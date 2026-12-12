import CommitGolfCandidate.F64Edges
import CommitGolfCandidate.C3PCommitPass1

namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.F64
open TwoPermutationPrototype.RV64.C3P (cpc cpc_next)
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] execute

def advances : Instr → Bool
  | .BEQ .. | .BNE .. | .BLT .. | .BGE .. | .BLTU .. | .BGEU .. | .JAL .. | .JALR .. => false
  | _ => true

def forwardWord (word : BitVec 32) : Bool :=
  match decodeInstruction word with
  | some (.base op) => advances op
  | _ => false

theorem forwardPC {s t : MachineState} {word : BitVec 32} {op : Instruction}
    (forward : forwardWord word = true) (decoded : decodeInstruction word = some op)
    (step : ordinaryStep s op = some t) : t.pc = s.pc+4 := by
  simp only [forwardWord,decoded] at forward
  cases op with
  | word | sraiw => contradiction
  | base i =>
    let dest := fun (x : Word) => decide (x = s.pc + 4)
    have edge : admissibleEdge dest s.pc i = true := by
      cases i <;> simp_all [dest,admissibleEdge,advances]
    exact of_decide_eq_true (edge_ordinary edge step)

private def ordinaryTail (img : Image) (fuel : Nat) (s : MachineState) (op : Instruction)
    (coins : Bool) : OracleComp World Execution :=
  match ordinaryStep s op with
  | none => pure ⟨.failure,s,1,0⟩
  | some t => do let e ← execute img fuel t coins; return e.charge (instructionCycles op) 0

/-- Compare one step with two continuations, including all random and oracle replies. -/
theorem stepEq (a b : Image) (s : MachineState) (k : Nat) (coins : Bool)
    (same : fetch a s = fetch b s)
    (ordinary : ∀ op t, fetch a s = some op → ordinaryStep s op = some t →
      execute a k t coins = execute b k t coins)
    (call : ∀ t : MachineState, t.pc = s.pc+4 → execute a k t coins = execute b k t coins) :
    execute a (k+1) s coins = execute b (k+1) s coins := by
  cases hf : fetch a s with
  | none => simp only [execute,←same,hf]
  | some op =>
    have other := same.symm.trans hf
    have rest : ordinaryTail a k s op coins = ordinaryTail b k s op coins := by
      unfold ordinaryTail
      cases h : ordinaryStep s op with
      | none => rfl
      | some t => dsimp only; rw [ordinary op t hf h]
    simp only [execute,hf,other]
    cases op with
    | word | sraiw => exact rest
    | base i =>
      cases i <;> try exact rest
      dsimp only
      split
      · cases q : oracleInput s with
        | none => rfl
        | some input =>
          dsimp only
          apply bind_congr; intro ans
          rw [call _ (by cases input with
                         | inl x => rfl
                         | inr k => cases k <;> rfl)]
      · split
        · rfl
        · split
          · apply bind_congr; intro ans; rw [call _ rfl]
          · rfl

/-- A forward instruction stream may be followed by any pair of equal tails.
    A fault within the stream preserves its exact location and charges. -/
theorem windowEq (a b : Image) (coins : Bool) (tail : Nat) :
    ∀ (n start : Nat) (s : MachineState), s.pc = cpc start →
    (∀ i, start ≤ i → i < start+n → ∀ u : MachineState, u.pc = cpc i →
      ∃ w, fetch a u = decodeInstruction w ∧ fetch b u = decodeInstruction w ∧ forwardWord w = true) →
    (∀ t : MachineState, t.pc = cpc (start+n) → execute a tail t coins = execute b tail t coins) →
    execute a (n+tail) s coins = execute b (n+tail) s coins := by
  intro n
  induction n with
  | zero => intro start s pc _ finish; simpa using finish s (by simpa using pc)
  | succ n ih =>
    intro start s pc slots finish
    obtain ⟨w,fa,fb,fw⟩ := slots start le_rfl (by omega) s pc
    have next (t : MachineState) (hp : t.pc = s.pc+4) :
        execute a (n+tail) t coins = execute b (n+tail) t coins := by
      apply ih (start+1) t
      · rw [hp,pc]; exact cpc_next start
      · intro i lo hi; exact slots i (by omega) (by omega)
      · intro u hu; apply finish; rw [show start+(n+1) = start+1+n by omega]; exact hu
    rw [Nat.succ_add]
    exact stepEq a b s _ coins (fa.trans fb.symm)
      (fun op t hf st => next t (forwardPC fw (fa.symm.trans hf) st)) next

/-- Properties of the packed executable are compositional over the exact counted
    subtrees emitted by the benchmark renderer. -/
def AllIn (lo hi off : Nat) {n : Nat} (p : ArtifactEncoding.Packed n) :=
  ∀ i : Fin n, lo ≤ off+i.val → off+i.val < hi → forwardWord (p.get 32 i) = true

instance {lo hi off n p} : Decidable (@AllIn lo hi off n p) := by unfold AllIn; infer_instance

def ForwardChunk {n : Nat} (p : ArtifactEncoding.Packed n) :=
  ∀ i : Fin n, forwardWord (p.get 32 i) = true

instance {n p} : Decidable (@ForwardChunk n p) := by unfold ForwardChunk; infer_instance

theorem allInside {lo hi off n p} (h : @ForwardChunk n p) : AllIn lo hi off p := fun i _ _ => h i

theorem allOutside {lo hi off n p} (h : off+n ≤ lo ∨ hi ≤ off) : @AllIn lo hi off n p := by
  intro i low high; have := i.isLt; omega

theorem allJoin {lo hi off l r} {p : ArtifactEncoding.Packed l} {q : ArtifactEncoding.Packed r}
    (a : AllIn lo hi off p) (b : AllIn lo hi (off+l) q) : AllIn lo hi off (.join p q) := by
  intro i low high
  by_cases left : i.val < l
  · rw [ArtifactEncoding.get_join_left _ _ _ _ left]; exact a ⟨i.val,left⟩ low high
  · rw [ArtifactEncoding.get_join_right _ _ _ _ left]
    exact b ⟨i.val-l,by have := i.isLt; omega⟩ (by change lo ≤ off+l+(i.val-l); omega)
      (by change off+l+(i.val-l) < hi; omega)

def EqualIn (lo hi off : Nat) {n : Nat} (p q : ArtifactEncoding.Packed n) :=
  ∀ i : Fin n, lo ≤ off+i.val → off+i.val < hi → p.get 32 i = q.get 32 i

instance {lo hi off n p q} : Decidable (@EqualIn lo hi off n p q) := by unfold EqualIn; infer_instance

theorem equalSame {lo hi off n} (p : ArtifactEncoding.Packed n) : EqualIn lo hi off p p :=
  fun _ _ _ => rfl

theorem equalOutside {lo hi off n p q} (h : off+n ≤ lo ∨ hi ≤ off) : @EqualIn lo hi off n p q := by
  intro i low high; have := i.isLt; omega

theorem equalJoin {lo hi off l r} {p a : ArtifactEncoding.Packed l} {q b : ArtifactEncoding.Packed r}
    (x : EqualIn lo hi off p a) (y : EqualIn lo hi (off+l) q b) :
    EqualIn lo hi off (.join p q) (.join a b) := by
  intro i low high
  by_cases left : i.val < l
  · rw [ArtifactEncoding.get_join_left _ _ _ _ left, ArtifactEncoding.get_join_left _ _ _ _ left]
    exact x ⟨i.val,left⟩ low high
  · rw [ArtifactEncoding.get_join_right _ _ _ _ left, ArtifactEncoding.get_join_right _ _ _ _ left]
    exact y ⟨i.val-l,by have := i.isLt; omega⟩ (by change lo ≤ off+l+(i.val-l); omega)
      (by change off+l+(i.val-l) < hi; omega)

end GradedFusion
