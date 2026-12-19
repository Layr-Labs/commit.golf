import CommitGolfCandidate.BankAccess
namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 TwoPermutationPrototype.Sampling OracleComp
open QOpening (OpeningLayout trapdoorBase proofBase nonceBase indicesBase)
open TwoPermutationPrototype.RV64
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
attribute [local simp] QOpening.getReg_setReg MachineState.getReg_setPC
theorem write_pc {bits : Nat} (st : MachineState) (d : Word) (v : BitVec bits) :
    (writeBits st d v).pc = st.pc + 4 := rfl

theorem charge_merge (r : Execution) (a b c d : Nat) :
    (r.charge a b).charge c d = r.charge (c+a) (d+b) := by
  cases r; simp [Execution.charge]; omega

def fadv (s : MachineState) : MachineState := ([.ADDI .x12 .x12 200] : List Instr).foldl execInstrBr s
def recFwdTrace (x TW : Nat) : Nat → Nat → MachineState → OracleComp World MachineState
  | 0, _, s => pure s
  | n+1, k, s => do
      let y ← World.query (.inr (.inr (.inl (packBuffer (window (memoryView (fpre k s)) (grpWord k x))))))
      recFwdTrace x TW n (k+1) (fadv (writeBits (fpre k s) (wordAddress (TW+25*k)) y))



theorem fwd_step_rec (x TW k fuel : Nat) (s : MachineState) (hk : k < 7) (hx : x < LENGTH)
    (at_ : RFwd x TW k s) (sb : grpWord k x + 25 ≤ 2^33) (tb : TW+25*k+25 ≤ 2^33) :
    execute openingImage ((fpreCode k).length+2+fuel) s true = (do
      let y ← World.query (.inr (.inr (.inl (packBuffer (window (memoryView (fpre k s)) (grpWord k x))))))
      let r ← execute openingImage fuel (fadv (writeBits (fpre k s) (wordAddress (TW+25*k)) y)) true
      pure (r.charge (cost (fpreCode k)+9) 1)) := by
  obtain ⟨_, _, _, _, ec, adv⟩ := accesses
  obtain ⟨run₁, pc₁, x10', _, _, keep'⟩ := fpre_ok s x TW k hk hx at_
  have fetched : fetch openingImage (fpre k s) = some (.base .ECALL) :=
    fetch_program _ _ .ECALL (ec k hk) pc₁
  rw [show (fpreCode k).length+2+fuel = (fpreCode k).length+((1+fuel)+1) by omega, run₁ _ true,
    execute_permutation_call openingImage (1+fuel) (fpre k s) true (grpWord k x) (TW+25*k) sb tb x10'
      ((keep' .x12 (by decide) (by decide) (by decide) (by decide)).trans at_.x12)
      ((keep' .x5 (by decide) (by decide) (by decide) (by decide)).trans at_.sel)
      ((keep' .x11 (by decide) (by decide) (by decide) (by decide)).trans at_.size)
      ((keep' .x13 (by decide) (by decide) (by decide) (by decide)).trans at_.prim) fetched]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y
  have pcw : (writeBits (fpre k s) (wordAddress (TW+25*k)) y).pc =
      BitVec.ofNat 64 (4096+4*(fPC k+(fpreCode k).length+1)) := by
    rw [write_pc, pc_next _ _ pc₁]
  have run₂ : Runs _ (fadv (writeBits (fpre k s) (wordAddress (TW+25*k)) y)) 1 1 :=
    (runs_pure _ _ _ (adv k hk) pcw rfl).cast rfl rfl
  rw [run₂ fuel true]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro r
  rw [charge_merge, charge_merge]

theorem fwd_next_rec (x TW k : Nat) (hk : k < 7) (hx : x < LENGTH) (s : MachineState)
    (at_ : RFwd x TW k s) (y : BitVec 1600) :
    RFwd x TW (k+1) (fadv (writeBits (fpre k s) (wordAddress (TW+25*k)) y)) ∧
      ∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → r ≠ .x24 → r ≠ .x25 →
        (fadv (writeBits (fpre k s) (wordAddress (TW+25*k)) y)).getReg r = s.getReg r := by
  obtain ⟨_, pc₁, _, high, low, keep'⟩ := fpre_ok s x TW k hk hx at_
  have w (r : Reg) := writeBits_register (fpre k s) (wordAddress (TW+25*k)) y r
  have adv12 : (fadv (writeBits (fpre k s) (wordAddress (TW+25*k)) y)).getReg .x12 =
      (writeBits (fpre k s) (wordAddress (TW+25*k)) y).getReg .x12 + signExtend12 200 := by
    simp [fadv, execInstrBr]
  have advKeep (r : Reg) (a : r ≠ .x12) : (fadv (writeBits (fpre k s) (wordAddress (TW+25*k)) y)).getReg r =
      (writeBits (fpre k s) (wordAddress (TW+25*k)) y).getReg r := by simp [fadv, execInstrBr, Ne.symm a]
  have all (r : Reg) (a : r ≠ .x6) (b : r ≠ .x10) (c : r ≠ .x12) (d : r ≠ .x24) (e : r ≠ .x25) :
      (fadv (writeBits (fpre k s) (wordAddress (TW+25*k)) y)).getReg r = s.getReg r := by
    rw [advKeep r c, w, keep' r a b d e]
  refine ⟨⟨?_, fun z => by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, at_.space⟩, all⟩
  · rw [fadv, pure_pc _ _ rfl, write_pc, pc₁, show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, fPC]
    simp only [List.length_cons, List.length_nil]
    apply congrArg (BitVec.ofNat 64); omega
  · rw [adv12, w, keep' _ (by decide) (by decide) (by decide) (by decide), at_.x12,
      show signExtend12 (200 : BitVec 12) = wordAddress 25 by decide, ← wordAddress_add]; congr 1
  · rw [all _ (by decide) (by decide) (by decide) (by decide) (by decide), at_.sel]
  · rw [all _ (by decide) (by decide) (by decide) (by decide) (by decide), at_.size]
  · rw [all _ (by decide) (by decide) (by decide) (by decide) (by decide), at_.prim]
  · rw [all _ (by decide) (by decide) (by decide) (by decide) (by decide), at_.five]
  · rw [all _ (by decide) (by decide) (by decide) (by decide) (by decide), at_.width]
  · intro j hj
    have ne : recBase j ≠ .x6 ∧ recBase j ≠ .x10 ∧ recBase j ≠ .x12 ∧ recBase j ≠ .x24 ∧ recBase j ≠ .x25 := by
      unfold recBase; split <;> decide
    obtain ⟨a,b,c,d,e⟩ := ne
    rw [all _ a b c d e, at_.bases j hj]
  · intro _; rw [advKeep _ (by decide), w, high]
  · intro _; rw [advKeep _ (by decide), w, low]
  · apply Tables.of_mem (t := fadv _) _ (show (fadv (writeBits (fpre k s) (wordAddress (TW+25*k)) y)).mem =
        (writeBits (fpre k s) (wordAddress (TW+25*k)) y).mem from pure_mem _ _ rfl)
    intro i hi
    have room := at_.space
    rw [permutation_write_memory _ _ _ y (by omega) (by omega), writeWindow, dite_eq_right (by omega),
      view_of_mem (fpre_mem k s)]
    exact at_.tabs i hi

theorem fwd_run_rec (x TW : Nat) (hx : x < LENGTH) (tb : TW+25*7 ≤ 2^33) (sb : ∀ k < 7, grpWord k x + 25 ≤ 2^33) :
    ∀ n k fuel (s : MachineState), k+n ≤ 7 → RFwd x TW k s →
      execute openingImage (fSteps n k+fuel) s true = (do
        let t ← recFwdTrace x TW n k s
        let r ← execute openingImage fuel t true
        pure (r.charge (fCycles n k) n)) := by
  intro n
  induction n with
  | zero =>
    intro k fuel s _ _
    simp only [recFwdTrace, pure_bind, fSteps, fCycles, Nat.zero_add]
    conv => lhs; rw [← bind_pure (execute openingImage fuel s true)]
    apply bind_congr; intro r; cases r; simp [Execution.charge]
  | succ n ih =>
    intro k fuel s le at_
    rw [fSteps, Nat.add_assoc ((fpreCode k).length+2) _ fuel,
      fwd_step_rec x TW k _ s (by omega) hx at_ (sb k (by omega)) (by omega)]
    simp only [recFwdTrace, bind_assoc]
    apply bind_congr; intro y
    rw [ih (k+1) fuel (fadv (writeBits (fpre k s) (wordAddress (TW+25*k)) y)) (by omega) (fwd_next_rec x TW k (by omega) hx s at_ y).1]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro t
    apply bind_congr; intro r
    rw [charge_merge, fCycles, show 1+n=n+1 by omega]

theorem fwd_post_rec (x TW : Nat) (hx : x < LENGTH) : ∀ n k (s t : MachineState), k+n ≤ 7 → RFwd x TW k s →
    t ∈ support (recFwdTrace x TW n k s) →
      RFwd x TW (k+n) t ∧ ∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x12 → r ≠ .x24 → r ≠ .x25 → t.getReg r = s.getReg r := by
  intro n
  induction n with
  | zero =>
    intro k s t _ at_ hit
    simp only [recFwdTrace, support_pure, Set.mem_singleton_iff] at hit
    subst t; exact ⟨at_, fun _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    intro k s t le at_ hit
    simp only [recFwdTrace, mem_support_bind_iff] at hit
    obtain ⟨y, _, rest⟩ := hit
    obtain ⟨next, keep⟩ := fwd_next_rec x TW k (by omega) hx s at_ y
    obtain ⟨fin, keep'⟩ := ih (k+1) _ t (by omega) next rest
    exact ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 n] using fin,
      fun r a b c d e => (keep' r a b c d e).trans (keep r a b c d e)⟩


end TwoPermutationPrototype.QuadOpening
