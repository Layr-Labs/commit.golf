import CommitGolfCandidate.F64Edges
import CommitGolfCandidate.Execution

namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate
set_option Elab.async false
set_option maxHeartbeats 1500000

/-- Two images agree for arbitrarily long runs inside a state invariant. Successful
    oracle and random calls preserve the register file while advancing the PC. -/
structure Confined (a b : Image) (P : MachineState → Prop) : Prop where
  fetchEq : ∀ s, P s → fetch a s = fetch b s
  ordinary : ∀ s i t, P s → fetch a s = some i → ordinaryStep s i = some t → P t
  call : ∀ s, P s → fetch a s = some (.base .ECALL) → ∀ t : MachineState, t.pc = s.pc+4 →
    (∀ r, t.getReg r = s.getReg r) → P t

private def rest (img : Image) (fuel : Nat) (s : MachineState) (op : Instruction) (coins : Bool) :
    OracleComp World Execution :=
  match ordinaryStep s op with
  | none => pure ⟨.failure,s,1,0⟩
  | some t => do let e ← execute img fuel t coins; return e.charge (instructionCycles op) 0

theorem Confined.run {a b P} (region : Confined a b P) (coins : Bool) :
    ∀ n (s : MachineState), P s → execute a n s coins = execute b n s coins := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hs
    have same := region.fetchEq s hs
    cases hf : fetch a s with
    | none => simp only [execute,←same,hf]
    | some op =>
      have other := same.symm.trans hf
      have ord : rest a n s op coins = rest b n s op coins := by
        unfold rest
        cases h : ordinaryStep s op with
        | none => rfl
        | some t => dsimp only; rw [ih t (region.ordinary s op t hs hf h)]
      simp only [execute,hf,other]
      cases op with
      | word | sraiw => exact ord
      | base i =>
        cases i <;> try exact ord
        dsimp only
        split
        · cases q : oracleInput s with
          | none => rfl
          | some input =>
            dsimp only
            apply bind_congr; intro ans
            rw [ih _ (region.call s hs hf _ (by cases input with
                                               | inl x => rfl
                                               | inr j => cases j <;> rfl) (by
              intro r
              cases input with
              | inl x => exact writeBits_register .. 
              | inr j => cases j <;> exact writeBits_register ..))]
        · split
          · rfl
          · split
            · apply bind_congr; intro ans
              rw [ih _ (region.call s hs hf _ rfl (fun r => writeBits_register ..))]
            · rfl

end GradedFusion
