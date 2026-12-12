import CommitGolf.Statements
import Mathlib.Tactic

set_option Elab.async false
namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv OracleComp RiscvZkvm.Rv64
set_option autoImplicit false

/-- Closed fetch region. An ECALL which faults or halts needs no continuation;
requiring the next PC for all ECALLs also covers every possible oracle answer. -/
structure Locality (im other : Image) (region : Word → Prop) : Prop where
  fetchEq : ∀ s : MachineState, region s.pc → fetch im s=fetch other s
  ordinary : ∀ s : MachineState, ∀ i t, region s.pc → fetch im s=some i →
    ordinaryStep s i=some t → region t.pc
  call : ∀ s : MachineState, region s.pc → fetch im s=some (.base .ECALL) → region (s.pc+4)

private def rest (img : Image) (n : Nat) (s : MachineState) (op : Instruction) (coins : Bool) :
    OracleComp World Execution :=
  match ordinaryStep s op with
  | none => pure ⟨.failure,s,1,0⟩
  | some next => do let e ← execute img n next coins;return e.charge (instructionCycles op) 0

theorem Locality.executeEq {im other reg} (L : Locality im other reg) (coins : Bool) :
    ∀ n (s : MachineState), reg s.pc → execute im n s coins=execute other n s coins := by
  intro n
  induction n with
  | zero => intro s _;rfl
  | succ n ih =>
    intro s hs
    have same := L.fetchEq s hs
    cases hf : fetch im s with
    | none => simp only [execute,←same,hf]
    | some op =>
      have hother : fetch other s=some op := same.symm.trans hf
      have ordinary : rest im n s op coins=rest other n s op coins := by
        unfold rest
        cases h : ordinaryStep s op with
        | none => rfl
        | some t => dsimp only; rw [ih t (L.ordinary s op t hs hf h)]
      simp only [execute,hf,hother]
      cases op with
      | word op rd rs1 rs2 => exact ordinary
      | sraiw rd rs shift => exact ordinary
      | base i =>
        cases i <;> try exact ordinary
        have next := L.call s hs hf
        dsimp only
        split
        · cases available : oracleInput s with
          | none => rfl
          | some q =>
            dsimp only
            apply bind_congr;intro ans
            rw [ih _ (by cases q with
                         | inl x => exact next
                         | inr k => cases k <;> exact next)]
        · split
          · rfl
          · split
            · apply bind_congr;intro ans
              rw [ih _ (by exact next)]
            · rfl

end CommitGolfCandidate.F64
