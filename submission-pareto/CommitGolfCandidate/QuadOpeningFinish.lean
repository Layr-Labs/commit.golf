import CommitGolfCandidate.QuadOpeningCapPreparation
import CommitGolfCandidate.QuadOpeningCapEmit
import CommitGolfCandidate.QuadOpeningExit

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp
open QOpening (markBase trapdoorBase proofBase marks_before_trapdoor nat_address_injective)

private theorem observed_store_outside (before after : MachineState) (dest value address : Word)
    (memory : after.mem = (before.setMem dest value).mem) (outside : address ≠ dest) :
    after.getMem address = before.getMem address := by
  have observed : after.getMem address = (before.setMem dest value).getMem address :=
    congrFun memory address
  exact observed.trans (MachineState.getMem_setMem_ne outside)

attribute [local irreducible] markLoopPrefix execute

theorem prep_get_mem (m : MachineState) (a : Word) :
    (cursorEntry (sweepExit m)).getMem a = m.getMem a := by
  unfold MachineState.getMem
  rw [cursor_sweep_mem]

theorem cap_preparation_frame (state : MachineState) (address : Nat) (above : trapdoorBase ≤ address)
    (fit : address < 2^64) (pc : state.pc = 0x1be8)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) :
    (capPreparation state).getMem (BitVec.ofNat 64 address) =
      state.getMem (BitVec.ofNat 64 address) := by
  have ⟨firstPC, firstAt⟩ := mark_entry_at state pc base
  have entryMem : (markSweepEntry state).mem = state.mem := by
    simp [markSweepEntry, markEntryPrefix, markEntryCode, execInstrBr]
    rfl
  have swept := mark_sweep_frame _ 51 address (by decide) above fit (by simpa using firstPC) firstAt
  have entry : (markSweepEntry state).getMem (BitVec.ofNat 64 address) =
      state.getMem (BitVec.ofNat 64 address) := by
    unfold MachineState.getMem
    rw [entryMem]
  exact ((prep_get_mem _ _).trans swept).trans entry

attribute [local simp] QOpening.getReg_setReg QOpening.getReg_setMem

@[local simp] private theorem abi_zero (state : MachineState) : state.getReg .x0 = 0#64 := rfl

/-- The root's advance: odd, so it shifts to node 0 and falls through to the exit jump. -/
def rootLeave (state : MachineState) : MachineState :=
  advancePrefix (advanceUp state) 45 1

theorem root_exit (state : MachineState) (pc : state.pc = 0x1cb8)
    (root : state.getReg .x6 = 1#64) (fuel : Nat) (allowCoins : Bool) :
    let result := exitPrefix (rootLeave state) 3
    execute openingImage (9 + fuel) state allowCoins = pure ⟨.success, result, 9, 0⟩ ∧
    result.mem = state.mem ∧ result.getReg .x11 = state.getReg .x21 - state.getReg .x20 := by
  let checked := afterAdvanceChecks state
  have checkedReg (r : Reg) (h : r ≠ .x7) : checked.getReg r = state.getReg r := parity_check_reg state r h
  have upPC : checked.pc = 0x1cc0 := by
    change (advancePrefix state 41 2).pc = _
    rw [advance_parity_target state pc, root]
    decide
  have ⟨upNext, upNode, upRegs, upMem⟩ := advance_up_post checked upPC
  have leavePC : (advanceUp state).pc = 0x1cc8 := by
    change (advancePrefix checked 43 2).pc = _
    rw [upNext, checkedReg .x6 (by decide), root]
    decide
  have ⟨readyPC, leaveRegs, leaveMem⟩ := advance_leave_post (advanceUp state) leavePC
  have kept (r : Reg) (a : r ≠ .x7) (b : r ≠ .x6) : (rootLeave state).getReg r = state.getReg r :=
    ((leaveRegs r).trans (upRegs r b)).trans (checkedReg r a)
  have memory : (rootLeave state).mem = state.mem :=
    (leaveMem.trans upMem).trans (parity_check_mem state)
  refine ⟨?_, (exit_memory _).trans memory, ?_⟩
  · rw [show 9 + fuel = 2 + (2 + (1 + (4 + fuel))) by omega, execute_advance_parity_test _ pc,
      execute_advance_up (advancePrefix state 41 2) upPC,
      execute_advance_leave (advancePrefix (advancePrefix state 41 2) 43 2) leavePC,
      execute_exit (advancePrefix (advancePrefix (advancePrefix state 41 2) 43 2) 45 1) readyPC]
    simp [Execution.charge, rootLeave, advanceUp, afterAdvanceChecks, checked]
  · rw [exit_register, kept .x21 (by decide) (by decide), kept .x20 (by decide) (by decide)]

theorem terminal_length (state : MachineState) (outputLen : Nat)
    (final : state.getReg .x21 = BitVec.ofNat 64 (proofBase+outputLen))
    (start : state.getReg .x20 = BitVec.ofNat 64 proofBase)
    (fits : proofBase + outputLen ≤ MEMORY_BYTES) :
    (state.getReg .x21 - state.getReg .x20).toNat = outputLen := by
  rw [final, start, BitVec.ofNat_sub_ofNat_of_le (w := 64) _ _ (by
    have : proofBase < 2^64 := by decide
    omega) (by omega), Nat.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold MEMORY_BYTES at fits
  omega

end TwoPermutationPrototype.QuadOpening
