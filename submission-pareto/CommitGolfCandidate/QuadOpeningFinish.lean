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
    (fit : address < 2^64) (pc : state.pc = 0x1b14)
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

/-- The root (odd) shifts to node 0, which fails the parent and zero tests and jumps to the exit. -/
theorem root_exit (state : MachineState) (finished : Finished state) (root : state.getReg .x6 = 1#64) :
    ∃ leave : MachineState, (∀ fuel allowCoins, execute openingImage (11 + fuel) state allowCoins =
        pure ⟨.success, exitPrefix leave 3, 11, 0⟩) ∧
      (exitPrefix leave 3).mem = state.mem ∧
      (exitPrefix leave 3).getReg .x11 = state.getReg .x21 - state.getReg .x20 := by
  obtain ⟨tested, run, target, node6, regs, memory⟩ := finished_test state finished
  have odd : (state.getReg .x6 &&& 1#64) ≠ 0#64 := by rw [root]; decide
  have shiftPC : tested.pc = 0x1bec := by rw [target, if_neg odd]
  let up := advancePrefix tested 2 1
  have upPC : up.pc = 0x1bf0 := advance_shift_pc tested shiftPC
  have upNode : up.getReg .x6 = 0#64 := by
    change (advancePrefix tested 2 1).getReg .x6 = _
    rw [advance_shift_value, node6, root]
    decide
  let parentTested := advancePrefix up 3 2
  have ptNode : parentTested.getReg .x6 = 0#64 := (parent_test_x6 up).trans upNode
  have ptPC : parentTested.pc = 0x1bf8 := by
    change (advancePrefix up 3 2).pc = _
    rw [parent_test_target up upPC, upNode]
    decide
  let zeroed := advancePrefix parentTested 5 1
  have zPC : zeroed.pc = 0x1bfc := by
    change (advancePrefix parentTested 5 1).pc = _
    rw [zero_test_target parentTested ptPC, if_pos ptNode]
  let leave := advancePrefix zeroed 6 1
  have lPC : leave.pc = 0x1c04 := leave_jump_target zeroed zPC
  have regsAll (r : Reg) (a : r ≠ .x6) (b : r ≠ .x7) : leave.getReg r = state.getReg r := by
    change (advancePrefix (advancePrefix (advancePrefix (advancePrefix tested 2 1) 3 2) 5 1) 6 1).getReg r = _
    rw [advance_leave_register _ r a b, advance_zero_register _ r a b, advance_parent_register _ r a b,
      advance_shift_register _ r a b, regs r a b]
  have memAll : leave.mem = state.mem := by
    change (advancePrefix (advancePrefix (advancePrefix (advancePrefix tested 2 1) 3 2) 5 1) 6 1).mem = _
    rw [advance_leave_mem, advance_zero_mem, advance_parent_mem, advance_shift_mem, memory]
  refine ⟨leave, fun fuel coins => ?_, (exit_memory _).trans memAll, ?_⟩
  · have chain := (((run.next (fun f c => execute_advance_shift tested shiftPC f c)).next
        (fun f c => execute_parent_test up upPC f c)).next
        (fun f c => execute_zero_test parentTested ptPC f c)).next
        (fun f c => execute_leave_jump zeroed zPC f c)
    rw [show 11 + fuel = 2 + 1 + 2 + 1 + 1 + (4 + fuel) by omega, chain (4+fuel) coins, execute_exit leave lPC]
    simp [Execution.charge]
  · rw [exit_register, regsAll .x21 (by decide) (by decide), regsAll .x20 (by decide) (by decide)]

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
