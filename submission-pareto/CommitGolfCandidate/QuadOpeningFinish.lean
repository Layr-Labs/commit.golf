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

private theorem sweep_frame (state : MachineState) (remaining address : Nat) (bounded : remaining < 256)
    (above : trapdoorBase ≤ address) (fit : address < 2^64)
    (pc : state.pc = if remaining = 0 then 0x1c0c else 0x1bf0)
    (at_ : LoopAt state remaining) :
    (markLoopMachine state remaining).getMem (BitVec.ofNat 64 address) =
      state.getMem (BitVec.ofNat 64 address) := by
  induction remaining generalizing state with
  | zero => rfl
  | succ remaining ih =>
    have parentPC : state.pc = 0x1bf0 := by simpa using pc
    have ⟨_, _, parent⟩ := loop_addresses state (remaining+1) at_ bounded
    have mark := mark_parent_post state parentPC
    have different : BitVec.ofNat 64 address ≠ state.getReg .x6 := by
      rw [parent]
      intro same
      have below := marks_before_trapdoor
      have cellFit : markBase + 8*(remaining+1) < 2^64 := by unfold markBase; omega
      have eq := nat_address_injective fit cellFit same
      omega
    have ⟨nextAt, nextPC⟩ := loop_next state remaining at_ (by omega) parentPC
    have earlier := observed_store_outside _ _ _ _ _ mark.1 different
    change (markLoopMachine (markLoopPrefix state 7) remaining).getMem (BitVec.ofNat 64 address) = _
    exact (ih _ (by omega) nextPC nextAt).trans earlier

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
  have swept := sweep_frame _ 255 address (by decide) above fit (by simpa using firstPC) firstAt
  have entry : (markSweepEntry state).getMem (BitVec.ofNat 64 address) =
      state.getMem (BitVec.ofNat 64 address) := by
    unfold MachineState.getMem
    rw [entryMem]
  exact ((prep_get_mem _ _).trans swept).trans entry

attribute [local simp] at_root_test

attribute [local simp] QOpening.getReg_setReg QOpening.getReg_setMem

@[local simp] private theorem abi_zero (state : MachineState) : state.getReg .x0 = 0#64 := rfl

theorem root_exit (state : MachineState) (pc : state.pc = 0x1cb8)
    (root : state.getReg .x6 = 1#64) (one : state.getReg .x23 = 1#64) (fuel : Nat) (allowCoins : Bool) :
    let result := exitPrefix (advancePrefix state 41 1) 3
    execute openingImage (5 + fuel) state allowCoins = pure ⟨.success, result, 5, 0⟩ ∧
    result.mem = state.mem ∧ result.getReg .x11 = state.getReg .x21 - state.getReg .x20 := by
  let checked := advancePrefix state 41 1
  have same : state.getReg .x6 = state.getReg .x23 := root.trans one.symm
  have ready : checked.pc = 0x1cd8 := by rw [advance_root_target state pc, same]; simp
  have memory : checked.mem = state.mem := by
    simp [checked, advancePrefix, advanceCode, execInstrBr, signExtend12, same]
    rfl
  have dest : checked.getReg .x21 = state.getReg .x21 := by
    simp [checked, advancePrefix, advanceCode, execInstrBr, signExtend12, same]
  have start : checked.getReg .x20 = state.getReg .x20 := by
    simp [checked, advancePrefix, advanceCode, execInstrBr, signExtend12, same]
  refine ⟨?_, (exit_memory checked).trans memory, ?_⟩
  · rw [show 5 + fuel = 1 + (4 + fuel) by omega, execute_advance_root_test _ pc,
      execute_exit _ ready]
    simp [Execution.charge, checked]
  · rw [exit_register, dest, start]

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
