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

attribute [local irreducible] execute

attribute [local simp] QOpening.getReg_setReg QOpening.getReg_setMem

@[local simp] private theorem abi_zero (state : MachineState) : state.getReg .x0 = 0#64 := rfl

/-- The finished root (odd, at the climb loop) shifts to node 0, which fails the parity and zero
tests and jumps to the exit. -/
theorem root_exit (state : MachineState) (finished : Finished state 1) (root : state.getReg .x6 = 1#64) :
    ∃ leave : MachineState, (∀ fuel allowCoins, execute openingImage (9 + fuel) state allowCoins =
        pure ⟨.success, exitPrefix leave 3, 9, 0⟩) ∧
      (exitPrefix leave 3).mem = state.mem ∧
      (exitPrefix leave 3).getReg .x11 = state.getReg .x21 - state.getReg .x20 := by
  have pc : state.pc = BitVec.ofNat 64 (4096+4*shiftWord) := by
    unfold Finished at finished; simpa using finished
  obtain ⟨leave, up, lPC, _, lMem, lRegs⟩ := walk_climb state 0 root pc (by decide)
  have lAt : leave.pc = 0x1cd8 := by rw [lPC]; rfl
  refine ⟨leave, fun fuel coins => ?_, (exit_memory _).trans lMem, ?_⟩
  · rw [show 9 + fuel = (if 0 = 0 then 5 else if 0 % 2 = 1 then 3 else 4) + (4 + fuel) by simp; omega,
      up (4+fuel) coins, execute_exit leave lAt]
    simp [Execution.charge]
  · rw [exit_register, lRegs .x21 (by decide) (by decide), lRegs .x20 (by decide) (by decide)]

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
