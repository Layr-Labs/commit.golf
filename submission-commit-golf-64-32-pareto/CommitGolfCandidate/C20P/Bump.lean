import CommitGolfCandidate.C20P.MarkSeg2
import CommitGolfCandidate.C20C.Adv

namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem se8 : signExtend12 (8 : BitVec 12) = bv 8 := by decide +kernel
theorem se4095 : signExtend12 (4095 : BitVec 12) = bv 18446744073709551615 := by decide +kernel

theorem bump_ok (s : MachineState) : linearOK s [.ADDI .x1 .x1 8, .ADDI .x2 .x2 4095] := by
  refine ⟨by decide, rfl, rfl, by decide, rfl, rfl, trivial⟩

theorem bump_seq (s : MachineState) : seq s [.ADDI .x1 .x1 8, .ADDI .x2 .x2 4095] =
    (((s.setReg .x1 (s.getReg .x1 + signExtend12 8)).setPC (s.pc + 4)).setReg .x2
      (s.getReg .x2 + signExtend12 4095)).setPC (s.pc + 4 + 4) := by
  simp only [seq, List.foldl, execInstrBr, MachineState.getReg_setPC, pc_setPC',
    getReg_setReg_other _ _ _ _ (show Reg.x1 ≠ .x2 by decide)]

theorem bump_run' {o : Oracle} {s : MachineState} {X n : Nat} (pc : At 29 s)
    (r1 : s.getReg .x1 = bv X) (r2 : s.getReg .x2 = bv n) (pos : 1 ≤ n) :
    ∃ t, Reach o s t [] ∧ At 31 t ∧ t.getReg .x1 = bv (X + 8) ∧ t.getReg .x2 = bv (n - 1) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → t.getReg q = s.getReg q) ∧ t.mem = s.mem := by
  obtain ⟨run, at'⟩ := straight (o := o) pc c29 (bump_ok s)
  rw [bump_seq] at run at'
  refine ⟨_, run, at', ?_, ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC, getReg_setReg_other _ _ _ _ (by decide), MachineState.getReg_setPC,
      getReg_setReg_same _ _ _ (by decide), r1, se8, bv_add]
  · rw [MachineState.getReg_setPC, getReg_setReg_same _ _ _ (by decide), r2, se4095, bv_add, dec1 pos]
  · intro q h1 h2
    rw [MachineState.getReg_setPC, getReg_setReg_other _ _ _ _ (Ne.symm h2), MachineState.getReg_setPC,
      getReg_setReg_other _ _ _ _ (Ne.symm h1)]
  · rw [mem_setPC, mem_setReg, mem_setPC, mem_setReg]

end C20P
