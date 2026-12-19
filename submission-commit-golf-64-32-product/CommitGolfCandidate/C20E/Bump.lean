import CommitGolfCandidate.C20E.Mark
import CommitGolfCandidate.C20C.Adv
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

private def vbump : List Instr := [.ADDI .x1 .x1 8, .ADDI .x2 .x2 4095]

theorem bump_run (o : Oracle) {s : MachineState} {X n : Nat} (pc : At 33 s)
    (r1 : s.getReg .x1 = bv X) (r2 : s.getReg .x2 = bv n) (pos : 1 ≤ n) :
    ∃ t, Reach o s t [] ∧ At 35 t ∧ t.getReg .x1 = bv (X+8) ∧ t.getReg .x2 = bv (n-1) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → t.getReg q = s.getReg q) ∧ t.mem = s.mem := by
  have d := dec1 pos
  have ok : linearOK s vbump := by sym [vbump,r1,r2,d]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 33 vbump = true by decide +kernel) ok
  refine ⟨_,r,a,?_,?_,?_,rfl⟩
  · sym [vbump,r1,r2,d]
  · sym [vbump,r1,r2,d]
  · intro q h1 h2
    simp only [seq,vbump,List.foldl,execInstrBr,MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h2)]
    simp only [MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h1)]

end C20E
