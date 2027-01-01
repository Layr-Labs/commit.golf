import CommitGolfCandidate.C20P.MarkSegB
import CommitGolfCandidate.C20P.Code

namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem mulshr_run {o : Oracle} {s : MachineState} {P a m : Nat} (pc : At P s)
    (code : covers P [.ADDI .x6 .x0 (BitVec.ofNat 12 m), .MUL .x4 .x4 .x6, .SRLI .x4 .x4 8] = true)
    (hm : m < 2048) (x4 : s.getReg .x4 = bv a) (ha : a * m < W64) :
    ∃ t, Reach o s t [] ∧ At (P + 3) t ∧ t.getReg .x4 = bv (a * m / 256) ∧
      (∀ q, q ≠ .x4 → q ≠ .x6 → t.getReg q = s.getReg q) ∧ t.mem = s.mem := by
  have ok : linearOK s [.ADDI .x6 .x0 (BitVec.ofNat 12 m), .MUL .x4 .x4 .x6, .SRLI .x4 .x4 8] := by sym []
  obtain ⟨run, at'⟩ := straight (o := o) pc code ok
  refine ⟨_, run, at', ?_, ?_, ?_⟩
  · sym [x4, se12 _ hm, getReg_x0', BitVec.zero_add, mul_bv, srl_bv _ _ ha]; norm_num
  · intro q h4 h6; have := Ne.symm h4; have := Ne.symm h6; sym []
  · sym []; simp only [mem_setPC, mem_setReg]

theorem load_run {o : Oracle} {s : MachineState} {j I : Nat} (pc : At 13 s)
    (code : covers 13 [.LD .x4 .x1 0, .SRLI .x4 .x4 15] = true)
    (x1 : s.getReg .x1 = bv (ixAddr j)) (hj : j < 16777216)
    (idx : s.getMem (bv (ixAddr j)) = bv I) (hI : I < 16777216) :
    ∃ t, Reach o s t [] ∧ At 15 t ∧ t.getReg .x4 = bv (I / 2 ^ 15) ∧
      (∀ q, q ≠ .x4 → t.getReg q = s.getReg q) ∧ t.mem = s.mem := by
  have al : ixAddr j % 8 = 0 := by unfold ixAddr; omega
  have hi : ixAddr j + 8 ≤ 68719476736 := by unfold ixAddr; omega
  have ok : linearOK s [.LD .x4 .x1 0, .SRLI .x4 .x4 15] := by sym [x1]
  obtain ⟨run, at'⟩ := straight (o := o) pc code ok
  refine ⟨_, run, at', ?_, ?_, ?_⟩
  · sym [x1, idx, srl_bv _ _ (show I < W64 by omega)]
  · intro q hq; have := Ne.symm hq; sym []
  · sym []; simp only [mem_setPC, mem_setReg]

end C20P
