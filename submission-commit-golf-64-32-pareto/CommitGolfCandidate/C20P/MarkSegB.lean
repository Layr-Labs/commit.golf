import CommitGolfCandidate.C20P.MarkSegA

/-! # C20-P. ALU segments of the P93 check mark loop. -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem shr_run {o : Oracle} {s : MachineState} {P a k : Nat} (pc : At P s)
    (code : covers P [.SRLI .x4 .x4 (BitVec.ofNat 6 k)] = true) (hk : k < 64)
    (x4 : s.getReg .x4 = bv a) (ha : a < W64) :
    ∃ t, Reach o s t [] ∧ At (P + 1) t ∧ t.getReg .x4 = bv (a / 2 ^ k) ∧
      (∀ q, q ≠ .x4 → t.getReg q = s.getReg q) ∧ t.mem = s.mem := by
  have ok : linearOK s [.SRLI .x4 .x4 (BitVec.ofNat 6 k)] := by sym []
  obtain ⟨run, at'⟩ := straight (o := o) pc code ok
  have kk : (BitVec.ofNat 6 k).toNat = k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, run, at', ?_, ?_, ?_⟩
  · sym [x4, kk, srl_bv _ _ ha]
  · intro q hq; have := Ne.symm hq; sym []
  · sym []; simp only [mem_setPC, mem_setReg]

end C20P
