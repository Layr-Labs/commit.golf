import CommitGolfCandidate.C20G.Step

namespace C20G
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open C20E (CapRegs addr)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- The decrement and backward jump touch no memory. This is the machine
part of C20E.cap_dec without its honest-tree invariant. -/
theorem decrement (o : Oracle) {s : MachineState} {n : Nat}
    (pc : At 5287 s) (g : CapRegs s (n+1)) (hi : n < 255) :
    ∃ t, Reach o s t [] ∧ At (if n=0 then 5289 else 5277) t ∧ CapRegs t n ∧ t.mem = s.mem := by
  let code := [Instr.ADDI .x26 .x26 4095]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5287 code = true by decide +kernel)
    (by sym [code])
  let u := seq s code
  have x26 : u.getReg .x26 = bv n := by
    change s.getReg .x26 + signExtend12 4095 = _
    rw [g.x26,bv,← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 1 + signExtend12 4095 = 0#64 from rfl,BitVec.add_zero]
  have eq : u.getReg .x26 = u.getReg .x0 ↔ n=0 := by
    rw [x26];exact bv_inj (by omega) (by decide : 0 < W64)
  have run := one_step (o := o) (i := .BNE .x26 .x0 8148) (show At 5288 u from a) rfl (by simp) rfl
  simp only [execInstrBr,bne_iff_ne,ne_eq,eq] at run
  have step (w : Word) : CapRegs (u.setPC w) n ∧ (u.setPC w).mem = s.mem :=
    ⟨⟨g.x5,g.x8,g.x9,g.x11,g.x13,x26⟩,rfl⟩
  by_cases hz : n=0
  · simp only [hz,not_true_eq_false,↓reduceIte] at run
    rw [ite_eq_left hz]
    exact ⟨_,r.trans run,at_step a (by decide),step _⟩
  · simp only [hz,not_false_eq_true,↓reduceIte] at run
    rw [ite_eq_right hz]
    exact ⟨_,r.trans run,C19B.pc_branch (show At 5288 u from a) (signExtend13 8148) rfl rfl,step _⟩

end C20G
