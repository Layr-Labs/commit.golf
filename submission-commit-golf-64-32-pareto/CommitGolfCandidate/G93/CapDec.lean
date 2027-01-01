import CommitGolfCandidate.G93.CapIter
set_option linter.deprecated false
namespace G93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- The P93 decrement and latch (5306–5308): the binary loop stops after node 128. -/
theorem decrement (o : Oracle) {s : MachineState} {n : Nat}
    (pc : At 5306 s) (g : CapRegs s (n+1)) (lo : 127 ≤ n) (hi : n < 255) :
    ∃ t, Reach o s t [] ∧ At (if n=127 then 5309 else 5296) t ∧ CapRegs t n ∧ t.mem = s.mem := by
  let code := [Instr.ADDI .x26 .x26 4095]
  obtain ⟨r1,a1⟩ := straight (o := o) pc (show covers 5306 code = true by decide +kernel)
    (by sym [code])
  let u1 := seq s code
  have y26 : u1.getReg .x26 = bv n := by
    change s.getReg .x26 + signExtend12 4095 = _
    rw [g.x26,bv,← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 1 + signExtend12 4095 = 0#64 from rfl,BitVec.add_zero]
  have k1 : ∀ q, q ≠ .x26 → u1.getReg q = s.getReg q := by
    intro q h
    simp only [u1, code, seq, List.foldl, execInstrBr, MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h)]
  let code2 := [Instr.ADDI .x1 .x0 127]
  obtain ⟨r2,a⟩ := straight (o := o) (show At 5307 u1 from a1) (show covers 5307 code2 = true by decide +kernel)
    (by sym [code2])
  let u := seq u1 code2
  have r : Reach o s u [] := r1.trans r2
  have k2 : ∀ q, q ≠ .x1 → u.getReg q = u1.getReg q := by
    intro q h
    simp only [u, code2, seq, List.foldl, execInstrBr, MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm h)]
  have x26 : u.getReg .x26 = bv n := by rw [k2 _ (by decide)]; exact y26
  have x1 : u.getReg .x1 = bv 127 := rfl
  have eq : u.getReg .x26 = u.getReg .x1 ↔ n=127 := by
    rw [x26,x1];exact bv_inj (by omega) (by decide : 127 < W64)
  have run := one_step (o := o) (i := .BNE .x26 .x1 8144) (show At 5308 u from a) (by decide +kernel) (by simp) rfl
  simp only [execInstrBr,bne_iff_ne,ne_eq,eq] at run
  have keep : ∀ q, q ≠ .x1 → q ≠ .x26 → u.getReg q = s.getReg q := by
    intro q h1 h26
    rw [k2 q h1, k1 q h26]
  have step (w : Word) : CapRegs (u.setPC w) n ∧ (u.setPC w).mem = s.mem :=
    ⟨⟨(keep _ (by decide) (by decide)).trans g.x5,(keep _ (by decide) (by decide)).trans g.x8,
      (keep _ (by decide) (by decide)).trans g.x9,(keep _ (by decide) (by decide)).trans g.x11,
      (keep _ (by decide) (by decide)).trans g.x13,x26⟩,rfl⟩
  by_cases hz : n=127
  · simp only [hz,not_true_eq_false,↓reduceIte] at run
    rw [ite_eq_left hz]
    exact ⟨_,r.trans run,at_step (show At 5308 u from a) (by decide),step _⟩
  · simp only [hz,not_false_eq_true,↓reduceIte] at run
    rw [ite_eq_right hz]
    exact ⟨_,r.trans run,C19B.pc_branch (show At 5308 u from a) (signExtend13 8144) rfl (by decide +kernel),step _⟩

end G93
