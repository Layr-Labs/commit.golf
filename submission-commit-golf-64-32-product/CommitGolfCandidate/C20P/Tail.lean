import CommitGolfCandidate.C20P.Code

/-! # C20-P. Scan tail 4371..4390 (x22 = proof base + 392n + 24f + 8g) and the length branch 4391..4396. -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

theorem jal_eq' (s : MachineState) (k : BitVec 21) :
    execInstrBr s (.JAL .x0 k) = s.setPC (s.pc + signExtend21 k) := rfl

theorem shl_bv (a k : Nat) : bv a <<< k = bv (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv, BitVec.toNat_ofNat, two64]
  rw [Nat.mod_mul_mod]

theorem tailA_run {o : Oracle} {s : MachineState} {B n f g : Nat} (pc : At 4371 s)
    (x16 : s.getReg .x16 = bv n) (x26 : s.getReg .x26 = bv f) (x6 : s.getReg .x6 = bv g)
    (x15 : s.getReg .x15 = bv B) :
    Reach o s (seq s tailA) [] ∧ At 4379 (seq s tailA) ∧
      (seq s tailA).getReg .x22 = bv (B + 392 * n + 24 * f + 8 * g) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x22 → (seq s tailA).getReg q = s.getReg q) ∧
      (seq s tailA).mem = s.mem := by
  have ok : linearOK s tailA := by sym [tailA]
  obtain ⟨run, at'⟩ := straight (o := o) pc cA ok
  refine ⟨run, at', ?_, ?_, ?_⟩
  · sym [tailA, x16, x26, x6, x15, getReg_x0', BitVec.zero_add]
    simp only [mul_bv, shl_bv, bv_add]
    congr 1; ring
  · intro q h1 h2 h22; have := Ne.symm h1; have := Ne.symm h2; have := Ne.symm h22
    sym [tailA]
  · sym [tailA]; simp only [mem_setPC, mem_setReg]

theorem tailB_run {o : Oracle} {s : MachineState} (pc : At 4379 s) :
    Reach o s (seq s tailB) [] ∧ At 4391 (seq s tailB) ∧
      (∀ q, q ≠ .x2 → q ≠ .x3 → q ≠ .x25 → (seq s tailB).getReg q = s.getReg q) ∧
      (seq s tailB).mem = s.mem := by
  have ok : linearOK s tailB := by sym [tailB]
  obtain ⟨run, at'⟩ := straight (o := o) pc cB ok
  refine ⟨run, at', ?_, ?_⟩
  · intro q h2 h3 h25; have := Ne.symm h2; have := Ne.symm h3; have := Ne.symm h25
    sym [tailB]
  · sym [tailB]; simp only [mem_setPC, mem_setReg]

theorem tailC_run {o : Oracle} {s : MachineState} (pc : At 4393 s) :
    Reach o s (seq s tailC) [] ∧ At 4396 (seq s tailC) ∧ (seq s tailC).getReg .x23 = 0 ∧
      (seq s tailC).getReg .x5 = 0 ∧
      (∀ q, q ≠ .x23 → q ≠ .x24 → q ≠ .x5 → (seq s tailC).getReg q = s.getReg q) ∧
      (seq s tailC).mem = s.mem := by
  have ok : linearOK s tailC := by sym [tailC]
  obtain ⟨run, at'⟩ := straight (o := o) pc cC ok
  refine ⟨run, at', ?_, ?_, ?_, ?_⟩
  · sym [tailC, getReg_x0']
  · sym [tailC, getReg_x0']
  · intro q h23 h24 h5; have := Ne.symm h23; have := Ne.symm h24; have := Ne.symm h5
    sym [tailC]
  · sym [tailC]; simp only [mem_setPC, mem_setReg]

/-- The scan tail and length branch: reject, or pc 4396 with the record-loop registers. -/
theorem tail_run {o : Oracle} {s : MachineState} {B n f g : Nat} (pc : At 4371 s)
    (x16 : s.getReg .x16 = bv n) (x26 : s.getReg .x26 = bv f) (x6 : s.getReg .x6 = bv g)
    (x15 : s.getReg .x15 = bv B) :
    (∃ t, Reach o s t [] ∧ At 7096 t) ∨
    (∃ t, Reach o s t [] ∧ At 4396 t ∧ t.mem = s.mem ∧
      t.getReg .x22 = bv (B + 392 * n + 24 * f + 8 * g) ∧ t.getReg .x23 = 0 ∧ t.getReg .x5 = 0 ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x22 → q ≠ .x23 → q ≠ .x24 → q ≠ .x25 → q ≠ .x5 →
        t.getReg q = s.getReg q)) := by
  obtain ⟨rA, aA, vA, kA, mA⟩ := tailA_run (o := o) pc x16 x26 x6 x15
  obtain ⟨rB, aB, kB, mB⟩ := tailB_run (o := o) aA
  set u := seq (seq s tailA) tailB with hu
  have rb := one_step (o := o) (i := .BEQ .x25 .x17 8) aB i4391 (by simp) rfl
  by_cases e : u.getReg .x25 = u.getReg .x17
  · right
    have ex : execInstrBr u (.BEQ .x25 .x17 8) = u.setPC (u.pc + signExtend13 8) := by
      simp only [execInstrBr, e, beq_self_eq_true, ↓reduceIte]
    rw [ex] at rb
    have a2 : At 4393 (u.setPC (u.pc + signExtend13 8)) :=
      at_jump (p := 4391) (k := 2) aB (by omega) _ (by decide)
    obtain ⟨rC, aC, c23, c5, kC, mC⟩ := tailC_run (o := o) a2
    refine ⟨_, rA.trans (rB.trans (rb.trans rC)), aC, ?_, ?_, c23, c5, ?_⟩
    · rw [mC, mem_setPC, mB, mA]
    · rw [kC _ (by decide) (by decide) (by decide), MachineState.getReg_setPC,
        kB _ (by decide) (by decide) (by decide), vA]
    · intro q h1 h2 h3 h22 h23 h24 h25 h5
      rw [kC q h23 h24 h5, MachineState.getReg_setPC, kB q h2 h3 h25, kA q h1 h2 h22]
  · left
    have ex : execInstrBr u (.BEQ .x25 .x17 8) = u.setPC (u.pc + 4) := by
      simp only [execInstrBr, beq_iff_eq, e, ↓reduceIte, Bool.false_eq_true]
    rw [ex] at rb
    have a2 : At 4392 (u.setPC (u.pc + 4)) := at_step aB (by omega)
    have rj := one_step (o := o) (i := .JAL .x0 10816) a2 i4392 (by simp)
      (by simp [ordinaryStep, memoryArgumentsValid, memAccess])
    have aj : At 7096 (execInstrBr (u.setPC (u.pc + 4)) (.JAL .x0 10816)) := by
      rw [jal_eq']
      exact at_jump (p := 4392) (k := 2704) a2 (by omega) _ (by decide)
    exact ⟨_, rA.trans (rB.trans (rb.trans rj)), aj⟩

end C20P
