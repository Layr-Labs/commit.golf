import CommitGolfCandidate.C20C.Epilogue
set_option linter.deprecated false

/-! # C20-C. Advance to the next record (5212–5216) -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem dec1 {c : Nat} (h : 1 ≤ c) : bv (c + 18446744073709551615) = bv (c - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [bv, BitVec.toNat_ofNat]; omega

/-- Advance the record pointers and either loop back to the next record or leave the loop. -/
theorem adv_run {o : Oracle} {u : MachineState} {X v c : Nat} (pc : At 5212 u)
    (r14 : u.getReg .x14 = bv v) (r18 : u.getReg .x18 = bv X) (r16 : u.getReg .x16 = bv c)
    (hc : 1 ≤ c) (hcW : c < W64) :
    ∃ t, Reach o u t [] ∧ At (if c = 1 then 5217 else 4398) t ∧
      t.getReg .x14 = bv (v + 256) ∧ t.getReg .x18 = bv (X + 8) ∧ t.getReg .x16 = bv (c - 1) ∧
      (∀ q, q ≠ .x14 → q ≠ .x18 → q ≠ .x16 → t.getReg q = u.getReg q) ∧
      (∀ a, t.getMem a = u.getMem a) ∧ (∀ a, t.getByte a = u.getByte a) := by
  have d := dec1 hc
  have ok : linearOK u [.ADDI .x14 .x14 256, .ADDI .x18 .x18 8, .ADDI .x16 .x16 4095] := by
    sym [r14, r18, r16, d]
  obtain ⟨R1, A1⟩ := straight (o := o) pc cAdv ok
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = seq u [.ADDI .x14 .x14 256, .ADDI .x18 .x18 8, .ADDI .x16 .x16 4095] :=
    ⟨_, rfl⟩
  rw [← hu1] at R1 A1
  have y14 : u1.getReg .x14 = bv (v + 256) := by rw [hu1]; sym [r14, r18, r16, d]
  have y18 : u1.getReg .x18 = bv (X + 8) := by rw [hu1]; sym [r14, r18, r16, d]
  have y16 : u1.getReg .x16 = bv (c - 1) := by rw [hu1]; sym [r14, r18, r16, d]
  have g1 : ∀ q, q ≠ .x14 → q ≠ .x18 → q ≠ .x16 → u1.getReg q = u.getReg q := by
    intro q a b e
    rw [hu1]
    simp only [seq, List.foldl, execInstrBr, MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm e)]
    simp only [MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm b)]
    simp only [MachineState.getReg_setPC]
    rw [getReg_setReg_other _ _ _ _ (Ne.symm a)]
  have m1 : u1.mem = u.mem := by rw [hu1]; simp only [seq, List.foldl, execInstrBr]; rfl
  have gm1 : ∀ a, u1.getMem a = u.getMem a := fun a => by unfold MachineState.getMem; rw [m1]
  have gb1 : ∀ a, u1.getByte a = u.getByte a := fun a => by
    unfold MachineState.getByte MachineState.getMem; rw [m1]
  have A1' : At 5215 u1 := A1
  obtain ⟨u2, R2, A2, g2, m2, b2⟩ := beq_to (o := o) 2 A1' i5215 (by norm_num) (by norm_num) (by norm_num)
  by_cases e : c = 1
  · have cnd : u1.getReg .x16 = u1.getReg .x0 := by rw [y16, getReg_x0', e]; rfl
    rw [if_pos cnd] at A2
    refine ⟨u2, R1.trans R2, by rw [if_pos e]; exact A2, by rw [g2]; exact y14, by rw [g2]; exact y18,
      by rw [g2]; exact y16, fun q a b c => by rw [g2, g1 q a b c], fun a => by rw [m2, gm1],
      fun a => by rw [b2, gb1]⟩
  · have cnd : ¬ u1.getReg .x16 = u1.getReg .x0 := by
      rw [y16, getReg_x0']
      intro h
      have := congrArg BitVec.toNat h
      rw [bv_toNat (by omega)] at this
      simp at this; omega
    rw [if_neg cnd] at A2
    have A2' : At 5216 u2 := A2
    obtain ⟨u3, R3, A3, g3, m3, b3⟩ := jal_back (o := o) 4398 A2' i5216 (by norm_num) (by norm_num)
    refine ⟨u3, R1.trans (R2.trans R3), by rw [if_neg e]; exact A3, by rw [g3, g2]; exact y14,
      by rw [g3, g2]; exact y18, by rw [g3, g2]; exact y16, fun q a b c => by rw [g3, g2, g1 q a b c],
      fun a => by rw [m3, m2, gm1], fun a => by rw [b3, b2, gb1]⟩

end C20C
