import CommitGolfCandidate.C20C.Epilogue
set_option linter.deprecated false

/-! # C20-C. The composed epilogue and the advance to the next record -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- The epilogue: either reject, or the level-16 value now sits in (or already equals) the
duplicate-group slot `256 + I / 2^16`, whose seen byte is set. -/
theorem epi_run {o : Oracle} {s : MachineState} {I : Nat} (pc : At 5178 s) (hI : I < 2 ^ 24)
    (r19 : s.getReg .x19 = bv I) (r26 : s.getReg .x26 = bv 128) (r9 : s.getReg .x9 = bv 16384) :
    (∃ t, Reach o s t [] ∧ At 5309 t) ∨
    (∃ t, Reach o s t [] ∧ At 5212 t ∧ nw t (24576 + 32 * (I / 65536)) 4 = nw s 128 4 ∧
      t.getByte (bv (512 + I / 65536)) ≠ 0 ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x27 → q ≠ .x28 → t.getReg q = s.getReg q) ∧
      (∀ x < W64, x ≠ 512 + I / 65536 →
        (x < 24576 + 32 * (I / 65536) ∨ 24576 + 32 * (I / 65536) + 32 ≤ x) →
        t.getByte (bv x) = s.getByte (bv x)) ∧
      (s.getByte (bv (512 + I / 65536)) ≠ 0 → ∀ a, t.getMem a = s.getMem a)) := by
  have hg : I / 65536 < 256 := by omega
  obtain ⟨R1, A1, ⟨y27, y28, y1⟩, G1, M1⟩ := epiA_run (o := o) pc hI r19 r9
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = seq s epiA := ⟨_, rfl⟩
  rw [← hs1] at R1 A1 y27 y28 y1 G1 M1
  have gb1 : ∀ a, s1.getByte a = s.getByte a := fun a => by
    unfold MachineState.getByte MachineState.getMem; rw [M1]
  have gm1 : ∀ a, s1.getMem a = s.getMem a := fun a => by unfold MachineState.getMem; rw [M1]
  have y26 : s1.getReg .x26 = bv 128 := by rw [G1 _ (by decide) (by decide) (by decide)]; exact r26
  obtain ⟨u2, R2, A2, g2, m2, b2⟩ := beq_to (o := o) 18 A1 i5184 (by norm_num) (by norm_num) (by norm_num)
  by_cases hb : s.getByte (bv (512 + I / 65536)) = 0
  · -- first record of its group: save
    have cnd : s1.getReg .x1 = s1.getReg .x0 := by rw [y1, hb, getReg_x0']; rfl
    rw [if_pos cnd] at A2
    obtain ⟨t, R3, A3, B3, G3⟩ := save_run (o := o) A2 hg (by rw [g2]; exact y27) (by rw [g2]; exact y28)
      (by rw [g2]; exact y26)
    right
    have bt : ∀ x < W64, (x < 24576 + 32 * (I / 65536) ∨ 24576 + 32 * (I / 65536) + 32 ≤ x) →
        x ≠ 512 + I / 65536 → t.getByte (bv x) = s.getByte (bv x) := by
      intro x hx o1 o2
      rw [B3 x hx, if_neg (by omega), if_neg o2, b2, gb1]
    refine ⟨t, R1.trans (R2.trans R3), A3, ?_, ?_, ?_, fun x hx o2 o1 => bt x hx o1 o2,
      fun h => absurd hb h⟩
    · rw [nw_four, nw_four]
      have w : ∀ j, j < 4 → t.getMem (bv (24576 + 32 * (I / 65536) + 8 * j)) = s.getMem (bv (128 + 8 * j)) := by
        intro j hj
        apply mem_of_bytes (by omega) (by omega) (by omega) (by omega)
        intro i hi
        rw [B3 _ (by omega), if_pos (by omega), b2, gb1]
        congr 2; omega
      have w0 := w 0 (by norm_num)
      have w1 := w 1 (by norm_num)
      have w2 := w 2 (by norm_num)
      have w3 := w 3 (by norm_num)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at w0 w1 w2 w3
      rw [w0, w1, w2, w3]
    · rw [B3 _ (by omega), if_neg (by omega), if_pos rfl]; decide
    · intro q h1 h2 h27 h28
      rw [G3 q h1, g2, G1 q h1 h27 h28]
  · -- a later record of an occupied group: compare all four words
    have cnd : ¬ s1.getReg .x1 = s1.getReg .x0 := by rw [y1, getReg_x0']; exact zext_ne hb
    rw [if_neg cnd] at A2
    have z26 : ∀ u : MachineState, (∀ q, q ≠ .x1 → q ≠ .x2 → u.getReg q = u2.getReg q) →
        u.getReg .x26 = bv 128 := fun u h => by rw [h _ (by decide) (by decide), g2]; exact y26
    have z28 : ∀ u : MachineState, (∀ q, q ≠ .x1 → q ≠ .x2 → u.getReg q = u2.getReg q) →
        u.getReg .x28 = bv (24576 + 32 * (I / 65536)) := fun u h => by
      rw [h _ (by decide) (by decide), g2]; exact y28
    have A2' : At (5185 + 4 * 0) u2 := A2
    rcases cmp_run (o := o) A2' cCmp0 (by norm_num) (z26 u2 (fun _ _ _ => rfl)) (z28 u2 (fun _ _ _ => rfl))
        (by omega) (by omega) with ⟨t, R, A⟩ | ⟨u3, R3, A3, e0, G3, B3, M3⟩
    · exact Or.inl ⟨t, R1.trans (R2.trans R), A⟩
    rcases cmp_run (o := o) A3 cCmp1 (by norm_num) (z26 u3 G3) (z28 u3 G3) (by omega) (by omega)
      with ⟨t, R, A⟩ | ⟨u4, R4, A4, e1, G4, B4, M4⟩
    · exact Or.inl ⟨t, R1.trans (R2.trans (R3.trans R)), A⟩
    have G34 : ∀ q, q ≠ .x1 → q ≠ .x2 → u4.getReg q = u2.getReg q := fun q a b => by rw [G4 q a b, G3 q a b]
    rcases cmp_run (o := o) A4 cCmp2 (by norm_num) (z26 u4 G34) (z28 u4 G34) (by omega) (by omega)
      with ⟨t, R, A⟩ | ⟨u5, R5, A5, e2, G5, B5, M5⟩
    · exact Or.inl ⟨t, R1.trans (R2.trans (R3.trans (R4.trans R))), A⟩
    have G35 : ∀ q, q ≠ .x1 → q ≠ .x2 → u5.getReg q = u2.getReg q := fun q a b => by rw [G5 q a b, G34 q a b]
    rcases cmp_run (o := o) A5 cCmp3 (by norm_num) (z26 u5 G35) (z28 u5 G35) (by omega) (by omega)
      with ⟨t, R, A⟩ | ⟨u6, R6, A6, e3, G6, B6, M6⟩
    · exact Or.inl ⟨t, R1.trans (R2.trans (R3.trans (R4.trans (R5.trans R)))), A⟩
    have G36 : ∀ q, q ≠ .x1 → q ≠ .x2 → u6.getReg q = u2.getReg q := fun q a b => by rw [G6 q a b, G35 q a b]
    have A6' : At 5201 u6 := A6
    obtain ⟨t, R7, A7, G7, M7, B7⟩ := jal_to (o := o) 5212 A6' i5201 (by norm_num) (by norm_num)
    have mt : ∀ a, t.getMem a = s.getMem a := fun a => by rw [M7, M6, M5, M4, M3, m2, gm1]
    have bt : ∀ a, t.getByte a = s.getByte a := fun a => by rw [B7, B6, B5, B4, B3, b2, gb1]
    have ms : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [m2, gm1]
    have m3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [M3, ms]
    have m4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [M4, m3]
    have m5 : ∀ a, u5.getMem a = s.getMem a := fun a => by rw [M5, m4]
    rw [ms, ms] at e0; rw [m3, m3] at e1; rw [m4, m4] at e2; rw [m5, m5] at e3
    right
    refine ⟨t, R1.trans (R2.trans (R3.trans (R4.trans (R5.trans (R6.trans R7))))), A7, ?_, ?_, ?_,
      fun x _ _ _ => bt _, fun _ => mt⟩
    · rw [nw_four, nw_four, mt, mt, mt, mt]
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at e0 e1 e2 e3
      rw [← e0, ← e1, ← e2, ← e3]
    · rw [bt]; exact hb
    · intro q h1 h2 h27 h28
      rw [G7, G36 q h1 h2, g2, G1 q h1 h27 h28]

end C20C
