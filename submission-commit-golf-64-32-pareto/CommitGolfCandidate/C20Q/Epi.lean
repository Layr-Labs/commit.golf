import CommitGolfCandidate.C20C.EpiRun
set_option linter.deprecated false

/-! # C20-Q. The honest epilogue: a repeated group compares equal, so no reject. -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem nw_eq_words4 {s : MachineState} {a b : Nat} : ∀ {n : Nat}, nw s a n = nw s b n →
    ∀ k, k < n → s.getMem (bv (a + 8 * k)) = s.getMem (bv (b + 8 * k)) := by
  intro n
  induction n generalizing a b with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro eq
    rw [nw_succ, nw_succ] at eq
    have xa := (s.getMem (bv a)).isLt
    have xb := (s.getMem (bv b)).isLt
    have la := nw_lt s (a + 8) n
    have lb := nw_lt s (b + 8) n
    have h0 : (s.getMem (bv a)).toNat = (s.getMem (bv b)).toNat := by omega
    have h1 : nw s (a + 8) n = nw s (b + 8) n := by omega
    intro k hk
    cases k with
    | zero => simp only [Nat.mul_zero, Nat.add_zero]; exact BitVec.eq_of_toNat_eq h0
    | succ k =>
      rw [show a + 8 * (k + 1) = a + 8 + 8 * k by omega, show b + 8 * (k + 1) = b + 8 + 8 * k by omega]
      exact ih h1 k (by omega)

theorem cmp_honest {o : Oracle} {u : MachineState} {k Sl : Nat} (pc : At (5191 + 4 * k) u)
    (code : covers (5191 + 4 * k) (cmpBlk k) = true) (hk : k < 4)
    (r26 : u.getReg .x26 = bv 128) (r28 : u.getReg .x28 = bv Sl) (alS : Sl % 8 = 0)
    (hS : Sl + 32 ≤ 68719476736) (same : u.getMem (bv (128 + 8 * k)) = u.getMem (bv (Sl + 8 * k))) :
    (∃ t, Reach o u t [] ∧ At (5191 + 4 * (k + 1)) t ∧
      u.getMem (bv (128 + 8 * k)) = u.getMem (bv (Sl + 8 * k)) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → t.getReg q = u.getReg q) ∧ (∀ a, t.getByte a = u.getByte a) ∧
      (∀ a, t.getMem a = u.getMem a)) := by
  obtain ⟨i0, c1⟩ := covers_at code
  obtain ⟨i1, c2⟩ := covers_at c1
  obtain ⟨i2, c3⟩ := covers_at c2
  obtain ⟨i3, -⟩ := covers_at c3
  have cl : covers (5191 + 4 * k) [.LD .x1 .x26 (BitVec.ofNat 12 (8 * k)), .LD .x2 .x28 (BitVec.ofNat 12 (8 * k))] = true := by
    simp [covers, i0, i1]
  have sk := se12 (8 * k) (by omega)
  have ok : linearOK u [.LD .x1 .x26 (BitVec.ofNat 12 (8 * k)), .LD .x2 .x28 (BitVec.ofNat 12 (8 * k))] := by
    sym [r26, r28, sk]
  obtain ⟨R1, A1⟩ := straight (o := o) pc cl ok
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = seq u [.LD .x1 .x26 (BitVec.ofNat 12 (8 * k)), .LD .x2 .x28 (BitVec.ofNat 12 (8 * k))] := ⟨_, rfl⟩
  rw [← hu1] at R1 A1
  have x1v : u1.getReg .x1 = u.getMem (bv (128 + 8 * k)) := by rw [hu1]; sym [r26, r28, sk]
  have x2v : u1.getReg .x2 = u.getMem (bv (Sl + 8 * k)) := by rw [hu1]; sym [r26, r28, sk]
  have g1 : ∀ q, q ≠ .x1 → q ≠ .x2 → u1.getReg q = u.getReg q := by
    intro q h1 h2
    have h1' := Ne.symm h1
    have h2' := Ne.symm h2
    rw [hu1]; sym [h1, h2, h1', h2']
  have m1 : u1.mem = u.mem := by rw [hu1]; simp only [seq, List.foldl, execInstrBr]; rfl
  have gm1 : ∀ a, u1.getMem a = u.getMem a := fun a => by unfold MachineState.getMem; rw [m1]
  have gb1 : ∀ a, u1.getByte a = u.getByte a := fun a => by
    unfold MachineState.getByte MachineState.getMem; rw [m1]
  have i2' : instr (5191 + 4 * k + 2) = some (.BEQ .x1 .x2 (BitVec.ofNat 13 (4 * 2))) := i2
  have A1' : At (5191 + 4 * k + 2) u1 := A1
  obtain ⟨u2, R2, A2, g2, m2, b2⟩ := beq_to (o := o) 2 A1' i2' (by norm_num) (by norm_num) (by omega)
  have e : u1.getReg .x1 = u1.getReg .x2 := by rw [x1v, x2v]; exact same
  rw [if_pos e] at A2
  refine ⟨u2, R1.trans R2, by rw [show 5191 + 4 * (k + 1) = 5191 + 4 * k + 2 + 2 by ring]; exact A2,
    by rw [← x1v, ← x2v]; exact e, fun q h1 h2 => by rw [g2, g1 q h1 h2],
    fun a => by rw [b2, gb1], fun a => by rw [m2, gm1]⟩

theorem epi_honest {o : Oracle} {s : MachineState} {I : Nat} (pc : At 5183 s) (hI : I < 2 ^ 24)
    (r19 : s.getReg .x19 = bv I) (r26 : s.getReg .x26 = bv 128) (r9 : s.getReg .x9 = bv 16384)
    (same : s.getByte (bv (512 + I / 32768)) ≠ 0 → nw s 128 4 = nw s (32768 + 32 * (I / 32768)) 4) :
    (∃ t, Reach o s t [] ∧ At 5218 t ∧ nw t (32768 + 32 * (I / 32768)) 4 = nw s 128 4 ∧
      t.getByte (bv (512 + I / 32768)) ≠ 0 ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x27 → q ≠ .x28 → t.getReg q = s.getReg q) ∧
      (∀ x < W64, x ≠ 512 + I / 32768 →
        (x < 32768 + 32 * (I / 32768) ∨ 32768 + 32 * (I / 32768) + 32 ≤ x) →
        t.getByte (bv x) = s.getByte (bv x)) ∧
      (s.getByte (bv (512 + I / 32768)) ≠ 0 → ∀ a, t.getMem a = s.getMem a)) := by
  have hg : I / 32768 < 512 := by omega
  obtain ⟨R1, A1, ⟨y27, y28, y1⟩, G1, M1⟩ := epiA_run (o := o) pc hI r19 r9
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = seq s epiA := ⟨_, rfl⟩
  rw [← hs1] at R1 A1 y27 y28 y1 G1 M1
  have gb1 : ∀ a, s1.getByte a = s.getByte a := fun a => by
    unfold MachineState.getByte MachineState.getMem; rw [M1]
  have gm1 : ∀ a, s1.getMem a = s.getMem a := fun a => by unfold MachineState.getMem; rw [M1]
  have y26 : s1.getReg .x26 = bv 128 := by rw [G1 _ (by decide) (by decide) (by decide)]; exact r26
  obtain ⟨u2, R2, A2, g2, m2, b2⟩ := beq_to (o := o) 18 A1 i5184 (by norm_num) (by norm_num) (by norm_num)
  by_cases hb : s.getByte (bv (512 + I / 32768)) = 0
  · -- first record of its group: save
    have cnd : s1.getReg .x1 = s1.getReg .x0 := by rw [y1, hb, getReg_x0']; rfl
    rw [if_pos cnd] at A2
    obtain ⟨t, R3, A3, B3, G3⟩ := save_run (o := o) A2 hg (by rw [g2]; exact y27) (by rw [g2]; exact y28)
      (by rw [g2]; exact y26)
    have bt : ∀ x < W64, (x < 32768 + 32 * (I / 32768) ∨ 32768 + 32 * (I / 32768) + 32 ≤ x) →
        x ≠ 512 + I / 32768 → t.getByte (bv x) = s.getByte (bv x) := by
      intro x hx o1 o2
      rw [B3 x hx, if_neg (by omega), if_neg o2, b2, gb1]
    refine ⟨t, R1.trans (R2.trans R3), A3, ?_, ?_, ?_, fun x hx o2 o1 => bt x hx o1 o2,
      fun h => absurd hb h⟩
    · rw [nw_four, nw_four]
      have w : ∀ j, j < 4 → t.getMem (bv (32768 + 32 * (I / 32768) + 8 * j)) = s.getMem (bv (128 + 8 * j)) := by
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
        u.getReg .x28 = bv (32768 + 32 * (I / 32768)) := fun u h => by
      rw [h _ (by decide) (by decide), g2]; exact y28
    have A2' : At (5191 + 4 * 0) u2 := A2
    have ws := nw_eq_words4 (same hb)
    have ms0 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [m2, gm1]
    obtain ⟨u3, R3, A3, e0, G3, B3, M3⟩ := cmp_honest (o := o) A2' cCmp0 (by norm_num) (z26 u2 (fun _ _ _ => rfl))
      (z28 u2 (fun _ _ _ => rfl)) (by omega) (by omega) (by rw [ms0, ms0]; exact ws 0 (by norm_num))
    obtain ⟨u4, R4, A4, e1, G4, B4, M4⟩ := cmp_honest (o := o) A3 cCmp1 (by norm_num) (z26 u3 G3) (z28 u3 G3)
      (by omega) (by omega) (by rw [M3, M3, ms0, ms0]; exact ws 1 (by norm_num))
    have G34 : ∀ q, q ≠ .x1 → q ≠ .x2 → u4.getReg q = u2.getReg q := fun q a b => by rw [G4 q a b, G3 q a b]
    obtain ⟨u5, R5, A5, e2, G5, B5, M5⟩ := cmp_honest (o := o) A4 cCmp2 (by norm_num) (z26 u4 G34) (z28 u4 G34)
      (by omega) (by omega) (by rw [M4, M4, M3, M3, ms0, ms0]; exact ws 2 (by norm_num))
    have G35 : ∀ q, q ≠ .x1 → q ≠ .x2 → u5.getReg q = u2.getReg q := fun q a b => by rw [G5 q a b, G34 q a b]
    obtain ⟨u6, R6, A6, e3, G6, B6, M6⟩ := cmp_honest (o := o) A5 cCmp3 (by norm_num) (z26 u5 G35) (z28 u5 G35)
      (by omega) (by omega) (by rw [M5, M5, M4, M4, M3, M3, ms0, ms0]; exact ws 3 (by norm_num))
    have G36 : ∀ q, q ≠ .x1 → q ≠ .x2 → u6.getReg q = u2.getReg q := fun q a b => by rw [G6 q a b, G35 q a b]
    have A6' : At 5207 u6 := A6
    obtain ⟨t, R7, A7, G7, M7, B7⟩ := jal_to (o := o) 5218 A6' i5201 (by norm_num) (by norm_num)
    have mt : ∀ a, t.getMem a = s.getMem a := fun a => by rw [M7, M6, M5, M4, M3, m2, gm1]
    have bt : ∀ a, t.getByte a = s.getByte a := fun a => by rw [B7, B6, B5, B4, B3, b2, gb1]
    have ms : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [m2, gm1]
    have m3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [M3, ms]
    have m4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [M4, m3]
    have m5 : ∀ a, u5.getMem a = s.getMem a := fun a => by rw [M5, m4]
    rw [ms, ms] at e0; rw [m3, m3] at e1; rw [m4, m4] at e2; rw [m5, m5] at e3
    refine ⟨t, R1.trans (R2.trans (R3.trans (R4.trans (R5.trans (R6.trans R7))))), A7, ?_, ?_, ?_,
      fun x _ _ _ => bt _, fun _ => mt⟩
    · rw [nw_four, nw_four, mt, mt, mt, mt]
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at e0 e1 e2 e3
      rw [← e0, ← e1, ← e2, ← e3]
    · rw [bt]; exact hb
    · intro q h1 h2 h27 h28
      rw [G7, G36 q h1 h2, g2, G1 q h1 h27 h28]

end C20C
