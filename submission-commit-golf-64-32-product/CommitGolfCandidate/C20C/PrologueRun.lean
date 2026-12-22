import CommitGolfCandidate.C20C.Prologue
set_option linter.deprecated false

/-! # C20-C. The composed record prologue -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

theorem prologue_run {o : Oracle} {s : MachineState} {X v A Q I : Nat} (pc : At 4398 s)
    (r18 : s.getReg .x18 = bv X) (r14 : s.getReg .x14 = bv v) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (r5 : s.getReg .x5 = 0) (mI : s.getMem (bv X) = bv I) (hI : I < 2 ^ 24)
    (alX : X % 8 = 0) (hX : X + 8 ≤ 68719476736)
    (alv : v % 8 = 0) (lov : 328 ≤ v) (hv : v + 256 ≤ 68719476736)
    (alA : A % 8 = 0) (hA : A + 8 ≤ 68719476736) (hvA : v + 256 ≤ A)
    (hvQ : v + 256 ≤ 8 * (Q / 64)) (hiQ : 8 * (Q / 64) + 16 ≤ 68719476736) :
    ∃ (t : MachineState) (L : List PublicRow) (Pin : BitVec 1600),
      Reach o s t L ∧ At 4438 t ∧
      PublicRow.compression (cin s v) (o.compression (cin s v)) ∈ L ∧
      PublicRow.compression (cin s (v + 192)) (o.compression (cin s (v + 192))) ∈ L ∧
      PublicRow.permutation Pin (o.permutation Pin) ∈ L ∧
      Pin.toNat = pinN (o.compression (cin s v)).toNat (nw s (v + 64) 16)
        (o.compression (cin s (v + 192))).toNat
        (((s.getMem (bv A)).toNat +
          2 ^ 64 * window2 (s.getMem (bv (8 * (Q / 64)))) (s.getMem (bv (8 * (Q / 64) + 8))) (Q % 64) 56) +
          2 ^ 120 * ((s.getMem (bv (v + 232))).toNat / 2 ^ 56))
        (I / 4096) ((I / 2 * 416 + I % 2 * 216) % 2 ^ 16) ∧
      nw t ((1 - I % 2) * 184 + 120) 4 =
        digN (I % 2) (o.permutation Pin).toNat ((o.compression (cin s v)).toNat % 2 ^ 64) ∧
      t.getReg .x19 = bv I ∧ t.getReg .x26 = bv ((1 - I % 2) * 184 + 120) ∧
      t.getReg .x15 = bv (A + 8) ∧ t.getReg .x22 = bv (8 * ((Q + 56) / 64)) ∧
      t.getReg .x23 = bv ((Q + 56) % 64) ∧ t.getReg .x11 = bv 64 ∧ t.getReg .x13 = bv 0 ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x4 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 →
        q ≠ .x15 → q ≠ .x19 → q ≠ .x22 → q ≠ .x23 → q ≠ .x26 → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 336 ≤ a → (a + 8 ≤ v ∨ v + 256 ≤ a) →
        t.getMem (bv a) = s.getMem (bv a)) := by
  have codeA := prologA_code
  unfold prologA at codeA
  have l1 : pseg1.length = 5 := rfl
  have l2 : pseg2.length = 2 := rfl
  obtain ⟨c123, c4⟩ := (covers_append _ _ _).mp codeA
  obtain ⟨c12, c3⟩ := (covers_append _ _ _).mp c123
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp c12
  simp only [List.length_append, l1, l2, List.length_singleton, Nat.reduceAdd] at c2 c3 c4
  have codeB := prologB_code
  unfold prologB at codeB
  have l3b : pseg3b.length = 14 := rfl
  obtain ⟨c56, c7⟩ := (covers_append _ _ _).mp codeB
  obtain ⟨c5, c6⟩ := (covers_append _ _ _).mp c56
  simp only [List.length_append, l3b, List.length_singleton, Nat.reduceAdd] at c6 c7
  -- segment 1
  obtain ⟨R1, A1, ⟨y19, y10, y11, y12, y13⟩, G1, M1⟩ :=
    pseg1_run (o := o) pc c1 r18 r14 mI alX hX hv
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = seq s pseg1 := ⟨_, rfl⟩
  rw [← hs1] at R1 A1 y19 y10 y11 y12 y13 G1 M1
  have gm1 : ∀ a, s1.getMem a = s.getMem a := fun a => by unfold MachineState.getMem; rw [M1]
  -- compression of v[0,64) into v[32,64)
  obtain ⟨s2, R2, A2, G2, N2, M2⟩ := compress_run (o := o) A1 c2
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r5)
    y13 y11 y10 y12 alv (by omega) (by omega) (by omega)
  have cq : cin s1 v = cin s v := cin_of_mem M1 v
  rw [cq] at R2 N2
  -- segment 2
  obtain ⟨R3, A3, ⟨z10, z12⟩, G3, M3⟩ := pseg2_run (o := o) A2 c3
    (by rw [G2, G1 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r14)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = seq s2 pseg2 := ⟨_, rfl⟩
  rw [← hs3] at R3 A3 z10 z12 G3 M3
  have gm3 : ∀ a, s3.getMem a = s2.getMem a := fun a => by unfold MachineState.getMem; rw [M3]
  -- compression of v[192,256) into v[192,224)
  obtain ⟨s4, R4, A4, G4, N4, M4⟩ := compress_run (o := o) A3 c4
    (by rw [G3 _ (by decide) (by decide), G2, G1 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r5)
    (by rw [G3 _ (by decide) (by decide), G2]; exact y13)
    (by rw [G3 _ (by decide) (by decide), G2]; exact y11) z10 z12 (by omega) (by omega) (by omega) (by omega)
  have cr : cin s3 (v + 192) = cin s (v + 192) := by
    apply BitVec.eq_of_toNat_eq
    rw [cin_nw s3 _ (by omega) (by omega), cin_nw s _ (by omega) (by omega)]
    apply nw_congr; intro j hj
    rw [gm3, M2 _ (by omega) (by omega) (by omega), gm1]
  rw [cr] at R4 N4
  -- segment 3: salt trampoline, tile, offset, permutation arguments
  have back4 : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ v + 32 ∨ v + 64 ≤ a) →
      (a + 8 ≤ v + 192 ∨ v + 224 ≤ a) → s4.getMem (bv a) = s.getMem (bv a) := by
    intro a al ha o1 o2
    rw [M4 a al ha o2, gm3, M2 a al ha o1, gm1]
  have gr4 : ∀ q, q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 → q ≠ .x19 → s4.getReg q = s.getReg q := by
    intro q h10 h11 h12 h13 h19
    rw [G4, G3 q h10 h12, G2, G1 q h10 h11 h12 h13 h19]
  obtain ⟨s5, R5, A5, ⟨u15, u22, u23, u2, u10, u11, u12, u13, w224, w232, w56, w216⟩, G5, M5⟩ :=
    pseg3_run (o := o) A4 c5
      (by rw [gr4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r14)
      (by rw [gr4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r15)
      (by rw [gr4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r22)
      (by rw [gr4 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r23)
      (by omega)
      (by rw [G4, G3 _ (by decide) (by decide), G2]; exact y19) hI alv hv alA hA hvA (by omega) hiQ hvQ
  -- the permutation input
  have PIN : (pin s5 (v + 40)).toNat = pinN (o.compression (cin s v)).toNat (nw s (v + 64) 16)
      (o.compression (cin s (v + 192))).toNat
      (((s.getMem (bv A)).toNat +
        2 ^ 64 * window2 (s.getMem (bv (8 * (Q / 64)))) (s.getMem (bv (8 * (Q / 64) + 8))) (Q % 64) 56) +
        2 ^ 120 * ((s.getMem (bv (v + 232))).toNat / 2 ^ 56))
      (I / 4096) ((I / 2 * 416 + I % 2 * 216) % 2 ^ 16) := by
    rw [pin_nw s5 _ (by omega) (by omega)]
    rw [show (25 : Nat) = 3 + (16 + (4 + 2)) from rfl, nw_add, nw_add, nw_add]
    simp only [show v + 40 + 8 * 3 = v + 64 by ring, show v + 64 + 8 * 16 = v + 192 by ring,
      show v + 192 + 8 * 4 = v + 224 by ring]
    -- q window
    obtain ⟨q0, q1, q2, q3⟩ := words_of_nw4 s2 (v + 32)
    rw [N2] at q0 q1 q2 q3
    have e40 : (s5.getMem (bv (v + 40))).toNat = (o.compression (cin s v)).toNat / 2 ^ 64 % 2 ^ 64 := by
      rw [M5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        M4 _ (by omega) (by omega) (by omega), gm3, show v + 40 = v + 32 + 8 by ring, q1]
    have e48 : (s5.getMem (bv (v + 48))).toNat = (o.compression (cin s v)).toNat / 2 ^ 128 % 2 ^ 64 := by
      rw [M5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        M4 _ (by omega) (by omega) (by omega), gm3, show v + 48 = v + 32 + 16 by ring, q2]
    have e56 : (s5.getMem (bv (v + 56))).toNat =
        (o.compression (cin s v)).toNat / 2 ^ 192 % 2 ^ 48 + I / 4096 * 2 ^ 48 := by
      rw [w56, replaceHalfword_three, trunc16_mod _ (by omega), Nat.mod_eq_of_lt (show I / 4096 < 2 ^ 16 by omega),
        M4 _ (by omega) (by omega) (by omega), gm3, show v + 56 = v + 32 + 24 by ring, q3]
    have hq : nw s5 (v + 40) 3 = (o.compression (cin s v)).toNat / 2 ^ 64 % 2 ^ 176 + 2 ^ 176 * (I / 4096) := by
      simp only [nw, Nat.mul_zero, Nat.add_zero, show v + 40 + 8 = v + 48 by ring,
        show v + 48 + 8 = v + 56 by ring]
      rw [e40, e48, e56]
      have := (o.compression (cin s v)).isLt
      omega
    -- middle words
    have hm : nw s5 (v + 64) 16 = nw s (v + 64) 16 := by
      apply nw_congr; intro j hj
      rw [M5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact back4 _ (by omega) (by omega) (by omega) (by omega)
    -- r window
    obtain ⟨r0, r1, r2, r3⟩ := words_of_nw4 s4 (v + 192)
    rw [N4] at r0 r1 r2 r3
    have hr : nw s5 (v + 192) 4 = (o.compression (cin s (v + 192))).toNat % 2 ^ 240 +
        2 ^ 240 * ((I / 2 * 416 + I % 2 * 216) % 2 ^ 16) := by
      rw [nw_four, M5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        M5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        M5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        show v + 192 + 24 = v + 216 by ring, w216, replaceHalfword_three, trunc16_mod _ (by omega),
        r0, r1, r2, show v + 216 = v + 192 + 24 by ring, r3]
      have := (o.compression (cin s (v + 192))).isLt
      omega
    -- salt + leaf byte 239
    have hs : nw s5 (v + 224) 2 =
        ((s.getMem (bv A)).toNat +
          2 ^ 64 * window2 (s.getMem (bv (8 * (Q / 64)))) (s.getMem (bv (8 * (Q / 64) + 8))) (Q % 64) 56) +
          2 ^ 120 * ((s.getMem (bv (v + 232))).toNat / 2 ^ 56) := by
      simp only [nw, Nat.mul_zero, Nat.add_zero, show v + 224 + 8 = v + 232 by ring]
      rw [w224, w232,
        back4 _ alA (by omega) (by omega) (by omega),
        back4 _ (by omega) (by omega) (by omega) (by omega),
        back4 _ (by omega) (by omega) (by omega) (by omega),
        back4 _ (by omega) (by omega) (by omega) (by omega)]
      ring
    rw [hq, hm, hr, hs]
    unfold pinN
    ring
  -- permutation
  have gr5 : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x4 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 →
      q ≠ .x15 → q ≠ .x19 → q ≠ .x22 → q ≠ .x23 → s5.getReg q = s.getReg q := by
    intro q h1 h2 h3 h4 h10 h11 h12 h13 h15 h19 h22 h23
    rw [G5 q h1 h2 h3 h4 h10 h11 h12 h13 h15 h22 h23, gr4 q h10 h11 h12 h13 h19]
  obtain ⟨s6, R6, A6, G6, W6, M6⟩ := permute_run (o := o) A5 c6
    (by rw [gr5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r5)
    u13 u11 u10 u12 (by omega) (by norm_num) (by omega) (by norm_num)
  -- segment 4: digest window and the q-feed XOR
  obtain ⟨R7, A7, ⟨v26, v11, v13, wD⟩, G7, M7⟩ := pseg4_run (o := o) (I := I) A6 c7
    (by rw [G6, gr5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r14)
    (by rw [G6]; exact u2) alv hv
  obtain ⟨t, ht⟩ : ∃ t, t = seq s6 pseg4 := ⟨_, rfl⟩
  rw [← ht] at R7 A7 v26 v11 v13 wD G7 M7
  have hq0 : (s6.getMem (bv (v + 32))).toNat = (o.compression (cin s v)).toNat % 2 ^ 64 := by
    rw [M6 _ (by omega) (by omega) (by omega), M5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      M4 _ (by omega) (by omega) (by omega), gm3, (words_of_nw4 s2 (v + 32)).1, N2]
  have DIG : nw t ((1 - I % 2) * 184 + 120) 4 =
      digN (I % 2) (o.permutation (pin s5 (v + 40))).toNat ((o.compression (cin s v)).toNat % 2 ^ 64) := by
    set P := (o.permutation (pin s5 (v + 40))).toNat with hP
    have PL : P < 2 ^ 1600 := (o.permutation (pin s5 (v + 40))).isLt
    have pw : ∀ j, j < 25 → (s6.getMem (bv (128 + 8 * j))).toNat = P / 2 ^ (64 * j) % 2 ^ 64 :=
      fun j hj => W6 j hj
    have hM : (o.compression (cin s v)).toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
    rw [nw_four]
    obtain h | h : I % 2 = 0 ∨ I % 2 = 1 := by omega
    · rw [h] at wD M7 ⊢
      simp only [Nat.sub_zero, Nat.one_mul, Nat.reduceAdd] at wD M7 ⊢
      have p21 := pw 21 (by norm_num)
      have p22 := pw 22 (by norm_num)
      have p23 := pw 23 (by norm_num)
      have p24 := pw 24 (by norm_num)
      simp only [Nat.reduceMul, Nat.reduceAdd] at p21 p22 p23 p24
      rw [M7 _ (by omega) (by omega) (by omega), M7 _ (by omega) (by omega) (by omega),
        M7 _ (by omega) (by omega) (by omega), wD, BitVec.toNat_xor, hq0, p21, p22, p23, p24]
      unfold digN
      simp only [↓reduceIte, Nat.reduceMul]
      have e1 : P / 2 ^ 1472 = P / 2 ^ 1408 / 2 ^ 64 := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
      have e2 : P / 2 ^ 1536 = P / 2 ^ 1408 / 2 ^ 128 := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
      rw [e1, e2]
      omega
    · rw [h] at wD M7 ⊢
      simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_add] at wD M7 ⊢
      have p0 := pw 0 (by norm_num)
      have p1 := pw 1 (by norm_num)
      have p2 := pw 2 (by norm_num)
      have p3 := pw 3 (by norm_num)
      simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, pow_zero, Nat.div_one] at p0 p1 p2 p3
      rw [wD, M7 _ (by omega) (by omega) (by omega), M7 _ (by omega) (by omega) (by omega),
        M7 _ (by omega) (by omega) (by omega), BitVec.toNat_xor, hq0, p0, p1, p2, p3]
      unfold digN
      simp only [one_ne_zero, ↓reduceIte, Nat.reduceMul]
      omega
  refine ⟨t, _, pin s5 (v + 40), R1.trans (R2.trans (R3.trans (R4.trans (R5.trans (R6.trans R7))))),
    A7, ?_, ?_, ?_, PIN, DIG, ?_, v26, ?_, ?_, ?_, v11, v13, ?_, ?_⟩
  · simp
  · simp
  · simp
  · rw [G7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), G6,
      G5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      G4, G3 _ (by decide) (by decide), G2]; exact y19
  · rw [G7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), G6]; exact u15
  · rw [G7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), G6, u22]
    exact congrArg bv (by omega)
  · rw [G7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), G6, u23]
    exact congrArg bv (by omega)
  · intro q h1 h2 h3 h4 h10 h11 h12 h13 h15 h19 h22 h23 h26
    rw [G7 q h1 h2 h3 h11 h13 h26, G6, gr5 q h1 h2 h3 h4 h10 h11 h12 h13 h15 h19 h22 h23]
  · intro a al ha lo out
    rw [M7 a al ha (by omega), M6 a al ha (by omega),
      M5 a al ha (by omega) (by omega) (by omega) (by omega)]
    exact back4 a al ha (by omega) (by omega)

end C20C
