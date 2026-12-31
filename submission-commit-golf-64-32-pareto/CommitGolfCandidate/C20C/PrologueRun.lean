import CommitGolfCandidate.C20C.Prologue
set_option linter.deprecated false

/-! # C20-C. The composed Win #2 record prologue (even and odd parity trampolines) -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

private theorem jmp_to {o : Oracle} {s : MachineState} {p q : Nat} {k : BitVec 21}
    (pc : At p s) (op : instr p = some (.JAL .x0 k))
    (dest : bv (4096 + 4 * p) + signExtend21 k = bv (4096 + 4 * q))
    (hp : 4096 + 4 * p < W64) (hq : 4096 + 4 * q < W64) :
    ∃ t, Reach o s t [] ∧ At q t ∧ (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have st := one_step (o := o) pc op (by intro h; cases h) (pjal_ok s k)
  have hpc : s.pc = bv (4096 + 4 * p) := by
    apply BitVec.eq_of_toNat_eq; rw [pc, bv_toNat hp]
  have j : execInstrBr s (.JAL .x0 k) = s.setPC (bv (4096 + 4 * q)) := by
    show s.setPC (s.pc + signExtend21 k) = _; rw [hpc, dest]
  rw [j] at st
  have Aq : At q (s.setPC (bv (4096 + 4 * q))) := by
    unfold At C19B.At; change (bv (4096 + 4 * q)).toNat = _; exact bv_toNat hq
  exact ⟨s.setPC (bv (4096 + 4 * q)), st, Aq, fun _ => MachineState.getReg_setPC, fun _ => MachineState.getMem_setPC⟩

private theorem even_arm {o : Oracle} {s : MachineState} {v A Q I : Nat} (pc : At 302 s)
    (r14 : s.getReg .x14 = bv v) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (r5 : s.getReg .x5 = 0) (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24) (hpar : I % 2 = 0)
    (alv : v % 8 = 0) (lov : 328 ≤ v) (hv : v + 256 ≤ 68719476736)
    (alA : A % 8 = 0) (hA : A + 16 ≤ 68719476736) (hvA : v + 256 ≤ A) :
    ∃ (t : MachineState) (L : List PublicRow) (Pin : BitVec 1600),
      Reach o s t L ∧ At 4438 t ∧
      PublicRow.compression (cin s v) (o.compression (cin s v)) ∈ L ∧
      PublicRow.compression (cin s (v + 192)) (o.compression (cin s (v + 192))) ∈ L ∧
      PublicRow.permutation Pin (o.permutation Pin) ∈ L ∧
      Pin.toNat = pinEvenN (o.compression (cin s v)).toNat (nw s (v + 64) 16)
        (o.compression (cin s (v + 192))).toNat
        ((s.getMem (bv A)).toNat + 2 ^ 64 * (s.getMem (bv (A + 8))).toNat)
        (I / 4096) ((I / 2 * 416) % 2 ^ 16) ∧
      nw t 304 4 = digN 0 (o.permutation Pin).toNat ((o.compression (cin s v)).toNat % 2 ^ 64) ∧
      t.getReg .x19 = bv I ∧ t.getReg .x26 = bv 304 ∧
      t.getReg .x15 = bv (A + 16) ∧ t.getReg .x22 = bv (8 * (Q / 64)) ∧
      t.getReg .x23 = bv (Q % 64) ∧ t.getReg .x11 = bv 64 ∧ t.getReg .x13 = bv 0 ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x4 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 →
        q ≠ .x15 → q ≠ .x19 → q ≠ .x26 → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 336 ≤ a → (a + 8 ≤ v ∨ v + 256 ≤ a) →
        t.getMem (bv a) = s.getMem (bv a)) := by
  have cA := pEvenA_code; unfold pEvenA at cA
  have l1 : pEven1.length = 4 := rfl
  have l2 : pEven2.length = 2 := rfl
  obtain ⟨c123, c4⟩ := (covers_append _ _ _).mp cA
  obtain ⟨c12, c3⟩ := (covers_append _ _ _).mp c123
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp c12
  simp only [List.length_append, l1, l2, List.length_singleton, Nat.reduceAdd] at c2 c3 c4
  have cB := pEvenB_code; unfold pEvenB at cB
  have l3 : pEven3.length = 15 := rfl
  obtain ⟨c56, c7⟩ := (covers_append _ _ _).mp cB
  obtain ⟨c5, c6⟩ := (covers_append _ _ _).mp c56
  simp only [List.length_append, l3, List.length_singleton, Nat.reduceAdd] at c6 c7
  -- q = compress(v[0..64) -> v[32..64))
  obtain ⟨R1, A1, ⟨y10, y11, y12, y13⟩, G1, M1⟩ := pEven1_run (o := o) pc c1 r14
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = seq s pEven1 := ⟨_, rfl⟩
  rw [← hs1] at R1 A1 y10 y11 y12 y13 G1 M1
  have gm1 : ∀ a, s1.getMem a = s.getMem a := fun a => by unfold MachineState.getMem; rw [M1]
  obtain ⟨s2, R2, A2, G2, N2, M2⟩ := compress_run (o := o) A1 c2
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide)]; exact r5)
    y13 y11 y10 y12 alv (by omega) (by omega) (by omega)
  have cq : cin s1 v = cin s v := cin_of_mem M1 v
  rw [cq] at R2 N2
  -- r = compress(v[192..256) -> v[192..224))
  obtain ⟨R3, A3, ⟨z10, z12⟩, G3, M3⟩ := pEven2_run (o := o) A2 c3
    (by rw [G2, G1 _ (by decide) (by decide) (by decide) (by decide)]; exact r14)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = seq s2 pEven2 := ⟨_, rfl⟩
  rw [← hs3] at R3 A3 z10 z12 G3 M3
  have gm3 : ∀ a, s3.getMem a = s2.getMem a := fun a => by unfold MachineState.getMem; rw [M3]
  obtain ⟨s4, R4, A4, G4, N4, M4⟩ := compress_run (o := o) A3 c4
    (by rw [G3 _ (by decide) (by decide), G2, G1 _ (by decide) (by decide) (by decide) (by decide)]; exact r5)
    (by rw [G3 _ (by decide) (by decide), G2]; exact y13)
    (by rw [G3 _ (by decide) (by decide), G2]; exact y11) z10 z12 (by omega) (by omega) (by omega) (by omega)
  have cr : cin s3 (v + 192) = cin s (v + 192) := by
    apply BitVec.eq_of_toNat_eq
    rw [cin_nw s3 _ (by omega) (by omega), cin_nw s _ (by omega) (by omega)]
    apply nw_congr; intro j hj; rw [gm3, M2 _ (by omega) (by omega) (by omega), gm1]
  rw [cr] at R4 N4
  have back4 : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ v + 32 ∨ v + 64 ≤ a) →
      (a + 8 ≤ v + 192 ∨ v + 224 ≤ a) → s4.getMem (bv a) = s.getMem (bv a) := by
    intro a al ha o1 o2; rw [M4 a al ha o2, gm3, M2 a al ha o1, gm1]
  have gr4 : ∀ q, q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 → s4.getReg q = s.getReg q := by
    intro q h10 h11 h12 h13; rw [G4, G3 q h10 h12, G2, G1 q h10 h11 h12 h13]
  -- tags + 16B salt + perm args
  obtain ⟨R5, A5, ⟨u15, u10, u11, u12, u13, w48, w208, w224, w232⟩, G5, M5⟩ :=
    pEven3_run (o := o) A4 c5
      (by rw [gr4 _ (by decide) (by decide) (by decide) (by decide)]; exact r14)
      (by rw [gr4 _ (by decide) (by decide) (by decide) (by decide)]; exact r15)
      (by rw [gr4 _ (by decide) (by decide) (by decide) (by decide)]; exact r19)
      hI alv hv alA hA hvA
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = seq s4 pEven3 := ⟨_, rfl⟩
  rw [← hs5] at R5 A5 u15 u10 u11 u12 u13 w48 w208 w224 w232 G5 M5
  have PIN : (pin s5 (v + 40)).toNat = pinEvenN (o.compression (cin s v)).toNat (nw s (v + 64) 16)
      (o.compression (cin s (v + 192))).toNat
      ((s.getMem (bv A)).toNat + 2 ^ 64 * (s.getMem (bv (A + 8))).toNat)
      (I / 4096) ((I / 2 * 416) % 2 ^ 16) := by
    rw [pin_nw s5 _ (by omega) (by omega), show (25 : Nat) = 3 + (16 + (4 + 2)) from rfl, nw_add, nw_add, nw_add]
    simp only [show v + 40 + 8 * 3 = v + 64 by ring, show v + 64 + 8 * 16 = v + 192 by ring,
      show v + 192 + 8 * 4 = v + 224 by ring]
    obtain ⟨_, q1, q2, q3⟩ := words_of_nw4 s2 (v + 32)
    rw [N2] at q1 q2 q3
    have e40 : (s5.getMem (bv (v + 40))).toNat = (o.compression (cin s v)).toNat / 2 ^ 64 % 2 ^ 64 := by
      rw [M5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        M4 _ (by omega) (by omega) (by omega), gm3, show v + 40 = v + 32 + 8 by ring, q1]
    have e48 : (s5.getMem (bv (v + 48))).toNat =
        (o.compression (cin s v)).toNat / 2 ^ 128 % 2 ^ 48 + I / 4096 * 2 ^ 48 := by
      rw [w48, replaceHalfword_three, trunc16_mod _ (by omega), Nat.mod_eq_of_lt (show I / 4096 < 2 ^ 16 by omega),
        M4 _ (by omega) (by omega) (by omega), gm3, show v + 48 = v + 32 + 16 by ring, q2]
      rw [Nat.mod_mod_of_dvd _ (by norm_num)]
    have e56 : (s5.getMem (bv (v + 56))).toNat = (o.compression (cin s v)).toNat / 2 ^ 192 % 2 ^ 64 := by
      rw [M5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        M4 _ (by omega) (by omega) (by omega), gm3, show v + 56 = v + 32 + 24 by ring, q3]
      have := (o.compression (cin s v)).isLt; omega
    have hq : nw s5 (v + 40) 3 =
        (o.compression (cin s v)).toNat / 2 ^ 64 % 2 ^ 112 + 2 ^ 112 * (I / 4096) +
          2 ^ 128 * ((o.compression (cin s v)).toNat / 2 ^ 192 % 2 ^ 64) := by
      simp only [nw, Nat.mul_zero, Nat.add_zero, show v + 40 + 8 = v + 48 by ring, show v + 48 + 8 = v + 56 by ring]
      rw [e40, e48, e56]; have := (o.compression (cin s v)).isLt; omega
    have hm : nw s5 (v + 64) 16 = nw s (v + 64) 16 := by
      apply nw_congr; intro j hj
      rw [M5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact back4 _ (by omega) (by omega) (by omega) (by omega)
    obtain ⟨r0, r1, r2, r3⟩ := words_of_nw4 s4 (v + 192)
    rw [N4] at r0 r1 r2 r3
    have hr : nw s5 (v + 192) 4 =
        (o.compression (cin s (v + 192))).toNat % 2 ^ 176 +
          2 ^ 176 * ((I / 2 * 416) % 2 ^ 16) +
          2 ^ 192 * ((o.compression (cin s (v + 192))).toNat / 2 ^ 192 % 2 ^ 64) := by
      rw [nw_four, M5 (v + 192) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        M5 (v + 192 + 8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        M5 (v + 192 + 24) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        show v + 192 + 16 = v + 208 by ring, w208, replaceHalfword_three, trunc16_mod _ (by omega),
        r0, r1, show v + 208 = v + 192 + 16 by ring, r2, r3]
      have := (o.compression (cin s (v + 192))).isLt; omega
    have hs : nw s5 (v + 224) 2 = (s.getMem (bv A)).toNat + 2 ^ 64 * (s.getMem (bv (A + 8))).toNat := by
      simp only [nw, Nat.mul_zero, Nat.add_zero, show v + 224 + 8 = v + 232 by ring]
      rw [w224, w232, back4 _ alA (by omega) (by omega) (by omega), back4 _ (by omega) (by omega) (by omega) (by omega)]
    rw [hq, hm, hr, hs]; unfold pinEvenN; ring
  have gr5 : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 → q ≠ .x15 →
      s5.getReg q = s.getReg q := fun q h1 h2 h10 h11 h12 h13 h15 => by
    rw [G5 q h1 h2 h10 h11 h12 h13 h15, gr4 q h10 h11 h12 h13]
  -- permutation
  obtain ⟨s6, R6, A6, G6, W6, M6⟩ := permute_run (o := o) A5 c6
    (by rw [gr5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r5)
    u13 u11 u10 u12 (by omega) (by norm_num) (by omega) (by norm_num)
  -- digest
  obtain ⟨R7, A7, ⟨v26, v11, v13, wD⟩, G7, M7⟩ := pEven4_run (o := o) A6 c7
    (by rw [G6, gr5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r14)
    alv hv
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = seq s6 pEven4 := ⟨_, rfl⟩
  rw [← hs7] at R7 A7 v26 v11 v13 wD G7 M7
  -- jump 333 -> 4438
  obtain ⟨t, R8, A8, G8, M8⟩ := jmp_to (o := o) (p := 333) (q := 4438) A7 pEvenJmp_code (by decide +kernel) (by decide) (by decide)
  have hq0 : (s6.getMem (bv (v + 32))).toNat = (o.compression (cin s v)).toNat % 2 ^ 64 := by
    rw [M6 _ (by omega) (by omega) (by omega), M5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      M4 _ (by omega) (by omega) (by omega), gm3, (words_of_nw4 s2 (v + 32)).1, N2]
  have DIG : nw t 304 4 = digN 0 (o.permutation (pin s5 (v + 40))).toNat ((o.compression (cin s v)).toNat % 2 ^ 64) := by
    set P := (o.permutation (pin s5 (v + 40))).toNat
    have PL : P < 2 ^ 1600 := (o.permutation (pin s5 (v + 40))).isLt
    have p21 := W6 21 (by norm_num); have p22 := W6 22 (by norm_num)
    have p23 := W6 23 (by norm_num); have p24 := W6 24 (by norm_num)
    simp only [Nat.reduceMul, Nat.reduceAdd] at p21 p22 p23 p24
    have hM : (o.compression (cin s v)).toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
    rw [nw_four, M8, M8, M8, M8, M7 _ (by omega) (by omega) (by omega), M7 _ (by omega) (by omega) (by omega),
      M7 _ (by omega) (by omega) (by omega), wD, BitVec.toNat_xor, hq0, p21, p22, p23, p24]
    unfold digN; simp only [↓reduceIte, Nat.reduceMul]
    have e1 : P / 2 ^ 1472 = P / 2 ^ 1408 / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have e2 : P / 2 ^ 1536 = P / 2 ^ 1408 / 2 ^ 128 := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    rw [e1, e2]; omega
  refine ⟨t, _, pin s5 (v + 40),
    R1.trans (R2.trans (R3.trans (R4.trans (R5.trans (R6.trans (R7.trans R8)))))),
    A8, by simp, by simp, by simp, PIN, DIG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [G8, G7 _ (by decide) (by decide) (by decide) (by decide) (by decide), G6,
      gr5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r19
  · rw [G8]; exact v26
  · rw [G8, G7 _ (by decide) (by decide) (by decide) (by decide) (by decide), G6]; exact u15
  · rw [G8, G7 _ (by decide) (by decide) (by decide) (by decide) (by decide), G6,
      gr5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r22
  · rw [G8, G7 _ (by decide) (by decide) (by decide) (by decide) (by decide), G6,
      gr5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r23
  · rw [G8]; exact v11
  · rw [G8]; exact v13
  · intro q h1 h2 h3 h4 h10 h11 h12 h13 h15 h19 h26
    rw [G8, G7 q h1 h3 h11 h13 h26, G6, gr5 q h1 h2 h10 h11 h12 h13 h15]
  · intro a al ha lo out
    rw [M8, M7 a al ha (by omega), M6 a al ha (by omega),
      M5 a al ha (by omega) (by omega) (by omega) (by omega)]
    exact back4 a al ha (by omega) (by omega)

private theorem odd_arm {o : Oracle} {s : MachineState} {v A Q I : Nat} (pc : At 340 s)
    (r14 : s.getReg .x14 = bv v) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (r5 : s.getReg .x5 = 0) (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24) (hpar : I % 2 = 1)
    (alv : v % 8 = 0) (hv : v + 256 ≤ 68719476736) (hvS : v + 256 ≤ 4096 ∨ 4304 ≤ v)
    (alA : A % 8 = 0) (hA : A + 16 ≤ 68719476736) (hvA : v + 256 ≤ A) (hAS : A + 16 ≤ 4096 ∨ 4304 ≤ A) :
    ∃ (t : MachineState) (L : List PublicRow) (Pin : BitVec 1600),
      Reach o s t L ∧ At 4438 t ∧
      PublicRow.compression (cin s (v + 192)) (o.compression (cin s (v + 192))) ∈ L ∧
      PublicRow.compression (cin s (v + 128)) (o.compression (cin s (v + 128))) ∈ L ∧
      PublicRow.permutation Pin (o.permutation Pin) ∈ L ∧
      Pin.toNat = pinOddN (o.compression (cin s (v + 192))).toNat (nw s v 16)
        (o.compression (cin s (v + 128))).toNat
        ((s.getMem (bv A)).toNat + 2 ^ 64 * (s.getMem (bv (A + 8))).toNat)
        (I / 4096) ((I / 2 * 416 + 216) % 2 ^ 16) ∧
      nw t 120 4 = digN 1 (o.permutation Pin).toNat ((o.compression (cin s (v + 192))).toNat / 2 ^ 192 % 2 ^ 64) ∧
      t.getReg .x19 = bv I ∧ t.getReg .x26 = bv 120 ∧
      t.getReg .x15 = bv (A + 16) ∧ t.getReg .x22 = bv (8 * (Q / 64)) ∧
      t.getReg .x23 = bv (Q % 64) ∧ t.getReg .x11 = bv 64 ∧ t.getReg .x13 = bv 0 ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x4 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 →
        q ≠ .x15 → q ≠ .x19 → q ≠ .x26 → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 336 ≤ a → (a + 8 ≤ 4096 ∨ 4304 ≤ a) →
        t.getMem (bv a) = s.getMem (bv a)) := by
  have cA := pOddA_code; unfold pOddA at cA
  have lS : pOddSalt.length = 6 := rfl
  have lC1 : pOddCopy1.length = 16 := rfl
  have lC2 : pOddCopy2.length = 16 := rfl
  have l1 : pOdd1.length = 4 := rfl
  have l2 : pOdd2.length = 2 := rfl
  obtain ⟨cA1, cE2⟩ := (covers_append _ _ _).mp cA
  obtain ⟨cA2, c2⟩ := (covers_append _ _ _).mp cA1
  obtain ⟨cA3, cE1⟩ := (covers_append _ _ _).mp cA2
  obtain ⟨cA4, c1⟩ := (covers_append _ _ _).mp cA3
  obtain ⟨cA5, cc2⟩ := (covers_append _ _ _).mp cA4
  obtain ⟨cS, cc1⟩ := (covers_append _ _ _).mp cA5
  simp only [List.length_append, lS, lC1, lC2, l1, l2, List.length_singleton, Nat.reduceAdd] at cc1 cc2 c1 cE1 c2 cE2
  have cB := pOddB_code; unfold pOddB at cB
  have l3 : pOdd3.length = 11 := rfl
  obtain ⟨cB1, c4⟩ := (covers_append _ _ _).mp cB
  obtain ⟨c3, cP⟩ := (covers_append _ _ _).mp cB1
  simp only [List.length_append, l3, List.length_singleton, Nat.reduceAdd] at cP c4
  -- salt copy into [4096..4112)
  obtain ⟨R0, A0, ⟨u4, u15, wS0, wS1⟩, G0, M0⟩ := pOddSalt_run (o := o) pc cS r15 alA hA hAS
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = seq s pOddSalt := ⟨_, rfl⟩
  rw [← hs0] at R0 A0 u4 u15 wS0 wS1 G0 M0
  -- 128B middleOdd copy into [4112..4240)
  obtain ⟨sc, Rc, Ac, Wc, Gc, Mc⟩ := pOddCopy16_run (o := o) A0 cc1 cc2
    (by rw [G0 _ (by decide) (by decide) (by decide)]; exact r14) u4 alv hv hvS
  have grC : ∀ q, q ≠ .x1 → q ≠ .x4 → q ≠ .x15 → sc.getReg q = s.getReg q := fun q h1 h4 h15 => by
    rw [Gc q h1, G0 q h1 h4 h15]
  -- r_odd = compress(v[128..192) -> 4240..4272)
  obtain ⟨R1, A1, ⟨y10, y11, y12, y13⟩, G1, M1⟩ := pOdd1_run (o := o) Ac c1
    (by rw [grC _ (by decide) (by decide) (by decide)]; exact r14)
    (by rw [Gc _ (by decide)]; exact u4)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = seq sc pOdd1 := ⟨_, rfl⟩
  rw [← hs1] at R1 A1 y10 y11 y12 y13 G1 M1
  have gm1 : ∀ a, s1.getMem a = sc.getMem a := fun a => by unfold MachineState.getMem; rw [M1]
  obtain ⟨s2, R2, A2, G2, N2, M2⟩ := compress_run (o := o) A1 cE1
    (by rw [G1 _ (by decide) (by decide) (by decide) (by decide), grC _ (by decide) (by decide) (by decide)]; exact r5)
    y13 y11 y10 y12 (by omega) (by decide) (by omega) (by norm_num)
  have cr : cin s1 (v + 128) = cin s (v + 128) := by
    apply BitVec.eq_of_toNat_eq
    rw [cin_nw s1 _ (by omega) (by omega), cin_nw s _ (by omega) (by omega)]
    apply nw_congr; intro j hj
    rw [gm1, Mc (v + 128 + 8 * j) (by omega) (by omega) (by rcases hvS with h | h <;> omega),
      M0 (v + 128 + 8 * j) (by omega) (by omega) (by rcases hvS with h | h <;> omega) (by rcases hvS with h | h <;> omega)]
  rw [cr] at R2 N2
  -- q_odd = compress(v[192..256) -> 4272..4304)
  obtain ⟨R3, A3, ⟨z10, z12⟩, G3, M3⟩ := pOdd2_run (o := o) A2 c2
    (by rw [G2, G1 _ (by decide) (by decide) (by decide) (by decide), grC _ (by decide) (by decide) (by decide)]; exact r14)
    (by rw [G2, G1 _ (by decide) (by decide) (by decide) (by decide), Gc _ (by decide)]; exact u4)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = seq s2 pOdd2 := ⟨_, rfl⟩
  rw [← hs3] at R3 A3 z10 z12 G3 M3
  have gm3 : ∀ a, s3.getMem a = s2.getMem a := fun a => by unfold MachineState.getMem; rw [M3]
  obtain ⟨s4, R4, A4, G4, N4, M4⟩ := compress_run (o := o) A3 cE2
    (by rw [G3 _ (by decide) (by decide), G2, G1 _ (by decide) (by decide) (by decide) (by decide), grC _ (by decide) (by decide) (by decide)]; exact r5)
    (by rw [G3 _ (by decide) (by decide), G2]; exact y13)
    (by rw [G3 _ (by decide) (by decide), G2]; exact y11) z10 z12 (by omega) (by decide) (by omega) (by norm_num)
  have cq : cin s3 (v + 192) = cin s (v + 192) := by
    apply BitVec.eq_of_toNat_eq
    rw [cin_nw s3 _ (by omega) (by omega), cin_nw s _ (by omega) (by omega)]
    apply nw_congr; intro j hj
    rw [gm3, M2 (v + 192 + 8 * j) (by omega) (by omega) (by rcases hvS with h | h <;> omega), gm1,
      Mc (v + 192 + 8 * j) (by omega) (by omega) (by rcases hvS with h | h <;> omega),
      M0 (v + 192 + 8 * j) (by omega) (by omega) (by rcases hvS with h | h <;> omega) (by rcases hvS with h | h <;> omega)]
  rw [cq] at R4 N4
  have gr4 : ∀ q, q ≠ .x1 → q ≠ .x4 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 → q ≠ .x15 →
      s4.getReg q = s.getReg q := fun q h1 h4 h10 h11 h12 h13 h15 => by
    rw [G4, G3 q h10 h12, G2, G1 q h10 h11 h12 h13, grC q h1 h4 h15]
  -- tags + perm args
  obtain ⟨R5, A5, ⟨u10, u11, u12, u13, wT, wO⟩, G5, M5⟩ := pOdd3_run (o := o) A4 c3
    (by rw [G4, G3 _ (by decide) (by decide), G2, G1 _ (by decide) (by decide) (by decide) (by decide), Gc _ (by decide)]; exact u4)
    (by rw [gr4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r19) hI
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = seq s4 pOdd3 := ⟨_, rfl⟩
  rw [← hs5] at R5 A5 u10 u11 u12 u13 wT wO G5 M5
  have back4 : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ 4096 ∨ 4304 ≤ a) →
      s4.getMem (bv a) = s.getMem (bv a) := fun a al ha out => by
    rw [M4 a al ha (by omega), gm3, M2 a al ha (by omega), gm1, Mc a al ha (by omega), M0 a al ha (by omega) (by omega)]
  have m5_sc : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 4256 → a ≠ 4288 → (a + 8 ≤ 4240 ∨ 4304 ≤ a) →
      s5.getMem (bv a) = sc.getMem (bv a) := fun a al ha n1 n2 out => by
    rw [M5 a al ha n1 n2, M4 a al ha (by omega), gm3, M2 a al ha (by omega), gm1]
  have m4_s2 : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ 4272 ∨ 4304 ≤ a) →
      s4.getMem (bv a) = s2.getMem (bv a) := fun a al ha out => by
    rw [M4 a al ha out, gm3]
  have PIN : (pin s5 4096).toNat = pinOddN (o.compression (cin s (v + 192))).toNat (nw s v 16)
      (o.compression (cin s (v + 128))).toNat
      ((s.getMem (bv A)).toNat + 2 ^ 64 * (s.getMem (bv (A + 8))).toNat)
      (I / 4096) ((I / 2 * 416 + 216) % 2 ^ 16) := by
    rw [pin_nw s5 4096 (by norm_num) (by norm_num), show (25 : Nat) = 2 + (16 + (4 + 3)) from rfl,
      nw_add, nw_add, nw_add]
    simp only [show 4096 + 8 * 2 = 4112 by norm_num, show 4112 + 8 * 16 = 4240 by norm_num,
      show 4240 + 8 * 4 = 4272 by norm_num]
    have hs : nw s5 4096 2 = (s.getMem (bv A)).toNat + 2 ^ 64 * (s.getMem (bv (A + 8))).toNat := by
      simp only [nw, Nat.mul_zero, Nat.add_zero, show 4096 + 8 = 4104 by norm_num]
      rw [m5_sc 4096 (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide)),
        m5_sc 4104 (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide)),
        Mc 4096 (by decide) (by decide) (Or.inl (by decide)),
        Mc 4104 (by decide) (by decide) (Or.inl (by decide)), wS0, wS1]
    have nw_shift : ∀ (s1 s2 : MachineState) (a b n : Nat),
        (∀ j, j < n → s1.getMem (bv (a + 8 * j)) = s2.getMem (bv (b + 8 * j))) → nw s1 a n = nw s2 b n := by
      intro s1 s2 a b n
      induction n generalizing a b with
      | zero => intro _; rfl
      | succ n ih =>
        intro h
        rw [nw_succ, nw_succ]
        have h0 := h 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at h0
        rw [h0]
        congr 2
        exact ih (a + 8) (b + 8) (fun j hj => by
          have := h (j + 1) (by omega)
          rwa [show a + 8 * (j + 1) = a + 8 + 8 * j by ring, show b + 8 * (j + 1) = b + 8 + 8 * j by ring] at this)
    have hm : nw s5 4112 16 = nw s v 16 := by
      apply nw_shift; intro j hj
      rw [m5_sc (4112 + 8 * j) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
        Wc j hj, M0 (v + 8 * j) (by omega) (by omega) (by rcases hvS with h | h <;> omega) (by rcases hvS with h | h <;> omega)]
    obtain ⟨r0, r1, r2, r3⟩ := words_of_nw4 s2 4240
    rw [N2] at r0 r1 r2 r3
    have hr : nw s5 4240 4 =
        (o.compression (cin s (v + 128))).toNat % 2 ^ 176 + 2 ^ 176 * (I / 4096) +
          2 ^ 192 * ((o.compression (cin s (v + 128))).toNat / 2 ^ 192 % 2 ^ 64) := by
      rw [nw_four,
        M5 4240 (by decide) (by decide) (by decide) (by decide),
        M5 4248 (by decide) (by decide) (by decide) (by decide),
        M5 4264 (by decide) (by decide) (by decide) (by decide),
        show 4240 + 16 = 4256 by norm_num, wT, replaceHalfword_three, trunc16_mod _ (by omega),
        Nat.mod_eq_of_lt (show I / 4096 < 2 ^ 16 by omega),
        m4_s2 4240 (by decide) (by decide) (Or.inl (by decide)),
        m4_s2 4248 (by decide) (by decide) (Or.inl (by decide)),
        m4_s2 4256 (by decide) (by decide) (Or.inl (by decide)),
        m4_s2 4264 (by decide) (by decide) (Or.inl (by decide)),
        r0, r1, show 4256 = 4240 + 16 by norm_num, r2, show 4264 = 4240 + 24 by norm_num, r3]
      have := (o.compression (cin s (v + 128))).isLt; omega
    obtain ⟨q0, q1, q2, _⟩ := words_of_nw4 s4 4272
    rw [N4] at q0 q1 q2
    have hq : nw s5 4272 3 =
        (o.compression (cin s (v + 192))).toNat % 2 ^ 176 +
          2 ^ 176 * ((I / 2 * 416 + 216) % 2 ^ 16) := by
      simp only [nw, Nat.mul_zero, Nat.add_zero, show 4272 + 8 = 4280 by norm_num, show 4280 + 8 = 4288 by norm_num]
      rw [M5 4272 (by decide) (by decide) (by decide) (by decide),
        M5 4280 (by decide) (by decide) (by decide) (by decide),
        wO, replaceHalfword_three, trunc16_mod _ (by omega),
        q0, show 4280 = 4272 + 8 by norm_num, q1, show 4288 = 4272 + 16 by norm_num, q2]
      have := (o.compression (cin s (v + 192))).isLt; omega
    rw [hs, hm, hr, hq]; unfold pinOddN; ring
  have gr5 : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x4 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 → q ≠ .x15 →
      s5.getReg q = s.getReg q := fun q h1 h2 h4 h10 h11 h12 h13 h15 => by
    rw [G5 q h1 h2 h10 h11 h12 h13, gr4 q h1 h4 h10 h11 h12 h13 h15]
  -- permutation
  obtain ⟨s6, R6, A6, G6, W6, M6⟩ := permute_run (o := o) A5 cP
    (by rw [gr5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r5)
    u13 u11 u10 u12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- digest
  obtain ⟨R7, A7, ⟨v26, v11, v13, wD⟩, G7, M7⟩ := pOdd4_run (o := o) A6 c4
    (by rw [G6, G5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      G4, G3 _ (by decide) (by decide), G2, G1 _ (by decide) (by decide) (by decide) (by decide),
      Gc _ (by decide)]; exact u4)
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = seq s6 pOdd4 := ⟨_, rfl⟩
  rw [← hs7] at R7 A7 v26 v11 v13 wD G7 M7
  -- jump 405 -> 4438
  obtain ⟨t, R8, A8, G8, M8⟩ := jmp_to (o := o) (p := 405) (q := 4438) A7 pOddJmp_code (by decide +kernel) (by decide) (by decide)
  have hq3 : (s6.getMem (bv 4296)).toNat = (o.compression (cin s (v + 192))).toNat / 2 ^ 192 := by
    rw [M6 _ (by omega) (by omega) (by omega), M5 _ (by omega) (by omega) (by omega) (by omega),
      show 4296 = 4272 + 24 by norm_num, (words_of_nw4 s4 4272).2.2.2, N4]
  have hq3' : (o.compression (cin s (v + 192))).toNat / 2 ^ 192 % 2 ^ 64 =
      (o.compression (cin s (v + 192))).toNat / 2 ^ 192 :=
    Nat.mod_eq_of_lt (by have := (o.compression (cin s (v + 192))).isLt; omega)
  have DIG : nw t 120 4 = digN 1 (o.permutation (pin s5 4096)).toNat
      ((o.compression (cin s (v + 192))).toNat / 2 ^ 192 % 2 ^ 64) := by
    set P := (o.permutation (pin s5 4096)).toNat
    have PL : P < 2 ^ 1600 := (o.permutation (pin s5 4096)).isLt
    have p0 := W6 0 (by norm_num); have p1 := W6 1 (by norm_num)
    have p2 := W6 2 (by norm_num); have p3 := W6 3 (by norm_num)
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, pow_zero, Nat.div_one] at p0 p1 p2 p3
    rw [nw_four, M8, M8, M8, M8, wD, M7 _ (by omega) (by omega) (by omega),
      M7 _ (by omega) (by omega) (by omega), M7 _ (by omega) (by omega) (by omega),
      BitVec.toNat_xor, hq3, hq3', p0, p1, p2, p3]
    unfold digN; simp only [one_ne_zero, ↓reduceIte, Nat.reduceMul]; omega
  refine ⟨t, _, pin s5 4096,
    R0.trans (Rc.trans (R1.trans (R2.trans (R3.trans (R4.trans (R5.trans (R6.trans (R7.trans R8)))))))),
    A8, by simp, by simp, by simp, PIN, DIG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [G8, G7 _ (by decide) (by decide) (by decide) (by decide) (by decide), G6,
      gr5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r19
  · rw [G8]; exact v26
  · rw [G8, G7 _ (by decide) (by decide) (by decide) (by decide) (by decide), G6,
      G5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      G4, G3 _ (by decide) (by decide), G2, G1 _ (by decide) (by decide) (by decide) (by decide),
      Gc _ (by decide)]; exact u15
  · rw [G8, G7 _ (by decide) (by decide) (by decide) (by decide) (by decide), G6,
      gr5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r22
  · rw [G8, G7 _ (by decide) (by decide) (by decide) (by decide) (by decide), G6,
      gr5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r23
  · rw [G8]; exact v11
  · rw [G8]; exact v13
  · intro q h1 h2 h3 h4 h10 h11 h12 h13 h15 h19 h26
    rw [G8, G7 q h1 h3 h11 h13 h26, G6, gr5 q h1 h2 h4 h10 h11 h12 h13 h15]
  · intro a al ha lo out
    rw [M8, M7 a al ha (by omega), M6 a al ha (by omega), M5 a al ha (by omega) (by omega)]
    exact back4 a al ha out

theorem prologue_run {o : Oracle} {s : MachineState} {X v A Q I : Nat} (pc : At 4398 s)
    (r18 : s.getReg .x18 = bv X) (r14 : s.getReg .x14 = bv v) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (r5 : s.getReg .x5 = 0) (mI : s.getMem (bv X) = bv I) (hI : I < 2 ^ 24)
    (alX : X % 8 = 0) (hX : X + 8 ≤ 68719476736)
    (alv : v % 8 = 0) (lov : 4304 ≤ v) (hv : v + 256 ≤ 68719476736)
    (alA : A % 8 = 0) (hA : A + 16 ≤ 68719476736) (hvA : v + 256 ≤ A) :
    ∃ (t : MachineState) (L : List PublicRow) (Pin : BitVec 1600),
      Reach o s t L ∧ At 4438 t ∧
      PublicRow.compression (cin s (if I % 2 = 0 then v else v + 192))
        (o.compression (cin s (if I % 2 = 0 then v else v + 192))) ∈ L ∧
      PublicRow.compression (cin s (if I % 2 = 0 then v + 192 else v + 128))
        (o.compression (cin s (if I % 2 = 0 then v + 192 else v + 128))) ∈ L ∧
      PublicRow.permutation Pin (o.permutation Pin) ∈ L ∧
      Pin.toNat = pinN (I % 2)
        (o.compression (cin s (if I % 2 = 0 then v else v + 192))).toNat
        (nw s (if I % 2 = 0 then v + 64 else v) 16)
        (o.compression (cin s (if I % 2 = 0 then v + 192 else v + 128))).toNat
        ((s.getMem (bv A)).toNat + 2 ^ 64 * (s.getMem (bv (A + 8))).toNat)
        (I / 4096) ((I / 2 * 416 + I % 2 * 216) % 2 ^ 16) ∧
      nw t ((1 - I % 2) * 184 + 120) 4 =
        digN (I % 2) (o.permutation Pin).toNat
          (if I % 2 = 0 then (o.compression (cin s v)).toNat % 2 ^ 64
           else (o.compression (cin s (v + 192))).toNat / 2 ^ 192 % 2 ^ 64) ∧
      t.getReg .x19 = bv I ∧ t.getReg .x26 = bv ((1 - I % 2) * 184 + 120) ∧
      t.getReg .x15 = bv (A + 16) ∧ t.getReg .x22 = bv (8 * (Q / 64)) ∧
      t.getReg .x23 = bv (Q % 64) ∧ t.getReg .x11 = bv 64 ∧ t.getReg .x13 = bv 0 ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x4 → q ≠ .x10 → q ≠ .x11 → q ≠ .x12 → q ≠ .x13 →
        q ≠ .x15 → q ≠ .x19 → q ≠ .x26 → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 336 ≤ a → (a + 8 ≤ 4096 ∨ 4304 ≤ a) →
        (a + 8 ≤ v ∨ v + 256 ≤ a) → t.getMem (bv a) = s.getMem (bv a)) := by
  -- 4398: LD x19, 0(x18)
  obtain ⟨R0, A0, y19, G0, M0⟩ := pEntry_run (o := o) pc r18 mI alX hX
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = seq s pEntry := ⟨_, rfl⟩
  rw [← hs0] at R0 A0 y19 G0 M0
  have gm0 : ∀ a, s0.getMem a = s.getMem a := fun a => by unfold MachineState.getMem; rw [M0]
  -- 4399: JAL x0, -16396 -> 300
  obtain ⟨s1, R1, A1, G1, M1⟩ := jmp_to (o := o) (p := 4399) (q := 300) A0 pEntryJmp_code (by decide +kernel) (by decide) (by decide)
  -- 300: ANDI x1, x19, 1
  let s2 := execInstrBr s1 (.ANDI .x1 .x19 1)
  have R2 : Reach o s1 s2 [] :=
    one_step (o := o) A1 dispAnd_code (fun h => by cases h) (by simp [ordinaryStep, memoryArgumentsValid, memAccess])
  have A2 : At 301 s2 := at_step A1 (by omega)
  have x1_2 : s2.getReg .x1 = bv (I % 2) := by
    change s1.getReg .x19 &&& signExtend12 1 = bv (I % 2)
    rw [G1, y19]; exact bv_and1 (by omega)
  have G2 : ∀ q, q ≠ .x1 → s2.getReg q = s1.getReg q := fun q hq => by
    simp only [s2, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hq)]
  have M2 : ∀ a, s2.getMem a = s1.getMem a := fun _ => rfl
  -- 301: BNE x1, x0, 156 -> 340 | 302
  let s3 := execInstrBr s2 (.BNE .x1 .x0 156)
  have R3 : Reach o s2 s3 [] := one_step (o := o) A2 dispBne_code (by decide) (pbne_ok s2 .x1 .x0 156)
  obtain hpar | hpar : I % 2 = 0 ∨ I % 2 = 1 := by omega
  · have cond : (s2.getReg .x1 != s2.getReg .x0) = false := by rw [x1_2, hpar]; rfl
    have A3 : At 302 s3 := by
      have eq : s3 = s2.setPC (s2.pc + 4) := by simp only [s3, execInstrBr, cond]; rfl
      rw [eq]; exact at_step A2 (by omega)
    have G3 : ∀ q, s3.getReg q = s2.getReg q := fun q => by simp only [s3, execInstrBr, cond]; rfl
    have M3 : ∀ a, s3.getMem a = s2.getMem a := fun a => by simp only [s3, execInstrBr, cond]; rfl
    have mem3 : s3.mem = s.mem := funext fun k => by change s3.getMem k = s.getMem k; rw [M3, M2, M1, gm0]
    have cm : ∀ a, cin s3 a = cin s a := fun a => cin_of_mem mem3 a
    have nwm : ∀ a n, nw s3 a n = nw s a n := fun a n => nw_congr (fun j _ => by rw [M3, M2, M1, gm0])
    obtain ⟨t, L, Pin, Rt, At', mq, mr, mp, PIN, DIG, t19, t26, t15, t22, t23, t11, t13, Gt, Mt⟩ :=
      even_arm (o := o) A3
        (by rw [G3, G2 _ (by decide), G1, G0 _ (by decide)]; exact r14)
        (by rw [G3, G2 _ (by decide), G1, G0 _ (by decide)]; exact r15)
        (by rw [G3, G2 _ (by decide), G1, G0 _ (by decide)]; exact r22)
        (by rw [G3, G2 _ (by decide), G1, G0 _ (by decide)]; exact r23)
        (by rw [G3, G2 _ (by decide), G1, G0 _ (by decide)]; exact r5)
        (by rw [G3, G2 _ (by decide), G1, y19]) hI hpar alv (by omega) hv alA hA hvA
    rw [cm v] at mq PIN DIG
    rw [cm (v + 192)] at mr PIN
    rw [nwm, M3, M2, M1, gm0, M3, M2, M1, gm0] at PIN
    refine ⟨t, L, Pin, R0.trans (R1.trans (R2.trans (R3.trans Rt))), At', ?_, ?_, mp, ?_, ?_,
      t19, ?_, t15, t22, t23, t11, t13, ?_, ?_⟩
    · simpa [hpar] using mq
    · simpa [hpar] using mr
    · simpa [hpar, pinN] using PIN
    · simpa [hpar] using DIG
    · simpa [hpar] using t26
    · intro q h1 h2 h3 h4 h10 h11 h12 h13 h15 h19 h26
      rw [Gt q h1 h2 h3 h4 h10 h11 h12 h13 h15 h19 h26, G3, G2 q h1, G1, G0 q h19]
    · intro a al ha lo _ out
      rw [Mt a al ha lo out, M3, M2, M1, gm0]
  · have cond : (s2.getReg .x1 != s2.getReg .x0) = true := by rw [x1_2, hpar]; rfl
    have A3 : At 340 s3 := by
      have eq : s3 = s2.setPC (s2.pc + signExtend13 156) := by simp only [s3, execInstrBr, cond, ite_true]
      rw [eq, show signExtend13 156 = 156#64 by decide]
      have := at_jump (k := 39) A2 (by omega) 156 rfl; simpa using this
    have G3 : ∀ q, s3.getReg q = s2.getReg q := fun q => by simp only [s3, execInstrBr, cond, ite_true]; rfl
    have M3 : ∀ a, s3.getMem a = s2.getMem a := fun a => by simp only [s3, execInstrBr, cond, ite_true]; rfl
    have mem3 : s3.mem = s.mem := funext fun k => by change s3.getMem k = s.getMem k; rw [M3, M2, M1, gm0]
    have cm : ∀ a, cin s3 a = cin s a := fun a => cin_of_mem mem3 a
    have nwm : ∀ a n, nw s3 a n = nw s a n := fun a n => nw_congr (fun j _ => by rw [M3, M2, M1, gm0])
    obtain ⟨t, L, Pin, Rt, At', mq, mr, mp, PIN, DIG, t19, t26, t15, t22, t23, t11, t13, Gt, Mt⟩ :=
      odd_arm (o := o) A3
        (by rw [G3, G2 _ (by decide), G1, G0 _ (by decide)]; exact r14)
        (by rw [G3, G2 _ (by decide), G1, G0 _ (by decide)]; exact r15)
        (by rw [G3, G2 _ (by decide), G1, G0 _ (by decide)]; exact r22)
        (by rw [G3, G2 _ (by decide), G1, G0 _ (by decide)]; exact r23)
        (by rw [G3, G2 _ (by decide), G1, G0 _ (by decide)]; exact r5)
        (by rw [G3, G2 _ (by decide), G1, y19]) hI hpar alv hv (Or.inr lov) alA hA hvA (Or.inr (by omega))
    rw [cm (v + 192)] at mq PIN DIG
    rw [cm (v + 128)] at mr PIN
    rw [nwm, M3, M2, M1, gm0, M3, M2, M1, gm0] at PIN
    refine ⟨t, L, Pin, R0.trans (R1.trans (R2.trans (R3.trans Rt))), At', ?_, ?_, mp, ?_, ?_,
      t19, ?_, t15, t22, t23, t11, t13, ?_, ?_⟩
    · simpa [hpar] using mq
    · simpa [hpar] using mr
    · simpa [hpar, pinN] using PIN
    · simpa [hpar] using DIG
    · simpa [hpar] using t26
    · intro q h1 h2 h3 h4 h10 h11 h12 h13 h15 h19 h26
      rw [Gt q h1 h2 h3 h4 h10 h11 h12 h13 h15 h19 h26, G3, G2 q h1, G1, G0 q h19]
    · intro a al ha lo scr _
      rw [Mt a al ha lo scr, M3, M2, M1, gm0]

end C20C
