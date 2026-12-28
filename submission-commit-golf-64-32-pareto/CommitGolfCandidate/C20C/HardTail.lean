import CommitGolfCandidate.C20C.Hard
set_option linter.deprecated false

/-! # C20-C. The hardened tail: tag halfword, first compression, continuation chain, mask -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option maxHeartbeats 8000000

def segA (hv : Nat) : List Instr :=
  [.ADDI .x1 .x0 (BitVec.ofNat 12 (hv + 1)), .SH .x0 .x1 62, .ADDI .x10 .x0 0, .ADDI .x12 .x0 128]

def segC (hv : Nat) : List Instr :=
  [.ADDI .x1 .x0 (BitVec.ofNat 12 (hv + 257)), .SH .x0 .x1 190, .ADDI .x10 .x0 128]

def tailH (hv n mk : Nat) : List Instr :=
  segA hv ++ [.ECALL] ++ segC hv ++ List.replicate n .ECALL ++ maskc mk

/-- The pad words `[160,192)`: zero apart from the top halfword. -/
def PadOK (s : MachineState) : Prop :=
  s.getMem (bv 160) = 0 ∧ s.getMem (bv 168) = 0 ∧ s.getMem (bv 176) = 0 ∧
    (s.getMem (bv 184)).toNat % 2 ^ 48 = 0

theorem segA_run {o : Oracle} {s : MachineState} {p hv : Nat} (pc : At p s)
    (code : covers p (segA hv) = true) (hh : hv < 32) :
    Reach o s (seq s (segA hv)) [] ∧ At (p + 4) (seq s (segA hv)) ∧
      ((seq s (segA hv)).getReg .x10 = bv 0 ∧ (seq s (segA hv)).getReg .x12 = bv 128 ∧
        ((seq s (segA hv)).getMem (bv 56)).toNat = (s.getMem (bv 56)).toNat % 2 ^ 48 + (hv + 1) * 2 ^ 48) ∧
      (∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → (seq s (segA hv)).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 56 → (seq s (segA hv)).getMem (bv a) = s.getMem (bv a)) := by
  have e1 : BitVec.signExtend 64 (BitVec.ofNat 12 (hv + 1)) = bv (hv + 1) := se12 _ (by omega)
  have ok : linearOK s (segA hv) := by sym [segA, getReg_x0', e1]
  obtain ⟨R, A⟩ := straight (o := o) pc code ok
  refine ⟨R, A, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · sym [segA, getReg_x0', e1]
  · sym [segA, getReg_x0', e1]
  · have m : (seq s (segA hv)).getMem (bv 56) =
        replaceHalfword (s.getMem (bv 56)) 3 ((bv (hv + 1)).truncate 16) := by
      sym [segA, getReg_x0', e1, getMem_setHalfword6, eq_self_iff_true, ↓reduceIte, Nat.zero_add]
    rw [m, replaceHalfword_three, trunc16 _ (by omega)]
  · intro q h1 h10 h12
    have h1' := Ne.symm h1
    have h10' := Ne.symm h10
    have h12' := Ne.symm h12
    sym [segA, getReg_x0', e1, h1, h10, h12, h1', h10', h12']
  · intro a al ha ne
    sym [segA, getReg_x0', e1, getMem_setHalfword6, ne, ite_false, if_false]

theorem segC_run {o : Oracle} {s : MachineState} {p hv : Nat} (pc : At p s)
    (code : covers p (segC hv) = true) (hh : hv < 32) :
    Reach o s (seq s (segC hv)) [] ∧ At (p + 3) (seq s (segC hv)) ∧
      ((seq s (segC hv)).getReg .x10 = bv 128 ∧
        ((seq s (segC hv)).getMem (bv 184)).toNat =
          (s.getMem (bv 184)).toNat % 2 ^ 48 + (hv + 257) * 2 ^ 48) ∧
      (∀ q, q ≠ .x1 → q ≠ .x10 → (seq s (segC hv)).getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 184 → (seq s (segC hv)).getMem (bv a) = s.getMem (bv a)) := by
  have e1 : BitVec.signExtend 64 (BitVec.ofNat 12 (hv + 257)) = bv (hv + 257) := se12 _ (by omega)
  have ok : linearOK s (segC hv) := by sym [segC, getReg_x0', e1]
  obtain ⟨R, A⟩ := straight (o := o) pc code ok
  refine ⟨R, A, ⟨?_, ?_⟩, ?_, ?_⟩
  · sym [segC, getReg_x0', e1]
  · have m : (seq s (segC hv)).getMem (bv 184) =
        replaceHalfword (s.getMem (bv 184)) 3 ((bv (hv + 257)).truncate 16) := by
      sym [segC, getReg_x0', e1, getMem_setHalfword6, eq_self_iff_true, ↓reduceIte, Nat.zero_add]
    rw [m, replaceHalfword_three, trunc16 _ (by omega)]
  · intro q h1 h10
    have h1' := Ne.symm h1
    have h10' := Ne.symm h10
    sym [segC, getReg_x0', e1, h1, h10, h1', h10']
  · intro a al ha ne
    sym [segC, getReg_x0', e1, getMem_setHalfword6, ne, ite_false, if_false]

theorem top_small {s : MachineState} {a : Nat} (hY : nw s a 4 < 2 ^ 238) :
    (s.getMem (bv (a + 24))).toNat < 2 ^ 46 := by
  rw [nw_four] at hY
  have : 2 ^ 192 * (s.getMem (bv (a + 24))).toNat < 2 ^ 192 * 2 ^ 46 := by
    calc _ ≤ _ := Nat.le_add_left _ _
      _ < 2 ^ 238 := hY
      _ = 2 ^ 192 * 2 ^ 46 := by norm_num
  exact Nat.lt_of_mul_lt_mul_left this

theorem tailH_run {o : Oracle} {s : MachineState} {p hv n mk : Nat} (pc : At p s)
    (code : covers p (tailH hv n mk) = true) (hh : hv < 32) (hmk : mk < 64)
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 64) (r13 : s.getReg .x13 = 0)
    (pad : PadOK s) (hY : nw s 32 4 < 2 ^ 238) :
    ∃ (K : BitVec 512) (t : MachineState) (L : List PublicRow),
      K.toNat = nw s 0 4 + 2 ^ 256 * (nw s 32 4 + 2 ^ 240 * (hv + 1)) ∧
      Reach o s t L ∧
      (∀ j < n + 1, PublicRow.compression (ck o.compression ((hv + 257) * 2 ^ 240) K j)
          (o.compression (ck o.compression ((hv + 257) * 2 ^ 240) K j)) ∈ L) ∧
      At (p + 12 + n) t ∧
      nw t 128 4 =
        (o.compression (ck o.compression ((hv + 257) * 2 ^ 240) K n)).toNat % 2 ^ (256 - mk) ∧
      PadOK t ∧
      (∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 192 ≤ a → t.getMem (bv a) = s.getMem (bv a)) := by
  unfold tailH at code
  have lA : (segA hv).length = 4 := rfl
  have lC : (segC hv).length = 3 := rfl
  obtain ⟨c1234, c5⟩ := (covers_append _ _ _).mp code
  obtain ⟨c123, c4⟩ := (covers_append _ _ _).mp c1234
  obtain ⟨c12, c3⟩ := (covers_append _ _ _).mp c123
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp c12
  simp only [List.length_append, lA, lC, List.length_replicate, List.length_singleton,
    Nat.reduceAdd] at c2 c3 c4 c5
  -- tag the first key
  obtain ⟨R1, A1, ⟨x10a, x12a, m56⟩, G1, M1⟩ := segA_run (o := o) pc c1 hh
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = seq s (segA hv) := ⟨_, rfl⟩
  rw [← hs1] at R1 A1 x10a x12a m56 G1 M1
  -- first compression
  obtain ⟨s2, R2, A2, G2, N2, M2⟩ := compress_run (o := o) A1 c2
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact r5)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact r13)
    (by rw [G1 _ (by decide) (by decide) (by decide)]; exact r11) x10a x12a
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- continuation pad
  obtain ⟨R3, A3, ⟨x10c, m184⟩, G3, M3⟩ := segC_run (o := o) A2 c3 hh
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = seq s2 (segC hv) := ⟨_, rfl⟩
  rw [← hs3] at R3 A3 x10c m184 G3 M3
  have back : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 56 → (a + 8 ≤ 128 ∨ 160 ≤ a) → a ≠ 184 →
      s3.getMem (bv a) = s.getMem (bv a) := by
    intro a al ha n56 out n184
    rw [M3 a al ha n184, M2 a al ha out, M1 a al ha n56]
  have w160 : (s3.getMem (bv 160)).toNat = 0 := by
    rw [back 160 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), pad.1]; rfl
  have w168 : (s3.getMem (bv 168)).toNat = 0 := by
    rw [back 168 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), pad.2.1]; rfl
  have w176 : (s3.getMem (bv 176)).toNat = 0 := by
    rw [back 176 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), pad.2.2.1]; rfl
  have w184 : (s3.getMem (bv 184)).toNat = (hv + 257) * 2 ^ 48 := by
    rw [m184, M2 184 (by norm_num) (by norm_num) (by norm_num), M1 184 (by norm_num) (by norm_num) (by norm_num),
      pad.2.2.2, Nat.zero_add]
  have P3 : nw s3 160 4 = (hv + 257) * 2 ^ 240 := by
    rw [nw_four]
    simp only [Nat.reduceAdd]
    rw [w160, w168, w176, w184]
    ring
  have cur3 : nw s3 128 4 = (o.compression (ck o.compression ((hv + 257) * 2 ^ 240) (cin s1 0) 0)).toNat := by
    show nw s3 128 4 = (o.compression (cin s1 0)).toNat
    rw [← N2]
    apply nw_congr
    intro j hj
    exact M3 _ (by omega) (by omega) (by omega)
  have hP : (hv + 257) * 2 ^ 240 < 2 ^ 256 := by omega
  obtain ⟨s4, R4, A4, N4, G4, M4⟩ := chain_run (o := o) (k0 := cin s1 0) hP n s3 (p + 8) 0 A3 c4
    (by rw [G3 _ (by decide) (by decide), G2, G1 _ (by decide) (by decide) (by decide)]; exact r5)
    (by rw [G3 _ (by decide) (by decide), G2, G1 _ (by decide) (by decide) (by decide)]; exact r11)
    (by rw [G3 _ (by decide) (by decide), G2, G1 _ (by decide) (by decide) (by decide)]; exact r13)
    x10c (by rw [G3 _ (by decide) (by decide), G2]; exact x12a) P3 cur3
  rw [← Nat.add_assoc] at c5
  obtain ⟨R5, A5, N5, G5, M5⟩ := mask_run (o := o) A4 c5 hmk
  -- the first key value
  have h56 := top_small (a := 32) hY
  have K0 : (cin s1 0).toNat = nw s 0 4 + 2 ^ 256 * (nw s 32 4 + 2 ^ 240 * (hv + 1)) := by
    rw [cin_nw s1 0 (by norm_num) (by norm_num), nw_split]
    have lo : nw s1 0 4 = nw s 0 4 := by
      apply nw_congr; intro j hj; exact M1 _ (by omega) (by omega) (by omega)
    have hi : nw s1 32 4 = nw s 32 4 + 2 ^ 240 * (hv + 1) := by
      rw [nw_four, nw_four]
      simp only [Nat.reduceAdd] at h56 ⊢
      rw [m56, M1 32 (by norm_num) (by norm_num) (by norm_num), M1 40 (by norm_num) (by norm_num) (by norm_num),
        M1 48 (by norm_num) (by norm_num) (by norm_num), Nat.mod_eq_of_lt (by omega)]
      ring
    rw [lo, show (0 : Nat) + 32 = 32 from rfl, hi]
  have R := ((R1.trans R2).trans R3).trans (R4.trans R5)
  simp only [List.nil_append, List.append_nil, List.singleton_append, List.cons_append] at R
  refine ⟨cin s1 0, seq s4 (maskc mk), _, K0, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => exact List.mem_cons_self
    | succ i =>
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
      rw [Nat.zero_add, Nat.add_comm 1 i]
  · rw [show p + 12 + n = p + 8 + n + 4 by omega]; exact A5
  · rw [N5, N4, Nat.zero_add]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [M5 _ (by norm_num) (by norm_num) (by norm_num), M4 _ (by norm_num) (by norm_num) (by norm_num),
        back 160 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact pad.1
    · rw [M5 _ (by norm_num) (by norm_num) (by norm_num), M4 _ (by norm_num) (by norm_num) (by norm_num),
        back 168 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact pad.2.1
    · rw [M5 _ (by norm_num) (by norm_num) (by norm_num), M4 _ (by norm_num) (by norm_num) (by norm_num),
        back 176 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact pad.2.2.1
    · rw [M5 _ (by norm_num) (by norm_num) (by norm_num), M4 _ (by norm_num) (by norm_num) (by norm_num),
        w184]
      omega
  · intro q h1 h10 h12
    rw [G5 q h1, G4, G3 q h1 h10, G2, G1 q h1 h10 h12]
  · intro a al ha lo
    rw [M5 a al ha (by omega), M4 a al ha (by omega)]
    exact back a al ha (by omega) (by omega) (by omega)

end C20C
