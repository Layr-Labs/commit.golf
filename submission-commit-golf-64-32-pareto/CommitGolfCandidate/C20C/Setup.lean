import CommitGolfCandidate.C20C.PartialRun
import CommitGolfCandidate.C20C.HardTail
import CommitGolfCandidate.C20C.Grade
set_option linter.deprecated false

/-! # C20-C. Level setup: orientation bit, digest copy and sibling read into `[0,64)` -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option maxHeartbeats 8000000

/-- The heap address of the stored value at height `k` on the path of leaf index `I`. -/
def nodeAt (I k : Nat) : Nat := (2 ^ 24 + I) / 2 ^ k

theorem nodeAt_mod (I k : Nat) (hk : k < 24) : nodeAt I k % 2 = I / 2 ^ k % 2 := by
  unfold nodeAt
  have e : 2 ^ 24 + I = I + 2 ^ k * 2 ^ (24 - k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk.le]; ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity)]
  have : 2 ^ (24 - k) % 2 = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, 24 - k = m + 1 := ⟨23 - k, by omega⟩
    rw [hm, Nat.pow_succ, Nat.mul_mod_left]
  omega

theorem nodeAt_succ (I k : Nat) : nodeAt I k / 2 = nodeAt I (k + 1) := by
  unfold nodeAt; rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]

def lowHalf (node X S : Nat) : Nat := if node % 2 = 0 then X else S
def highHalf (node X S : Nat) : Nat := if node % 2 = 0 then S else X

theorem oriented_halves (node X S : Nat) :
    lowHalf node X S + 2 ^ 256 * highHalf node X S = oriented node X S := by
  unfold lowHalf highHalf oriented; split <;> rfl

/-- Four words in place give the two halves of the key. -/
theorem halves {s t : MachineState} {c D node S : Nat} (hc : c < 2) (hn : node % 2 = c)
    (w0 : t.getMem (bv (32 * c)) = s.getMem (bv D))
    (w1 : t.getMem (bv (32 * c + 8)) = s.getMem (bv (D + 8)))
    (w2 : t.getMem (bv (32 * c + 16)) = s.getMem (bv (D + 16)))
    (w3 : t.getMem (bv (32 * c + 24)) = s.getMem (bv (D + 24)))
    (hS : nw t (32 * (1 - c)) 4 = S) :
    nw t 0 4 = lowHalf node (nw s D 4) S ∧ nw t 32 4 = highHalf node (nw s D 4) S := by
  have hX : nw t (32 * c) 4 = nw s D 4 := by rw [nw_four, nw_four, w0, w1, w2, w3]
  unfold lowHalf highHalf
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · simp only [hn, ite_true]; exact ⟨hX, hS⟩
  · simp only [hn, show (1 : Nat) ≠ 0 by decide, ite_false]
    exact ⟨hS, hX⟩

theorem setupF_run {o : Oracle} {s : MachineState} {p A D I sh : Nat} (pc : At p s)
    (code : covers p (pre3 sh ++ restF) = true)
    (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24) (hsh : sh < 24)
    (r26 : s.getReg .x26 = bv D) (r15 : s.getReg .x15 = bv A)
    (alD : D % 8 = 0) (loD : 64 ≤ D) (hiD : D + 32 ≤ 32768)
    (alA : A % 8 = 0) (loA : 32768 ≤ A) (hiA : A + 32 ≤ 68719476736) :
    ∃ t, Reach o s t [] ∧ At (p + 21) t ∧
      nw t 0 4 = lowHalf (nodeAt I sh) (nw s D 4) (nw s A 4) ∧
      nw t 32 4 = highHalf (nodeAt I sh) (nw s D 4) (nw s A 4) ∧
      t.getReg .x15 = bv (A + 32) ∧
      (∀ q, q ≠ .x1 → q ≠ .x15 → q ≠ .x27 → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 64 ≤ a → t.getMem (bv a) = s.getMem (bv a)) := by
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp code
  have l3 : (pre3 sh).length = 3 := rfl
  rw [l3] at c2
  obtain ⟨s1, R1, A1, x27, G1, M1⟩ := pre3_run (o := o) pc c1 r19 (by omega) (by omega)
  obtain ⟨R2, A2, ⟨x15, w0, w1, w2, w3, v0, v1, v2, v3⟩, G2, M2⟩ :=
    restF_run (o := o) A1 c2 (c := I / 2 ^ sh % 2) (by omega) x27
      (by rw [G1 _ (by decide)]; exact r26) (by rw [G1 _ (by decide)]; exact r15)
      alD loD hiD alA loA hiA
  obtain ⟨t, ht⟩ : ∃ t, t = seq s1 restF := ⟨_, rfl⟩
  rw [← ht] at R2 A2 x15 w0 w1 w2 w3 v0 v1 v2 v3 G2 M2
  simp only [M1] at w0 w1 w2 w3 v0 v1 v2 v3
  have hS : nw t (32 * (1 - I / 2 ^ sh % 2)) 4 = nw s A 4 := by rw [nw_four, nw_four, v0, v1, v2, v3]
  obtain ⟨L, H⟩ := halves (node := nodeAt I sh) (by omega) (nodeAt_mod I sh hsh) w0 w1 w2 w3 hS
  refine ⟨t, R1.trans R2, by rw [show p + 21 = p + 3 + 18 by omega]; exact A2, L, H, x15, ?_, ?_⟩
  · intro q h1 h15 h27; rw [G2 q h1 h15 h27, G1 q h27]
  · intro a al ha lo; rw [M2 a al ha lo, M1]

theorem setupF1_run {o : Oracle} {s : MachineState} {p A D I : Nat} (pc : At p s)
    (code : covers p (pre1 ++ restF) = true)
    (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24)
    (r26 : s.getReg .x26 = bv D) (r15 : s.getReg .x15 = bv A)
    (alD : D % 8 = 0) (loD : 64 ≤ D) (hiD : D + 32 ≤ 32768)
    (alA : A % 8 = 0) (loA : 32768 ≤ A) (hiA : A + 32 ≤ 68719476736) :
    ∃ t, Reach o s t [] ∧ At (p + 20) t ∧
      nw t 0 4 = lowHalf (nodeAt I 0) (nw s D 4) (nw s A 4) ∧
      nw t 32 4 = highHalf (nodeAt I 0) (nw s D 4) (nw s A 4) ∧
      t.getReg .x15 = bv (A + 32) ∧
      (∀ q, q ≠ .x1 → q ≠ .x15 → q ≠ .x27 → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 64 ≤ a → t.getMem (bv a) = s.getMem (bv a)) := by
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp code
  have l3 : pre1.length = 2 := rfl
  rw [l3] at c2
  obtain ⟨s1, R1, A1, x27, G1, M1⟩ := pre1_run (o := o) pc c1 r19 (by omega)
  obtain ⟨R2, A2, ⟨x15, w0, w1, w2, w3, v0, v1, v2, v3⟩, G2, M2⟩ :=
    restF_run (o := o) A1 c2 (c := I / 2 ^ 0 % 2) (by omega) x27
      (by rw [G1 _ (by decide)]; exact r26) (by rw [G1 _ (by decide)]; exact r15)
      alD loD hiD alA loA hiA
  obtain ⟨t, ht⟩ : ∃ t, t = seq s1 restF := ⟨_, rfl⟩
  rw [← ht] at R2 A2 x15 w0 w1 w2 w3 v0 v1 v2 v3 G2 M2
  simp only [M1] at w0 w1 w2 w3 v0 v1 v2 v3
  have hS : nw t (32 * (1 - I / 2 ^ 0 % 2)) 4 = nw s A 4 := by rw [nw_four, nw_four, v0, v1, v2, v3]
  obtain ⟨L, H⟩ := halves (node := nodeAt I 0) (by omega) (nodeAt_mod I 0 (by norm_num)) w0 w1 w2 w3 hS
  refine ⟨t, R1.trans R2, by rw [show p + 20 = p + 2 + 18 by omega]; exact A2, L, H, x15, ?_, ?_⟩
  · intro q h1 h15 h27; rw [G2 q h1 h15 h27, G1 q h27]
  · intro a al ha lo; rw [M2 a al ha lo, M1]

/-- The sibling value assembled from three stream-A words (`W0, W1, W3`) and one stream-B window (`W2`). -/
def sibP (s : MachineState) (A T r : Nat) : Nat :=
  (s.getMem (bv A)).toNat + 2 ^ 64 * (s.getMem (bv (A + 8))).toNat +
    2 ^ 128 * window2 (s.getMem (bv (8 * (T / 64)))) (s.getMem (bv (8 * (T / 64) + 8))) (T % 64) r +
    2 ^ 192 * (s.getMem (bv (A + 16))).toNat

theorem sibP_bound (s : MachineState) (A T r : Nat) (hr : r ≤ 64) : w2Bound (sibP s A T r) r := by
  unfold sibP w2Bound window2
  have a0 := (s.getMem (bv A)).isLt
  have a1 := (s.getMem (bv (A + 8))).isLt
  have a3 := (s.getMem (bv (A + 16))).isLt
  have w : (((s.getMem (bv (8 * (T / 64)))).toNat + 2 ^ 64 * (s.getMem (bv (8 * (T / 64) + 8))).toNat) /
      2 ^ (T % 64) % 2 ^ r) < 2 ^ r := Nat.mod_lt _ (by positivity)
  have w64 : (((s.getMem (bv (8 * (T / 64)))).toNat + 2 ^ 64 * (s.getMem (bv (8 * (T / 64) + 8))).toNat) /
      2 ^ (T % 64) % 2 ^ r) < 2 ^ 64 := lt_of_lt_of_le w (Nat.pow_le_pow_right (by norm_num) hr)
  have L128 : (s.getMem (bv A)).toNat + 2 ^ 64 * (s.getMem (bv (A + 8))).toNat < 2 ^ 128 := by
    have : 2 ^ 64 * (s.getMem (bv (A + 8))).toNat ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    norm_num at *; omega
  constructor
  · have h2 : 2 ^ 128 * (((s.getMem (bv (8 * (T / 64)))).toNat + 2 ^ 64 * (s.getMem (bv (8 * (T / 64) + 8))).toNat) /
        2 ^ (T % 64) % 2 ^ r) ≤ 2 ^ 128 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 ^ 192 * (s.getMem (bv (A + 16))).toNat ≤ 2 ^ 192 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    norm_num at *; omega
  · rw [show (s.getMem (bv A)).toNat + 2 ^ 64 * (s.getMem (bv (A + 8))).toNat +
        2 ^ 128 * (((s.getMem (bv (8 * (T / 64)))).toNat + 2 ^ 64 * (s.getMem (bv (8 * (T / 64) + 8))).toNat) /
          2 ^ (T % 64) % 2 ^ r) + 2 ^ 192 * (s.getMem (bv (A + 16))).toNat =
      2 ^ 128 * ((((s.getMem (bv (8 * (T / 64)))).toNat + 2 ^ 64 * (s.getMem (bv (8 * (T / 64) + 8))).toNat) /
          2 ^ (T % 64) % 2 ^ r) + 2 ^ 64 * (s.getMem (bv (A + 16))).toNat) +
        ((s.getMem (bv A)).toNat + 2 ^ 64 * (s.getMem (bv (A + 8))).toNat) by ring,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt L128, Nat.add_zero,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w64]
    exact w

theorem setupP_run {o : Oracle} {s : MachineState} {p A D I sh T r : Nat} (pc : At p s)
    (code : covers p (pre3 sh ++ restP r) = true)
    (r19 : s.getReg .x19 = bv I) (hI : I < 2 ^ 24) (hsh : sh < 24)
    (r26 : s.getReg .x26 = bv D) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (T / 64))) (r23 : s.getReg .x23 = bv (T % 64))
    (hr1 : 1 ≤ r) (hr : r < 64)
    (alD : D % 8 = 0) (loD : 64 ≤ D) (hiD : D + 32 ≤ 32768)
    (alA : A % 8 = 0) (loA : 32768 ≤ A) (hiA : A + 32 ≤ 68719476736)
    (loT : 32768 * 8 ≤ T) (hiT : 8 * (T / 64) + 16 ≤ 68719476736) :
    ∃ t, Reach o s t [] ∧ At (p + 34) t ∧
      nw t 0 4 = lowHalf (nodeAt I sh) (nw s D 4) (sibP s A T r) ∧
      nw t 32 4 = highHalf (nodeAt I sh) (nw s D 4) (sibP s A T r) ∧
      t.getReg .x15 = bv (A + 24) ∧ t.getReg .x22 = bv (8 * ((T + r) / 64)) ∧
      t.getReg .x23 = bv ((T + r) % 64) ∧
      (∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x4 → q ≠ .x15 → q ≠ .x22 → q ≠ .x23 → q ≠ .x27 →
        t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 64 ≤ a → t.getMem (bv a) = s.getMem (bv a)) := by
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp code
  have l3 : (pre3 sh).length = 3 := rfl
  rw [l3] at c2
  obtain ⟨s1, R1, A1, x27, G1, M1⟩ := pre3_run (o := o) pc c1 r19 (by omega) (by omega)
  obtain ⟨t, R2, A2, ⟨x15, x22, x23, w0, w1, w2, w3, v0, v1, v2, v3⟩, G2, M2⟩ :=
    restP_run (o := o) A1 c2 (c := I / 2 ^ sh % 2) (B := 8 * (T / 64)) (u := T % 64) (by omega) x27
      (by rw [G1 _ (by decide)]; exact r26) (by rw [G1 _ (by decide)]; exact r15)
      (by rw [G1 _ (by decide)]; exact r22) (by rw [G1 _ (by decide)]; exact r23)
      (by omega) hr1 hr alD loD hiD alA loA hiA (by omega) (by omega) hiT
  simp only [M1] at w0 w1 w2 w3 v0 v1 v2 v3
  have hS : nw t (32 * (1 - I / 2 ^ sh % 2)) 4 = sibP s A T r := by
    rw [nw_four, v0, v1, v2, v3]; rfl
  obtain ⟨L, H⟩ := halves (node := nodeAt I sh) (by omega) (nodeAt_mod I sh hsh) w0 w1 w2 w3 hS
  refine ⟨t, R1.trans R2, by rw [show p + 34 = p + 3 + 31 by omega]; exact A2, L, H, x15, ?_, ?_, ?_, ?_⟩
  · rw [x22]; congr 1; omega
  · rw [x23]; congr 1; omega
  · intro q h1 h2 h3 h4 h15 h22 h23 h27
    rw [G2 q h1 h2 h3 h4 h15 h22 h23 h27, G1 q h27]
  · intro a al ha lo; rw [M2 a al ha lo, M1]

end C20C
