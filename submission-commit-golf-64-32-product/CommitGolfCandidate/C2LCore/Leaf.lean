import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Lemmas
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! C2-L standalone `Leaf`: the replay-allowance arithmetic of the C2 draft `C2LeafAllowance`
(`c3_square_bound_R32`, `c3_table_margin_R32`, `c3_flag_margin_R32`) with statements and proof
text unchanged. The probability theorems of that draft (`shape_table_term_R32`,
`shape_flag_term_R32`, `shape_witness_bound_sharp_R32`, ...) reuse official VCVio-based lemmas
(`shape_table_probability`, `shape_fixed_permutation_flag_bound`, `perm_sampling_prob`, ...) and
are NOT ported. `combined_share_real` composes the tree and leaf shares. -/
namespace TwoPermutationPrototype.Sampling
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 2100
/-- `Q^2 ≤ q · 2^122` for `Q ≤ q + 2^32` and `1 ≤ q ≤ 2^120`. -/
theorem c3_square_bound_R32 (q calls : ℕ) (positive : 1 ≤ q) (small : q ≤ 2 ^ 120)
    (count : calls ≤ q + 2 ^ 32) : calls * calls ≤ q * 2 ^ 122 := by
  have quadratic := Nat.mul_le_mul_left q small
  have floor := Nat.mul_le_mul_right (2 ^ 32 * 2 ^ 32) positive
  have reserve := Nat.mul_le_mul_left q (by decide : 2 * (2 ^ 32 * 2 ^ 32 + 2 * 2 ^ 32) ≤ 2 ^ 120)
  have bound := Nat.mul_le_mul count count
  nlinarith

-- C2-L note (R4, toolchain portability only): proof text verbatim; the local Lean 4.36.0
-- elaborator needs a larger recursion budget on `2 ^ 1600`-sized terms than the draft's 8192.
set_option maxRecDepth 200000 in
/-- The union bound of the permutation table at the sizes of the leaf. -/
theorem c3_table_margin_R32 (q calls : ℕ) (positive : 1 ≤ q) (small : q ≤ 2 ^ 120)
    (count : calls ≤ q + 2 ^ 32) :
    ((calls : ℝ) * ((calls : ℝ) - 1) / 2 * ((2 ^ 1344 : ℕ) : ℝ) + (calls : ℝ) * ((0 : ℕ) : ℝ)) /
        (((2 ^ 1600 : ℕ) : ℝ) - calls) ≤ (q : ℝ) / 2 ^ 134 := by
  have qNonneg : (0 : ℝ) ≤ q := by positivity
  have qUpper : (q : ℝ) ≤ 2 ^ 120 := by exact_mod_cast small
  have nonneg : (0 : ℝ) ≤ calls := by positivity
  have terms : (calls : ℝ) ≤ (q : ℝ) + 2 ^ 32 := by exact_mod_cast count
  have callsUpper : (calls : ℝ) ≤ 2 ^ 121 := by
    have threshold : (2 : ℝ) ^ 120 + 2 ^ 32 ≤ 2 ^ 121 := by norm_num
    linarith
  have denominator : (2 : ℝ) ^ 1599 ≤ 2 ^ 1600 - (calls : ℝ) := by
    have threshold : (2 : ℝ) ^ 1599 + 2 ^ 121 ≤ 2 ^ 1600 := by norm_num
    linarith
  have denominatorPos : (0 : ℝ) < 2 ^ 1600 - (calls : ℝ) :=
    lt_of_lt_of_le (by positivity) denominator
  have squareBound : (calls : ℝ) * calls ≤ (q : ℝ) * 2 ^ 122 := by
    exact_mod_cast c3_square_bound_R32 q calls positive small count
  have factor : (calls : ℝ) * ((calls : ℝ) - 1) ≤ (calls : ℝ) * calls := by nlinarith
  have half : (calls : ℝ) * ((calls : ℝ) - 1) / 2 * 2 ^ 1344 =
      (calls : ℝ) * ((calls : ℝ) - 1) * 2 ^ 1343 := by
    rw [show (2 : ℝ) ^ 1344 = 2 * 2 ^ 1343 by norm_num]
    ring
  have unified : (2 : ℝ) ^ 122 * 2 ^ 1343 * 2 ^ 134 = 2 ^ 1599 := by norm_num
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, mul_zero, add_zero]
  rw [div_le_div_iff₀ denominatorPos (by positivity), half]
  calc (calls : ℝ) * ((calls : ℝ) - 1) * 2 ^ 1343 * 2 ^ 134
      ≤ (calls : ℝ) * calls * 2 ^ 1343 * 2 ^ 134 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right factor (by positivity))
          (by positivity)
    _ ≤ (q : ℝ) * 2 ^ 122 * 2 ^ 1343 * 2 ^ 134 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right squareBound (by positivity))
          (by positivity)
    _ = (q : ℝ) * 2 ^ 1599 := by rw [← unified]; ring
    _ ≤ (q : ℝ) * (2 ^ 1600 - (calls : ℝ)) := mul_le_mul_of_nonneg_left denominator qNonneg

/-- The flag term at the sizes of the leaf. -/
theorem c3_flag_margin_R32 (q calls : ℕ) (positive : 1 ≤ q) (small : q ≤ 2 ^ 120)
    (count : calls ≤ q + 2 ^ 32) :
    ((calls * (calls - 1) : ℕ) : ENNReal) / (2 * 2 ^ 256) ≤ (q : ENNReal) / 2 ^ 134 := by
  have natural : calls * (calls - 1) ≤ q * 2 ^ 123 := by
    have square := c3_square_bound_R32 q calls positive small count
    have shrink := Nat.mul_le_mul_left calls (Nat.sub_le calls 1)
    have double : q * 2 ^ 122 ≤ q * 2 ^ 123 := Nat.mul_le_mul_left q (by decide)
    omega
  have base : ((calls * (calls - 1) : ℕ) : ENNReal) ≤ (q : ENNReal) * 2 ^ 123 := by
    exact_mod_cast natural
  calc ((calls * (calls - 1) : ℕ) : ENNReal) / (2 * 2 ^ 256)
      ≤ ((q : ENNReal) * 2 ^ 123) / (2 * 2 ^ 256) := ENNReal.div_le_div_right base _
    _ = (q : ENNReal) / 2 ^ 134 := by
      rw [show (2 : ENNReal) * 2 ^ 256 = 2 ^ 134 * 2 ^ 123 by ring]
      exact ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)

/-! ### C2-L additions -/

/-- Two shapes, each `q/2^134` (table) + `q/2^134` (flag): the paired-leaf share `q/2^132`. -/
theorem leaf_share (x : ℝ) : 2 * (x / 2^134 + x / 2^134) = x / 2^132 := by ring

/-- Composition of the tree share and the paired-leaf share, against the official target. -/
theorem combined_share_real {tree leaf q : ℝ} (q0 : 0 ≤ q)
    (ht : tree ≤ 811033/819200 * (q / 2^120)) (hl : leaf ≤ q / 2^132) :
    tree + leaf ≤ 811233/819200 * (q / 2^120) ∧ 811233/819200 * (q / 2^120) < q / 2^120 ∨ q = 0 := by
  rcases q0.lt_or_eq with pos | zero
  · left
    have e : q / 2^132 = 1/2^12 * (q / 2^120) := by ring
    have x0 : 0 < q / 2^120 := by positivity
    constructor
    · rw [e] at hl
      nlinarith
    · nlinarith
  · right; exact zero.symm

#print axioms c3_square_bound_R32
#print axioms c3_table_margin_R32
#print axioms c3_flag_margin_R32
#print axioms combined_share_real
end TwoPermutationPrototype.Sampling
