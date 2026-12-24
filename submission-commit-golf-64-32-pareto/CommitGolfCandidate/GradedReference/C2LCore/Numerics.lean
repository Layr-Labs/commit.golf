import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Exponential
/-! C2-L standalone `Numerics`: the C2 draft `C2Numerics` with every statement and proof text
unchanged; only `import Mathlib` was narrowed to built modules. The 80 interval certificates are
closed by `interval_cases` + `norm_num` (kernel-checked GMP-backed `Nat` arithmetic); there is no
`native_decide`, no `decide := true` override, and no premise imported from Python JSON. -/

/-! UNCOMPILED arithmetic draft. Exact integers and rationals, not native evaluation.
The interval certificates are stated directly in cross-multiplied form. -/
namespace GradedParent.C2
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192
set_option maxHeartbeats 0

def c : ℚ := 113 / 49

def replayLinear : ℚ := 1 / 2^87 + 1 / 2^56

def residual : ℚ := 1 / 2^16 + (c + 1 / 2^16) * replayLinear +
    (1 / 2^108) * (c + 1 / 2^16) * (1 + replayLinear)

theorem residual_small : residual < 1 / 2^15 := by norm_num [residual, c, replayLinear]

theorem small_interval : c * (3/8 : ℚ) ≤ 99/100 := by norm_num [c]

theorem height_coefficients :
    (2^3 : ℚ) / 3^2 ≤ 64/49 ∧ (2^5 : ℚ) / 5^2 ≤ 64/49 ∧
    (2^6 : ℚ) / 7^2 ≤ 64/49 ∧ (2^7 : ℚ) / 10^2 ≤ 64/49 ∧ (2^8 : ℚ) / 14^2 ≤ 64/49 := by norm_num

theorem share_exact : (99/100 : ℚ) + 1/2^15 = 811033/819200 := by norm_num

theorem tree_margin : (811033/819200 : ℚ) < 255/256 := by norm_num

theorem combined_share : (811033/819200 : ℚ) + 1/2^12 = 811233/819200 := by norm_num

theorem combined_margin : (811233/819200 : ℚ) < 1 := by norm_num

-- D=49*128^3. This is exactly (1-c*((j+1)/128)^2/128)^128
-- >= 1-(99/100)*(j/128), after multiplying both positive denominators.
-- Each closed instance must be kernel checked, not imported from the Python JSON.
theorem interval_integer_certificate (j : ℕ) (lo : 48 ≤ j) (hi : j < 128) :
    (12800 - 99*j) * (49*128^3)^128 ≤
      12800 * (49*128^3 - 113*(j+1)^2)^128 := by
  interval_cases j <;> norm_num

-- Universal Nat inequality, source-derived argument with R=2^32.
theorem replay_square (q calls : ℕ) (positive : 1 ≤ q) (small : q ≤ 2^120)
    (count : calls ≤ q + 2^32) : calls*calls ≤ q*2^122 := by
  have quadratic := Nat.mul_le_mul_left q small
  have floor := Nat.mul_le_mul_right (2 ^ 32 * 2 ^ 32) positive
  have reserve := Nat.mul_le_mul_left q (by decide : 2 * (2 ^ 32 * 2 ^ 32 + 2 * 2 ^ 32) ≤ 2 ^ 120)
  have bound := Nat.mul_le_mul count count
  nlinarith

#print axioms residual_small
#print axioms interval_integer_certificate
#print axioms replay_square
#print axioms combined_margin
end GradedParent.C2
