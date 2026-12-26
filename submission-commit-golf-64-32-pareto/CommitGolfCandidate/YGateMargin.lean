import CommitGolfCandidate.ReconstructedBindingMargin
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Y-gate: the one-variable margin used by the Y-bin binding bound.

`y_real_margin` is the final inequality
  1 - exp(-a x²) + x³/1500 + x/2^34 ≤ x   on [0,1],  a = 2.4446,
where `a x²` dominates the refitted exponential cap, `x³/1500` the f-triple escape
(C(Q,3)/2^368) and `x/2^34` the u-pair escape (late-candidate threshold Q/2^20).
It reuses the base certificate's `weighted_survival_margin` (L = 2.45). -/

namespace CommitGolfCandidate.YGate
open CommitGolfCandidate.Reconstruction.Binding

theorem exp_two_lt : Real.exp 2 < 1000/135 := by
  have e1 := Real.exp_one_lt_d9
  have e0 := Real.exp_pos 1
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith

theorem exp_neg_two_gt : (135/1000 : ℝ) < Real.exp (-2) := by
  rw [Real.exp_neg]
  have h := exp_two_lt
  have p := Real.exp_pos 2
  rw [lt_inv_comm₀ (by norm_num) p]
  linarith

theorem y_real_margin (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    1 - Real.exp (-(24446/10000)*x^2) + x^3/1500 + x/2^34 ≤ x := by
  by_cases r1 : x ≤ 3/10
  · have t := Real.add_one_le_exp (-(24446/10000)*x^2)
    nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx]
  by_cases r2 : x ≤ 85/100
  · have base := weighted_survival_margin x hx h1
    have split : Real.exp (-(24446/10000)*x^2) =
        Real.exp (-(245/100)*x^2) * Real.exp ((54/10000)*x^2) := by
      rw [← Real.exp_add]; ring_nf
    have t := Real.add_one_le_exp ((54/10000)*x^2)
    have lo : 1 - x ≤ Real.exp (-(245/100)*x^2) := by linarith
    have om : 0 ≤ 1 - x := by linarith
    have prod : (1-x)*((54/10000)*x^2+1) ≤
        Real.exp (-(245/100)*x^2) * Real.exp ((54/10000)*x^2) :=
      mul_le_mul lo t (by positivity) (Real.exp_pos _).le
    rw [split]
    have r1 := lt_of_not_ge r1
    have poly : x^3/1500 + x/2^34 ≤ (1-x)*((54/10000)*x^2) := by
      nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx,
        mul_nonneg om (mul_nonneg hx hx), mul_nonneg (sub_nonneg.mpr r2) (mul_nonneg hx hx)]
    nlinarith
  · have r2 := lt_of_not_ge r2
    have split : Real.exp (-(24446/10000)*x^2) =
        Real.exp (-(24446/10000)*(81/100)) * Real.exp (-(24446/10000)*(x^2-81/100)) := by
      rw [← Real.exp_add]; ring_nf
    have t := Real.add_one_le_exp (-(24446/10000)*(x^2-81/100))
    have c0 : (135/1000 : ℝ) ≤ Real.exp (-(24446/10000)*(81/100)) := by
      have m : Real.exp (-2) ≤ Real.exp (-(24446/10000)*(81/100)) :=
        Real.exp_le_exp.mpr (by norm_num)
      linarith [exp_neg_two_gt]
    have pos : 0 ≤ -(24446/10000)*(x^2-81/100) + 1 := by nlinarith
    have prod : (135/1000)*(-(24446/10000)*(x^2-81/100) + 1) ≤
        Real.exp (-(24446/10000)*(81/100)) * Real.exp (-(24446/10000)*(x^2-81/100)) :=
      mul_le_mul c0 t pos (Real.exp_pos _).le
    rw [split]
    nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx]

end CommitGolfCandidate.YGate
