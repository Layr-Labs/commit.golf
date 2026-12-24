import CommitGolfCandidate.GradedReference.C2LCore.Numerics
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # C2-L standalone `Analytic`: from the exact certificates to the real tail bound

* `tail_bound`: for `0 ≤ x ≤ 1`, `1 - exp(-(41/18) x^2) ≤ (99/100) x`, using
  `1 - e^{-t} ≤ t` on `[0, 3/8]`, and on `[j/128, (j+1)/128]`, `j = 48..127`, the elementary
  inequality `e^{-t} ≥ (1 - t/128)^128` (Mathlib `Real.one_sub_div_pow_le_exp_neg`) together
  with the 80 kernel-checked integer certificates `interval_integer_certificate`.
* `tail_linear`: adding any `D x` with `0 ≤ D ≤ 2^-15` costs at most `D x`, giving `811033/819200`.
* `budget_bound`: C1 §6 replay expansion. For `1 ≤ q ≤ 2^120` and `N ≤ q + 2^32`,
  `(1 + 2^-108)(41/18 + 2^-16)(N/2^120)^2 ≤ (41/18) x^2 + residual · x` with `x = q/2^120`. -/
namespace GradedParent.C2

theorem one_sub_exp_neg_le (t : ℝ) : 1 - Real.exp (-t) ≤ t := by
  have := Real.add_one_le_exp (-t)
  linarith

theorem tail_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 3/8) :
    1 - Real.exp (-(113/49 * x^2)) ≤ 99/100 * x := by
  refine (one_sub_exp_neg_le _).trans ?_
  nlinarith

/-- The certificate with its base abstracted (avoids unary unfolding of large literals). -/
theorem interval_cert_opaque (j : ℕ) (lo : 48 ≤ j) (hi : j < 128) (Dn : ℕ) (hD : Dn = 49 * 128^3) :
    (12800 - 99*j) * Dn^128 ≤ 12800 * (Dn - 113*(j+1)^2)^128 := by
  subst hD
  exact interval_integer_certificate j lo hi

/-- Division form of a cross-multiplied certificate, with all large quantities as atoms. -/
theorem cert_div {E P j : ℝ} (Pp : 0 < P) (h : (12800 - 99 * j) * P ≤ 12800 * E) :
    1 - 99/100 * (j / 128) ≤ E / P := by
  rw [le_div_iff₀ Pp]
  linarith

theorem tail_finish {x t j Q : ℝ} (mono : Real.exp (-t) ≤ Real.exp (-(113/49 * x^2)))
    (lin : 1 - 99/100 * x ≤ 1 - 99/100 * (j / 128)) (elem : Q ≤ Real.exp (-t))
    (cert : 1 - 99/100 * (j / 128) ≤ Q) : 1 - Real.exp (-(113/49 * x^2)) ≤ 99/100 * x := by
  linarith

set_option maxRecDepth 8192 in
theorem tail_interval (j : ℕ) (lo : 48 ≤ j) (hi : j < 128) {x : ℝ}
    (hx0 : (j : ℝ) / 128 ≤ x) (hx1 : x ≤ ((j : ℝ) + 1) / 128) :
    1 - Real.exp (-(113/49 * x^2)) ≤ 99/100 * x := by
  -- small facts first (no large powers in context)
  have j0 : (0 : ℝ) ≤ j := by positivity
  have j1 : (j : ℝ) + 1 ≤ 128 := by
    have : j + 1 ≤ 128 := hi
    exact_mod_cast this
  have x0 : 0 ≤ x := le_trans (by positivity) hx0
  set t : ℝ := 113/49 * (((j : ℝ) + 1) / 128)^2 with ht
  have t128 : t ≤ (128 : ℕ) := by
    have sq : (((j : ℝ) + 1) / 128)^2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]
      nlinarith
    push_cast
    rw [ht]
    linarith
  have mono : Real.exp (-t) ≤ Real.exp (-(113/49 * x^2)) := by
    apply Real.exp_le_exp.mpr
    have : x^2 ≤ (((j : ℝ) + 1) / 128)^2 := pow_le_pow_left₀ x0 hx1 2
    rw [ht]; linarith
  have lin : 1 - 99/100 * x ≤ 1 - 99/100 * ((j : ℝ) / 128) := by linarith
  have elem : (1 - t / (128 : ℕ))^(128 : ℕ) ≤ Real.exp (-t) := Real.one_sub_div_pow_le_exp_neg t128
  -- the integer certificate, with the large base kept opaque
  have sNat : 99 * j ≤ 12800 := by omega
  have aNat : 113 * (j + 1)^2 ≤ 49 * 128^3 := by
    have h2 : (j + 1)^2 ≤ 128^2 := Nat.pow_le_pow_left hi 2
    calc 113 * (j + 1)^2 ≤ 113 * 128^2 := Nat.mul_le_mul_left _ h2
      _ ≤ 49 * 128^3 := by norm_num
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℕ, Dn = 49 * 128^3 := ⟨_, rfl⟩
  have cert := interval_cert_opaque j lo hi Dn hDn
  have aNat' : 113 * (j + 1)^2 ≤ Dn := by rw [hDn]; exact aNat
  have hDr : (Dn : ℝ) = 102760448 := by rw [hDn]; norm_num
  have castc : ((12800 - 99 * j : ℕ) : ℝ) * (Dn : ℝ)^128 ≤ 12800 * ((Dn - 113 * (j + 1)^2 : ℕ) : ℝ)^128 := by
    exact_mod_cast cert
  rw [Nat.cast_sub sNat, Nat.cast_sub aNat'] at castc
  push_cast at castc
  have Dpos : (0 : ℝ) < Dn := by rw [hDr]; norm_num
  have tEq : 1 - t / (128 : ℕ) = ((Dn : ℝ) - 113 * ((j : ℝ) + 1)^2) / Dn := by
    rw [ht, hDr]; push_cast; field_simp; ring
  rw [tEq, div_pow] at elem
  have Ppos : (0 : ℝ) < (Dn : ℝ)^128 := by positivity
  exact tail_finish mono lin elem (cert_div Ppos castc)

theorem tail_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 - Real.exp (-(113/49 * x^2)) ≤ 99/100 * x := by
  by_cases small : x ≤ 3/8
  · exact tail_small h0 small
  have small' : 3/8 < x := lt_of_not_ge small
  set j := min (⌊128 * x⌋₊) 127 with hj
  have fl0 : 0 ≤ 128 * x := by positivity
  have lo : 48 ≤ j := by
    rw [hj]
    apply le_min _ (by norm_num)
    apply Nat.le_floor
    push_cast; linarith only [small']
  have hi : j < 128 := by rw [hj]; omega
  apply tail_interval j lo hi
  · have : (j : ℝ) ≤ ⌊128 * x⌋₊ := by exact_mod_cast min_le_left _ _
    have := Nat.floor_le fl0
    linarith
  · by_cases cap : ⌊128 * x⌋₊ ≤ 127
    · rw [hj, min_eq_left cap]
      have := Nat.lt_floor_add_one (128 * x)
      linarith
    · rw [hj, min_eq_right (by omega)]
      push_cast; linarith

theorem tail_linear {x D : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hD0 : 0 ≤ D) (hD : D ≤ 1/2^15) :
    1 - Real.exp (-(113/49 * x^2 + D * x)) ≤ 811033/819200 * x := by
  have base := tail_bound h0 h1
  have split : Real.exp (-(113/49 * x^2 + D * x)) = Real.exp (-(113/49 * x^2)) * Real.exp (-(D * x)) := by
    rw [← Real.exp_add]; ring_nf
  have e1 : Real.exp (-(113/49 * x^2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have e0 : 0 ≤ Real.exp (-(113/49 * x^2)) := (Real.exp_pos _).le
  have lower : 1 - D * x ≤ Real.exp (-(D * x)) := by have := Real.add_one_le_exp (-(D * x)); linarith
  have prod : Real.exp (-(113/49 * x^2)) - D * x ≤ Real.exp (-(113/49 * x^2 + D * x)) := by
    rw [split]
    have Dx : 0 ≤ D * x := mul_nonneg hD0 h0
    nlinarith
  have share : (99/100 : ℝ) + 1/2^15 = 811033/819200 := by norm_num
  have Dx : D * x ≤ 1/2^15 * x := mul_le_mul_of_nonneg_right hD h0
  nlinarith

/-- Real form of the draft's `residual` (C1 constant `D`). -/
noncomputable def residualR : ℝ :=
  1 / 2^16 + (113/49 + 1 / 2^16) * (1 / 2^87 + 1 / 2^56) +
    (1 / 2^108) * (113/49 + 1 / 2^16) * (1 + (1 / 2^87 + 1 / 2^56))

theorem residualR_eq : residualR = ((residual : ℚ) : ℝ) := by
  simp only [residualR, residual, c, replayLinear]
  push_cast
  ring

theorem residualR_small : residualR ≤ 1 / 2^15 := by
  rw [residualR_eq]
  have := residual_small
  have h : ((residual : ℚ) : ℝ) < ((1 / 2^15 : ℚ) : ℝ) := by exact_mod_cast this
  push_cast at h
  exact h.le

theorem residualR_nonneg : 0 ≤ residualR := by unfold residualR; positivity

/-- C1 §6 replay expansion with the corrected allowance `R = 2^32`. -/
theorem budget_bound (q N : ℕ) (hq1 : 1 ≤ q) (hq2 : q ≤ 2^120) (hN : N ≤ q + 2^32) :
    (1 + 1/2^108) * ((113/49 + 1/2^16) * (N : ℝ)^2 / 2^240) ≤
      113/49 * ((q : ℝ) / 2^120)^2 + residualR * ((q : ℝ) / 2^120) := by
  set x : ℝ := (q : ℝ) / 2^120 with hx
  set y : ℝ := (N : ℝ) / 2^120 with hy
  have x1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]; exact_mod_cast hq2
  have xlo : 1 / 2^120 ≤ x := by
    rw [hx]; exact div_le_div_of_nonneg_right (by exact_mod_cast hq1) (by positivity)
  have x0 : 0 ≤ x := le_trans (by positivity) xlo
  have y0 : 0 ≤ y := by positivity
  have yx : y ≤ x + 1 / 2^88 := by
    have : (N : ℝ) ≤ q + 2^32 := by exact_mod_cast hN
    rw [hy, hx, show (1 : ℝ) / 2^88 = 2^32 / 2^120 by norm_num, ← add_div]
    exact div_le_div_of_nonneg_right this (by positivity)
  have ysq : y^2 ≤ x^2 + (1/2^87 + 1/2^56) * x := by
    have h1 : y^2 ≤ (x + 1/2^88)^2 := pow_le_pow_left₀ y0 yx 2
    have h2 : (1 : ℝ) / 2^176 ≤ 1/2^56 * x := by
      have : (1 : ℝ) / 2^176 = 1/2^56 * (1/2^120) := by norm_num
      rw [this]; exact mul_le_mul_of_nonneg_left xlo (by positivity)
    have h3 : (x + 1/2^88)^2 = x^2 + 1/2^87 * x + 1/2^176 := by ring
    calc y^2 ≤ (x + 1/2^88)^2 := h1
      _ = x^2 + 1/2^87 * x + 1/2^176 := h3
      _ ≤ x^2 + 1/2^87 * x + 1/2^56 * x := by linarith only [h2]
      _ = x^2 + (1/2^87 + 1/2^56) * x := by ring
  have NN : (N : ℝ)^2 / 2^240 = y^2 := by rw [hy, div_pow]; norm_num
  rw [show (113/49 + 1/2^16 : ℝ) * (N : ℝ)^2 / 2^240 = (113/49 + 1/2^16) * ((N : ℝ)^2 / 2^240) by ring, NN]
  set L : ℝ := 1/2^87 + 1/2^56 with hL
  have L0 : 0 ≤ L := by positivity
  have xx : x^2 ≤ x := by
    calc x^2 = x * x := sq x
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right x1 x0
      _ = x := one_mul x
  have cpos : (0 : ℝ) ≤ 113/49 + 1/2^16 := by positivity
  calc (1 + 1/2^108) * ((113/49 + 1/2^16) * y^2)
      ≤ (1 + 1/2^108) * ((113/49 + 1/2^16) * (x^2 + L * x)) := by gcongr
    _ = 113/49 * x^2 + (1/2^16 * x^2 + (113/49 + 1/2^16) * L * x +
          1/2^108 * (113/49 + 1/2^16) * (x^2 + L * x)) := by ring
    _ ≤ 113/49 * x^2 + (1/2^16 * x + (113/49 + 1/2^16) * L * x +
          1/2^108 * (113/49 + 1/2^16) * (x + L * x)) := by gcongr
    _ = 113/49 * x^2 + residualR * x := by rw [residualR, hL]; ring

/-- The tree-share coefficient from the cumulative-hazard budget. -/
theorem tree_tail (q N : ℕ) (hq1 : 1 ≤ q) (hq2 : q ≤ 2^120) (hN : N ≤ q + 2^32) :
    1 - Real.exp (-((1 + 1/2^108) * ((113/49 + 1/2^16) * (N : ℝ)^2 / 2^240))) ≤
      811033/819200 * ((q : ℝ) / 2^120) := by
  have b := budget_bound q N hq1 hq2 hN
  have x1 : (q : ℝ) / 2^120 ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hq2
  have x0 : 0 ≤ (q : ℝ) / 2^120 := by positivity
  have mono : Real.exp (-(113/49 * ((q : ℝ) / 2^120)^2 + residualR * ((q : ℝ) / 2^120))) ≤
      Real.exp (-((1 + 1/2^108) * ((113/49 + 1/2^16) * (N : ℝ)^2 / 2^240))) :=
    Real.exp_le_exp.mpr (by linarith)
  have tl := tail_linear x0 x1 residualR_nonneg residualR_small
  linarith

#print axioms tail_bound
#print axioms budget_bound
#print axioms tree_tail
end GradedParent.C2
