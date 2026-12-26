import CommitGolfCandidate.YGateMargin
import Mathlib.Data.Nat.Choose.Bounds

/-! Y-gate: refitted hazard, credit and cap, and the final margin.

* `hazardY B n c w = (320147(n+2)w + 258c + 1 + 2^9 B)/2^256` bounds every step.
* `creditY B n c = (320148(n+2)^2 + 260(c+1)^2 + 2^11 B (c+1))/2^257` pays for it
  (`hazard_le_lossY`); the chain constant moves from 320512 to 320148.
* `capY_margin`: with the late-mask threshold `B = ⌊Q/2^20⌋`,
  `1 - exp(-cap) + C(Q,3)/2^368 + 2α C(Q,2)/(B+1) ≤ q/2^120`, α = 2^1424/(2^1600-Q),
  for every `1 ≤ q < 2^120` and `Q ≤ q + 2^32`. -/

namespace CommitGolfCandidate.YGate

set_option exponentiation.threshold 2100
set_option maxHeartbeats 1000000

noncomputable def hazardY (B n c w : ℝ) : ℝ := (320147*(n+2)*w + 258*c + 1 + 2^9*B)/2^256

noncomputable def creditY (B n c : ℝ) : ℝ := (320148*(n+2)^2 + 260*(c+1)^2 + 2^11*B*(c+1))/2^257

noncomputable def incrementY (B n c w : ℝ) : ℝ := creditY B (n+w) (c+1) - creditY B n c

noncomputable def capY (B : ℝ) (Q : Nat) : ℝ := creditY B ((Q:ℝ)+9) ((Q:ℝ)+1)

theorem creditY_nonneg {B n c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) : 0 ≤ creditY B n c := by
  unfold creditY; positivity

theorem creditY_mono {B n m c e : ℝ} (hB : 0 ≤ B) (n0 : 0 ≤ n) (c0 : 0 ≤ c) (nm : n ≤ m) (ce : c ≤ e) :
    creditY B n c ≤ creditY B m e := by
  unfold creditY; gcongr

theorem incrementY_nonneg {B n c w : ℝ} (hB : 0 ≤ B) (hn : 0 ≤ n) (hc : 0 ≤ c) (hw : 0 ≤ w) :
    0 ≤ incrementY B n c w :=
  sub_nonneg.mpr (creditY_mono hB hn hc (by linarith) (by linarith))

theorem hazard_le_lossY {B n c w : ℝ} (hB : 0 ≤ B) (hn : 0 ≤ n) (hc : 0 ≤ c) (hw : 0 ≤ w)
    (Bmax : B ≤ 2^121) (nmax : n ≤ 2^121) (cmax : c ≤ 2^121) (wmax : w ≤ 9) :
    hazardY B n c w ≤ 1 - Real.exp (-incrementY B n c w) := by
  let delta := incrementY B n c w
  have nonneg : 0 ≤ delta := incrementY_nonneg hB hn hc hw
  have expand : delta = (320148*(2*(n+2)*w + w^2) + 260*(2*c+3) + 2^11*B)/2^257 := by
    simp only [delta, incrementY, creditY]; ring
  have upper : delta ≤ 1/2^20 := by
    have nw := mul_le_mul nmax wmax hw (by positivity : (0:ℝ) ≤ 2^121)
    have ww := mul_le_mul wmax wmax hw (by norm_num : (0:ℝ) ≤ 9)
    rw [expand]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [nw, ww, cmax, wmax, Bmax, hw]
  have headroom : hazardY B n c w * (1 + 1/2^20) ≤ delta := by
    rw [expand]
    unfold hazardY
    have t : 0 ≤ (n+2)*w := mul_nonneg (by linarith) hw
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg w]
  have h0 : 0 ≤ hazardY B n c w := by unfold hazardY; positivity
  have ratio : hazardY B n c w ≤ delta/(1+delta) :=
    (le_div_iff₀ (by linarith)).2 ((mul_le_mul_of_nonneg_left (by linarith : 1+delta ≤ 1+1/2^20) h0).trans headroom)
  have invExp : Real.exp (-delta) ≤ 1/(1+delta) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp delta])
  change hazardY B n c w ≤ 1 - Real.exp (-delta)
  calc
    _ ≤ delta/(1+delta) := ratio
    _ = 1-1/(1+delta) := by field_simp; ring
    _ ≤ _ := by linarith

/-- The starting value of the escape potential: f-triples plus u-pairs over `B+1`. -/
noncomputable def escapeY (B Q : Nat) : ℝ :=
  (Q.choose 3 : ℝ) / 2^368 + 2 * (2^1424 / (2^1600 - (Q:ℝ))) * (Q.choose 2 : ℝ) / ((B:ℝ) + 1)

theorem upair_bound (Q : Nat) (hQ : Q ≤ 2^1598) :
    2 * (2^1424 / (2^1600 - (Q:ℝ))) * (Q.choose 2 : ℝ) / (((Q / 2^20 : Nat) : ℝ) + 1) ≤ (Q:ℝ) / 2^155 := by
  have q0 : (0:ℝ) ≤ Q := by positivity
  have qs : (Q:ℝ) ≤ 2^1598 := by exact_mod_cast hQ
  have den : (2:ℝ)^1599 ≤ 2^1600 - Q := by nlinarith
  have alpha : 2^1424 / (2^1600 - (Q:ℝ)) ≤ 1/2^175 := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have choose2 : (Q.choose 2 : ℝ) ≤ (Q:ℝ)^2/2 := by
    have := Nat.choose_le_pow_div (α := ℝ) 2 Q
    simpa using this
  have Bq : (Q:ℝ) ≤ 2^20 * (((Q / 2^20 : Nat) : ℝ) + 1) := by
    have h : Q < (Q / 2^20 + 1) * 2^20 := by
      have := Nat.lt_div_mul_add (a := Q) (b := 2^20) (by norm_num); linarith
    have : (Q:ℝ) < (((Q / 2^20 : Nat) : ℝ) + 1) * 2^20 := by exact_mod_cast h
    linarith
  have Bpos : (0:ℝ) < ((Q / 2^20 : Nat) : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ Bpos (by positivity)]
  have a0 : 0 ≤ 2^1424 / (2^1600 - (Q:ℝ)) := div_nonneg (by positivity) (by linarith)
  calc 2 * (2^1424 / (2^1600 - (Q:ℝ))) * (Q.choose 2 : ℝ) * 2^155
      ≤ 2 * (1/2^175) * ((Q:ℝ)^2/2) * 2^155 := by gcongr
    _ = (Q:ℝ) * (Q / 2^20) := by ring
    _ ≤ (Q:ℝ) * (((Q / 2^20 : Nat) : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left _ q0
        rw [div_le_iff₀ (by positivity)]; linarith

theorem triple_bound (Q : Nat) : (Q.choose 3 : ℝ) / 2^368 ≤ (Q:ℝ)^3/6/2^368 := by
  have := Nat.choose_le_pow_div (α := ℝ) 3 Q
  gcongr
  simpa [Nat.factorial] using this

theorem capY_margin (q Q : Nat) (hq : 1 ≤ q) (small : q < 2^120) (replay : Q ≤ q + 2^32) :
    1 - Real.exp (-capY ((Q / 2^20 : Nat) : ℝ) Q) + escapeY (Q / 2^20) Q ≤ (q:ℝ)/2^120 := by
  have qlo : (1:ℝ) ≤ q := by exact_mod_cast hq
  have qhi : (q:ℝ) ≤ 2^120 := by exact_mod_cast small.le
  have Qhi : (Q:ℝ) ≤ q + 2^32 := by exact_mod_cast replay
  have Q0 : (0:ℝ) ≤ Q := by positivity
  have QB : (((Q / 2^20 : Nat) : ℝ)) * 2^20 ≤ Q := by
    have := Nat.div_mul_le_self Q (2^20); exact_mod_cast this
  have B0 : (0:ℝ) ≤ ((Q / 2^20 : Nat) : ℝ) := by positivity
  have up := upair_bound Q (by omega)
  have tr := triple_bound Q
  have capPos : 0 ≤ capY ((Q / 2^20 : Nat) : ℝ) Q := creditY_nonneg B0 (by positivity)
  unfold escapeY
  by_cases low : q ≤ 2^50
  · have qs : (q:ℝ) ≤ 2^50 := by exact_mod_cast low
    have Qs : (Q:ℝ) ≤ 2^51 := by linarith
    have Bs : ((Q / 2^20 : Nat) : ℝ) ≤ 2^31 := by nlinarith
    have capLe : capY ((Q / 2^20 : Nat) : ℝ) Q ≤ 1/2^130 := by
      have m := creditY_mono (B := ((Q / 2^20 : Nat) : ℝ)) (n := (Q:ℝ)+9) (m := 2^51+9)
        (c := (Q:ℝ)+1) (e := 2^51+1) B0 (by positivity) (by positivity) (by linarith) (by linarith)
      have m2 : creditY ((Q / 2^20 : Nat) : ℝ) (2^51+9) (2^51+1) ≤ creditY (2^31) (2^51+9) (2^51+1) := by
        unfold creditY; gcongr
      have v : creditY (2^31) (2^51+9) (2^51+1) ≤ 1/2^130 := by norm_num [creditY]
      exact m.trans (m2.trans v)
    have ex := Real.add_one_le_exp (-capY ((Q / 2^20 : Nat) : ℝ) Q)
    have t3 : (Q:ℝ)^3/6/2^368 ≤ 1/2^200 := by
      have : (Q:ℝ)^3 ≤ (2^51)^3 := by gcongr
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have u2 : (Q:ℝ)/2^155 ≤ q/2^155 + 1/2^123 := by
      have : (Q:ℝ)/2^155 ≤ (q + 2^32)/2^155 := by gcongr
      have e : ((q:ℝ) + 2^32)/2^155 = q/2^155 + 1/2^123 := by ring
      linarith
    have one_sub : 1 - Real.exp (-capY ((Q / 2^20 : Nat) : ℝ) Q) ≤ 1/2^130 := by linarith
    have hfin : (1:ℝ)/2^130 + 1/2^200 + (q/2^155 + 1/2^123) ≤ q/2^120 := by linarith
    linarith [up, tr, t3, u2]
  · push_neg at low
    have qbig : (2:ℝ)^50 < q := by exact_mod_cast low
    let x : ℝ := (q:ℝ)/2^120
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      show (q:ℝ)/2^120 ≤ 1; rw [div_le_one (by positivity)]; exact qhi
    have qx : (q:ℝ) = x * 2^120 := by simp only [x]; field_simp
    have Q11 : (Q:ℝ) + 11 ≤ q * (1 + 1/2^17) := by nlinarith
    have capLe : capY ((Q / 2^20 : Nat) : ℝ) Q ≤ (24446/10000) * x^2 := by
      unfold capY creditY
      have Bq : ((Q / 2^20 : Nat) : ℝ) ≤ q * (1 + 1/2^17) / 2^20 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have s1 := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ (Q:ℝ)+9+2) (by linarith : (Q:ℝ)+9+2 ≤ q*(1+1/2^17))
      have s2 := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ (Q:ℝ)+1+1) (by linarith : (Q:ℝ)+1+1 ≤ q*(1+1/2^17))
      have s3 := mul_le_mul Bq (by linarith : (Q:ℝ)+1+1 ≤ q*(1+1/2^17)) (by positivity) (by positivity)
      rw [qx] at s1 s2 s3
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg x]
    have ex := Real.exp_le_exp.mpr (neg_le_neg capLe)
    have t3 : (Q:ℝ)^3/6/2^368 ≤ x^3/1500 := by
      have c := pow_le_pow_left₀ (by positivity) (by linarith : (Q:ℝ) ≤ q * (1 + 1/2^17)) 3
      rw [qx] at c
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_nonneg hx0 3]
    have u2 : (Q:ℝ)/2^155 ≤ x/2^34 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have m := y_real_margin x hx0 hx1
    have neg : -(24446/10000)*x^2 = -((24446/10000)*x^2) := by ring
    rw [neg] at m
    show _ ≤ x
    linarith
end CommitGolfCandidate.YGate
