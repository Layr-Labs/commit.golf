import CommitGolfCandidate.Stage3cSurvival

set_option Elab.async false

/-! Finite shifted survival arithmetic with a full 32-bit verifier replay at density `225 * 2^230`. -/
namespace CommitGolfCandidate.Chained.Reserve
open CommitGolfCandidate

set_option exponentiation.threshold 2100
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

noncomputable def exponent (m : ℝ) : ℝ := m^2/(2*(225*(2:ℝ)^230-16*m))

theorem exponent_le (q m hi : ℝ) (hq : q ≤ hi*2^120)
    (hm : m ≤ q+2^33) (m0 : 0 ≤ m) (q0 : 0 ≤ q)
    (hlo : 1/4 ≤ hi) (hhi : hi ≤ 2) :
    exponent m ≤ (512/225)*hi^2*(1001/1000) := by
  have mUp : m ≤ hi*2^120+2^33 := by linarith
  have mSmall : m ≤ 2^122 := by nlinarith
  have gap : 225*(2:ℝ)^230*(1-1/2^111) ≤ 225*(2:ℝ)^230-16*m := by nlinarith
  have gapPos : (0:ℝ) < 225*(2:ℝ)^230-16*m := by
    have far : (0:ℝ) < 225*(2:ℝ)^230-16*2^122 := by norm_num
    linarith
  unfold exponent
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*(225*(2:ℝ)^230-16*m))]
  have sq : m^2 ≤ (hi*2^120+2^33)^2 := by nlinarith
  have expand : (hi*2^120+2^33)^2 ≤ hi^2*2^240*(1+1/2^80) := by nlinarith
  have hi2 : 0 ≤ hi^2 := sq_nonneg hi
  have key : hi^2*2^240*(1+1/2^80) ≤
      hi^2*(1001/1000)*(2^240*(1-1/2^111)) := by
    have c : (1:ℝ)+1/2^80 ≤ (1001/1000)*(1-1/2^111) := by norm_num
    nlinarith
  have scaled := mul_le_mul_of_nonneg_left gap (by positivity : (0:ℝ) ≤ 2*(512/225)*hi^2*(1001/1000))
  have eq : 2*(512/225)*hi^2*(1001/1000)*(225*(2:ℝ)^230*(1-1/2^111)) =
      hi^2*(1001/1000)*(2^240*(1-1/2^111)) := by ring
  nlinarith

theorem small_budget (q m lo : ℝ) (q1 : 1 ≤ q) (hq : q ≤ lo*2^120)
    (hm : m ≤ q+2^33) (m0 : 0 ≤ m) (lo1 : lo ≤ 1)
    (room : (lo+1/2^50)*2^240 ≤ 1003/512*(225*(2:ℝ)^230)*(1-1/2^111)) :
    1-Real.exp (-exponent m) ≤ (1003/1024)*(q/2^120) := by
  have q0 : 0 ≤ q := by linarith
  have mSmall : m ≤ 2^121 := by nlinarith
  have gap : 225*(2:ℝ)^230*(1-1/2^111) ≤ 225*(2:ℝ)^230-16*m := by nlinarith
  have gapPos : (0:ℝ) < 225*(2:ℝ)^230-16*m := by
    have far : (0:ℝ) < 225*(2:ℝ)^230-16*2^121 := by norm_num
    linarith
  have lin : 1-Real.exp (-exponent m) ≤ exponent m := by
    linarith [Real.add_one_le_exp (-exponent m)]
  refine lin.trans ?_
  unfold exponent
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*(225*(2:ℝ)^230-16*m))]
  have m2 : m*m ≤ (q+2^33)*(q+2^33) := mul_self_le_mul_self m0 hm
  have qq : q*q ≤ q*(lo*2^120) := mul_le_mul_of_nonneg_left hq q0
  have lin2 : 2*2^33*q+2^66 ≤ q*2^67 := by nlinarith
  have sq : m^2 ≤ q*(lo*2^120+2^67) := by nlinarith
  have inner : lo*2^120+2^67 ≤ 1003/512*(225*(2:ℝ)^230-16*m)/2^120 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have scaled := mul_le_mul_of_nonneg_left inner q0
  have eq : 1003/1024*(q/2^120)*(2*(225*(2:ℝ)^230-16*m)) =
      q*(1003/512*(225*(2:ℝ)^230-16*m)/2^120) := by ring
  linarith

theorem survival_margin (q : Nat) (positive : 1 ≤ q) (small : (q:ℝ) ≤ (33/32)*2^120) :
    1-Real.exp (-exponent ((q+2^32+1 : Nat) : ℝ)) ≤ (1003/1024)*((q:ℝ)/2^120) := by
  let m : ℝ := ((q+2^32+1 : Nat) : ℝ)
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast positive
  have qs : (q:ℝ) ≤ (33/32)*2^120 := small
  have mR : m ≤ (q:ℝ)+2^33 := by dsimp [m]; push_cast; linarith
  have m0 : 0 ≤ m := by positivity
  have piece : ∀ lo hi u : ℝ, lo*2^120 ≤ q → (q:ℝ) ≤ hi*2^120 →
      1/4 ≤ hi → hi ≤ 2 → (512/225)*hi^2*(1001/1000) ≤ u → u ≤ ((64:Nat):ℝ) →
      1-(1-u/((64:Nat):ℝ))^64 ≤ (1003/1024)*lo →
      1-Real.exp (-exponent m) ≤ (1003/1024)*((q:ℝ)/2^120) := by
    intro lo hi u hl hh h4 h1 hu hu64 check
    exact interval_step _ _ _ lo u 64
      ((exponent_le _ _ _ hh mR m0 (by linarith) h4 h1).trans hu) hu64 (by norm_num)
      (by rw [le_div_iff₀ (by positivity)]; linarith) (by norm_num) check
  by_cases h0 : (q:ℝ) ≤ (42/100)*2^120
  · exact small_budget _ _ (42/100) q1 h0 mR m0 (by norm_num) (by norm_num)
  by_cases h1 : (q:ℝ) ≤ (23/50)*2^120
  · exact piece (21/50) (23/50) (241/500) (by linarith) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h1 := le_of_lt (not_le.mp h1)
  by_cases h2 : (q:ℝ) ≤ (1/2)*2^120
  · exact piece (23/50) (1/2) (1139/2000) (by linarith) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h2 := le_of_lt (not_le.mp h2)
  by_cases h3 : (q:ℝ) ≤ (27/50)*2^120
  · exact piece (1/2) (27/50) (6643/10000) (by linarith) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h3 := le_of_lt (not_le.mp h3)
  by_cases h4 : (q:ℝ) ≤ (57/100)*2^120
  · exact piece (27/50) (57/100) (7401/10000) (by linarith) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h4 := le_of_lt (not_le.mp h4)
  by_cases h5 : (q:ℝ) ≤ (59/100)*2^120
  · exact piece (57/100) (59/100) (793/1000) (by linarith) h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h5 := le_of_lt (not_le.mp h5)
  by_cases h6 : (q:ℝ) ≤ (61/100)*2^120
  · exact piece (59/100) (61/100) (2119/2500) (by linarith) h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h6 := le_of_lt (not_le.mp h6)
  by_cases split1 : (q:ℝ) ≤ (31/50)*2^120
  · exact piece (61/100) (31/50) (2189/2500) (by linarith) split1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace split1 := le_of_lt (not_le.mp split1)
  by_cases h7 : (q:ℝ) ≤ (63/100)*2^120
  · exact piece (31/50) (63/100) (9041/10000) (by linarith) h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h7 := le_of_lt (not_le.mp h7)
  by_cases h8 : (q:ℝ) ≤ (16/25)*2^120
  · exact piece (63/100) (16/25) (933/1000) (by linarith) h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h8 := le_of_lt (not_le.mp h8)
  by_cases h9 : (q:ℝ) ≤ (13/20)*2^120
  · exact piece (16/25) (13/20) (1203/1250) (by linarith) h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h9 := le_of_lt (not_le.mp h9)
  by_cases h10 : (q:ℝ) ≤ (33/50)*2^120
  · exact piece (13/20) (33/50) (9923/10000) (by linarith) h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h10 := le_of_lt (not_le.mp h10)
  by_cases h11 : (q:ℝ) ≤ (67/100)*2^120
  · exact piece (33/50) (67/100) (5113/5000) (by linarith) h11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h11 := le_of_lt (not_le.mp h11)
  by_cases h12 : (q:ℝ) ≤ (17/25)*2^120
  · exact piece (67/100) (17/25) (10533/10000) (by linarith) h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h12 := le_of_lt (not_le.mp h12)
  by_cases h13 : (q:ℝ) ≤ (69/100)*2^120
  · exact piece (17/25) (69/100) (2169/2000) (by linarith) h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h13 := le_of_lt (not_le.mp h13)
  by_cases h14 : (q:ℝ) ≤ (7/10)*2^120
  · exact piece (69/100) (7/10) (5581/5000) (by linarith) h14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h14 := le_of_lt (not_le.mp h14)
  by_cases split2 : (q:ℝ) ≤ (141/200)*2^120
  · exact piece (7/10) (141/200) (56607/50000) (by linarith) split2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace split2 := le_of_lt (not_le.mp split2)
  by_cases h15 : (q:ℝ) ≤ (71/100)*2^120
  · exact piece (141/200) (71/100) (11483/10000) (by linarith) h15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h15 := le_of_lt (not_le.mp h15)
  by_cases split3 : (q:ℝ) ≤ (143/200)*2^120
  · exact piece (71/100) (143/200) (116449/100000) (by linarith) split3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace split3 := le_of_lt (not_le.mp split3)
  by_cases h16 : (q:ℝ) ≤ (18/25)*2^120
  · exact piece (143/200) (18/25) (11809/10000) (by linarith) h16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h16 := le_of_lt (not_le.mp h16)
  by_cases split4 : (q:ℝ) ≤ (29/40)*2^120
  · exact piece (18/25) (29/40) (119729/100000) (by linarith) split4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace split4 := le_of_lt (not_le.mp split4)
  by_cases h17 : (q:ℝ) ≤ (73/100)*2^120
  · exact piece (29/40) (73/100) (12139/10000) (by linarith) h17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h17 := le_of_lt (not_le.mp h17)
  by_cases split5 : (q:ℝ) ≤ (147/200)*2^120
  · exact piece (73/100) (147/200) (24611/20000) (by linarith) split5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace split5 := le_of_lt (not_le.mp split5)
  by_cases h18 : (q:ℝ) ≤ (37/50)*2^120
  · exact piece (147/200) (37/50) (6237/5000) (by linarith) h18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h18 := le_of_lt (not_le.mp h18)
  by_cases split6 : (q:ℝ) ≤ (149/200)*2^120
  · exact piece (37/50) (149/200) (63213/50000) (by linarith) split6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace split6 := le_of_lt (not_le.mp split6)
  by_cases h19 : (q:ℝ) ≤ (3/4)*2^120
  · exact piece (149/200) (3/4) (12813/10000) (by linarith) h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h19 := le_of_lt (not_le.mp h19)
  by_cases split7 : (q:ℝ) ≤ (151/200)*2^120
  · exact piece (3/4) (151/200) (129843/100000) (by linarith) split7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace split7 := le_of_lt (not_le.mp split7)
  by_cases h20 : (q:ℝ) ≤ (19/25)*2^120
  · exact piece (151/200) (19/25) (13157/10000) (by linarith) h20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h20 := le_of_lt (not_le.mp h20)
  by_cases split8 : (q:ℝ) ≤ (153/200)*2^120
  · exact piece (19/25) (153/200) (26661/20000) (by linarith) split8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace split8 := le_of_lt (not_le.mp split8)
  by_cases h21 : (q:ℝ) ≤ (77/100)*2^120
  · exact piece (153/200) (77/100) (6753/5000) (by linarith) h21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h21 := le_of_lt (not_le.mp h21)
  by_cases h22 : (q:ℝ) ≤ (39/50)*2^120
  · exact piece (77/100) (39/50) (13859/10000) (by linarith) h22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h22 := le_of_lt (not_le.mp h22)
  by_cases h23 : (q:ℝ) ≤ (79/100)*2^120
  · exact piece (39/50) (79/100) (1777/1250) (by linarith) h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h23 := le_of_lt (not_le.mp h23)
  by_cases h24 : (q:ℝ) ≤ (4/5)*2^120
  · exact piece (79/100) (4/5) (14579/10000) (by linarith) h24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h24 := le_of_lt (not_le.mp h24)
  by_cases h25 : (q:ℝ) ≤ (81/100)*2^120
  · exact piece (4/5) (81/100) (2989/2000) (by linarith) h25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h25 := le_of_lt (not_le.mp h25)
  by_cases split9 : (q:ℝ) ≤ (41/50)*2^120
  · exact piece (81/100) (41/50) (76581/50000) (by linarith) split9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace split9 := le_of_lt (not_le.mp split9)
  by_cases h26 : (q:ℝ) ≤ (83/100)*2^120
  · exact piece (41/50) (83/100) (3923/2500) (by linarith) h26 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h26 := le_of_lt (not_le.mp h26)
  by_cases h27 : (q:ℝ) ≤ (17/20)*2^120
  · exact piece (83/100) (17/20) (8229/5000) (by linarith) h27 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h27 := le_of_lt (not_le.mp h27)
  by_cases split10 : (q:ℝ) ≤ (173/200)*2^120
  · exact piece (17/20) (173/200) (85217/50000) (by linarith) split10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace split10 := le_of_lt (not_le.mp split10)
  by_cases h28 : (q:ℝ) ≤ (22/25)*2^120
  · exact piece (173/200) (22/25) (441/250) (by linarith) h28 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h28 := le_of_lt (not_le.mp h28)
  by_cases h29 : (q:ℝ) ≤ (23/25)*2^120
  · exact piece (22/25) (23/25) (241/125) (by linarith) h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h29 := le_of_lt (not_le.mp h29)
  by_cases h30 : (q:ℝ) ≤ (24/25)*2^120
  · exact piece (23/25) (24/25) (20993/10000) (by linarith) h30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h30 := le_of_lt (not_le.mp h30)
  by_cases h31 : (q:ℝ) ≤ (1/1)*2^120
  · exact piece (24/25) (1/1) (22779/10000) (by linarith) h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  replace h31 := le_of_lt (not_le.mp h31)
  exact piece (1/1) (33/32) (969/400) (by linarith) qs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem graph_margin (q : Nat) (positive : 1 ≤ q) (small : (q:ℝ) ≤ (33/32)*2^120) :
    (((q+2^32 : Nat) : ℝ)*((q+2^32 : Nat) : ℝ))/2^248 ≤ (5/1024)*((q:ℝ)/2^120) := by
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast positive
  have q0 : (0:ℝ) ≤ q := by positivity
  have qq := mul_le_mul_of_nonneg_left small q0
  have linear : 2*2^32*(q:ℝ)+2^64 ≤ q*2^66 := by nlinarith
  push_cast
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^248)]
  nlinarith

theorem joint_margin (q : Nat) (positive : 1 ≤ q) (small : (q:ℝ) ≤ (33/32)*2^120) :
    (1-Real.exp (-exponent ((q+2^32+1 : Nat) : ℝ)))+
      (((q+2^32 : Nat) : ℝ)*((q+2^32 : Nat) : ℝ))/2^248 ≤
      (63/64)*((q:ℝ)/2^120) := by
  have a := survival_margin q positive small
  have b := graph_margin q positive small
  linarith

end CommitGolfCandidate.Chained.Reserve
