import CommitGolfCandidate.S3LeafBinding

/-!
# Graft: the two-permutation leaf hash under the graded tree, sharp collision bound

The S3 leaf game (`S3LeafGame.lean`) relaxes its unary term to `q / 2^127`. At the stage-3 sizes the
unrelaxed union bound is `(Q (Q-1)/2 (2^1345 + 2^897) + q 2^896) / (2^1600 - Q)`, so the unary term is
`q / 2^704`. This file keeps it (`q / 2^700`) at the price of a factor 4 on the birthday term, and
drops the `q ≤ 2^120` side condition in favour of `q + 2 extra ≤ 2^128`, which is what the graded
tree's replay budget (`q + 2^32` calls) needs.
-/

set_option exponentiation.threshold 2100

namespace CommitGolfCandidate.Permutation

theorem graft_union_core (a b Q q : ℝ) (hb : 0 ≤ b) (ha : 1 ≤ a) (hab : 2 ^ 445 * b ≤ a)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2 ^ 128) (hq0 : 0 ≤ q) :
    (Q * (Q - 1) / 2 * (2 * a + 2 * b) + q * b) / (a * 2 ^ 256 - Q) ≤
      4 * Q ^ 2 / 2 ^ 256 + q / 2 ^ 700 := by
  have hba : b ≤ a := by nlinarith
  have hD : a * 2 ^ 255 ≤ a * 2 ^ 256 - Q := by nlinarith
  have hDpos : 0 < a * 2 ^ 256 - Q := lt_of_lt_of_le (by positivity) hD
  have hR : 0 ≤ 4 * Q ^ 2 / 2 ^ 256 + q / 2 ^ 700 := by positivity
  rw [div_le_iff₀ hDpos]
  have h1 := mul_le_mul_of_nonneg_left hD hR
  have h2 : (4 * Q ^ 2 / 2 ^ 256 + q / 2 ^ 700) * (a * 2 ^ 255) =
      2 * Q ^ 2 * a + q * a / 2 ^ 445 := by
    field_simp
    ring
  have h3 : Q * (Q - 1) / 2 * (2 * a + 2 * b) ≤ Q ^ 2 * (a + b) := by
    nlinarith [mul_nonneg hQ0 (add_nonneg (le_trans zero_le_one ha) hb)]
  have h4 : Q ^ 2 * (a + b) ≤ 2 * Q ^ 2 * a := by
    nlinarith [mul_nonneg (sq_nonneg Q) (sub_nonneg.2 hba)]
  have h5 : q * b ≤ q * a / 2 ^ 445 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hab hq0]
  linarith

theorem graft_union_bound_le (q e : ℕ) (hsmall : q + 2 * e ≤ 2 ^ 128) :
    (((q + 2 * e : ℕ) : ℝ) * (((q + 2 * e : ℕ) : ℝ) - 1) / 2 *
        ((2 ^ 1345 + 2 ^ 897 : ℕ) : ℝ) + (q : ℝ) * ((2 ^ 896 : ℕ) : ℝ)) /
      ((Fintype.card S3State : ℝ) - ((q + 2 * e : ℕ) : ℝ)) ≤
      4 * ((q : ℝ) + 2 * e) ^ 2 / 2 ^ 256 + (q : ℝ) / 2 ^ 700 := by
  have hcore := graft_union_core ((2 : ℝ) ^ 1344) ((2 : ℝ) ^ 896) ((q + 2 * e : ℕ) : ℝ) (q : ℝ)
    (by positivity) (one_le_pow₀ (by norm_num)) (by norm_num) (Nat.cast_nonneg _)
    (by exact_mod_cast hsmall) (Nat.cast_nonneg _)
  have hN : (Fintype.card S3State : ℝ) = (2 : ℝ) ^ 1344 * 2 ^ 256 := by
    rw [s3_card_state, ← pow_add]
    norm_num
  have hk : ((2 ^ 1345 + 2 ^ 897 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ 1344 + 2 * 2 ^ 896 := by
    push_cast
    ring
  have hu : ((2 ^ 896 : ℕ) : ℝ) = (2 : ℝ) ^ 896 := by push_cast; ring
  rw [hN, hk, hu]
  have hcast : ((q + 2 * e : ℕ) : ℝ) = (q : ℝ) + 2 * e := by push_cast; ring
  rw [hcast] at hcore ⊢
  exact hcore

/-- Sharp form of `s3_collision_prob_le`: unary term `q / 2^700`, no `q ≤ 2^120` condition. -/
theorem graft_collision_prob_le {ι : Type} (inp : ι → S3LeafInput) (A : Strat S3State (List ι))
    (q extra : ℕ) (hA : A.QB q) (hsmall : q + 2 * extra ≤ 2 ^ 128) :
    (A.bind fun items => s3EvalList inp (items.take extra)).prob PState.init
        (fun out _ => S3Collides inp out) ≤
      4 * ((q : ℝ) + 2 * extra) ^ 2 / 2 ^ 256 + (q : ℝ) / 2 ^ 700 := by
  have hQ : q + 2 * extra < Fintype.card S3State := by
    rw [s3_card_state]
    exact lt_of_le_of_lt hsmall (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have h := s3PinCall.probe_collision_bound inp (2 ^ 1344) (2 ^ 896) (2 ^ 1344) (2 ^ 896)
    (2 ^ 1345 + 2 ^ 897) q extra hQ s3_trunc_fiber s3_chop_fiber s3_pin_fiber s3_second_inputs
    (by norm_num) (by norm_num) A hA
  simp only [s3EvalList_eq_probe]
  exact h.trans (graft_union_bound_le q extra hsmall)

end CommitGolfCandidate.Permutation

namespace CommitGolfCandidate

open CommitGolf OracleComp OracleSpec
open CommitGolfCandidate.Permutation

/-- **Leaf binding, sharp form.** Fixed compression function, uniform permutation, inverse queries
allowed in the first stage; the first stage may use up to `2^128 - 2 extra` public queries. -/
theorem graft_leaf_collision_bound (compression : Compression)
    (first : OracleComp World (Option (List (BitVec 256 × Entry)))) (budget extra : Nat)
    (bounded : PublicQueryBound first budget) (small : budget + 2 * extra ≤ 2 ^ 128) :
    prEvent (LeafCollision <$> (($ᵗ Perm) >>= fun permutation =>
        fixedOracleRun ⟨compression, permutation⟩ (s3LeafSearch first extra))) ≤
      ENNReal.ofReal (4 * ((budget : ℝ) + 2 * extra) ^ 2 / 2 ^ 256 + (budget : ℝ) / 2 ^ 700) := by
  rw [perm_sampling_prob]
  apply ENNReal.ofReal_le_ofReal
  let adversary : Strat S3State (List (BitVec 256 × Entry)) :=
    (toStrat compression first).bind fun outcome => Strat.done (outcome.getD [])
  have adversaryBound : adversary.QB budget :=
    (Strat.QB.bind (to_strat_QB compression bounded)
      fun outcome => Strat.QB.done (outcome.getD []) 0).mono (by omega)
  have search : toStrat compression (s3LeafSearch first extra) =
      adversary.bind fun items => s3EvalList s3Input (items.take extra) := by
    unfold s3LeafSearch
    refine (to_strat_bind compression first _).trans ?_
    refine Eq.trans ?_ (Strat.bind_assoc (toStrat compression first)
      (fun outcome => Strat.done (outcome.getD []))
      (fun items => s3EvalList s3Input (items.take extra))).symm
    refine congrArg (Strat.bind (toStrat compression first)) (funext fun outcome => ?_)
    cases outcome with
    | none =>
      have empty : s3EvalList s3Input (List.take extra ([] : List (BitVec 256 × Entry))) =
          Strat.done [] := by rw [List.take_nil]; rfl
      exact empty.symm
    | some items => exact to_strat_probe_leaves compression (items.take extra)
  rw [search]
  refine le_trans ?_ (graft_collision_prob_le s3Input adversary budget extra adversaryBound small)
  refine Strat.exp_mono (fun replies _ => ind_mono ?_) _ _
  rintro ⟨a, ha, b, hb, hne, heq⟩
  exact ⟨a, ha, b, hb, s3_input_ne hne, heq⟩

/-- The leaf charge of the graft at `T` recorded calls (adversary plus replay), with the two
witness leaves replayed once more (`extra = 2`). -/
noncomputable def graftLeafCharge (T : ℝ) : ℝ := 4 * (T + 4) ^ 2 / 2 ^ 256 + T / 2 ^ 700

/-- **Binding margin.** With the replay overhead `2^32` of the graded tree's reduction, the
two-permutation leaf costs at most the `1/256` leaf share of `q / 2^120` that `C18.replay_budget`
already reserves next to the tree share `811033/819200`. -/
theorem graft_real_budget (q : ℝ) (h : 1 ≤ q) (m : q ≤ 2 ^ 120) :
    graftLeafCharge (q + 2 ^ 32) ≤ 1 / 256 * (q / 2 ^ 120) := by
  have hq : 0 ≤ q := by linarith
  have b : (q + 2 ^ 32 + 4) ^ 2 ≤ 2 ^ 122 * q := by
    nlinarith [mul_le_mul_of_nonneg_right m hq]
  unfold graftLeafCharge
  linarith only [hq, h, b]

/-- The same margin with room to spare: the leaf uses at most `1/4096` of `q / 2^120`
(the old compression leaf needed `1/256`). -/
theorem graft_real_budget_4096 (q : ℝ) (h : 1 ≤ q) (m : q ≤ 2 ^ 120) :
    graftLeafCharge (q + 2 ^ 32) ≤ 1 / 4096 * (q / 2 ^ 120) := by
  have hq : 0 ≤ q := by linarith
  have b : (q + 2 ^ 32 + 4) ^ 2 ≤ (2 ^ 120 + 2 ^ 34) * q := by
    nlinarith [mul_le_mul_of_nonneg_right m hq]
  unfold graftLeafCharge
  linarith only [hq, h, b]

end CommitGolfCandidate
