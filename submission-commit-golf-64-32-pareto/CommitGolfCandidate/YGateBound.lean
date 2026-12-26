import CommitGolfCandidate.YGateSteps
import CommitGolfCandidate.YGateMoment
import CommitGolfCandidate.ReconstructedBindingSurvival

/-! Y-gate: composition. The escape wrapper `Esc ∨ GoodY` runs through 0xplemonade's
`adaptive_exponential` with the refit credit `creditY` (A = 320148, `260(c+1)^2`, late-mask
term `2^11·B(c+1)`), the escape event is charged by the first-moment bound, and the sum fits
`q/2^120` for the Q-dependent u-pair threshold `B = ⌊Q/2^20⌋`. -/

namespace CommitGolfCandidate.YGate
open CommitGolf OracleComp OracleSpec CommitGolfCandidate.JointOracle241
open CommitGolfCandidate.Permutation CommitGolfCandidate.Reconstruction.Binding
set_option exponentiation.threshold 2100
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

noncomputable section

theorem empty_goodY : GoodY State.empty := by
  have no {seed : Reconstruction.Binding.Seed} {v : Reconstruction.Binding.Digest} : finish (table State.empty) seed ≠ some v := by
    intro run
    obtain ⟨k,_,read⟩ := Option.bind_eq_some_iff.1 run
    change none = some v at read
    cases read
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b v h _; change none = some v at h; cases h
  · rintro ⟨_,_,_,_,_,_,l,_,_⟩; exact no l
  · intro x x' y y' h; change none = some y at h; cases h
  · intro e he; cases he
  · intro e he; cases he

/-- The escape wrapper: once an escape event has happened the run is billed elsewhere. -/
def goodE (B : Nat) (s : State) : Prop := Esc B s ∨ GoodY s

open Classical in
def creditE (B Q : Nat) (s : State) : ℝ :=
  if Esc B s then capY (B:ℝ) Q else creditY (B:ℝ) (used s) s.count

theorem creditE_nonneg (B Q : Nat) (s : State) : 0 ≤ creditE B Q s := by
  unfold creditE capY
  split_ifs
  · exact creditY_nonneg (by positivity) (by positivity)
  · exact creditY_nonneg (by positivity) (by positivity)

theorem query_chargeY (B Q : Nat) (small : Q ≤ 2^121) (hB : B ≤ 2^121)
    (query : PublicSpec.Domain) (s : State) (room : s.count < Q) (good : goodE B s) :
    ∃ (reject : PublicSpec.Range query × State → Prop) (delta : ℝ),
      0 ≤ delta ∧ creditE B Q s + delta ≤ capY (B:ℝ) Q ∧
      Pr{let r ← handler (.inr query) s}[reject r] ≤ 1-ENNReal.ofReal (Real.exp (-delta)) ∧
      ∀ r ∈ support (handler (.inr query) s), ¬ reject r → goodE B r.2 ∧
        creditE B Q s + delta ≤ creditE B Q r.2 := by
  classical
  by_cases esc : Esc B s
  · refine ⟨fun _ => False, 0, le_rfl, ?_, by simp, ?_⟩
    · unfold creditE; rw [if_pos esc]; simp
    · intro r hr _
      have grow := (handler_stores (.inr query) s r hr).1
      have e2 := esc_mono grow esc
      refine ⟨Or.inl e2, ?_⟩
      unfold creditE; rw [if_pos esc, if_pos e2]; simp
  · have gY : GoodY s := good.resolve_left esc
    let st := query_stepY B query s gY esc (by omega)
    have bu := used_leY s gY
    have bw := st.bound
    have d0 := incrementY_nonneg (B := (B:ℝ)) (n := (used s : ℝ)) (c := (s.count : ℝ)) (w := (st.w : ℝ))
      (by positivity) (by positivity) (by positivity) (by positivity)
    have ce : creditE B Q s = creditY (B:ℝ) (used s) s.count := by unfold creditE; rw [if_neg esc]
    have capOk : creditE B Q s + incrementY (B:ℝ) (used s) s.count st.w ≤ capY (B:ℝ) Q := by
      rw [ce]
      unfold incrementY capY
      rw [add_sub_cancel]
      apply creditY_mono (by positivity) (by positivity) (by positivity)
      · exact_mod_cast (show used s + st.w ≤ Q + 9 by omega)
      · exact_mod_cast (show s.count + 1 ≤ Q + 1 by omega)
    refine ⟨fun r => st.reject r ∧ ¬ Esc B r.2, incrementY (B:ℝ) (used s) s.count st.w, d0, capOk, ?_, ?_⟩
    · have rate := hazard_le_lossY (B := (B:ℝ)) (n := (used s : ℝ)) (c := (s.count : ℝ)) (w := (st.w : ℝ))
        (by positivity) (by positivity) (by positivity) (by positivity)
        (by exact_mod_cast hB)
        (by exact_mod_cast (show used s ≤ 2^121 by omega))
        (by exact_mod_cast (show s.count ≤ 2^121 by omega)) (by exact_mod_cast bw)
      have scale := ENNReal.ofReal_le_ofReal rate
      rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one] at scale
      refine le_trans (prEvent_mono _ _ _ fun r h => h.1) (st.rate.trans scale)
    · intro r hr ok
      by_cases e2 : Esc B r.2
      · refine ⟨Or.inl e2, ?_⟩
        have : creditE B Q r.2 = capY (B:ℝ) Q := by unfold creditE; rw [if_pos e2]
        rw [this]; exact capOk
      · have nr : ¬ st.reject r := fun h => ok ⟨h, e2⟩
        obtain ⟨yes, hu⟩ := st.live r hr nr
        have hc := handler_count query s r hr
        refine ⟨Or.inr yes, ?_⟩
        have : creditE B Q r.2 = creditY (B:ℝ) (used r.2) r.2.count := by
          unfold creditE; rw [if_neg e2]
        rw [this, ce]
        unfold incrementY
        rw [hu, hc, add_sub_cancel]
        push_cast
        exact le_rfl

/-- **Y binding core.** For any adaptive program with at most `Q ≤ q + 2^32` public queries,
the joint Y invariant (tree part + G2 + G3 + G5) fails with probability at most `q/2^120`. -/
theorem lazy_replay_bound_Y {α : Type} (program : OracleComp World α) (q Q : Nat) (positive : 1 ≤ q)
    (replayed : Q ≤ q+2^32) (bounded : PublicQueryBound program Q) :
    Pr{let r ← model.run program State.empty}[¬ GoodY r.2] ≤ (q:ENNReal)/2^120 := by
  classical
  by_cases hi : 2^120 ≤ q
  · refine (prEvent_le_one _).trans ?_
    calc
      (1:ENNReal) = (2^120:ENNReal)/2^120 := (ENNReal.div_self (by norm_num) (by norm_num)).symm
      _ ≤ _ := ENNReal.div_le_div_right (by exact_mod_cast hi) _
  have small : q < 2^120 := by omega
  let B := Q / 2^20
  have hB : B ≤ 2^121 := by omega
  have surv := adaptive_exponential (goodE B) (creditE B Q) (capY (B:ℝ) Q) Q
    (query_chargeY B Q (by omega) hB) program Q bounded State.empty
    (by change 0+Q ≤ Q; omega) (Or.inr empty_goodY)
  have hQ : Q < 2^1600 := lt_of_le_of_lt (show Q ≤ 2^121 by omega) (by norm_num)
  have esc := escape_bound B Q hQ program bounded
  have split : Pr{let r ← model.run program State.empty}[¬ GoodY r.2] ≤
      Pr{let r ← model.run program State.empty}[¬ goodE B r.2] +
        Pr{let r ← model.run program State.empty}[Esc B r.2] := by
    have mono := prEvent_mono (model.run program State.empty) (fun r => ¬ GoodY r.2)
      (fun r => ¬ goodE B r.2 ∨ Esc B r.2) (fun r h => by
        by_cases e : Esc B r.2
        · exact Or.inr e
        · exact Or.inl fun g => g.elim e h)
    exact mono.trans (prEvent_or_le (model.run program State.empty) (fun r => ¬ goodE B r.2)
      (fun r => Esc B r.2))
  have e : ENNReal.ofReal (Real.exp (-capY (B:ℝ) Q)) ≤
      ENNReal.ofReal (Real.exp (creditE B Q State.empty - capY (B:ℝ) Q)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [creditE_nonneg B Q State.empty]))
  have margin := capY_margin q Q positive small replayed
  have expLe : Real.exp (-capY (B:ℝ) Q) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    have := creditY_nonneg (B := (B:ℝ)) (n := (Q:ℝ)+9) (c := (Q:ℝ)+1) (by positivity) (by positivity)
    unfold capY; linarith
  have escNonneg : 0 ≤ escapeY B Q := by
    unfold escapeY
    have : (Q:ℝ) < 2^1600 := by exact_mod_cast hQ
    have : 0 ≤ (2:ℝ)^1424 / (2^1600 - (Q:ℝ)) := div_nonneg (by positivity) (by linarith)
    positivity
  have total : 1 - ENNReal.ofReal (Real.exp (-capY (B:ℝ) Q)) + ENNReal.ofReal (escapeY B Q) ≤
      (q:ENNReal)/2^120 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (by linarith) escNonneg]
    have two : (q:ENNReal)/2^120 = ENNReal.ofReal ((q:ℝ)/2^120) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
      norm_num
    rw [two]
    exact ENNReal.ofReal_le_ofReal margin
  calc Pr{let r ← model.run program State.empty}[¬ GoodY r.2]
      ≤ (1 - ENNReal.ofReal (Real.exp (creditE B Q State.empty - capY (B:ℝ) Q))) +
          ENNReal.ofReal (escapeY B Q) := split.trans (add_le_add surv esc)
    _ ≤ 1 - ENNReal.ofReal (Real.exp (-capY (B:ℝ) Q)) + ENNReal.ofReal (escapeY B Q) := by
        gcongr
    _ ≤ _ := total

end

end CommitGolfCandidate.YGate
