import CommitGolfCandidate.C18.Conflict

/-! C18 binding composition. The stochastic estimate for MaskEvent is a premise,
not an axiom. Its four summands are those of C17, with T = q + 2^32. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp OracleComp.DeferredSampling GradedParent GradedParent.C2.T.Rows
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

noncomputable def charge (T : ℝ) : ℝ :=
  2 * T^4 / 2^528 + 4*T^3 / 2^416 + 40*T^2 / 2^256 + 24*T^3 / 2^432

theorem real_budget (q : ℝ) (h : 1 ≤ q) (m : q ≤ 2^120) :
    charge (q + 2^32) ≤ 1/256 * (q/2^120) := by
  let T := q + 2^32
  have hq : 0 ≤ q := by linarith
  have p : 0 ≤ T := by unfold T; positivity
  have a : T ≤ 2^121 := by unfold T; linarith
  have b : T^2 ≤ 2^122*q := by
    unfold T
    nlinarith [mul_le_mul_of_nonneg_right m hq]
  have c : T^3 ≤ 2^243*q := by
    calc
      T^3 = T^2*T := by ring
      _ ≤ (2^122*q)*2^121 := mul_le_mul b a p (by positivity)
      _ = 2^243*q := by ring
  have d : T^4 ≤ 2^364*q := by
    calc
      T^4 = T^3*T := by ring
      _ ≤ (2^243*q)*2^121 := mul_le_mul c a p (by positivity)
      _ = 2^364*q := by ring
  change charge T ≤ _
  unfold charge
  linarith only [hq,b,c,d]

def MaskBound : Prop :=
  ∀ (program : OracleComp World Unit) (q calls : Nat),
    1 ≤ q → q ≤ 2^120 → calls ≤ q + 2^32 → PublicQueryBound (recordRows program) calls →
      Pr{let z ← (Oracle.sample >>= fun o => fixedOracleRun o (recordRows program))}[
        MaskEvent z.2] ≤ ENNReal.ofReal (charge ((q : ℝ) + 2^32))

theorem replay_budget (bound : MaskBound) (program : OracleComp World Unit) (q calls : Nat)
    (positive : 1 ≤ q) (small : q ≤ 2^120) (limit : calls ≤ q+2^32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    Pr{let z ← (Oracle.sample >>= fun o => fixedOracleRun o (recordRows program))}[
      Evidence z.2] ≤ (q : ENNReal) / 2^120 := by
  have leaf := (bound program q calls positive small limit bounded).trans
    (ENNReal.ofReal_le_ofReal (real_budget q (by exact_mod_cast positive) (by exact_mod_cast small)))
  have share := ofReal_share 1 256 q (by norm_num)
  push_cast at share
  rw [share] at leaf
  have total : (811033 : ENNReal) / 819200 * ((q : ENNReal) / 2^120) +
      1 / 256 * ((q : ENNReal) / 2^120) ≤ (q : ENNReal) / 2^120 := by
    have tree := ofReal_share 811033 819200 q (by norm_num)
    push_cast at tree
    rw [← tree, ← share, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have eq := ofReal_share 1 1 q (by decide)
    simp only [Nat.cast_one, div_one,one_mul] at eq
    rw [← eq]
    apply ENNReal.ofReal_le_ofReal
    linarith [Nat.cast_nonneg (α := ℝ) q]
  unfold Evidence
  refine (prEvent_or_le _ _ _).trans ((add_le_add ?_ leaf).trans total)
  have exchanged := EvalDistEq.of_evalDist_eq
    (distribution_bind_comm ($ᵗ Compression) ($ᵗ Perm) (fun compress perm =>
      fixedOracleRun ⟨compress, perm⟩ (recordRows program)))
  simp only [Oracle.sample, bind_assoc, pure_bind]
  rw [exchanged.prEvent_eq (fun z => GradedTreeWitness z.2)]
  exact prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ =>
    graded_tree_bound_official p program q calls positive small limit bounded

theorem binding (s : Submission) (trace : AcceptedTrace s) (bound : MaskBound) :
    s.scheme.Binding :=
  scheme_binding_of_replay_with_R s.scheme (replay s trace)
    (fun inc h => event_mono inc h) (replay_budget bound)

end GradedTwoPermutation.Sampling.C18
