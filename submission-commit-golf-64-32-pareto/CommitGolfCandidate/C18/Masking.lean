import CommitGolfCandidate.C18.Inverse
import CommitGolfCandidate.C18.Early
import CommitGolfCandidate.C18.Late

/-! Close the masking field using C18's exact experiment and charge. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent
set_option autoImplicit false

theorem exposure_bounds : ExposureBounds where
  overflow := overflow_bound
  inverse := inverse_bound
  early := early_bound
  late := late_bound

theorem mask_bound : MaskBound := mask_of_exposures exposure_bounds

theorem mask_bound_explicit (program : OracleComp World Unit) (q calls : Nat)
    (positive : 1 ≤ q) (small : q ≤ 2^120) (count : calls ≤ q + 2^32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    let T := (q : ℝ) + 2^32
    Pr{let z ← (Oracle.sample >>= fun o => fixedOracleRun o (recordRows program))}[
      MaskEvent z.2] ≤ ENNReal.ofReal
        (2 * T^4 / 2^528 + 4*T^3 / 2^416 + 40*T^2 / 2^256 + 24*T^3 / 2^432) :=
  mask_bound program q calls positive small count bounded

theorem mask_share (program : OracleComp World Unit) (q calls : Nat)
    (positive : 1 ≤ q) (small : q ≤ 2^120) (count : calls ≤ q + 2^32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    Pr{let z ← (Oracle.sample >>= fun o => fixedOracleRun o (recordRows program))}[
      MaskEvent z.2] ≤ (1 : ENNReal)/256 * ((q : ENNReal)/2^120) := by
  have h := (mask_bound program q calls positive small count bounded).trans
    (ENNReal.ofReal_le_ofReal (real_budget q (by exact_mod_cast positive) (by exact_mod_cast small)))
  have e := GradedParent.C2.T.Rows.ofReal_share 1 256 q (by norm_num)
  push_cast at e
  rw [e] at h
  exact h

/-- The exact graded-tree and leaf event budget, with no mask premise. -/
theorem evidence_budget (program : OracleComp World Unit) (q calls : Nat)
    (positive : 1 ≤ q) (small : q ≤ 2^120) (count : calls ≤ q + 2^32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    Pr{let z ← (Oracle.sample >>= fun o => fixedOracleRun o (recordRows program))}[
      Evidence z.2] ≤ (q : ENNReal) / 2^120 :=
  replay_budget mask_bound program q calls positive small count bounded

end GradedTwoPermutation.Sampling.C18

namespace CommitGolf.Challenge
open GradedTwoPermutation.Sampling.C18

/-- A closed term for the masking field of C18's Remaining. -/
theorem masking : MaskBound := mask_bound

end CommitGolf.Challenge
