import CommitGolfCandidate.TwoPermutationCheckerReplay

/-! # C3 (O9): checker replay at `R = 2^32` (two checks, `2^31` public calls each)

The C2 draft `C2CheckerReplay`, compiled against the pinned sources. Every line below the marker
is the draft's text (its lines 3–62) unchanged, except one closing `rfl` (repair R-C3-1, marked). -/
-- ===== draft C2CheckerReplay.lean, lines 3–62 (verbatim) =====
/-! UNCOMPILED source-derived replay proof. This pays for both checker runs on all
claims, including rejected ones. It does not yet prove that every accepted graded
checker has completed within the per-checker limiter. -/
namespace TwoPermutationPrototype.Checker
open CommitGolf CommitGolf.Riscv CommitGolfCandidate OracleComp
open TwoPermutationPrototype.Sampling

def checkerReplay_R32 (s : Submission) (claim : Scheme.Claim) : OracleComp World Unit := do
  let _ ← limitPublicQueries (s.run .check (leftCheck claim)) (2^31)
  let _ ← limitPublicQueries (s.run .check (rightCheck claim)) (2^31)
  pure ()

theorem checker_replay_bounded_R32 (s : Submission) (claim : Scheme.Claim) :
    PublicQueryBound (checkerReplay_R32 s claim) (2^32) := by
  unfold checkerReplay_R32
  change PublicQueryBound (_ >>= _) (2^31 + 2^31)
  apply public_query_bound_bind (limit_public_bound _ _)
  intro _
  change PublicQueryBound (_ >>= _) (2^31 + 0)
  apply public_query_bound_bind (limit_public_bound _ _)
  intro _
  trivial

private theorem one_limited_check_R32 (s : Submission) (oracle : Oracle) (input : CheckInput)
    (fits : (checkObservation s oracle input).2 ≤ 2^31) :
    fixedOracleRun oracle (recordRows (limitPublicQueries (s.run .check input) (2^31))) =
      pure (some (checkObservation s oracle input).1.1, (checkObservation s oracle input).1.2) := by
  have coinFree := check_public_only s input
  rw [(coinFree.limit (2^31)).record.fixed oracle, coinFree.limit_recorded oracle _ fits]
  rfl


-- Explicit accepted-run count premises are necessary before extracting complete rows.
theorem checker_replay_recorded_R32 (s : Submission) (oracle : Oracle) (claim : Scheme.Claim)
    (fits₀ : (checkObservation s oracle (leftCheck claim)).2 ≤ 2^31)
    (fits₁ : (checkObservation s oracle (rightCheck claim)).2 ≤ 2^31) :
    fixedOracleRun oracle (recordRows (checkerReplay_R32 s claim)) =
      pure ((), (checkObservation s oracle (leftCheck claim)).1.2 ++
        (checkObservation s oracle (rightCheck claim)).1.2) := by
  let x := leftCheck claim
  let y := rightCheck claim
  unfold checkerReplay_R32
  change fixedOracleRun oracle
    (recordRows (do
      let _ ← limitPublicQueries (s.run .check x) (2^31)
      let _ ← limitPublicQueries (s.run .check y) (2^31)
      pure ())) = _
  have tail : fixedOracleRun oracle
      (recordRows (do let _ ← limitPublicQueries (s.run .check y) (2^31); pure ())) =
      pure ((), (checkObservation s oracle y).1.2) := by
    rw [record_rows_bind, fixed_oracle_run_bind, one_limited_check_R32 s oracle y fits₁]
    simp [record_rows_pure, fixed_oracle_run_pure, fixed_oracle_run_bind]
  rw [record_rows_bind, fixed_oracle_run_bind, one_limited_check_R32 s oracle x fits₀]
  simp only [pure_bind]
  rw [fixed_oracle_run_bind, tail]
  simp [fixed_oracle_run_pure]
  -- C3 repair (R-C3-1): close the residual goal; `x`, `y` are let-bound to `leftCheck claim`,
  -- `rightCheck claim`, so the two sides agree definitionally.
  rfl

#print axioms checker_replay_bounded_R32
#print axioms checker_replay_recorded_R32
end TwoPermutationPrototype.Checker
