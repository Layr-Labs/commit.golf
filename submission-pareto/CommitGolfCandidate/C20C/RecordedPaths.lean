import CommitGolfCandidate.C20C.Paths
import CommitGolfCandidate.C20F.PreRecord
import CommitGolfCandidate.C20G.CapPaths

/-! # C20-C. `C19B.RecordedPaths`

C20-C composes the record loop, the frontier fill, the padding guard and the `Opening`
assembly (`recorded_paths_of`). The pre-record obligation is `C20F.pre_record` (C20-F) and the
cap-path obligation is `C20G.cap_paths` (C20-G); both are stated in C20-C's interface modules. -/
namespace C20C

theorem recorded_paths : GraftRecordedPaths :=
  recorded_paths_of C20F.pre_record C20G.cap_paths

/-- The checker obligation `GraftAcceptedTrace` of `Graft/Certificate.lean`. -/
theorem graft_accepted_trace : GradedTwoPermutation.Sampling.C18.GraftAcceptedTrace candidate :=
  graft_trace_of_paths recorded_paths

end C20C
