import CommitGolfCandidate.G93.CapPaths
import CommitGolfCandidate.C20C.Trace93

/-! # P93 `AcceptedTrace93` from the two remaining machine obligations. -/
namespace G93

theorem accepted_trace93 (pre : C20C.PreRecordSpec) (perm : PermSpec) :
    GradedTwoPermutation.Sampling.C18.AcceptedTrace93 C20C.candidate :=
  C20C.accepted_trace93 pre (cap_paths_of perm)

end G93
