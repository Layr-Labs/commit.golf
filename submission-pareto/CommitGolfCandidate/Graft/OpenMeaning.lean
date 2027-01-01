import CommitGolfCandidate.C20B.OpenMeaning
import CommitGolfCandidate.C19B.Semantics

/-! The `openMeaning` field of `GraftObligations` for build A (f2349 opener with the counter salt):
the executable opening is coin-free and returns `graftProof o m k` for every trapdoor satisfying the
meaning worker's `GraftInv`. -/

namespace CommitGolfCandidate.Graft

theorem graft_open_meaning : GraftOpenMeaning C19B.Op.candidate (Inv C19B.Op.candidate) :=
  C19B.Op.graft_open_meaning C20B.open_meaning

#print axioms graft_open_meaning

end CommitGolfCandidate.Graft
