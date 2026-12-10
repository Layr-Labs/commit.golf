import CommitGolfCandidate.F64BAssemble
import CommitGolfCandidate.F64BCommitLaw
import CommitGolfCandidate.F64BOpeningLaw

namespace CommitGolfCandidate.F64
open CommitGolf
set_option Elab.async false
set_option autoImplicit false

theorem certificateB : Certificate F64BImage.submission 67489 1261265435 179802 :=
  certificateFromRuns BCommit.commitLawB BOpening.openingLawB

end CommitGolfCandidate.F64
