import CommitGolfCandidate.C20A.Commit
import CommitGolfCandidate.P93.Semantics93

/-! # P93 commit meaning in SPEC's vocabulary

`C20A.commit_meaning93` (the commit image's run publishes a P93 trapdoor fitting `heap93`) restated as
SPEC's `C19B.Op.CommitMeaning93` (P93/Semantics93.lean), which feeds `refinement93`. -/

namespace C20A

theorem commit_meaning93_op : C19B.Op.CommitMeaning93 := commit_meaning93

end C20A
