import CommitGolfCandidate.RungAOrbit
import CommitGolfCandidate.RungACompose
import CommitGolfCandidate.RungAOracle
namespace CommitGolfCandidate.RungA
open CommitGolf CommitGolf.Riscv

noncomputable def rungAOpening : OpeningLaw .twentyFour (Late.submission.image .commit) image 112581 :=
  openingOfPrelude (prelude ⟨runHash⟩)

noncomputable def openingWithCommit (commit : Image) : OpeningLaw .twentyFour commit image 112581 :=
  rungAOpening.withCommit commit

end CommitGolfCandidate.RungA
