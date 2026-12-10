import CommitGolfCandidate.S5HidingTransfer
import CommitGolfCandidate.RDAssembly
import CommitGolfCandidate.RDPrelude
import CommitGolfCandidate.S5BatchCap
import CommitGolfCandidate.S5TrialJudge
namespace CommitGolf.Challenge
open CommitGolfCandidate
def submission := Artifact.submission
theorem submission_matches_artifact : submission=Artifact.submission := rfl
theorem certificate : Certificate submission 69396 837078123 189414 :=
  RungD.Assembly.certified (S5Machine.Check.checker_of_batch (S5Machine.Check.batch_of_cap S5Machine.Check.cap_judgment))
    RungD.Opener.prelude
    (S5Hiding.machine_hiding_of_words _ (RungD.Assembly.referenceTranscript RungD.Opener.prelude))
end CommitGolf.Challenge
