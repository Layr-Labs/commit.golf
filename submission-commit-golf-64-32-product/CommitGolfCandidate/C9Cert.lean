import CommitGolfCandidate.C9Fields
import CommitGolfCandidate.C9GAcc
import CommitGolfCandidate.C9HTrans

/-! # C9: the complete certificate

All five premises of `C8.certificate_of_transcript` are now theorems about the frozen images:

1. `C9.admission`         — Admission (all three images).
2. `C9.commitFacts`       — `CommitFacts Artifact.submission 1270420997`.
3. `C9.checkTerminates`   — `CheckTerminates Artifact.submission`.
4. `C9.honestAccepted`    — `HonestAccepted Artifact.submission`.
5. `C9.transcriptRefines` — `C3PTranscriptRefines Artifact.submission.scheme C8.c4Builder`.

`certificate` packages them with C7's binding and C8's proof-size and opener results into the official
`CommitGolf.Certificate` with the claimed bounds: 66,760 proof bytes, 1,270,420,997 commitment cycles and
52,448 opening cycles. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv CommitGolfCandidate OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.Sampling

/-- **The official certificate for the frozen candidate.** -/
theorem certificate : Certificate Artifact.submission 66760 1270420997 52448 :=
  certificate_of_two transcriptRefines honestAccepted

end CommitGolfCandidate.C9
