import CommitGolfCandidate.C9Term
import CommitGolfCandidate.C9CCommit
import CommitGolfCandidate.C9Admit

/-! # C9: the certificate fields established unconditionally

This module uses three theorems about the frozen images to discharge premises of the C8 assembly:

* `C9.admission` — `Artifact.submission.Admission` (`C9Admit`);
* `C9.commitFacts` — `C8.CommitFacts Artifact.submission 1270420997` (`C9CCommit`): every commit
  execution in support succeeds within 1,270,420,997 cycles and the commit call budget;
* `C9.checkTerminates` — `C8.CheckTerminates Artifact.submission` (`C9Term`).

With C7's binding and C8's opener results this gives seven of the nine official certificate fields
(`admission`, `machineSuccess`, `termination`, `honestBudgets`, `proofSize`, `proverCycles`,
`binding`). For completeness and hiding, `certificate_of_two` takes the transcript refinement
(`C3PTranscriptRefines … C8.c4Builder`) and honest acceptance by the check image
(`C8.HonestAccepted`). `C9Cert` supplies `C9.transcriptRefines` and `C9.honestAccepted` to
complete the certificate. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv CommitGolfCandidate OracleComp TwoPermutationPrototype
  TwoPermutationPrototype.Sampling

set_option autoImplicit false

theorem machineSuccess : Artifact.submission.MachineSuccess := C8.machineSuccess_of_commit commitFacts

theorem termination : Artifact.submission.Termination := C8.termination_of commitFacts checkTerminates

theorem honestBudgets : Artifact.submission.scheme.HonestBudgets := C8.honestBudgets_of_commit commitFacts

theorem proofSize : Artifact.submission.scheme.ProofSize 66760 := C8.proofSize

theorem proverCycles : Artifact.submission.ProverCycles 1270420997 52448 :=
  C8.proverCycles_of_commit commitFacts

theorem binding : Artifact.submission.scheme.Binding := C7.binding

/-- Assemble the certificate from transcript refinement and honest check acceptance.
`C9Cert` discharges these two obligations with `C9.transcriptRefines` and `C9.honestAccepted`. -/
theorem certificate_of_two
    (refines : C3PTranscriptRefines Artifact.submission.scheme C8.c4Builder)
    (accepts : C8.HonestAccepted Artifact.submission) :
    Certificate Artifact.submission 66760 1270420997 52448 :=
  C8.certificate_of_transcript admission commitFacts checkTerminates refines accepts

end CommitGolfCandidate.C9
