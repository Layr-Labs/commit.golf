import CommitGolfCandidate.F64BArtifact
import CommitGolfCandidate.F64BContract
import CommitGolfCandidate.C3PHidingScheme

set_option Elab.async false
set_option maxRecDepth 16384
namespace CommitGolfCandidate.F64
open CommitGolf OracleComp TwoPermutationPrototype TwoPermutationPrototype.Sampling

private theorem fromRuns {s : Submission} (had : s.Admission)
    (hc : PackedCertificate.CheckerFacts s)
    (commit : CommitLaw referenceB s 1261265435 83886079)
    (op : OpeningLaw referenceB s 179419 67489) :
    Certificate s 67489 1261265435 179419 := by
  have viewLaw:=refines (r:=referenceB) (s:=s) commit op
  change C3PTranscriptRefines s.scheme Hybrid.wireBuilder at viewLaw
  apply F64Certificate.certificate_of_facts commit.resources had _ hc
    (scheme_hiding_of_c3p_transcript _ _ viewLaw)
  refine ⟨?_,viewLaw⟩
  intro o td ps e he
  obtain ⟨exit,succeeded,count,batch⟩ := op.resources o td ps e he
  exact ⟨exit,succeeded,count.trans_le (callBudget ps),batch⟩

theorem certificateFromRuns
    (commit : CommitLaw referenceB machineB 1261265435 83886079)
    (op : OpeningLaw referenceB machineB 179419 67489) :
    Certificate F64BImage.submission 67489 1261265435 179419 := by
  rw [←matchesB]
  exact fromRuns admittedB checkerB commit op

end CommitGolfCandidate.F64
