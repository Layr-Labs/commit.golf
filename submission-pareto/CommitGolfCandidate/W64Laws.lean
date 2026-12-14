import CommitGolfCandidate.Layout2OneByteCheckerFacts
import CommitGolfCandidate.W64Contract
import CommitGolfCandidate.W64Admission
import CommitGolfCandidate.W64CheckTransfer

namespace CommitGolfCandidate.W64

open CommitGolf CommitGolf.Riscv OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.GroupedOpening

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
attribute [local irreducible] ArtifactEncoding.decode

theorem checkerFacts : QuartetCertificate.CheckerFactsEnc CommitGolfCandidate.H21.sqEnc actual := by
  have code : Artifact.checkCode = K1Artifact.checkCode := rfl
  have data_ : Artifact.checkData = K1Artifact.checkData := rfl
  apply checkTransfer actual K1Artifact.submission rfl rfl _ rfl K1Check.onebyte_checker_facts
  change Image.mk (ArtifactEncoding.decode 32 Artifact.checkCode) (ArtifactEncoding.decode 8 Artifact.checkData) = _
  rw [code,data_]
  rfl

theorem assemble {stash : Oracle → Message → BitVec 192 → TD}
    {proofOf : Oracle → TD → Positions → Proof}
    (commit : CommitLaw stash) (opening : OpeningLaw proofOf) :
    Certificate actual 71904 505059703 158216 := by
  apply QuartetCounterCertificate.certificate_of_linked_enc (enc := CommitGolfCandidate.H21.sqEnc) _ admission _ checkerFacts
  · intro m z hit
    obtain ⟨ex, cost, calls⟩ := commit.runs m z hit
    exact ⟨ex, cost, by rw [calls]; decide⟩
  constructor
  · intro td p z hit
    obtain ⟨ex, ok, batch, calls⟩ := opening.runs td p z hit
    exact ⟨ex, ok, batch, by omega⟩
  · exact QuartetCounterCertificate.linked_refines_of_parts_enc actual.scheme CommitGolfCandidate.H21.sqEnc
      root stash proofOf commit.distribution opening.fixed (fun _ _ _ _ => rfl)
      (fun o m k p => opening.honest o m k _ p (commit.retained o m k))

end CommitGolfCandidate.W64
