import CommitGolfCandidate.F64BIdentity
import CommitGolfCandidate.C3PCheckerFacts
import CommitGolfCandidate.C3PAdmission

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv TwoPermutationPrototype
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000
attribute [local irreducible] ArtifactEncoding.decode

private theorem sameDataLength (p : Program) :
    (F64BImage.submission.image p).data.length=(donorB.image p).data.length := by
  cases p <;>
    (change (ArtifactEncoding.decode 8 _).length = (ArtifactEncoding.decode 8 _).length
     simp only [ArtifactEncoding.length_decode])

private theorem sameLayout (p : Program) :
    LayoutValid (F64BImage.submission.layout.buffers F64BImage.submission.sizes) (F64BImage.submission.image p) ↔
    LayoutValid (donorB.layout.buffers donorB.sizes) (donorB.image p)  := by
  simp only [LayoutValid,dataBase,sameDataLength]
  rfl

theorem admittedB : machineB.Admission := by
  rw [matchesB]
  intro p
  have old:=PackedCertificate.paired_admitted p
  refine ⟨⟨?_,(sameLayout p).2 old.1.2⟩,old.2⟩
  cases p <;>
    (unfold Image.byteSize
     change 4 * (ArtifactEncoding.decode 32 _).length + (ArtifactEncoding.decode 8 _).length < _
     simp only [ArtifactEncoding.length_decode]
     decide)

private theorem transfer {s : Submission} (c p : Image) (h : PackedCertificate.CheckerFacts s) :
    PackedCertificate.CheckerFacts (program s c p) :=
  ⟨h.terminates,h.queryBudget,(sameBinding s c p).2 h.binding,h.honestAccepted⟩

theorem checkerB : PackedCertificate.CheckerFacts machineB := transfer _ _
  (Packed.Checker.paired_checker_facts Hybrid.c3p_replay_bound238)

end CommitGolfCandidate.F64
