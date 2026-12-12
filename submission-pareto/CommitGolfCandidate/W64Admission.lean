import CommitGolf.Statements
import CommitGolf.Artifact

namespace CommitGolfCandidate.W64
open CommitGolf CommitGolf.Riscv
set_option Elab.async false
set_option autoImplicit false
attribute [local irreducible] ArtifactEncoding.decode

private abbrev submitted := Artifact.submission
private def codeCount : Program → Nat | .commit => 236900 | .opening => 12610 | .check => 1221
private def dataCount : Program → Nat | .commit => 0 | .opening => 65536 | .check => 337472

private theorem codeLen (p : Program) : (submitted.image p).code.length = codeCount p := by
  cases p <;> exact ArtifactEncoding.length_decode ..

private theorem dataLen (p : Program) : (submitted.image p).data.length = dataCount p := by
  cases p <;> exact ArtifactEncoding.length_decode ..

theorem admission : submitted.Admission := by
  intro p
  have cap : 4 * codeCount p + dataCount p < MAX_PROGRAM_BYTES := by cases p <;> decide
  have fuel : 0 < submitted.steps p ∧ submitted.steps p ≤ STEP_LIMIT := by cases p <;> decide
  refine ⟨⟨?_,?_⟩,fuel⟩
  · unfold Image.byteSize
    rw [codeLen,dataLen]
    exact cap
  · unfold LayoutValid dataBase
    rw [dataLen]
    change (∀ b ∈ (Layout.mk 4096 4294971392 4294971424 9395245088 9529462880 13824430176).buffers
        ⟨5100273664,8959041024⟩, _) ∧ _
    cases p <;> decide

end CommitGolfCandidate.W64
