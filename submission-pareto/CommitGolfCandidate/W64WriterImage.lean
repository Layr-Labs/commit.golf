import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.GroupOpenVirtual
import CommitGolfCandidate.CapBPrepCode
import CommitGolfCandidate.GroupOpenWalk

namespace CommitGolfCandidate.W64.WriterImage
open CommitGolf Riscv RiscvZkvm.Rv64 TwoPermutationPrototype
open TwoPermutationPrototype.GroupedOpening
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
attribute [local irreducible] ArtifactEncoding.decode

abbrev im : Image := Artifact.submission.image .opening

theorem word (i : Nat) (lo : 1 ≤ i) (hi : i<12702) : im.code[i]?=openingImage.code[i]? := by
  rw [←image_actual]
  change (ArtifactEncoding.decode 32 Artifact.openingCode)[i]?=(ArtifactEncoding.decode 32 K1Artifact.openingCode)[i]?
  have a : i<(ArtifactEncoding.decode 32 Artifact.openingCode).length := by rw [ArtifactEncoding.length_decode];omega
  have b : i<(ArtifactEncoding.decode 32 K1Artifact.openingCode).length := by rw [ArtifactEncoding.length_decode];omega
  rw [List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,←List.getD_eq_getElem _ _ a,←List.getD_eq_getElem _ _ b,
      ArtifactEncoding.getD_decode _ _ _ (by omega),ArtifactEncoding.getD_decode _ _ _ (by omega),openingWord_eq_full i lo hi]

theorem slice (i n : Nat) (lo : 1 ≤ i) (hi : i+n≤12702) :
    (im.code.drop i).take n=(openingImage.code.drop i).take n := by
  apply List.ext_getElem?;intro j
  simp only [List.getElem?_take,List.getElem?_drop]
  split
  · apply word <;> omega
  · rfl

theorem fetched (s : MachineState) (i : Nat) (lo : 1 ≤ i) (hi : i<12702) (pc : s.pc=address i) :
    fetch im s=fetch openingImage s := (W64.openingFetch_eq_full s i lo hi pc).trans (by rw [image_actual])

def present (rows : List Row) :=
  ∀ p∈rows, ∀ s : MachineState, s.pc=address p.1 → fetch im s=some (.base p.2)

theorem checked_bounds (rows : List Row)
    (checked : rows.all (fun p => decide (1 ≤ p.1 ∧ p.1<12329))=true) :
    ∀ p∈rows, 1 ≤ p.1 ∧ p.1<12329 := by
  simpa only [List.all_eq_true,decide_eq_true_eq] using checked

theorem transfer_rows (rows : List Row) (old : presentRows rows)
    (bounds : ∀ p∈rows, 1 ≤ p.1 ∧ p.1<12329) : present rows := by
  intro p hp s pc;rw [fetched s p.1 (bounds p hp).1 (by have := (bounds p hp).2; omega) pc];exact old _ hp _ pc

end CommitGolfCandidate.W64.WriterImage
