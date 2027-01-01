import CommitGolfCandidate.C20E.PositiveAcceptance
import CommitGolfCandidate.C20C.RecordedPaths
import CommitGolfCandidate.C19B.Checker
import CommitGolfCandidate.Graft.Certificate

/-! # Graft checker obligations

The grafted checker (f2349aa1 checker with words 300..343 replaced by the two-permutation leaf block)
discharges the checker fields of `GraftObligations`:
* `termination`, `checkCalls` (≤ 100 calls per position; the graft uses 99): `C19B.Checker`;
* `accepts`: `GraftHonestAcceptedAll` (C20E, honest view = `pinnedHonestView graftBuilder`), then `.keys`;
* `trace`: `GraftAcceptedTrace` (C20C, recorded two-permutation leaf rows + graded path). -/
namespace CommitGolfCandidate.Graft.CheckerProof
open CommitGolf CommitGolf.Riscv OracleComp GradedParent GradedParent.C8
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false

theorem graft_empty_accepts (o : Oracle) (m : Message) (p : Positions)
    (salts : TwoPermutationPrototype.Sampling.CompleteSaltTape) (z : p.card = 0) :
    (checkObservation Artifact.submission o (C20E.graftInput o m p salts)).1.1.exit = .success := by
  have h : (C20E.graftInput o m p salts).proof = [] := by
    simp only [C20E.graftInput, TwoPermutationPrototype.Sampling.pinnedHonestView, graftBuilder,
      c4Builder120, c4Proof120, z, ↓reduceIte]
  obtain ⟨n, eq⟩ := C19B.check_empty_run (C20E.graftInput o m p salts) z h
  have erase := congrArg Prod.fst (check_record_erase o
    (Artifact.submission.run .check (C20E.graftInput o m p salts)))
  dsimp only at erase
  unfold checkObservation
  rw [erase, eq, GradedParent.check_evaluation_pure]

/-- Completeness of the grafted checker for every salt tape. -/
theorem graft_honest_all : GraftHonestAcceptedAll Artifact.submission := by
  intro o m p salts
  by_cases z : p.card = 0
  · exact graft_empty_accepts o m p salts z
  · exact C20E.positive_acceptance o m p salts (by omega)

theorem graft_accepts : GraftHonestAccepted Artifact.submission := graft_honest_all.keys

theorem graft_termination : GradedParent.C18Machine.CheckTerminates Artifact.submission := C19B.termination

theorem graft_check_calls (o : Oracle) (x : CheckInput) :
    (checkObservation Artifact.submission o x).2 ≤ 100 * x.positions.card := C19B.checkCalls o x

theorem graft_trace : GradedTwoPermutation.Sampling.C18.GraftAcceptedTrace Artifact.submission :=
  C20C.graft_accepted_trace

end CommitGolfCandidate.Graft.CheckerProof

#print axioms CommitGolfCandidate.Graft.CheckerProof.graft_accepts
#print axioms CommitGolfCandidate.Graft.CheckerProof.graft_termination
#print axioms CommitGolfCandidate.Graft.CheckerProof.graft_check_calls
#print axioms CommitGolfCandidate.Graft.CheckerProof.graft_trace
