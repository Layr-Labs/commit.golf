import CommitGolfCandidate.C19B.CommitFacts
import CommitGolfCandidate.C19B.Semantics
import CommitGolfCandidate.C18.Binding
import CommitGolfCandidate.C18.DirectHiding
import CommitGolfCandidate.C18.Trapdoor
import CommitGolfCandidate.C18.Codec
import CommitGolfCandidate.C18.Masking

import CommitGolfCandidate.C20A.Commit
import CommitGolfCandidate.C20B.OpenMeaning
import CommitGolfCandidate.C20E.PositiveAcceptance
import CommitGolfCandidate.C20C.RecordedPaths

/-! Certificate for the fixed 64-byte compression input and 30-cycle permutation track. -/
namespace CommitGolf.Challenge
open GradedParent.C18Machine GradedParent.C8 GradedTwoPermutation.Sampling
open GradedTwoPermutation.Sampling.C18 GradedTwoPermutation.Checker

def submission : CommitGolf.Submission := CommitGolf.Artifact.submission
theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := rfl
theorem image_admission : submission.Admission := CommitGolf.C18.admission

abbrev Refinement : Prop :=
  TranscriptRefinesView120 submission.scheme (GradedTwoPermutation.Sampling.C18.honestView c4Builder120)

theorem hiding_from_view (h : Refinement) : submission.scheme.Hiding HIDING_ERROR := by
  rw [hiding_error_eq]
  exact c18_scheme_hiding_direct _ _ h

theorem bytes_from_view (h : Refinement) : submission.scheme.ProofSize 66288 :=
  proof_size_from_view _ h

theorem binding_from_replay (h : AcceptedTrace submission) (b : MaskBound) :
    submission.scheme.Binding := binding _ h b

structure Remaining : Prop where
  commit : CommitFacts submission 1221325272
  opening : OpenRuns submission
  termination : CheckTerminates submission
  checkCalls : ∀ o x, (checkObservation submission o x).2 ≤ 100 * x.positions.card
  view : Refinement
  accepts : HonestAccepted submission
  trace : AcceptedTrace submission
  masking : MaskBound

theorem certificate_of_remaining (h : Remaining) :
    CommitGolf.Certificate submission 66288 1221325272 144243 where
  admission := image_admission
  machineSuccess := machine_success' h.commit h.opening
  termination := termination' h.commit h.opening h.termination
  completeness := completeness_of h.view h.accepts
  honestBudgets := honest_budgets' h.commit h.opening h.checkCalls
  proofSize := bytes_from_view h.view
  proverCycles := prover_cycles' h.commit h.opening
  binding := binding_from_replay h.trace h.masking
  hidingProperty := hiding_from_view h.view

/-! Unconditional executable facts and the corresponding certificate fields. -/
theorem commit_facts : CommitFacts submission 1221325272 := C19B.Prover.commit

theorem open_runs : OpenRuns submission := C19B.Op.opening C19B.Op.record_body

theorem checker_terminates : CheckTerminates submission := C19B.termination

theorem checker_budget (o : Oracle) (x : CheckInput) :
    (checkObservation submission o x).2 ≤ 100 * x.positions.card := C19B.checkCalls o x

theorem machine_success : submission.MachineSuccess := machine_success' commit_facts open_runs

theorem all_terminate : submission.Termination :=
  termination' commit_facts open_runs checker_terminates

theorem honest_budgets : submission.scheme.HonestBudgets :=
  honest_budgets' commit_facts open_runs checker_budget

theorem proof_bytes : submission.scheme.ProofSize 66288 := proof_size' open_runs

theorem prover_cycles : submission.ProverCycles 1221325272 144243 :=
  prover_cycles' commit_facts open_runs

theorem binding_of_paths (p : C19B.RecordedPaths) : submission.scheme.Binding :=
  binding_from_replay (C19B.trace_of_paths p) CommitGolf.Challenge.masking

/-- Only semantic statements about values and public rows remain as inputs. -/
theorem remaining_of_machine (v : Refinement) (a : C19B.PositiveAcceptance)
    (p : C19B.RecordedPaths) : Remaining where
  commit := commit_facts
  opening := open_runs
  termination := checker_terminates
  checkCalls := checker_budget
  view := v
  accepts := C19B.accepts_of_positive a
  trace := C19B.trace_of_paths p
  masking := CommitGolf.Challenge.masking

theorem certificate_of_machine (v : Refinement) (a : C19B.PositiveAcceptance)
    (p : C19B.RecordedPaths) :
    CommitGolf.Certificate submission 66288 1221325272 144243 :=
  certificate_of_remaining (remaining_of_machine v a p)

/-- A sufficient split of the transcript hypothesis into concrete values.
Neither of these premises follows merely from resource accounting. -/
theorem certificate_of_values (c : C19B.Op.CommitMeaning) (o : C19B.Op.OpenMeaning)
    (a : C19B.PositiveAcceptance) (p : C19B.RecordedPaths) :
    CommitGolf.Certificate submission 66288 1221325272 144243 :=
  certificate_of_machine (C19B.Op.refinement c o) a p

/-- Complete certificate for the artifact generated from programs.json. -/
theorem certificate :
    CommitGolf.Certificate CommitGolf.Challenge.submission 66288 1221325272 144243 :=
  certificate_of_values C20A.commit_meaning C20B.open_meaning
    C20E.positive_acceptance C20C.recorded_paths

end CommitGolf.Challenge
