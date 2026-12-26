import CommitGolfCandidate.Wave1B.BinarySpec
import CommitGolfCandidate.Wave1B.Semantics
import CommitGolfCandidate.Wave1B.OpenExec
import CommitGolfCandidate.Wave1B.OpenMeaning
import CommitGolfCandidate.Wave1B.CheckExec
import CommitGolfCandidate.Wave1B.C2Spec
import CommitGolfCandidate.Wave1B.C2Machines
import CommitGolfCandidate.C18.Binding
import CommitGolfCandidate.C18.Hiding
import CommitGolfCandidate.C18.Trapdoor
import CommitGolfCandidate.C18.Codec
import CommitGolfCandidate.C18.Masking
import CommitGolfCandidate.C19B.CommitFacts
import CommitGolfCandidate.C20A.Commit

/-! Certificate for Wave 1B on the 64-byte compression input and 30-cycle permutation track:
C18 paired 1,600-bit permutation leaves (one 32-byte salt draw per leaf pair) under a uniform binary 256-bit compression Merkle tree.
c2 proof codec: for a 128-position batch the height-17 layer is not sent; each uncovered group's layer node rides in the
unused height-16 sibling slot of a non-first record of a shared group
(`71680` proof bytes, `1184556117` commit cycles, `105634` opening cycles). -/
namespace CommitGolf.Challenge
open GradedParent.C18Machine GradedParent.C8 GradedTwoPermutation.Sampling
open GradedTwoPermutation.Sampling.C18 GradedTwoPermutation.Sampling.Wave1B
open GradedTwoPermutation.Checker

def submission : CommitGolf.Submission := CommitGolf.Artifact.submission
theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := rfl
theorem image_admission : submission.Admission := CommitGolf.C18.admission

abbrev Refinement : Prop :=
  TranscriptRefinesView submission.scheme (GradedTwoPermutation.Sampling.C18.honestView c2Builder)

theorem hiding_from_view (h : Refinement) : submission.scheme.Hiding HIDING_ERROR := by
  rw [hiding_error_eq]
  exact Mirror.c18_scheme_hiding_of_mirror_transcript _ _ h


theorem binding_from_replay (h : AcceptedTrace submission) (b : MaskBound) :
    submission.scheme.Binding := binding _ h b

structure Remaining : Prop where
  commit : CommitFacts submission 1184556117
  opening : OpenRunsC2 submission
  termination : CheckTerminates submission
  checkCalls : ∀ o x, (checkObservation submission o x).2 ≤ 100 * x.positions.card
  view : Refinement
  accepts : HonestAcceptedC2 submission
  trace : AcceptedTrace submission
  masking : MaskBound

theorem certificate_of_remaining (h : Remaining) :
    CommitGolf.Certificate submission 71680 1184556117 105634 where
  admission := image_admission
  machineSuccess := machine_success_c2 h.commit h.opening
  termination := termination_c2 h.commit h.opening h.termination
  completeness := completeness_of_c2 h.view h.accepts
  honestBudgets := honest_budgets_c2 h.commit h.opening h.checkCalls
  proofSize := proof_size_c2 h.opening
  proverCycles := prover_cycles_c2 h.commit h.opening
  binding := binding_from_replay h.trace h.masking
  hidingProperty := hiding_from_view h.view

/-! Unconditional executable facts and the corresponding certificate fields. -/
theorem commit_facts : CommitFacts submission 1184556117 := C19B.Prover.commit

theorem open_runs : OpenRunsC2 submission := Wave1B.open_runs

theorem checker_terminates : CheckTerminates submission := Wave1B.check_terminates

theorem checker_budget (o : Oracle) (x : CheckInput) :
    (checkObservation submission o x).2 ≤ 100 * x.positions.card := Wave1B.check_calls o x

theorem machine_success : submission.MachineSuccess := machine_success_c2 commit_facts open_runs

theorem all_terminate : submission.Termination :=
  termination_c2 commit_facts open_runs checker_terminates

theorem honest_budgets : submission.scheme.HonestBudgets :=
  honest_budgets_c2 commit_facts open_runs checker_budget

theorem proof_bytes : submission.scheme.ProofSize 71680 := proof_size_c2 open_runs

theorem prover_cycles : submission.ProverCycles 1184556117 105634 :=
  prover_cycles_c2 commit_facts open_runs

theorem binding_of_trace : submission.scheme.Binding :=
  binding_from_replay Wave1B.accepted_trace CommitGolf.Challenge.masking

/-- Only semantic statements about values remain as inputs. -/
theorem remaining_of_machine (v : Refinement) : Remaining where
  commit := commit_facts
  opening := open_runs
  termination := checker_terminates
  checkCalls := checker_budget
  view := v
  accepts := Wave1B.honest_accepted
  trace := Wave1B.accepted_trace
  masking := CommitGolf.Challenge.masking

theorem certificate_of_machine (v : Refinement) :
    CommitGolf.Certificate submission 71680 1184556117 105634 :=
  certificate_of_remaining (remaining_of_machine v)

/-- Complete certificate for the artifact generated from programs.json. -/
theorem certificate :
    CommitGolf.Certificate CommitGolf.Challenge.submission 71680 1184556117 105634 :=
  certificate_of_machine
    (C19B.Op.refinement_c2 Wave1B.open_coin_free C20A.commit_meaning Wave1B.open_meaning)

end CommitGolf.Challenge
