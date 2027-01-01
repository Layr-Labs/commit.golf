import CommitGolfCandidate.C18.Resources
import CommitGolfCandidate.C18.Binding
import CommitGolfCandidate.C18.DirectHiding
import CommitGolfCandidate.P93.Machines93
import CommitGolfCandidate.P93.Spec
import CommitGolfCandidate.P93.HidingP93
import CommitGolfCandidate.C18.CapReplay
import CommitGolfCandidate.C19B.Checker
import CommitGolfCandidate.C19B.CommitFacts
import CommitGolfCandidate.G93.Trace
import CommitGolfCandidate.C19B.OpenBound93
import CommitGolfCandidate.C20A.Commit93Bridge
import CommitGolfCandidate.C19B.OpenRecordsQ
import CommitGolfCandidate.G93.Perm
import CommitGolfCandidate.C20B.Layout93
import CommitGolfCandidate.A93.Marks
import CommitGolfCandidate.C20P.HonestRec

/-! P93 certificate skeleton (INTEG): 66,688 B, 1,196,256,162 commitment cycles, opening bound `OPEN93`.
Every P93-specific piece that does not exist yet is a field of `Remaining93` / `Bridges93`, stated over
abstract parameters (`view`, `Trace`, `Mask`), so that the final file instantiates them with
`P93.honestView93 P93.builder93`, the P93 accepted-trace predicate and the P93 mask+cap bound. -/
namespace CommitGolf.Challenge
open GradedParent.C18Machine GradedParent.C8 GradedTwoPermutation.Sampling
open GradedTwoPermutation.Sampling.C18 GradedTwoPermutation.Checker P93.Machine

def submission : CommitGolf.Submission := CommitGolf.Artifact.submission
theorem submission_matches_artifact : submission = CommitGolf.Artifact.submission := rfl
theorem image_admission : submission.Admission := CommitGolf.C18.admission

/-- Opening bound of the claim (certified opener ledger; simulated worst case 126,026). -/
abbrev OPEN93 : Nat := 125642

section Skeleton
variable (view : TranscriptView120) (Trace Mask : Prop)

/-- The P93 refinement: executable transcript = honest P93 view (`P93.Refinement93`). -/
abbrev RefinementV : Prop := TranscriptRefinesView120 submission.scheme view

/-- Security bridges that P93 workers prove (hiding: HIDE; binding: BIND). -/
structure Bridges93 : Prop where
  hidingOf : RefinementV view → submission.scheme.Hiding HIDING_ERROR
  bindingOf : Trace → Mask → submission.scheme.Binding

/-- P93 analogue of R1's `Remaining`. -/
structure Remaining93 : Prop where
  commit : CommitFacts submission 1196256162
  opening : OpenRunsAt submission OPEN93 66688
  termination : CheckTerminates submission
  checkCalls : ∀ o x, (checkObservation submission o x).2 ≤ 100 * x.positions.card
  refines : RefinementV view
  accepts : HonestAcceptedV submission view
  trace : Trace
  masking : Mask

variable {view Trace Mask}

theorem certificate_of_remaining93 (b : Bridges93 view Trace Mask) (h : Remaining93 view Trace Mask) :
    CommitGolf.Certificate submission 66688 1196256162 OPEN93 where
  admission := image_admission
  machineSuccess := machine_successAt h.commit h.opening
  termination := terminationAt h.commit h.opening h.termination
  completeness := completeness_ofV h.refines h.accepts
  honestBudgets := honest_budgetsAt h.commit h.opening h.checkCalls
  proofSize := proof_sizeAt h.opening
  proverCycles := prover_cyclesAt h.commit h.opening
  binding := b.bindingOf h.trace h.masking
  hidingProperty := b.hidingOf h.refines

end Skeleton

/-- The P93 honest view (SPEC). -/
abbrev View93 : TranscriptView120 := GradedParent.P93.honestView93 GradedParent.P93.builder93
/-- The P93 refinement (SPEC's `Refinement93`). -/
abbrev Refinement : Prop := GradedParent.P93.Refinement93 submission.scheme
theorem refinement_eq : Refinement = RefinementV View93 := rfl


/-- Security bridges, discharged (HIDE: `p93_scheme_hiding`; BIND: `binding93`). -/
theorem bridges93 : Bridges93 View93 (AcceptedTrace93 submission) MaskBound :=
  ⟨fun h => GradedParent.P93.p93_scheme_hiding _ h, binding93 submission⟩

/-- What is left for P93: machine and value facts about the three images. -/
abbrev Remaining : Prop := Remaining93 View93 (AcceptedTrace93 submission) MaskBound

theorem certificate_of_remaining (h : Remaining) :
    CommitGolf.Certificate submission 66688 1196256162 OPEN93 :=
  certificate_of_remaining93 bridges93 h

/-! Discharged machine facts (CHECK). -/
theorem checker_terminates : CheckTerminates submission := C19B.termination

theorem checker_budget (o : Oracle) (x : CheckInput) :
    (checkObservation submission o x).2 ≤ 100 * x.positions.card := C19B.checkCalls o x

/-! Discharged commitment resource fact (COMMIT). -/
theorem commit_facts : CommitFacts submission 1196256162 := C19B.Prover.commit

/-- Certificate from the parts still open (as of 02:10 UTC):
`opening` (OPEN: OpenBound93), `refines` (= `C19B.Op.refinement93 C20A.commit_meaning93_op open_meaning93`; needs
C19B.Semantics to compile under P93, i.e. OPEN's opener run for `coin_free`, and OPEN's `OpenMeaning93`),
`accepts` (CHECK: C20E), `pre` (CHECK: C20C.PreRecordSpec), `perm` (CHECK: G93.PermSpec, permutation-cap stage). -/
theorem certificate_of_parts (opening : OpenRunsAt submission OPEN93 66688) (refines : Refinement)
    (accepts : HonestAcceptedV submission View93) (pre : C20C.PreRecordSpec) (perm : G93.PermSpec) :
    CommitGolf.Certificate submission 66688 1196256162 OPEN93 :=
  certificate_of_remaining
    ⟨commit_facts, opening, checker_terminates, checker_budget, refines, accepts,
     G93.accepted_trace93 pre perm, CommitGolf.Challenge.masking⟩

/-- Opener facts from OPEN's `opening93`, modulo its one named hypothesis `RecordsKeepQueue`. -/
theorem open_runs93 (q : C19B.Op.RecordsKeepQueue) : OpenRunsAt submission OPEN93 66688 :=
  C19B.Op.opening93 q

/-- Certificate with COMMIT's semantic side plugged in (02:45 UTC). Holes:
`q` (OPEN: records preserve the frontier queue), `om` (OPEN: C20B value side, `OpenMeaning93`),
`accepts` (CHECK: C20E), `pre` (CHECK: C20C.PreRecordSpec), `perm` (CHECK: G93.PermSpec). -/
theorem certificate_of_holes (q : C19B.Op.RecordsKeepQueue) (om : C19B.Op.OpenMeaning93)
    (accepts : HonestAcceptedV submission View93) (pre : C20C.PreRecordSpec) (perm : G93.PermSpec) :
    CommitGolf.Certificate submission 66688 1196256162 OPEN93 :=
  certificate_of_parts (open_runs93 q) (C19B.Op.refinement93 q C20A.commit_meaning93_op om) accepts pre perm

/-- Certificate with OPEN's `recordsKeepQueue` and CHECK's `perm_spec` plugged in (03:10 UTC). Holes:
`om` (OPEN/C20B value side, `OpenMeaning93`), `accepts` (CHECK: C20E), `pre` (CHECK: C20C.PreRecordSpec). -/
theorem certificate_of_three (om : C19B.Op.OpenMeaning93)
    (accepts : HonestAcceptedV submission View93) (pre : C20C.PreRecordSpec) :
    CommitGolf.Certificate submission 66688 1196256162 OPEN93 :=
  certificate_of_holes C19B.Op.recordsKeepQueue om accepts pre G93.perm_spec

/-! Final form (when the pieces land):
theorem certificate :
    CommitGolf.Certificate CommitGolf.Challenge.submission 66688 1196256162 OPEN93 :=
  certificate_of_remaining
    ⟨C19B.Prover.commit, <OpenRunsAt _ 125642 66688 : OPEN>, C19B.termination, C19B.checkCalls,
     C19B.Op.refinement93 <CommitMeaning93 : COMMIT> <OpenMeaning93 : OPEN>,
     <HonestAcceptedV _ View93 : CHECK>, <AcceptedTrace93 _ : CHECK RecordedPaths93>, CommitGolf.Challenge.masking⟩ -/

/-- **The P93 certificate.** Value side of the opener: OPEN's `C20B.open_meaning93`; honest acceptance: ACC's
`A93.accepts_of_prefixM` with FIN's honest prefix `C20P.prefixM`; pre-record: `C20P.pre_record`. -/
theorem certificate : CommitGolf.Certificate CommitGolf.Challenge.submission 66688 1196256162 125642 :=
  certificate_of_three C20B.open_meaning93 (A93.accepts_of_prefixM C20P.prefixM) C20P.pre_record

end CommitGolf.Challenge
