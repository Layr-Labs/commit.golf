import CommitGolfCandidate.GradedReference.C8Open
import CommitGolfCandidate.GradedReference.C6Budget
import CommitGolfCandidate.GradedReference.C7Main
import CommitGolfCandidate.GradedReference.CountingCoins
import CommitGolfCandidate.GradedReference.CheckEvaluation
import CommitGolfCandidate.GradedReference.TwoPermutationCheckerRecording
import CommitGolfCandidate.GradedReference.TwoPermutationCheckerReplay
import CommitGolf.Statements
import CommitGolfCandidate.GradedReference.TwoPermutationHidingBridge
import CommitGolfCandidate.GradedReference.C8Spec

/-! # C8: official certificate fields from the opener theorem

`C8.opening_runs` has exactly the shape of the leader's `OpeningFacts.runs`
(`TwoPermutationPackedCertificate`), with the candidate's constants 52,448 cycles and 66,760 bytes.
The leader's assembly lemmas are generic in the submission; they are restated here for those
constants (their proofs are the leader's, unchanged in substance) and instantiated for the official
`GradedReferenceImage.submission` regenerated from the frozen C4 `programs.json`.

* `proofSize`: the official `Scheme.ProofSize 66760` — **unconditional**.
* `honest_open_budget`: every honest opening makes at most `OPEN_BUDGET k` calls — unconditional.
* `machineSuccess_of_commit`, `proverCycles_of_commit`, `honestBudgets_of_commit`,
  `termination_of`: the official fields, from the single commit-run premise `CommitFacts`
  (and, for termination, the check-image premise `CheckTerminates`).
* `certificate_of_remaining`: the official `Certificate GradedReferenceImage.submission 66760 1270420997 52448`
  from exactly the premises still open — `Admission`, `CommitFacts`, `CheckTerminates`,
  `Completeness` and `Hiding`. Binding is `C7.binding`; proof size, opening cycles, opening success
  and the opening/check budgets are the checked C6/C8 results. This is a reduction, not a
  certificate: its premises are open obligations (`COMMIT_C8_OPEN_OBLIGATIONS.md`).
* `completeness_of`: the official `Completeness` from the transcript refinement
  `C3PTranscriptRefines s.scheme c4Builder` (H1–H5) and honest acceptance by the check image of the
  corrected builder's view (`HonestAccepted`, Phase D) — the leader's argument at `C8.c4Builder`.
* `certificate_of_transcript`: the certificate from `Admission`, `CommitFacts`, `CheckTerminates`,
  the transcript refinement and `HonestAccepted`; hiding then comes from the checked
  `c8_hiding_of_refines`. -/

namespace GradedParent.C8
open CommitGolf CommitGolf.Riscv GradedParent OracleComp GradedTwoPermutation GradedTwoPermutation.Sampling

set_option autoImplicit false

/-- `GradedParent.writer_support` (leader `Machine.lean`), restated verbatim so that the
leader's own submission modules need not be imported. -/
theorem writer_support' (impl : QueryImpl World (AddWriterT Nat ProbComp))
    {α : Type} (computation : OracleComp World α) (result : α × Multiplicative Nat)
    (reachable : result ∈ support (simulateQ impl computation).run) :
    result.1 ∈ support computation := by
  induction computation using OracleComp.inductionOn generalizing result with
  | pure value =>
    simp only [simulateQ_pure, WriterT.run_pure, support_pure, Set.mem_singleton_iff] at reachable
    subst result
    simp
  | query_bind query continuation ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind,
      support_bind, support_map, Set.mem_iUnion, exists_prop, Set.mem_image] at reachable
    obtain ⟨⟨answer, cost⟩, _, ⟨value, extra⟩, reached, rfl⟩ := reachable
    exact (mem_support_bind_iff _ _ _).mpr
      ⟨answer, mem_support_query query answer, ih answer (value, extra) reached⟩

/-! ### Premises still open -/

/-- The commit-run premise: every commitment execution succeeds within `commitCycles` cycles and
the official commit budget. (D2/D3/D5/D7 commit side.) -/
def CommitFacts (s : Submission) (commitCycles : Nat) : Prop :=
  ∀ (message : Message) (result : Execution), result ∈ support (s.run .commit message) →
    result.exit = .success ∧ result.cycles ≤ commitCycles ∧ result.oracleCalls ≤ COMMIT_BUDGET

/-- The check-image termination premise (D3 check side): the counted check never runs out of fuel. -/
def CheckTerminates (s : Submission) : Prop :=
  ∀ (oracle : Oracle) (input : CheckInput), (Checker.checkObservation s oracle input).1.1.exit ≠ .unfinished

/-- The check input of the corrected builder's honest view (the leader's `honestCheckInput` at
`C8.c4Builder`). -/
def honestCheckInput (oracle : Oracle) (message : Message) (positions : Positions)
    (salts : CompleteSaltTape) : CheckInput :=
  let view := c3pHonestView c4Builder oracle.compression
    (BiPermutation.equiv Block oracle.permutation) message positions salts
  ⟨view.1, positions, message.restrict positions, view.2⟩

/-- The check image accepts the corrected builder's honest view (Phase D, functional decoding). -/
def HonestAccepted (s : Submission) : Prop :=
  ∀ (oracle : Oracle) (message : Message) (positions : Positions) (salts : CompleteSaltTape),
    (Checker.checkObservation s oracle (honestCheckInput oracle message positions salts)).1.1.exit = .success

/-- The opener facts with the candidate's constants (the leader's `OpeningFacts.runs`). -/
def OpenRuns (s : Submission) : Prop :=
  ∀ (trapdoor : s.scheme.Trapdoor) (positions : Positions) (result : Execution),
    result ∈ support (s.run .opening (trapdoor, positions)) → result.exit = .success ∧
    s.openingSucceeded result = true ∧ result.oracleCalls ≤ OPEN_BUDGET positions.card ∧
    (positions.card = BATCH → result.cycles ≤ 52448 ∧ (s.readProof result).length ≤ 66760)

/-- **Checked:** the frozen opening image satisfies `OpenRuns` (`C8.opening_runs`). -/
theorem openRuns : OpenRuns GradedReferenceImage.submission := opening_runs

/-! ### Generic assembly (the leader's lemmas at the candidate's constants) -/

section Generic
variable {s : Submission}

theorem scheme_check_observation' (oracle : Oracle) (input : CheckInput) :
    oracle.eval (s.scheme.check input.commitment input.positions input.values input.proof) =
      let observed := Checker.checkObservation s oracle input
      (observed.1.1.exit == .success, observed.2) := by
  rw [scheme_check_evaluation]
  have erase := Checker.check_record_erase oracle (s.run .check input)
  rw [← erase]
  rfl

theorem counted_check_observation' (oracle : Oracle) (input : CheckInput) :
    oracle.run (s.run .check input) =
      let observed := Checker.checkObservation s oracle input
      pure (observed.1.1, observed.2) := by
  have erase := Checker.check_record_erase oracle (s.run .check input)
  dsimp only [Checker.checkObservation] at ⊢
  erw [erase]
  by_cases valid : input.proof.length ≤ s.sizes.proof
  · have run : s.run .check input = execute (s.image .check) (s.steps .check)
        (s.initialState .check input) false := by
      simp only [Submission.run, valid, decide_true, ite_true]
      rfl
    erw [run, execute_check_evaluation]
  · have run : s.run .check input = pure ⟨.failure, initialMachine, 0, 0⟩ := by
      simp only [Submission.run, valid, decide_false, Bool.false_eq_true, ite_false]
    erw [run, oracle_run_pure, check_evaluation_pure]

theorem scheme_commit_budget' {commitCycles : Nat} (commit : CommitFacts s commitCycles)
    (oracle : Oracle) (message : Message) (result : (Commitment × s.scheme.Trapdoor) × Nat)
    (reached : result ∈ support (oracle.run (s.scheme.commit message))) :
    result.2 ≤ COMMIT_BUDGET := by
  change result ∈ support (oracle.run (s.readCommit <$> s.run .commit message)) at reached
  rw [oracle_run_map oracle s.readCommit, support_map] at reached
  obtain ⟨execution, execReached, same⟩ := reached
  have actual := commit message execution.1
    (writer_support' (oracle.world.withAddCost Oracle.callCost) _ execution execReached)
  have calls := execute_counted_with_coins oracle (s.image .commit) (s.steps .commit)
    (s.initialState .commit message) true execution execReached
  have equal : execution.2 = result.2 := congrArg Prod.snd same
  rw [← equal, ← calls]
  exact actual.2.2

theorem scheme_open_budget' (opens : OpenRuns s) (oracle : Oracle) (trapdoor : s.scheme.Trapdoor)
    (positions : Positions) (opened : Proof × Nat)
    (reached : opened ∈ support (oracle.run (s.scheme.opening trapdoor positions))) :
    opened.2 ≤ OPEN_BUDGET positions.card ∧ (positions.card = BATCH → opened.1.length ≤ 66760) := by
  change opened ∈ support (oracle.run (s.readProof <$> s.run .opening (trapdoor, positions))) at reached
  rw [oracle_run_map oracle s.readProof, support_map] at reached
  obtain ⟨execution, execReached, same⟩ := reached
  have calls := execute_counted_with_coins oracle (s.image .opening) (s.steps .opening)
    (s.initialState .opening (trapdoor, positions)) true execution execReached
  have facts := opens trapdoor positions execution.1
    (writer_support' (oracle.world.withAddCost Oracle.callCost) _ execution execReached)
  subst same
  refine ⟨?_, fun batch => (facts.2.2.2 batch).2⟩
  change execution.2 ≤ _
  rw [← calls]
  exact facts.2.2.1

theorem honest_machine_resources' {commitCycles : Nat} (commit : CommitFacts s commitCycles)
    (opens : OpenRuns s) (message : Message) (positions : Positions)
    (result : MachineResult) (reached : result ∈ support (s.honestMachine message positions)) :
    result.success = true ∧
      (positions.card = BATCH → result.commitCycles ≤ commitCycles ∧ result.openingCycles ≤ 52448) := by
  change result ∈ support (do
    let committed ← s.run .commit message
    let opened ← s.run .opening ((s.readCommit committed).2, positions)
    pure ⟨committed.exit == Exit.success && s.openingSucceeded opened,
      committed.cycles, opened.cycles, (s.readProof opened).length⟩) at reached
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨committed, commitReached, opened, openReached, rfl⟩ := reached
  have finished := commit message committed commitReached
  have physical := opens (s.readCommit committed).2 positions opened openReached
  constructor
  · simp only [finished.1, beq_self_eq_true, physical.2.1, Bool.and_true]
  · intro batch
    exact ⟨finished.2.1, (physical.2.2.2 batch).1⟩

theorem proof_size' (opens : OpenRuns s) : s.scheme.ProofSize 66760 := by
  intro oracle message positions batch
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  simp only [Scheme.honest, mem_support_bind_iff] at reached
  obtain ⟨⟨⟨root, trapdoor⟩, calls⟩, _, ⟨proof, openCalls⟩, opening, remainder⟩ := reached
  have opened := scheme_open_budget' opens oracle trapdoor positions (proof, openCalls) opening
  simp only [support_pure, Set.mem_singleton_iff] at remainder
  subst result
  exact opened.2 batch

theorem machine_success' {commitCycles : Nat} (commit : CommitFacts s commitCycles) (opens : OpenRuns s) :
    s.MachineSuccess := by
  intro oracle message positions
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  exact (honest_machine_resources' commit opens message positions result.1
    (writer_support' (oracle.world.withAddCost Oracle.callCost) _ result reached)).1

theorem prover_cycles' {commitCycles : Nat} (commit : CommitFacts s commitCycles) (opens : OpenRuns s) :
    s.ProverCycles commitCycles 52448 := by
  intro oracle message positions batch
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  exact (honest_machine_resources' commit opens message positions result.1
    (writer_support' (oracle.world.withAddCost Oracle.callCost) _ result reached)).2 batch

theorem termination' {commitCycles : Nat} (commit : CommitFacts s commitCycles) (opens : OpenRuns s)
    (checks : CheckTerminates s) : s.Termination := by
  intro oracle program input
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  have execution := writer_support' (oracle.world.withAddCost Oracle.callCost) _ result reached
  cases program with
  | commit =>
    rw [(commit input result.1 execution).1]
    decide
  | opening =>
    rw [(opens input.1 input.2 result.1 execution).1]
    decide
  | check =>
    erw [counted_check_observation' oracle input] at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    subst result
    exact checks oracle input

theorem honest_budgets' {commitCycles : Nat} (commit : CommitFacts s commitCycles) (opens : OpenRuns s)
    (budget : ∀ (oracle : Oracle) (input : CheckInput),
      (Checker.checkObservation s oracle input).2 ≤ 100 * input.positions.card) :
    s.scheme.HonestBudgets := by
  intro oracle message positions
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  simp only [Scheme.honest, mem_support_bind_iff] at reached
  obtain ⟨⟨⟨root, trapdoor⟩, calls⟩, committed, ⟨proof, openCalls⟩, opening, remainder⟩ := reached
  have opened := scheme_open_budget' opens oracle trapdoor positions (proof, openCalls) opening
  simp only [support_pure, Set.mem_singleton_iff] at remainder
  subst result
  let input : CheckInput := ⟨root, positions, message.restrict positions, proof⟩
  have checked : (oracle.eval (s.scheme.check input.commitment input.positions input.values input.proof)).2 ≤
      100 * positions.card := by
    rw [scheme_check_observation']
    exact budget oracle input
  exact ⟨scheme_commit_budget' commit oracle message _ committed, opened.1, checked⟩

section Complete
local instance {α : Type} : MeasurableSpace α := ⊤

theorem honest_check_event' (scheme : Scheme) (oracle : Oracle) (message : Message) (positions : Positions) :
    (fun result : Scheme.HonestResult => result.accepted = true) <$> scheme.honest oracle message positions =
      (fun view : Commitment × Proof =>
        (oracle.eval (scheme.check view.1 positions (message.restrict positions) view.2)).1 = true) <$>
        fixedOracleRun oracle (executableTranscript scheme message positions) := by
  simp only [Scheme.honest, executableTranscript, fixed_oracle_run_bind,
    fixed_oracle_run_pure, map_bind, map_pure]
  simp only [fixedOracleRun, bind_map_left]

set_option linter.constructorNameAsVariable false in
/-- **Conditional completeness**: the leader's argument, at the corrected builder `C8.c4Builder`. -/
theorem completeness_of (refines : C3PTranscriptRefines s.scheme c4Builder) (accepts : HonestAccepted s) :
    s.scheme.Completeness := by
  intro oracle message positions
  rw [honest_check_event']
  rw [(refines oracle message positions).prEvent_eq]
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro view reached
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨salts, _, rfl⟩ := reached
  let input := honestCheckInput oracle message positions salts
  change (oracle.eval (s.scheme.check input.commitment input.positions input.values input.proof)).1 = true
  rw [scheme_check_observation']
  dsimp only
  erw [accepts oracle message positions salts]
  rfl

end Complete

end Generic

/-! ### The official fields for the concrete submission -/

/-- **Official proof size (D6), unconditional**: every honest opening of exactly `BATCH` positions of
the frozen candidate has at most 66,760 proof bytes, with probability one, for every oracle and
message. -/
theorem proofSize : GradedReferenceImage.submission.scheme.ProofSize 66760 := proof_size' openRuns

/-- **Honest opening budget, unconditional**: every honest opening makes at most `OPEN_BUDGET k`
counted calls (the opening part of `HonestBudgets`). -/
theorem honest_open_budget (oracle : Oracle) (trapdoor : GradedReferenceImage.submission.scheme.Trapdoor)
    (positions : Positions) (opened : Proof × Nat)
    (reached : opened ∈ support (oracle.run (GradedReferenceImage.submission.scheme.opening trapdoor positions))) :
    opened.2 ≤ OPEN_BUDGET positions.card :=
  (scheme_open_budget' openRuns oracle trapdoor positions opened reached).1

theorem machineSuccess_of_commit (commit : CommitFacts GradedReferenceImage.submission 1270420997) :
    GradedReferenceImage.submission.MachineSuccess := machine_success' commit openRuns

theorem proverCycles_of_commit (commit : CommitFacts GradedReferenceImage.submission 1270420997) :
    GradedReferenceImage.submission.ProverCycles 1270420997 52448 := prover_cycles' commit openRuns

theorem honestBudgets_of_commit (commit : CommitFacts GradedReferenceImage.submission 1270420997) :
    GradedReferenceImage.submission.scheme.HonestBudgets :=
  honest_budgets' commit openRuns C6.structuralCheckBudget

theorem termination_of (commit : CommitFacts GradedReferenceImage.submission 1270420997)
    (checks : CheckTerminates GradedReferenceImage.submission) : GradedReferenceImage.submission.Termination :=
  termination' commit openRuns checks

/-- **The remaining-certificate reduction.** The official certificate at the candidate's claimed
figures follows from exactly the five premises still open. Binding (C7), proof size, opening
success, opening cycles and the opening and check call budgets (C6/C8) are discharged. -/
theorem certificate_of_remaining
    (admitted : GradedReferenceImage.submission.Admission)
    (commit : CommitFacts GradedReferenceImage.submission 1270420997)
    (checks : CheckTerminates GradedReferenceImage.submission)
    (complete : GradedReferenceImage.submission.scheme.Completeness)
    (hidden : GradedReferenceImage.submission.scheme.Hiding HIDING_ERROR) :
    Certificate GradedReferenceImage.submission 66760 1270420997 52448 where
  admission := admitted
  machineSuccess := machineSuccess_of_commit commit
  termination := termination_of commit checks
  completeness := complete
  honestBudgets := honestBudgets_of_commit commit
  proofSize := proofSize
  proverCycles := proverCycles_of_commit commit
  binding := C7.binding
  hidingProperty := hidden

/-- **The transcript reduction.** With the transcript refinement (H1–H5) and honest acceptance
(Phase D), completeness and hiding follow (`completeness_of`, `c8_hiding_of_refines`), so the
official certificate at the claimed figures needs exactly `Admission`, `CommitFacts`,
`CheckTerminates`, the refinement and `HonestAccepted`. -/
theorem certificate_of_transcript
    (admitted : GradedReferenceImage.submission.Admission)
    (commit : CommitFacts GradedReferenceImage.submission 1270420997)
    (checks : CheckTerminates GradedReferenceImage.submission)
    (refines : C3PTranscriptRefines GradedReferenceImage.submission.scheme c4Builder)
    (accepts : HonestAccepted GradedReferenceImage.submission) :
    Certificate GradedReferenceImage.submission 66760 1270420997 52448 :=
  certificate_of_remaining admitted commit checks (completeness_of refines accepts)
    (c8_hiding_of_refines GradedReferenceImage.submission.scheme refines)

end GradedParent.C8
