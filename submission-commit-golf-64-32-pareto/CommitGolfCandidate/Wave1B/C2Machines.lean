import CommitGolfCandidate.C18.Machines
import CommitGolfCandidate.Wave1B.C2Spec

/-! c2 versions of the C18 machine interfaces: the opener bound at `BATCH = 128` is
`105634` cycles and `71680` bytes, and honest acceptance is stated for the c2 builder.
The generic assembly lemmas are the C18 ones at these constants. -/
namespace GradedParent.C18Machine
open GradedParent.C8 GradedTwoPermutation.Sampling.Wave1B
open CommitGolf CommitGolf.Riscv GradedParent OracleComp GradedTwoPermutation GradedTwoPermutation.Sampling
set_option autoImplicit false

def honestCheckInputC2 (oracle : Oracle) (message : Message) (positions : Positions)
    (salts : CompleteSaltTape) : CheckInput :=
  let view := GradedTwoPermutation.Sampling.C18.honestView c2Builder oracle.compression
    (BiPermutation.equiv Block oracle.permutation) message positions salts
  ⟨view.1, positions, message.restrict positions, view.2⟩

def HonestAcceptedC2 (s : Submission) : Prop :=
  ∀ (oracle : Oracle) (message : Message) (positions : Positions) (salts : CompleteSaltTape),
    (Checker.checkObservation s oracle (honestCheckInputC2 oracle message positions salts)).1.1.exit = .success

def OpenRunsC2 (s : Submission) : Prop :=
  ∀ (trapdoor : s.scheme.Trapdoor) (positions : Positions) (result : Execution),
    result ∈ support (s.run .opening (trapdoor, positions)) → result.exit = .success ∧
    s.openingSucceeded result = true ∧ result.oracleCalls ≤ OPEN_BUDGET positions.card ∧
    (positions.card = BATCH → result.cycles ≤ 105634 ∧ (s.readProof result).length ≤ 71680)

section Generic
variable {s : Submission}

theorem scheme_open_budget_c2 (opens : OpenRunsC2 s) (oracle : Oracle) (trapdoor : s.scheme.Trapdoor)
    (positions : Positions) (opened : Proof × Nat)
    (reached : opened ∈ support (oracle.run (s.scheme.opening trapdoor positions))) :
    opened.2 ≤ OPEN_BUDGET positions.card ∧ (positions.card = BATCH → opened.1.length ≤ 71680) := by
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

theorem honest_machine_resources_c2 {commitCycles : Nat} (commit : CommitFacts s commitCycles)
    (opens : OpenRunsC2 s) (message : Message) (positions : Positions)
    (result : MachineResult) (reached : result ∈ support (s.honestMachine message positions)) :
    result.success = true ∧
      (positions.card = BATCH → result.commitCycles ≤ commitCycles ∧ result.openingCycles ≤ 105634) := by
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

theorem proof_size_c2 (opens : OpenRunsC2 s) : s.scheme.ProofSize 71680 := by
  intro oracle message positions batch
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  simp only [Scheme.honest, mem_support_bind_iff] at reached
  obtain ⟨⟨⟨root, trapdoor⟩, calls⟩, _, ⟨proof, openCalls⟩, opening, remainder⟩ := reached
  have opened := scheme_open_budget_c2 opens oracle trapdoor positions (proof, openCalls) opening
  simp only [support_pure, Set.mem_singleton_iff] at remainder
  subst result
  exact opened.2 batch

theorem machine_success_c2 {commitCycles : Nat} (commit : CommitFacts s commitCycles) (opens : OpenRunsC2 s) :
    s.MachineSuccess := by
  intro oracle message positions
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  exact (honest_machine_resources_c2 commit opens message positions result.1
    (writer_support' (oracle.world.withAddCost Oracle.callCost) _ result reached)).1

theorem prover_cycles_c2 {commitCycles : Nat} (commit : CommitFacts s commitCycles) (opens : OpenRunsC2 s) :
    s.ProverCycles commitCycles 105634 := by
  intro oracle message positions batch
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  exact (honest_machine_resources_c2 commit opens message positions result.1
    (writer_support' (oracle.world.withAddCost Oracle.callCost) _ result reached)).2 batch

theorem termination_c2 {commitCycles : Nat} (commit : CommitFacts s commitCycles) (opens : OpenRunsC2 s)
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

theorem honest_budgets_c2 {commitCycles : Nat} (commit : CommitFacts s commitCycles) (opens : OpenRunsC2 s)
    (budget : ∀ (oracle : Oracle) (input : CheckInput),
      (Checker.checkObservation s oracle input).2 ≤ 100 * input.positions.card) :
    s.scheme.HonestBudgets := by
  intro oracle message positions
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  simp only [Scheme.honest, mem_support_bind_iff] at reached
  obtain ⟨⟨⟨root, trapdoor⟩, calls⟩, committed, ⟨proof, openCalls⟩, opening, remainder⟩ := reached
  have opened := scheme_open_budget_c2 opens oracle trapdoor positions (proof, openCalls) opening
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

set_option linter.constructorNameAsVariable false in
theorem completeness_of_c2
    (refines : TranscriptRefinesView s.scheme (GradedTwoPermutation.Sampling.C18.honestView c2Builder))
    (accepts : HonestAcceptedC2 s) :
    s.scheme.Completeness := by
  intro oracle message positions
  rw [honest_check_event']
  rw [(refines oracle message positions).prEvent_eq]
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro view reached
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨salts, _, rfl⟩ := reached
  let input := honestCheckInputC2 oracle message positions salts
  change (oracle.eval (s.scheme.check input.commitment input.positions input.values input.proof)).1 = true
  rw [scheme_check_observation']
  dsimp only
  erw [accepts oracle message positions salts]
  rfl
end Complete

end Generic
end GradedParent.C18Machine
