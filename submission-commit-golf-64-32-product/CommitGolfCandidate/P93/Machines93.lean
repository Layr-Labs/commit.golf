import CommitGolfCandidate.C18.Machines

/-! P93 machine interfaces: `C18/Machines.lean` with the opening-cycle bound `O`, the proof-byte bound `B`
and the honest transcript view as parameters (R1 hard-codes 126347, 66736 and `honestView c4Builder120`).
The constant-free lemmas of `C18/Machines.lean` are reused unchanged. -/
namespace P93.Machine
open GradedParent.C18Machine GradedParent.C8
open CommitGolf CommitGolf.Riscv GradedParent OracleComp GradedTwoPermutation GradedTwoPermutation.Sampling

set_option autoImplicit false

/-- The opener facts with opening bound `O` and proof-byte bound `B`. -/
def OpenRunsAt (s : Submission) (O B : Nat) : Prop :=
  ∀ (trapdoor : s.scheme.Trapdoor) (positions : Positions) (result : Execution),
    result ∈ support (s.run .opening (trapdoor, positions)) → result.exit = .success ∧
    s.openingSucceeded result = true ∧ result.oracleCalls ≤ OPEN_BUDGET positions.card ∧
    (positions.card = BATCH → result.cycles ≤ O ∧ (s.readProof result).length ≤ B)

/-- The check input of an honest transcript view. -/
def honestCheckInputV (view : GradedTwoPermutation.Sampling.C18.TranscriptView120)
    (oracle : Oracle) (message : Message) (positions : Positions)
    (salts : GradedTwoPermutation.Sampling.C18.CompleteSaltTape120) : CheckInput :=
  let v := view oracle.compression (BiPermutation.equiv Block oracle.permutation) message positions salts
  ⟨v.1, positions, message.restrict positions, v.2⟩

/-- The check image accepts the honest view `view`. -/
def HonestAcceptedV (s : Submission) (view : GradedTwoPermutation.Sampling.C18.TranscriptView120) : Prop :=
  ∀ (oracle : Oracle) (message : Message) (positions : Positions)
    (salts : GradedTwoPermutation.Sampling.C18.CompleteSaltTape120),
    (Checker.checkObservation s oracle (honestCheckInputV view oracle message positions salts)).1.1.exit = .success

section Generic
variable {s : Submission} {O B : Nat}

theorem scheme_open_budgetAt (opens : OpenRunsAt s O B) (oracle : Oracle) (trapdoor : s.scheme.Trapdoor)
    (positions : Positions) (opened : Proof × Nat)
    (reached : opened ∈ support (oracle.run (s.scheme.opening trapdoor positions))) :
    opened.2 ≤ OPEN_BUDGET positions.card ∧ (positions.card = BATCH → opened.1.length ≤ B) := by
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

theorem honest_machine_resourcesAt {commitCycles : Nat} (commit : CommitFacts s commitCycles)
    (opens : OpenRunsAt s O B) (message : Message) (positions : Positions)
    (result : MachineResult) (reached : result ∈ support (s.honestMachine message positions)) :
    result.success = true ∧
      (positions.card = BATCH → result.commitCycles ≤ commitCycles ∧ result.openingCycles ≤ O) := by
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

theorem proof_sizeAt (opens : OpenRunsAt s O B) : s.scheme.ProofSize B := by
  intro oracle message positions batch
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  simp only [Scheme.honest, mem_support_bind_iff] at reached
  obtain ⟨⟨⟨root, trapdoor⟩, calls⟩, _, ⟨proof, openCalls⟩, opening, remainder⟩ := reached
  have opened := scheme_open_budgetAt opens oracle trapdoor positions (proof, openCalls) opening
  simp only [support_pure, Set.mem_singleton_iff] at remainder
  subst result
  exact opened.2 batch

theorem machine_successAt {commitCycles : Nat} (commit : CommitFacts s commitCycles)
    (opens : OpenRunsAt s O B) : s.MachineSuccess := by
  intro oracle message positions
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  exact (honest_machine_resourcesAt commit opens message positions result.1
    (writer_support' (oracle.world.withAddCost Oracle.callCost) _ result reached)).1

theorem prover_cyclesAt {commitCycles : Nat} (commit : CommitFacts s commitCycles)
    (opens : OpenRunsAt s O B) : s.ProverCycles commitCycles O := by
  intro oracle message positions batch
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  exact (honest_machine_resourcesAt commit opens message positions result.1
    (writer_support' (oracle.world.withAddCost Oracle.callCost) _ result reached)).2 batch

theorem terminationAt {commitCycles : Nat} (commit : CommitFacts s commitCycles)
    (opens : OpenRunsAt s O B) (checks : CheckTerminates s) : s.Termination := by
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

theorem honest_budgetsAt {commitCycles : Nat} (commit : CommitFacts s commitCycles)
    (opens : OpenRunsAt s O B)
    (budget : ∀ (oracle : Oracle) (input : CheckInput),
      (Checker.checkObservation s oracle input).2 ≤ 100 * input.positions.card) :
    s.scheme.HonestBudgets := by
  intro oracle message positions
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  simp only [Scheme.honest, mem_support_bind_iff] at reached
  obtain ⟨⟨⟨root, trapdoor⟩, calls⟩, committed, ⟨proof, openCalls⟩, opening, remainder⟩ := reached
  have opened := scheme_open_budgetAt opens oracle trapdoor positions (proof, openCalls) opening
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
/-- Completeness from a transcript refinement onto any honest view the checker accepts. -/
theorem completeness_ofV {view : GradedTwoPermutation.Sampling.C18.TranscriptView120}
    (refines : GradedTwoPermutation.Sampling.C18.TranscriptRefinesView120 s.scheme view)
    (accepts : HonestAcceptedV s view) : s.scheme.Completeness := by
  intro oracle message positions
  rw [honest_check_event']
  rw [(refines oracle message positions).prEvent_eq]
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro v reached
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨salts, _, rfl⟩ := reached
  let input := honestCheckInputV view oracle message positions salts
  change (oracle.eval (s.scheme.check input.commitment input.positions input.values input.proof)).1 = true
  rw [scheme_check_observation']
  dsimp only
  erw [accepts oracle message positions salts]
  rfl

end Complete
end Generic
end P93.Machine
