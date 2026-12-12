import CommitGolfCandidate.CountingCoins
import CommitGolfCandidate.Machine

namespace GradedFusion.ResourceContract
open CommitGolf CommitGolf.Riscv CommitGolfCandidate OracleComp

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

local instance {α : Type} : MeasurableSpace α := ⊤

/-- The opener may make oracle calls (the paired opener inverts one stored reply per position), so its
facts speak of every reachable result. -/
structure OpeningFacts (s : Submission) : Prop where
  runs : ∀ (oracle : Oracle) (trapdoor : s.scheme.Trapdoor) (positions : Positions) (result : Execution × Nat),
    result ∈ support (oracle.run (s.run .opening (trapdoor, positions))) → result.1.exit = .success ∧
    s.openingSucceeded result.1 = true ∧ result.1.oracleCalls ≤ OPEN_BUDGET positions.card ∧
    (positions.card = BATCH → result.1.cycles ≤ 140295 ∧ (s.readProof result.1).length ≤ 66760)

structure CheckerFacts (s : Submission) : Prop where
  terminates : ∀ (o : Oracle) (i : CheckInput) (p : Execution × Nat), p ∈ support (o.run (s.run .check i)) →
    p.1.exit ≠ .unfinished
  queryBudget : ∀ (o : Oracle) (i : CheckInput),
    (o.eval (s.scheme.check i.commitment i.positions i.values i.proof)).2 ≤ 100*i.positions.card

variable {s : Submission} {commitCycles : Nat}
variable (commit : ∀ (oracle : Oracle) (message : Message) (result : Execution × Nat),
  result ∈ support (oracle.run (s.run .commit message)) →
  result.1.exit = .success ∧ result.1.cycles = commitCycles ∧ result.1.oracleCalls = 84186367)

include commit in
private theorem scheme_commit_budget (oracle : Oracle) (message : Message)
    (result : (Commitment × s.scheme.Trapdoor) × Nat)
    (reached : result ∈ support (oracle.run (s.scheme.commit message))) :
    result.2 ≤ COMMIT_BUDGET := by
  change result ∈ support (oracle.run (s.readCommit <$> s.run .commit message)) at reached
  rw [oracle_run_map oracle s.readCommit, support_map] at reached
  obtain ⟨execution,execReached,same⟩ := reached
  have actual := commit oracle message execution execReached
  have calls := execute_counted_with_coins oracle (s.image .commit) (s.steps .commit)
    (s.initialState .commit message) true execution execReached
  have equal : execution.2 = result.2 := congrArg Prod.snd same
  rw [← equal, ← calls, actual.2.2]
  decide

private theorem opening_run (opens : OpeningFacts s) (oracle : Oracle) (trapdoor : s.scheme.Trapdoor) (positions : Positions)
    (opened : Execution × Nat) (reached : opened ∈ support (oracle.run (s.run .opening (trapdoor,positions)))) :
    opened.1.exit = .success ∧ s.openingSucceeded opened.1 = true ∧
    (positions.card = BATCH → opened.1.cycles ≤ 140295 ∧ (s.readProof opened.1).length ≤ 66760) := by
  obtain ⟨success, succeeded, _, scored⟩ := opens.runs oracle trapdoor positions opened reached
  exact ⟨success, succeeded, scored⟩

/-- An honest opening's counted calls and proof bytes. -/
private theorem scheme_open_budget (opens : OpeningFacts s) (oracle : Oracle) (trapdoor : s.scheme.Trapdoor)
    (positions : Positions) (opened : Proof × Nat)
    (reached : opened ∈ support (oracle.run (s.scheme.opening trapdoor positions))) :
    opened.2 ≤ OPEN_BUDGET positions.card ∧ (positions.card = BATCH → opened.1.length ≤ 66760) := by
  change opened ∈ support (oracle.run (s.readProof <$> s.run .opening (trapdoor,positions))) at reached
  rw [oracle_run_map oracle s.readProof, support_map] at reached
  obtain ⟨execution, execReached, same⟩ := reached
  have calls := execute_counted_with_coins oracle (s.image .opening) (s.steps .opening)
    (s.initialState .opening (trapdoor,positions)) true execution execReached
  have facts := opens.runs oracle trapdoor positions execution execReached
  subst same
  refine ⟨?_, fun batch => (facts.2.2.2 batch).2⟩
  change execution.2 ≤ _
  rw [← calls]
  exact facts.2.2.1

include commit in
private theorem honest_machine_resources (opens : OpeningFacts s) (oracle : Oracle) (message : Message) (positions : Positions)
    (result : MachineResult × Nat) (reached : result ∈ support (oracle.run (s.honestMachine message positions))) :
    result.1.success = true ∧
      (positions.card = BATCH → result.1.commitCycles ≤ commitCycles ∧ result.1.openingCycles ≤ 140295) := by
  change result ∈ support (oracle.run (do
    let committed ← s.run .commit message
    let opened ← s.run .opening ((s.readCommit committed).2,positions)
    pure ⟨committed.exit == Exit.success && s.openingSucceeded opened,
      committed.cycles,opened.cycles,(s.readProof opened).length⟩)) at reached
  rw [oracle_run_bind] at reached
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨committed,commitReached,mid,midReached,rfl⟩ := reached
  rw [oracle_run_bind] at midReached
  simp only [mem_support_bind_iff,oracle_run_pure,support_pure,Set.mem_singleton_iff] at midReached
  obtain ⟨opened,openReached,_,rfl,rfl⟩ := midReached
  have finished := commit oracle message committed commitReached
  have physical := opening_run opens oracle (s.readCommit committed.1).2 positions opened openReached
  dsimp only
  constructor
  · simp only [finished.1,beq_self_eq_true,physical.2.1,Bool.and_true]
  · intro batch
    exact ⟨finished.2.1.le,(physical.2.2 batch).1⟩

include commit in
theorem machine_success (opens : OpeningFacts s) : s.MachineSuccess := by
  intro oracle message positions
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  exact (honest_machine_resources commit opens oracle message positions result reached).1

include commit in
theorem prover_cycles (opens : OpeningFacts s) : s.ProverCycles commitCycles 140295 := by
  intro oracle message positions batch
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  exact (honest_machine_resources commit opens oracle message positions result reached).2 batch

include commit in
theorem termination (opens : OpeningFacts s) (checks : CheckerFacts s) : s.Termination := by
  intro oracle program input
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  cases program with
  | commit =>
    rw [(commit oracle input result reached).1]
    decide
  | opening =>
    rw [(opening_run opens oracle input.1 input.2 result reached).1]
    decide
  | check => exact checks.terminates oracle input result reached

include commit in
theorem honest_budgets (opens : OpeningFacts s) (checks : CheckerFacts s) : s.scheme.HonestBudgets := by
  intro oracle message positions
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  simp only [Scheme.honest,mem_support_bind_iff] at reached
  obtain ⟨⟨⟨root,trapdoor⟩,calls⟩,committed,⟨proof,openCalls⟩,opening,remainder⟩ := reached
  have opened := scheme_open_budget opens oracle trapdoor positions (proof,openCalls) opening
  simp only [support_pure,Set.mem_singleton_iff] at remainder
  subst result
  let input : CheckInput := ⟨root,positions,message.restrict positions,proof⟩
  have checked : (oracle.eval (s.scheme.check input.commitment input.positions input.values input.proof)).2 ≤
      100*positions.card := by
    exact checks.queryBudget oracle input
  exact ⟨scheme_commit_budget commit oracle message _ committed,opened.1,checked⟩

theorem proof_size (opens : OpeningFacts s) : s.scheme.ProofSize 66760 := by
  intro oracle message positions batch
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro result reached
  simp only [Scheme.honest,mem_support_bind_iff] at reached
  obtain ⟨⟨⟨root,trapdoor⟩,calls⟩,_,⟨proof,openCalls⟩,opening,remainder⟩ := reached
  have opened := scheme_open_budget opens oracle trapdoor positions (proof,openCalls) opening
  simp only [support_pure,Set.mem_singleton_iff] at remainder
  subst result
  exact opened.2 batch

end GradedFusion.ResourceContract
