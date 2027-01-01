import CommitGolfCandidate.Graft.Machines
import CommitGolfCandidate.Graft.Hiding
import CommitGolfCandidate.Graft.Binding

/-! Certificate assembly for the graft (rival two-permutation leaf + our graded tree).

Every contract field is derived from the image obligations collected in `GraftObligations`:
* resources (admission, machine success, termination, budgets, cycles, proof bytes): `GraftMachine`,
  i.e. R1's `C18/Machines.lean` with free constants;
* completeness: counter-mode transcript refinement + the checker accepting the honest graft view;
* binding: `graft_binding` (`Graft/Binding.lean`, proved) from `GraftAcceptedTrace`;
* hiding: `graft_hiding` (`Graft/Hiding.lean`), the rival's `scheme_hiding_of_counter` at our builder.
No field needs anything else. -/

namespace CommitGolfCandidate.Graft
open CommitGolf OracleComp CommitGolfCandidate
open CommitGolfCandidate.Permutation.NonceChain (Key)

set_option autoImplicit false
set_option maxRecDepth 8192

/-- The honest check input of key `k`. -/
noncomputable def graftCheckInput (o : Oracle) (m : Message) (p : Positions) (k : Key) : CheckInput :=
  ⟨graftRoot o m k, p, m.restrict p, graftProof o m k p⟩

/-- **Checker obligation (completeness).** The checker image accepts the honest graft view for every key. -/
def GraftHonestAccepted (s : Submission) : Prop :=
  ∀ (o : Oracle) (m : Message) (p : Positions) (k : Key),
    (GradedTwoPermutation.Checker.checkObservation s o (graftCheckInput o m p k)).1.1.exit = .success

/-- The checker statement for arbitrary salt tapes (the form a checker proof usually gives); it implies the key form. -/
def GraftHonestAcceptedAll (s : Submission) : Prop :=
  ∀ (o : Oracle) (m : Message) (p : Positions) (salts : TwoPermutationPrototype.Sampling.CompleteSaltTape),
    let view := TwoPermutationPrototype.Sampling.pinnedHonestView graftBuilder o.compression (graftPerm o) m p salts
    (GradedTwoPermutation.Checker.checkObservation s o ⟨view.1, p, m.restrict p, view.2⟩).1.1.exit = .success

theorem GraftHonestAcceptedAll.keys {s : Submission} (h : GraftHonestAcceptedAll s) : GraftHonestAccepted s :=
  fun o m p k => h o m p (graftSalts o k)

section Complete
local instance graftCompleteDiscrete {α : Type} : MeasurableSpace α := ⊤

theorem graft_honest_check_event (scheme : Scheme) (oracle : Oracle) (message : Message) (positions : Positions) :
    (fun result : Scheme.HonestResult => result.accepted = true) <$> scheme.honest oracle message positions =
      (fun view : Commitment × Proof =>
        (oracle.eval (scheme.check view.1 positions (message.restrict positions) view.2)).1 = true) <$>
        fixedOracleRun oracle (TwoPermutationPrototype.Sampling.executableTranscript scheme message positions) := by
  simp only [Scheme.honest, TwoPermutationPrototype.Sampling.executableTranscript, fixed_oracle_run_bind,
    fixed_oracle_run_pure, map_bind, map_pure]
  simp only [fixedOracleRun, bind_map_left]

set_option linter.constructorNameAsVariable false in
theorem graft_completeness (s : Submission)
    (refines : TwoPermutationPrototype.Sampling.CounterTranscriptRefines s.scheme graftBuilder)
    (accepts : GraftHonestAccepted s) : s.scheme.Completeness := by
  intro oracle message positions
  rw [graft_honest_check_event]
  rw [(refines oracle message positions).prEvent_eq]
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro view reached
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨key, _, rfl⟩ := reached
  let input := graftCheckInput oracle message positions key
  change (oracle.eval (s.scheme.check input.commitment input.positions input.values input.proof)).1 = true
  rw [GradedParent.C18Machine.scheme_check_observation']
  dsimp only
  erw [accepts oracle message positions key]
  rfl

end Complete

/-- **Everything the graft images must supply.** Image workers fill these fields; nothing else is needed for
`CommitGolf.Certificate s proofBytes commitCycles openingCycles`. -/
structure GraftObligations (s : Submission) (proofBytes commitCycles openingCycles : Nat) where
  /-- `decide` on the images (R1: `CommitGolf.C18.admission`; rival: `p4_admitted`). -/
  admission : s.Admission
  /-- Commit image resources (C19B-style). -/
  commit : GradedParent.C18Machine.CommitFacts s commitCycles
  /-- Opener resources, success, proof length (C19B/Open-style). -/
  opening : GradedParent.GraftMachine.GraftOpenRuns s openingCycles proofBytes
  /-- Checker never runs out of fuel. -/
  termination : GradedParent.C18Machine.CheckTerminates s
  /-- Checker query budget. -/
  checkCalls : ∀ (o : Oracle) (x : CheckInput),
    (GradedTwoPermutation.Checker.checkObservation s o x).2 ≤ 100 * x.positions.card
  /-- Trapdoor invariant chosen by the image proof (e.g. "trapdoor memory holds `graftHeap` and the key"). -/
  Inv : Oracle → Message → Key → s.scheme.Trapdoor → Prop
  /-- Commit values: one uniform key, root `graftRoot`, trapdoor satisfying `Inv`. -/
  commitMeaning : GraftCommitMeaning s Inv
  /-- Opening values: coin-free, proof `graftProof`. -/
  openMeaning : GraftOpenMeaning s Inv
  /-- Checker accepts the honest view. -/
  accepts : GraftHonestAccepted s
  /-- Checker refinement for binding (`Graft/Binding.lean`). -/
  trace : GradedTwoPermutation.Sampling.C18.GraftAcceptedTrace s

theorem GraftObligations.refines {s : Submission} {proofBytes commitCycles openingCycles : Nat}
    (h : GraftObligations s proofBytes commitCycles openingCycles) :
    TwoPermutationPrototype.Sampling.CounterTranscriptRefines s.scheme graftBuilder :=
  graft_counter_refines s h.Inv h.commitMeaning h.openMeaning

/-- **The graft certificate** from its obligations. -/
theorem graft_certificate {s : Submission} {proofBytes commitCycles openingCycles : Nat}
    (h : GraftObligations s proofBytes commitCycles openingCycles) :
    CommitGolf.Certificate s proofBytes commitCycles openingCycles where
  admission := h.admission
  machineSuccess := GradedParent.GraftMachine.graft_machine_success h.commit h.opening
  termination := GradedParent.GraftMachine.graft_termination h.commit h.opening h.termination
  completeness := graft_completeness s h.refines h.accepts
  honestBudgets := GradedParent.GraftMachine.graft_honest_budgets h.commit h.opening h.checkCalls
  proofSize := GradedParent.GraftMachine.graft_proof_size h.opening
  proverCycles := GradedParent.GraftMachine.graft_prover_cycles h.commit h.opening
  binding := GradedTwoPermutation.Sampling.C18.graft_binding s h.trace
  hidingProperty := graft_hiding s h.Inv h.commitMeaning h.openMeaning

end CommitGolfCandidate.Graft
