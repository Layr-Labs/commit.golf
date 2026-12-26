import CommitGolfCandidate.ReconstructedHidingTranscript
import CommitGolfCandidate.ReconstructedSaltTable
import CommitGolfCandidate.ReconstructedYLeaf
import CommitGolfCandidate.ReconstructedYHidingBridge

/-! # Hiding with the RANDOM salt table and the Y leaf

The executable transcript averages over a uniform salt table (`SaltTable.Key`). Its 120-bit
projection is exactly the independent salt vector, so the hiding game equals the independent-salt
reference game `sampledIndependentY` (the F1 `HidingTape.sampledIndependent` with the Y honest view
`yHonestView`). Lane Y must bound that game for the Y leaf (`independent_hiding`). -/

namespace CommitGolfCandidate.Reconstruction.HidingTable
open CommitGolf OracleComp TwoPermutationPrototype.Sampling HidingTape
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048
local instance tableDiscrete {α : Type} : MeasurableSpace α := ⊤

/-- The executable commitment and opening produce, for every fixed oracle, exactly the reference
view built from a uniformly drawn salt table. -/
def TableTranscriptRefines (scheme : Scheme) (build : TranscriptBuilder) : Prop :=
  ∀ (o : Oracle) (m : Message) (p : Positions), fixedOracleRun o (executableTranscript scheme m p) =ᵈ
    (do let k ← $ᵗ SaltTable.Key
        pure (yHonestView build o.compression (BiPermutation.equiv Block o.permutation) m p (SaltTable.tape k)))

/-- The independent-salt reference game for the Y leaf (`HidingTape.sampledIndependent` with `yHonestView`). -/
noncomputable def sampledIndependentY {S O : Type} {n : Nat} (a : Hiding.HidingAdversary S O n)
    (build : TranscriptBuilder) (b : Bool) : ProbComp O := do
  let o ← Oracle.sample
  let ch ← fixedOracleRun o a.choose
  let r ← $ᵗ PrivateSalts
  observeTranscriptView a (yHonestView build) o.compression ch b
    (BiPermutation.equiv Block o.permutation) (widenTape r)

/-- With table salts the two-stage hiding experiment is the independent-salt reference game.
Model: the F1 proof of this theorem (lane F worker D), with `yHonestView` for `pinnedHonestView`; it does
not look inside the view. -/
theorem table_to_independent {State Output : Type} {openingSize : Nat}
    (scheme : Scheme) (build : TranscriptBuilder) (refines : TableTranscriptRefines scheme build)
    (adversary : Hiding.HidingAdversary State Output openingSize) (which : Bool) :
    Hiding.runHiding (Hiding.hidingExperiment scheme adversary which) =ᵈ
      sampledIndependentY adversary build which := by
  have grouping :
      Hiding.hidingExperiment scheme adversary which = (do
        let challenge ← adversary.choose
        let message := if which then challenge.message₁ else challenge.message₀
        let (root, proof) ← executableTranscript scheme message challenge.positions
        adversary.observe challenge.aux root proof) := by
    simp [Hiding.hidingExperiment, executableTranscript, bind_assoc]
  have counted :
      Hiding.runHiding (Hiding.hidingExperiment scheme adversary which) =
        (Oracle.sample >>= fun oracle => fixedOracleRun oracle (Hiding.hidingExperiment scheme adversary which)) := by
    simp only [Hiding.runHiding, fixedOracleRun, map_eq_bind_pure_comp, Function.comp_def]
  rw [counted]
  unfold sampledIndependentY
  apply EvalDistEq.bind_right Oracle.sample
  intro oracle
  rw [grouping, fixed_oracle_run_bind]
  apply EvalDistEq.bind_right
  intro challenge
  rw [fixed_oracle_run_bind]
  let message := if which then challenge.message₁ else challenge.message₀
  apply ((refines oracle message challenge.positions).bind_left
    (fun (view : Commitment × Proof) => fixedOracleRun oracle
      (adversary.observe challenge.aux view.1 view.2))).trans
  simp only [bind_assoc, pure_bind, message]
  have equivalentOracle : fixedOracle oracle.compression (BiPermutation.equiv Block oracle.permutation) = oracle := by
    unfold fixedOracle
    rw [Equiv.symm_apply_apply]
  let next : PrivateSalts → ProbComp Output := fun salts =>
    observeTranscriptView adversary (yHonestView build) oracle.compression challenge which
      (BiPermutation.equiv Block oracle.permutation) (widenTape salts)
  -- `SaltTable.salts_uniform` is stated with the table file's local salt sampler; move to the
  -- sampler of `sampledIndependentY` (both are uniform).
  have switch := @uniform_transport_bind PrivateSalts PrivateSalts Output SaltTable.privateSalts _
    (transportOfEquiv (Equiv.refl _)) next
  refine EvalDistEq.trans ?_ ((EvalDistEq.of_evalDist_eq (SaltTable.salts_uniform next)).trans switch)
  apply EvalDistEq.bind_right
  intro k
  simp only [next, observeTranscriptView, equivalentOracle]
  exact EvalDistEq.refl _

/-- The independent-salt Y game is the direct 120-bit reference game of the Y view
(`y_observe_widen`; the two uniform salt samplers agree). -/
private theorem independent_reference {S O : Type} {n : Nat} (a : Hiding.HidingAdversary S O n)
    (build : TranscriptBuilder) (b : Bool) :
    sampledIndependentY a build b =ᵈ
      TwoPermutationPrototype.Sampling.YHiding.sampledReferenceView120 a
        (TwoPermutationPrototype.Sampling.YHiding.honestView (yBuild build)) b := by
  unfold sampledIndependentY TwoPermutationPrototype.Sampling.YHiding.sampledReferenceView120
    TwoPermutationPrototype.Sampling.YHiding.sampleCompleteSaltTape120
  apply EvalDistEq.bind_right
  intro oracle
  apply EvalDistEq.bind_right
  intro challenge
  simp only [y_observe_widen]
  exact @uniform_transport_bind PrivateSalts TwoPermutationPrototype.Sampling.YHiding.CompleteSaltTape120 O _
    TwoPermutationPrototype.Sampling.YHiding.completeSalt120Sampler (transportOfEquiv (Equiv.refl _))
    (fun salts => TwoPermutationPrototype.Sampling.YHiding.observeTranscriptView120 a
      (TwoPermutationPrototype.Sampling.YHiding.honestView (yBuild build)) oracle.compression challenge b
      (BiPermutation.equiv Block oracle.permutation) salts)

/-- The independent-salt Y game is (q+1)/2^120-close for every query budget.
This is the Y hiding theorem. The F1 chain (`HidingTape.independent_positive`) is stated for the pinned
two-permutation leaf; the Y leaf (digest `P(W)[0:256) ⊕ (q[0:8) ‖ 0)`, 120-bit salt and index tags inside the
single window `W`) is covered by the port of lane D's direct 120-bit argument (`ReconstructedYHidingDirect`,
`final_reference_hiding120`), reached through `independent_reference` and `sampled_reference_eq120`. -/
theorem independent_hiding {S O : Type} {n q : Nat} (a : Hiding.HidingAdversary S O n)
    (bounded : Hiding.QueryBound a q) (build : TranscriptBuilder) :
    measureTVDist (sampledIndependentY a build false) (sampledIndependentY a build true) ≤
      min 1 (((q:ℝ)+1)/2^120) := by
  have each (b : Bool) : sampledIndependentY a build b =ᵈ
      (($ᵗ Compression) >>= fun compress =>
        TwoPermutationPrototype.Sampling.YHiding.viewReference120 a (yBuild build) compress b) :=
    (independent_reference a build b).trans
      (TwoPermutationPrototype.Sampling.YHiding.sampled_reference_eq120 a (yBuild build) b)
  unfold measureTVDist
  rw [(each false).evalDist_eq, (each true).evalDist_eq]
  apply measureTVDist_bind_left_le_of_forall_le _ _ _ (by positivity)
  intro compress
  exact TwoPermutationPrototype.Sampling.YHiding.final_reference_hiding120 a (yBuild build) compress q bounded

/-- The official hiding field from a table transcript refinement. -/
theorem hiding_of_table_transcript (scheme : Scheme) (build : TranscriptBuilder)
    (refines : TableTranscriptRefines scheme build) :
    scheme.Hiding (fun _ budget => min 1 (((budget : ℝ) + 1) / 2 ^ 120)) := by
  constructor
  · intro _ budget
    positivity
  · intro openingSize budget _ State Output adversary bounded
    unfold measureTVDist
    rw [(table_to_independent scheme build refines adversary false).evalDist_eq,
      (table_to_independent scheme build refines adversary true).evalDist_eq]
    exact independent_hiding adversary bounded build

end CommitGolfCandidate.Reconstruction.HidingTable
