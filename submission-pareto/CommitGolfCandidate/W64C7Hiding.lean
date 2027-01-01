import CommitGolfCandidate.W64C7Format
import CommitGolfCandidate.QuartetLinkedSecurity

/-! # Hiding for `W64-C7+d14+d8` (`c7Builder`)

Reuses `QuartetFinalSharp.final_reference_hiding_sharp` and `LinkedSaltOracle.linked_oracle_distance`
verbatim: `c7HeapFrom` performs zero permutation queries and depends on unopened leaves solely
through `upperHeapFrom`'s `d ≥ 15` nodes, so the statistical hiding bound is unchanged
(`min 1 ((budget + 1) / 2^120)`).
-/
namespace CommitGolfCandidate.W64C7.Hiding
open CommitGolf OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Sampling.Quartet
open CommitGolfCandidate.Permutation.NonceChain (Key)
open CommitGolfCandidate.W64C7.Format

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

local instance c7HidingDiscrete {α : Type} : MeasurableSpace α := ⊤

noncomputable def c7PublicComp {S O : Type} {n : Nat} (a : CommitGolf.Hiding.HidingAdversary S O n)
    (t : Nat) (c : Compression) (b : Bool) (r : CompleteSaltTape) : OracleComp World O := do
  let ch ← a.choose
  let ds ← queryDigests (if b then ch.message₁ else ch.message₀) r
  let qs ← queryQuartets ds
  let view := c7BuilderFrom (fun g => qs.getD g 0) c ch.positions (fun i => r i.val) ds
  guardedView a t ch.aux view.1 view.2

attribute [local irreducible] queryDigests queryQuartets guardedView

theorem c7_comp_bound {S O : Type} {n t : Nat} (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) (c : Compression) (b : Bool) (r : CompleteSaltTape) :
    PublicQueryBound (c7PublicComp a t c b r) (t + (2 * LENGTH + (4194304 + t))) := by
  unfold c7PublicComp
  apply public_query_bound_bind (hiding_choose_query_bound a h)
  intro ch
  apply public_query_bound_bind (query_digests_bound _ _)
  intro ds
  apply public_query_bound_bind (query_quartets_bound ds)
  intro qs
  exact guarded_view_bound a t ch.aux _ _

theorem c7_comp_run {S O : Type} {n t : Nat} (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) (o : Oracle) (b : Bool) (r : CompleteSaltTape) :
    fixedOracleRun o (c7PublicComp a t o.compression b r) =
      (do let ch ← fixedOracleRun o a.choose
          observeTranscriptView a (honestView c7Builder) o.compression ch b
            (BiPermutation.equiv Block o.permutation) r) := by
  rw [c7PublicComp, fixed_oracle_run_bind]
  apply bind_congr_of_forall_mem_support
  intro ch hit
  rw [fixed_oracle_run_bind, query_digests_run, pure_bind, fixed_oracle_run_bind, query_quartets_run, pure_bind,
    reached_view o a h ch hit]
  let p := BiPermutation.equiv Block o.permutation
  let message := if b then ch.message₁ else ch.message₀
  let ds := pinnedFullLeafDigests p message r
  have same := c7Builder_from_congr
    (fun g => ((List.range 4194304).map (fun g => quartetLookup p g (quartetPayload ds g))).getD g 0)
    (fun g => quartetLookup p g (quartetPayload ds g)) (fun g inside => queried_quartets p ds g inside)
    o.compression ch.positions (fun i => r i.val) ds
  rw [same]
  simp only [observeTranscriptView, Quartet.honestView, fixedOracle, Equiv.symm_apply_apply, c7Builder_eq_from, p, message, ds]

noncomputable def c7SampledLinked (σ : Permutation.LinkedSalt.Schedule Permutation.CounterSalt.groups)
    {S O : Type} {n : Nat} (a : CommitGolf.Hiding.HidingAdversary S O n) (b : Bool) : ProbComp O := do
  let o ← Oracle.sample
  let ch ← fixedOracleRun o a.choose
  let k ← $ᵗ Key
  observeTranscriptView a (honestView c7Builder) o.compression ch b
    (BiPermutation.equiv Block o.permutation) (Permutation.LinkedSalt.salts σ o.permutation k)

theorem c7_linked_grouped (σ : Permutation.LinkedSalt.Schedule Permutation.CounterSalt.groups)
    {S O : Type} {n t : Nat} (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) (b : Bool) :
    𝒟[c7SampledLinked σ a b] =
      𝒟[($ᵗ Compression) >>= fun c => linkedNonceGame σ c (c7PublicComp a t c b)] := by
  simp only [c7SampledLinked, Oracle.sample, bind_assoc, pure_bind, linkedNonceGame]
  apply _root_.evalDist_bind_congr; intro c
  apply _root_.evalDist_bind_congr; intro π
  simp_rw [c7_comp_run a h (⟨c, π⟩ : Oracle)]
  exact (distribution_bind_comm ($ᵗ Key) (fixedOracleRun ⟨c, π⟩ a.choose) _).symm

theorem c7_iid_grouped {S O : Type} {n t : Nat} (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) (b : Bool) :
    𝒟[sampledReferenceView a (honestView c7Builder) b] =
      𝒟[($ᵗ Compression) >>= fun c => iidNonceGame c (c7PublicComp a t c b)] := by
  simp only [sampledReferenceView, Oracle.sample, bind_assoc, pure_bind, iidNonceGame]
  apply _root_.evalDist_bind_congr; intro c
  trans 𝒟[do let π ← $ᵗ Perm
             let r ← $ᵗ SaltArray
             fixedOracleRun ⟨c, π⟩ (c7PublicComp a t c b r)]
  · apply _root_.evalDist_bind_congr; intro π
    simp_rw [c7_comp_run a h (⟨c, π⟩ : Oracle)]
    exact (distribution_bind_comm ($ᵗ SaltArray) (fixedOracleRun ⟨c, π⟩ a.choose) _).symm
  · exact distribution_bind_comm _ _ _

theorem c7_linked_reference_hiding (σ : Permutation.LinkedSalt.Schedule Permutation.CounterSalt.groups)
    {S O : Type} {n t : Nat} (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) :
    measureTVDist (c7SampledLinked σ a false) (c7SampledLinked σ a true) ≤ min 1 (((t : ℝ) + 1) / 2 ^ 120) := by
  have side (b : Bool) :
      measureTVDist (c7SampledLinked σ a b) (sampledReferenceView a (honestView c7Builder) b) ≤
        linkedError (t + (2 * LENGTH + (4194304 + t))) := by
    have d := measureTVDist_bind_left_le_of_forall_le ($ᵗ Compression)
      (fun c => linkedNonceGame σ c (c7PublicComp a t c b))
      (fun c => iidNonceGame c (c7PublicComp a t c b))
      (δ := linkedError (t + (2 * LENGTH + (4194304 + t)))) (by unfold linkedError; positivity)
      (fun c => linked_oracle_distance σ _ _ _ (c7_comp_bound a h c b))
    simpa only [measureTVDist, c7_linked_grouped σ a h b, c7_iid_grouped a h b] using d
  refine le_min (measureTVDist_le_one _ _) ?_
  by_cases small : t + 1 ≤ 2 ^ 120
  swap
  · apply (measureTVDist_le_one _ _).trans
    have large : 2 ^ 120 ≤ t + 1 := by omega
    have castLarge : (2 : ℝ) ^ 120 ≤ (t : ℝ) + 1 := by exact_mod_cast large
    exact (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ 120)).2 (by simpa using castLarge)
  have old : measureTVDist (sampledReferenceView a (honestView c7Builder) false)
      (sampledReferenceView a (honestView c7Builder) true) ≤ ((t : ℝ) + 1) / 2 ^ 121 := by
    unfold measureTVDist
    rw [(sampled_reference_eq a c7Builder false).evalDist_eq,
        (sampled_reference_eq a c7Builder true).evalDist_eq]
    apply measureTVDist_bind_left_le_of_forall_le _ _ _ (by positivity)
    intro c
    exact final_reference_hiding_sharp global_frame a c7Builder c t h small
  have right := side true
  rw [measureTVDist_comm] at right
  have combined := (measureTVDist_triangle (c7SampledLinked σ a false)
    (sampledReferenceView a (honestView c7Builder) false) _).trans
    (add_le_add (side false) ((measureTVDist_triangle _ (sampledReferenceView a (honestView c7Builder) true) _).trans
      (add_le_add old right)))
  refine combined.trans ?_
  have bound := Permutation.LinkedSalt.budget t
  unfold linkedError
  linarith

def C7LinkedRefines (σ : Permutation.LinkedSalt.Schedule Permutation.CounterSalt.groups)
    (scheme : Scheme) : Prop :=
  ∀ (o : Oracle) (m : Message) (p : Positions), fixedOracleRun o (executableTranscript scheme m p) =ᵈ
    (do let k ← $ᵗ Key
        pure (honestView c7Builder o.compression (BiPermutation.equiv Block o.permutation) m p
          (Permutation.LinkedSalt.salts σ o.permutation k)))

theorem scheme_hiding_of_c7_linked (σ : Permutation.LinkedSalt.Schedule Permutation.CounterSalt.groups)
    (scheme : Scheme) (refines : C7LinkedRefines σ scheme) :
    scheme.Hiding (fun _ budget => min 1 (((budget : ℝ) + 1) / 2 ^ 120)) := by
  constructor
  · intro _ budget; positivity
  · intro openingSize budget _ State Output adversary bounded
    unfold measureTVDist
    have exe (which : Bool) :
        CommitGolf.Hiding.runHiding (CommitGolf.Hiding.hidingExperiment scheme adversary which) =ᵈ
          c7SampledLinked σ adversary which := by
      have grouping :
          CommitGolf.Hiding.hidingExperiment scheme adversary which = (do
            let challenge ← adversary.choose
            let message := if which then challenge.message₁ else challenge.message₀
            let (root, proof) ← executableTranscript scheme message challenge.positions
            adversary.observe challenge.aux root proof) := by
        simp [CommitGolf.Hiding.hidingExperiment, executableTranscript, bind_assoc]
      have counted :
          CommitGolf.Hiding.runHiding (CommitGolf.Hiding.hidingExperiment scheme adversary which) =
            (Oracle.sample >>= fun o => fixedOracleRun o (CommitGolf.Hiding.hidingExperiment scheme adversary which)) := by
        simp only [CommitGolf.Hiding.runHiding, fixedOracleRun, map_eq_bind_pure_comp, Function.comp_def]
      rw [counted, c7SampledLinked]
      apply EvalDistEq.bind_right; intro oracle
      rw [grouping, fixed_oracle_run_bind]
      apply EvalDistEq.bind_right; intro challenge
      rw [fixed_oracle_run_bind]
      let message := if which then challenge.message₁ else challenge.message₀
      apply ((refines oracle message challenge.positions).bind_left
        (fun (view : Commitment × Proof) => fixedOracleRun oracle
          (adversary.observe challenge.aux view.1 view.2))).trans
      simp only [bind_assoc, pure_bind, observeTranscriptView, message]
      apply EvalDistEq.bind_right; intro salts
      have eqO : fixedOracle oracle.compression (BiPermutation.equiv Block oracle.permutation) = oracle := by
        unfold fixedOracle; rw [Equiv.symm_apply_apply]
      rw [eqO]
    rw [(exe false).evalDist_eq, (exe true).evalDist_eq]
    exact c7_linked_reference_hiding σ adversary bounded

#print axioms scheme_hiding_of_c7_linked

end CommitGolfCandidate.W64C7.Hiding
