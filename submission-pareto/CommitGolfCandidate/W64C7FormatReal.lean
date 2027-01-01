import CommitGolfCandidate.W64C7Hiding

/-! # Exact binary-layout `c7RecPrefixReal` & hiding theorem for `W64-C7+d14+d8`

Standalone module (avoids rebuilding `W64C7Format` dependents):
- Matches the exact 488-byte record layout emitted by `opening[4156..4234]` + `bandB[4410..4614]`:
  - `0..15`: salt (16B)
  - `16..47`: `l=1` sibling (32B)
  - `48..71`: `l=2` body (24B)
  - `72..199`: 4 quartet slots (`s = pos % 4` holds `l=0` sibling `4194304 + (pos/4 ^^^ 1)`;
    other `s` holds `leafAt leaves (4*(pos/4) + s)`)
  - `200..271`: `l=3, 4, 5` bodies (72B)
  - `272..295`: `pack48s` of `l=2, 3, 4, 5` 48-bit tails (24B)
  - `296..487`: `l=6..13` bodies (192B)
- Fixes the `level=0` double-XOR in `W64C7Format.c7RecPrefix` (`((4194304 + (q ^^^ 1)) / 2^0) ^^^ 1`
  was the self node instead of the sibling `4194304 + (q ^^^ 1)`).
- Exports `c7BuilderReal` and `scheme_hiding_of_c7_linked_real` with the exact same hiding bound
  `min 1 ((budget + 1) / 2^120)`.
-/
namespace CommitGolfCandidate.W64C7.FormatReal
open CommitGolf OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Sampling.Quartet
open CommitGolfCandidate.Permutation.NonceChain (Key)
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.Hiding

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- Exact 488-byte record prefix emitted by `W64-C7+d14+d8` `opening`. -/
def c7RecPrefixReal (leaves : DigestTape) (heap : Nat → BitVec 256)
    (index : Index) (salt : BitVec 128) : Proof :=
  let q := index.val / 4
  let r := index.val % 4
  saltBytes salt ++
    digestBytes (heap (((4194304 + q) / 2) ^^^ 1)) ++
    bytesOf192 ((heap (((4194304 + q) / 4) ^^^ 1)).extractLsb' 0 192) ++
    (List.range 4).flatMap (fun s =>
      if s == r then digestBytes (heap (4194304 + (q ^^^ 1)))
      else digestBytes (leafAt leaves (4 * q + s))) ++
    (List.range 3).flatMap (fun i =>
      bytesOf192 ((heap (((4194304 + q) / 2 ^ (3 + i)) ^^^ 1)).extractLsb' 0 192)) ++
    pack48s ((List.range 4).map (fun i =>
      (heap (((4194304 + q) / 2 ^ (2 + i)) ^^^ 1)).extractLsb' 192 48)) ++
    (List.range 8).flatMap (fun j =>
      bytesOf192 ((heap (((4194304 + q) / 2 ^ (6 + j)) ^^^ 1)).extractLsb' 0 192))

/-- Exact `W64-C7+d14+d8` `QuartetBuilder` matching the compiled binary byte-for-byte. -/
noncomputable def c7BuilderRealFrom (quads : Nat → BitVec 256) (compress : Compression)
    (positions : Positions) (salts : OpenedSalts positions) (leaves : DigestTape) :
    Commitment × Proof :=
  let heap := c7HeapFrom compress (upperHeapFrom quads compress)
  let ordered := positions.attach.sort (fun i j => i.val ≤ j.val)
  let records := ordered.flatMap (fun i => c7RecPrefixReal leaves heap i.val (salts i))
  let stream := if ordered.isEmpty then [] else packBitsLE (c7StreamBits heap (ordered.map Subtype.val))
  (heap 1, records ++ stream)

noncomputable def c7BuilderReal : QuartetBuilder :=
  fun lookup compress positions salts leaves =>
    c7BuilderRealFrom (fun g => lookup g (quartetPayload leaves g)) compress positions salts leaves

theorem c7BuilderReal_eq_from (lookup : Nat → BitVec 1024 → BitVec 256) (compress : Compression)
    (positions : Positions) (salts : OpenedSalts positions) (leaves : DigestTape) :
    c7BuilderReal lookup compress positions salts leaves =
      c7BuilderRealFrom (fun g => lookup g (quartetPayload leaves g)) compress positions salts leaves := rfl

theorem c7BuilderReal_from_congr (quads quads' : Nat → BitVec 256)
    (same : ∀ g < 4194304, quads g = quads' g) (compress : Compression)
    (positions : Positions) (salts : OpenedSalts positions) (leaves : DigestTape) :
    c7BuilderRealFrom quads compress positions salts leaves =
      c7BuilderRealFrom quads' compress positions salts leaves := by
  have hup : upperHeapFrom quads compress = upperHeapFrom quads' compress := by
    funext n
    exact upper_heap_from_congr quads quads' same compress n
  unfold c7BuilderRealFrom
  rw [hup]

theorem c7RecPrefixReal_length (leaves : DigestTape) (heap : Nat → BitVec 256)
    (index : Index) (salt : BitVec 128) :
    (c7RecPrefixReal leaves heap index salt).length = 488 := by
  have hsalt : (saltBytes salt).length = 16 := by simp [saltBytes]
  have hd : ∀ x : BitVec 256, (digestBytes x).length = 32 := fun x => by simp [digestBytes]
  have hb : ∀ x : BitVec 192, (bytesOf192 x).length = 24 := fun x => by simp [bytesOf192]
  have hp : ∀ xs : List (BitVec 48), xs.length = 4 → (pack48s xs).length = 24 := by
    intro xs hxs
    match xs with
    | [a, b, c, d] => simp [pack48s, bytesOf192]
    | [] | [_] | [_, _] | [_, _, _] | _::_::_::_::_::_ => simp at hxs
  have hq : ((List.range 4).flatMap fun s =>
      if s == index.val % 4 then digestBytes (heap (4194304 + (index.val / 4 ^^^ 1)))
      else digestBytes (leafAt leaves (4 * (index.val / 4) + s))).length = 128 := by
    have : ∀ s, (if s = index.val % 4 then digestBytes (heap (4194304 + (index.val / 4 ^^^ 1)))
        else digestBytes (leafAt leaves (4 * (index.val / 4) + s))).length = 32 := by
      intro s; split <;> exact hd _
    simp [List.length_flatMap, this]
  simp only [c7RecPrefixReal, List.length_append, hsalt, hd, hb, hq]
  have h3 : ((List.range 3).flatMap fun i =>
      bytesOf192 ((heap (((4194304 + index.val / 4) / 2 ^ (3 + i)) ^^^ 1)).extractLsb' 0 192)).length = 72 := by
    simp [List.length_flatMap, hb]
  have h8 : ((List.range 8).flatMap fun j =>
      bytesOf192 ((heap (((4194304 + index.val / 4) / 2 ^ (6 + j)) ^^^ 1)).extractLsb' 0 192)).length = 192 := by
    simp [List.length_flatMap, hb]
  rw [h3, h8, hp _ (by simp)]

/-! ### Hiding for `c7BuilderReal` -/

local instance c7RealDiscrete {α : Type} : MeasurableSpace α := ⊤

noncomputable def c7PublicCompReal {S O : Type} {n : Nat}
    (a : CommitGolf.Hiding.HidingAdversary S O n)
    (t : Nat) (c : Compression) (b : Bool) (r : CompleteSaltTape) : OracleComp World O := do
  let ch ← a.choose
  let ds ← queryDigests (if b then ch.message₁ else ch.message₀) r
  let qs ← queryQuartets ds
  let view := c7BuilderRealFrom (fun g => qs.getD g 0) c ch.positions (fun i => r i.val) ds
  guardedView a t ch.aux view.1 view.2

attribute [local irreducible] queryDigests queryQuartets guardedView

theorem c7_comp_real_bound {S O : Type} {n t : Nat}
    (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) (c : Compression) (b : Bool) (r : CompleteSaltTape) :
    PublicQueryBound (c7PublicCompReal a t c b r) (t + (2 * LENGTH + (4194304 + t))) := by
  unfold c7PublicCompReal
  apply public_query_bound_bind (hiding_choose_query_bound a h)
  intro ch
  apply public_query_bound_bind (query_digests_bound _ _)
  intro ds
  apply public_query_bound_bind (query_quartets_bound ds)
  intro qs
  exact guarded_view_bound a t ch.aux _ _

theorem c7_comp_real_run {S O : Type} {n t : Nat}
    (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) (o : Oracle) (b : Bool) (r : CompleteSaltTape) :
    fixedOracleRun o (c7PublicCompReal a t o.compression b r) =
      (do let ch ← fixedOracleRun o a.choose
          observeTranscriptView a (honestView c7BuilderReal) o.compression ch b
            (BiPermutation.equiv Block o.permutation) r) := by
  rw [c7PublicCompReal, fixed_oracle_run_bind]
  apply bind_congr_of_forall_mem_support
  intro ch hit
  rw [fixed_oracle_run_bind, query_digests_run, pure_bind, fixed_oracle_run_bind, query_quartets_run, pure_bind,
    reached_view o a h ch hit]
  let p := BiPermutation.equiv Block o.permutation
  let message := if b then ch.message₁ else ch.message₀
  let ds := pinnedFullLeafDigests p message r
  have same := c7BuilderReal_from_congr
    (fun g => ((List.range 4194304).map (fun g => quartetLookup p g (quartetPayload ds g))).getD g 0)
    (fun g => quartetLookup p g (quartetPayload ds g)) (fun g inside => queried_quartets p ds g inside)
    o.compression ch.positions (fun i => r i.val) ds
  rw [same]
  simp only [observeTranscriptView, Quartet.honestView, fixedOracle, Equiv.symm_apply_apply,
    c7BuilderReal_eq_from, p, message, ds]

noncomputable def c7SampledLinkedReal (σ : Permutation.LinkedSalt.Schedule Permutation.CounterSalt.groups)
    {S O : Type} {n : Nat} (a : CommitGolf.Hiding.HidingAdversary S O n) (b : Bool) : ProbComp O := do
  let o ← Oracle.sample
  let ch ← fixedOracleRun o a.choose
  let k ← $ᵗ Key
  observeTranscriptView a (honestView c7BuilderReal) o.compression ch b
    (BiPermutation.equiv Block o.permutation) (Permutation.LinkedSalt.salts σ o.permutation k)

theorem c7_linked_real_grouped (σ : Permutation.LinkedSalt.Schedule Permutation.CounterSalt.groups)
    {S O : Type} {n t : Nat} (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) (b : Bool) :
    𝒟[c7SampledLinkedReal σ a b] =
      𝒟[($ᵗ Compression) >>= fun c => linkedNonceGame σ c (c7PublicCompReal a t c b)] := by
  simp only [c7SampledLinkedReal, Oracle.sample, bind_assoc, pure_bind, linkedNonceGame]
  apply _root_.evalDist_bind_congr; intro c
  apply _root_.evalDist_bind_congr; intro π
  simp_rw [c7_comp_real_run a h (⟨c, π⟩ : Oracle)]
  exact (distribution_bind_comm ($ᵗ Key) (fixedOracleRun ⟨c, π⟩ a.choose) _).symm

theorem c7_iid_real_grouped {S O : Type} {n t : Nat}
    (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) (b : Bool) :
    𝒟[sampledReferenceView a (honestView c7BuilderReal) b] =
      𝒟[($ᵗ Compression) >>= fun c => iidNonceGame c (c7PublicCompReal a t c b)] := by
  simp only [sampledReferenceView, Oracle.sample, bind_assoc, pure_bind, iidNonceGame]
  apply _root_.evalDist_bind_congr; intro c
  trans 𝒟[do let π ← $ᵗ Perm
             let r ← $ᵗ SaltArray
             fixedOracleRun ⟨c, π⟩ (c7PublicCompReal a t c b r)]
  · apply _root_.evalDist_bind_congr; intro π
    simp_rw [c7_comp_real_run a h (⟨c, π⟩ : Oracle)]
    exact (distribution_bind_comm ($ᵗ SaltArray) (fixedOracleRun ⟨c, π⟩ a.choose) _).symm
  · exact distribution_bind_comm _ _ _

theorem c7_linked_reference_hiding_real (σ : Permutation.LinkedSalt.Schedule Permutation.CounterSalt.groups)
    {S O : Type} {n t : Nat} (a : CommitGolf.Hiding.HidingAdversary S O n)
    (h : CommitGolf.Hiding.QueryBound a t) :
    measureTVDist (c7SampledLinkedReal σ a false) (c7SampledLinkedReal σ a true) ≤
      min 1 (((t : ℝ) + 1) / 2 ^ 120) := by
  have side (b : Bool) :
      measureTVDist (c7SampledLinkedReal σ a b) (sampledReferenceView a (honestView c7BuilderReal) b) ≤
        linkedError (t + (2 * LENGTH + (4194304 + t))) := by
    have d := measureTVDist_bind_left_le_of_forall_le ($ᵗ Compression)
      (fun c => linkedNonceGame σ c (c7PublicCompReal a t c b))
      (fun c => iidNonceGame c (c7PublicCompReal a t c b))
      (δ := linkedError (t + (2 * LENGTH + (4194304 + t)))) (by unfold linkedError; positivity)
      (fun c => linked_oracle_distance σ _ _ _ (c7_comp_real_bound a h c b))
    simpa only [measureTVDist, c7_linked_real_grouped σ a h b, c7_iid_real_grouped a h b] using d
  refine le_min (measureTVDist_le_one _ _) ?_
  by_cases small : t + 1 ≤ 2 ^ 120
  swap
  · apply (measureTVDist_le_one _ _).trans
    have large : 2 ^ 120 ≤ t + 1 := by omega
    have castLarge : (2 : ℝ) ^ 120 ≤ (t : ℝ) + 1 := by exact_mod_cast large
    exact (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ 120)).2 (by simpa using castLarge)
  have old : measureTVDist (sampledReferenceView a (honestView c7BuilderReal) false)
      (sampledReferenceView a (honestView c7BuilderReal) true) ≤ ((t : ℝ) + 1) / 2 ^ 121 := by
    unfold measureTVDist
    rw [(sampled_reference_eq a c7BuilderReal false).evalDist_eq,
        (sampled_reference_eq a c7BuilderReal true).evalDist_eq]
    apply measureTVDist_bind_left_le_of_forall_le _ _ _ (by positivity)
    intro c
    exact final_reference_hiding_sharp global_frame a c7BuilderReal c t h small
  have right := side true
  rw [measureTVDist_comm] at right
  have combined := (measureTVDist_triangle (c7SampledLinkedReal σ a false)
    (sampledReferenceView a (honestView c7BuilderReal) false) _).trans
    (add_le_add (side false) ((measureTVDist_triangle _ (sampledReferenceView a (honestView c7BuilderReal) true) _).trans
      (add_le_add old right)))
  refine combined.trans ?_
  have bound := Permutation.LinkedSalt.budget t
  unfold linkedError
  linarith

def C7LinkedRefinesReal (σ : Permutation.LinkedSalt.Schedule Permutation.CounterSalt.groups)
    (scheme : Scheme) : Prop :=
  ∀ (o : Oracle) (m : Message) (p : Positions), fixedOracleRun o (executableTranscript scheme m p) =ᵈ
    (do let k ← $ᵗ Key
        pure (honestView c7BuilderReal o.compression (BiPermutation.equiv Block o.permutation) m p
          (Permutation.LinkedSalt.salts σ o.permutation k)))

theorem scheme_hiding_of_c7_linked_real (σ : Permutation.LinkedSalt.Schedule Permutation.CounterSalt.groups)
    (scheme : Scheme) (refines : C7LinkedRefinesReal σ scheme) :
    scheme.Hiding (fun _ budget => min 1 (((budget : ℝ) + 1) / 2 ^ 120)) := by
  constructor
  · intro _ budget; positivity
  · intro openingSize budget _ State Output adversary bounded
    unfold measureTVDist
    have exe (which : Bool) :
        CommitGolf.Hiding.runHiding (CommitGolf.Hiding.hidingExperiment scheme adversary which) =ᵈ
          c7SampledLinkedReal σ adversary which := by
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
      rw [counted, c7SampledLinkedReal]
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
    exact c7_linked_reference_hiding_real σ adversary bounded

#print axioms scheme_hiding_of_c7_linked_real

end CommitGolfCandidate.W64C7.FormatReal
