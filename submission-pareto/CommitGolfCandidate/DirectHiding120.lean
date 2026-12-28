import CommitGolfCandidate.MixedRadixSpec
import CommitGolfCandidate.CompressionSampling
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-! Core statistical-hiding building blocks for the 9-step hardened-leaf Merkle tree
with 117-bit salts (`0x00` salt-binding compression + `0x20..0x27` leaf hardening)
and salt-free 2-call permutation sponge leaf hashing (`leafEHash perm entry`).

Provides:
1. Reusable `UntilBad` oracle-change distance bound (`hOracle_change_distance_le_hit`,
   `hFlagged_hit_eq`).
2. Finite cell programming (`programCells`) and exact single-tag table splitting
   (`splitTag`, `evalDist_splitTag`) without ever instantiating `Fintype Compression`.
3. Coordinate-wise and pairwise uniform-table probability helpers (`uniform_coord_bind`,
   `prEvent_uniform_fun_bitvec_eval`, `prEvent_uniform_fun_pair_eq`).
4. Explicit 9-step leaf chain (`leafStepTag`, `leafChainInput`, `leafPre8`) with
   pairwise-disjoint domain tags `{0x00, 0x20..0x27}`. -/

namespace CommitGolfCandidate

local instance directHidingDiscreteSpace {α : Type} : MeasurableSpace α := ⊤
open CommitGolf OracleComp OracleSpec OracleComp.DeferredSampling OracleComp.ProgramLogic.Relational

/-! ### Reusable `UntilBad` Distance Bound (from pure `Oracle.world`) -/

def hFlaggedHandler (oracle : Oracle) (marked : World.Domain → Bool) :
    QueryImpl World (StateT (Unit × Bool) ProbComp) :=
  fun query state => do
    let answer ← oracle.world query
    pure (answer, (state.1, state.2 || marked query))

private theorem hFlaggedHandler_run (oracle : Oracle) (marked : World.Domain → Bool)
    (query : World.Domain) (state : Unit × Bool) :
    (hFlaggedHandler oracle marked query).run state =
      (do let answer ← oracle.world query
          pure (answer, (state.1, state.2 || marked query))) := rfl

def hFlaggedRun (oracle : Oracle) (marked : World.Domain → Bool) {α : Type}
    (computation : OracleComp World α) (flag : Bool := false) : ProbComp (α × Unit × Bool) :=
  (simulateQ (hFlaggedHandler oracle marked) computation).run ((), flag)

theorem hFlagged_step_support (oracle : Oracle) (marked : World.Domain → Bool)
    (query : World.Domain) (state : Unit × Bool) (result : World.Range query × Unit × Bool)
    (reached : result ∈ support ((hFlaggedHandler oracle marked query).run state)) :
    result.2.2 = (state.2 || marked query) := by
  simp only [hFlaggedHandler_run, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at reached
  obtain ⟨_, _, rfl⟩ := reached
  rfl

private theorem hFlagged_step_monotone (oracle : Oracle) (marked : World.Domain → Bool)
    (query : World.Domain) (state : Unit × Bool) (bad : state.2 = true)
    (result : World.Range query × Unit × Bool)
    (reached : result ∈ support ((hFlaggedHandler oracle marked query).run state)) :
    result.2.2 = true := by
  rw [hFlagged_step_support oracle marked query state result reached, bad, Bool.true_or]

private theorem hFlagged_good_agree (left right : Oracle) (marked : World.Domain → Bool)
    (agree : ∀ query, marked query = false → left.world query = right.world query)
    (query : World.Domain) (state : Unit × Bool) (_good : ¬state.2 = true)
    (event : World.Range query × Unit × Bool → Prop) :
    Pr{let result ← (hFlaggedHandler left marked query).run state}[
      event result ∧ ¬result.2.2 = true] =
    Pr{let result ← (hFlaggedHandler right marked query).run state}[
      event result ∧ ¬result.2.2 = true] := by
  cases hit : marked query with
  | false =>
    rw [hFlaggedHandler_run, hFlaggedHandler_run, hit, agree query hit]
  | true =>
    have zero (oracle : Oracle) :
        Pr{let result ← (hFlaggedHandler oracle marked query).run state}[
          event result ∧ ¬result.2.2 = true] = 0 := by
      apply prEvent_eq_zero_of_forall_mem_support
      intro result reached bad
      exact bad.2 (by simpa [hit] using hFlagged_step_support oracle marked query state result reached)
    rw [zero left, zero right]

private theorem hFlagged_projection (oracle : Oracle) (marked : World.Domain → Bool)
    {α : Type} (computation : OracleComp World α) (state : Unit × Bool) :
    Prod.fst <$> (simulateQ (hFlaggedHandler oracle marked) computation).run state =
      simulateQ oracle.world computation := by
  induction computation using OracleComp.inductionOn generalizing state with
  | pure value => simp
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, hFlaggedHandler_run,
      map_bind, bind_assoc, pure_bind, ih]

theorem hFixed_run_eq_simulate (oracle : Oracle) {α : Type} (computation : OracleComp World α) :
    fixedOracleRun oracle computation = simulateQ oracle.world computation :=
  QueryImpl.fst_map_run_withCost oracle.world
    (fun query => Multiplicative.ofAdd (Oracle.callCost query)) computation

theorem hOracle_change_distance_le_hit (left right : Oracle) (marked : World.Domain → Bool)
    (agree : ∀ query, marked query = false → left.world query = right.world query)
    {α : Type} (computation : OracleComp World α) :
    measureTVDist (fixedOracleRun left computation) (fixedOracleRun right computation) ≤
      (prEvent ((fun result => result.2.2 = true) <$> (hFlaggedRun left marked computation))).toReal := by
  let _ : MeasurableSpace (α × Unit × Bool) := ⊤
  have joint := measureETVDist_simulateQ_run_le_prEvent_bad
    (hFlaggedHandler left marked) (hFlaggedHandler right marked) (fun state => state.2 = true)
    (hFlagged_good_agree left right marked agree)
    (hFlagged_step_monotone left marked) (hFlagged_step_monotone right marked)
    computation ((), false)
  have projected := measureTVDist_map_le
    (hFlaggedRun left marked computation) (hFlaggedRun right marked computation)
    Prod.fst Measurable.of_discrete
  have hproj : ∀ o, Prod.fst <$> hFlaggedRun o marked computation = fixedOracleRun o computation := by
    intro o; rw [hFixed_run_eq_simulate]; exact hFlagged_projection o marked computation ((), false)
  rw [hproj, hproj] at projected
  exact projected.trans (ENNReal.toReal_mono (prEvent_ne_top _) joint)

theorem hFlagged_stay_true (o : Oracle) (marked : World.Domain → Bool) {α : Type}
    (c : OracleComp World α) (st : Unit × Bool) (res : α × Unit × Bool)
    (hst : st.2 = true) (hmem : res ∈ support ((simulateQ (hFlaggedHandler o marked) c).run st)) :
    res.2.2 = true := by
  induction c using OracleComp.inductionOn generalizing st with
  | pure v =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst res; exact hst
  | query_bind q k ihk =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨a, st'⟩, hstep, htail⟩ := hmem
    exact ihk a st' (hFlagged_step_monotone o marked q st hst (a, st') hstep) htail

theorem prob_eq_one_of_forall_mem_support {α : Type} (mx : ProbComp α) (p : α → Prop)
    (h : ∀ x ∈ support mx, p x) : prEvent (p <$> mx) = 1 := by
  have hcongr : prEvent (p <$> mx) = Pr{let _ ← mx}[True] :=
    prEvent_congr_of_support mx p (fun _ => True) fun x hx => ⟨fun _ => trivial, fun _ => h x hx⟩
  rw [hcongr]
  have hadd := prEvent_true_add_prFail mx
  rw [OracleComp.prFail_eq_zero, add_zero] at hadd
  exact hadd

/-- If `left` and `right` agree outside `marked`, then the bad-hit probability itself is
identical in `left` and `right`. -/
theorem hFlagged_hit_eq (left right : Oracle) (marked : World.Domain → Bool)
    (agree : ∀ query, marked query = false → left.world query = right.world query)
    {α : Type} (computation : OracleComp World α) :
    prEvent ((fun result => result.2.2 = true) <$> (hFlaggedRun left marked computation)) =
    prEvent ((fun result => result.2.2 = true) <$> (hFlaggedRun right marked computation)) := by
  suffices ∀ (flag : Bool),
      prEvent ((fun result => result.2.2 = true) <$> (hFlaggedRun left marked computation flag)) =
      prEvent ((fun result => result.2.2 = true) <$> (hFlaggedRun right marked computation flag)) by
    exact this false
  induction computation using OracleComp.inductionOn with
  | pure value =>
    intro flag; simp [hFlaggedRun]
  | query_bind query next ih =>
    intro flag
    cases flag with
    | true =>
      have hone (o : Oracle) :
          prEvent ((fun result => result.2.2 = true) <$>
            (hFlaggedRun o marked ((liftM (World.query query) : OracleComp World _) >>= next) true)) = 1 :=
        prob_eq_one_of_forall_mem_support _ _ fun r hr =>
          hFlagged_stay_true o marked _ ((), true) r rfl hr
      rw [hone left, hone right]
    | false =>
      cases hmk : marked query with
      | true =>
        have hone (o : Oracle) :
            prEvent ((fun result => result.2.2 = true) <$>
              (hFlaggedRun o marked ((liftM (World.query query) : OracleComp World _) >>= next) false)) = 1 := by
          apply prob_eq_one_of_forall_mem_support
          intro r hr
          simp only [hFlaggedRun, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hr
          obtain ⟨⟨a, st'⟩, hstep, htail⟩ := hr
          have hst' : st'.2 = true := by
            simpa [hmk] using hFlagged_step_support o marked query ((), false) (a, st') hstep
          exact hFlagged_stay_true o marked (next a) st' r hst' htail
        rw [hone left, hone right]
      | false =>
        simp only [hFlaggedRun, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind, hFlaggedHandler_run, hmk, Bool.or_false,
          bind_assoc, pure_bind]
        rw [agree query hmk]
        rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
        congr 1; funext a
        exact ih a false

/-! ### Finite Programming and Exact Single-Tag Table Splitting -/

def compGet (table : Compression) (x : BitVec 512) : Digest := table x

def updateComp (table : Compression) (x : BitVec 512) (y : Digest) : Compression :=
  Function.update table x y

theorem updateComp_self (table : Compression) (x : BitVec 512) (y : Digest) :
    compGet (updateComp table x y) x = y := by
  unfold compGet updateComp
  exact Function.update_self (f := table) x y

theorem updateComp_of_ne (table : Compression) {x z : BitVec 512} (y : Digest) (hne : z ≠ x) :
    compGet (updateComp table x y) z = compGet table z := by
  unfold compGet updateComp
  exact Function.update_of_ne (f := table) hne y

def programCells : List (BitVec 512 × Digest) → Compression → Compression
  | [], table => table
  | (x, y) :: rest, table => updateComp (programCells rest table) x y

theorem programCells_outside (cells : List (BitVec 512 × Digest)) (table : Compression) (x : BitVec 512)
    (hout : ∀ c ∈ cells, x ≠ c.1) :
    compGet (programCells cells table) x = compGet table x := by
  induction cells with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨a, b⟩
    rw [programCells, updateComp_of_ne _ _ (hout (a, b) (by simp))]
    exact ih (fun d hd => hout d (by simp [hd]))

theorem programCells_mem (cells : List (BitVec 512 × Digest)) (hnodup : (cells.map Prod.fst).Nodup)
    (table : Compression) {x : BitVec 512} {y : Digest} (hmem : (x, y) ∈ cells) :
    compGet (programCells cells table) x = y := by
  induction cells with
  | nil => simp at hmem
  | cons c rest ih =>
    rcases c with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with hEq | hmem'
    · cases hEq
      exact updateComp_self _ _ _
    · have hne : x ≠ a := fun h => hnodup.1 (h ▸ List.mem_map_of_mem hmem')
      rw [programCells, updateComp_of_ne _ _ hne]
      exact ih hnodup.2 hmem'

/-- Combine two compression tables by taking `tHi` on inputs with `tagByte z = tag` and `tLo`
elsewhere. -/
def splitTag (tag : BitVec 8) (tLo tHi : Compression) : Compression :=
  fun z => if tagByte z = tag then tHi z else tLo z

theorem splitTag_eq_hi (tag : BitVec 8) (tLo tHi : Compression) (z : BitVec 512)
    (h : tagByte z = tag) : splitTag tag tLo tHi z = tHi z := by
  simp [splitTag, h]

theorem splitTag_eq_lo (tag : BitVec 8) (tLo tHi : Compression) (z : BitVec 512)
    (h : tagByte z ≠ tag) : splitTag tag tLo tHi z = tLo z := by
  simp [splitTag, h]

theorem programCells_splitTag (tag : BitVec 8) (cells : List (BitVec 512 × Digest))
    (htag : ∀ c ∈ cells, tagByte c.1 = tag) (tLo tHi : Compression) :
    programCells cells (splitTag tag tLo tHi) = splitTag tag tLo (programCells cells tHi) := by
  induction cells with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨x, y⟩
    have hx : tagByte x = tag := htag (x, y) (by simp)
    rw [programCells, ih (fun d hd => htag d (by simp [hd]))]
    funext (z : BitVec 512)
    by_cases hzx : z = x
    · subst hzx
      change compGet (updateComp (splitTag tag tLo (programCells rest tHi)) z y) z =
        splitTag tag tLo (updateComp (programCells rest tHi) z y) z
      rw [updateComp_self, splitTag_eq_hi tag _ _ z hx]
      exact (updateComp_self _ _ _).symm
    · change compGet (updateComp (splitTag tag tLo (programCells rest tHi)) x y) z =
        splitTag tag tLo (updateComp (programCells rest tHi) x y) z
      rw [updateComp_of_ne _ _ hzx]
      by_cases hzt : tagByte z = tag
      · change splitTag tag tLo (programCells rest tHi) z = _
        rw [splitTag_eq_hi tag _ _ z hzt, splitTag_eq_hi tag _ _ z hzt]
        exact (updateComp_of_ne _ _ hzx).symm
      · change splitTag tag tLo (programCells rest tHi) z = _
        rw [splitTag_eq_lo tag _ _ z hzt, splitTag_eq_lo tag _ _ z hzt]

/-- Generic distributional splitting of a uniform function space `$ᵗ (D → R)` by any boolean
predicate `pred : D → Bool`, via the swap involution on `(D → R) × (D → R)`.
Polymorphic in `D, R` so Lean never evaluates `card (D → R)`. -/
theorem evalDist_splitPred_generic {D R α : Type} [Finite D] [Finite R] [Nonempty R]
    [SampleableType (D → R)] (pred : D → Bool) (cont : (D → R) → ProbComp α) :
    𝒟[do let tLo ← $ᵗ (D → R)
         let tHi ← $ᵗ (D → R)
         cont (fun z => if pred z then tHi z else tLo z)] =
    𝒟[do let table ← $ᵗ (D → R); cont table] := by
  let combine (a b : D → R) : D → R := fun z => if pred z then b z else a z
  let swap : (D → R) × (D → R) ≃ (D → R) × (D → R) :=
    { toFun := fun p => (combine p.1 p.2, combine p.2 p.1)
      invFun := fun p => (combine p.1 p.2, combine p.2 p.1)
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun z => by dsimp [combine]; cases pred z <;> rfl)
        (funext fun z => by dsimp [combine]; cases pred z <;> rfl)
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun z => by dsimp [combine]; cases pred z <;> rfl)
        (funext fun z => by dsimp [combine]; cases pred z <;> rfl) }
  have hswap : 𝒟[swap <$> ($ᵗ ((D → R) × (D → R)))] = 𝒟[$ᵗ ((D → R) × (D → R))] := by
    rw [evalDist_map_of_discrete, SampleableType.evalDist_uniformSample]
    exact ProbabilityTheory.map_uniformOn_univ_of_bijective Measurable.of_discrete swap.bijective
  have hfst_lhs : 𝒟[(Prod.fst ∘ swap) <$> ($ᵗ ((D → R) × (D → R)))] =
      𝒟[do let tLo ← $ᵗ (D → R); let tHi ← $ᵗ (D → R); pure (combine tLo tHi)] := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp [map_bind, swap]
  have hfst_rhs : 𝒟[Prod.fst <$> ($ᵗ ((D → R) × (D → R)))] = 𝒟[$ᵗ (D → R)] := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [map_bind, map_pure]
    have hc : ∀ a : D → R, 𝒟[($ᵗ (D → R)) >>= fun _ => pure a] = 𝒟[pure a] := fun a =>
      OracleComp.evalDist_bind_const ($ᵗ (D → R)) (pure a)
    simpa only [bind_pure] using _root_.evalDist_bind_congr ($ᵗ (D → R)) _ _ hc
  have hmarg : 𝒟[do let tLo ← $ᵗ (D → R); let tHi ← $ᵗ (D → R); pure (combine tLo tHi)] =
      𝒟[$ᵗ (D → R)] := by
    rw [← hfst_lhs, ← hfst_rhs]
    have hcomp : (Prod.fst ∘ swap) <$> ($ᵗ ((D → R) × (D → R))) =
        Prod.fst <$> (swap <$> ($ᵗ ((D → R) × (D → R)))) := by
      rw [Functor.map_map]; rfl
    rw [hcomp, evalDist_map_of_discrete, hswap, ← evalDist_map_of_discrete]
  calc 𝒟[do let tLo ← $ᵗ (D → R); let tHi ← $ᵗ (D → R); cont (combine tLo tHi)]
      = 𝒟[(do let tLo ← $ᵗ (D → R); let tHi ← $ᵗ (D → R); pure (combine tLo tHi)) >>= cont] := by
          simp only [bind_assoc, pure_bind]
    _ = 𝒟[do let table ← $ᵗ (D → R); cont table] := by
          rw [evalDist_bind_of_discrete, hmarg, ← evalDist_bind_of_discrete]

/-- Exact distributional splitting of `$ᵗ Compression` at any single tag byte. -/
theorem evalDist_splitTag (tag : BitVec 8) {α : Type} (cont : Compression → ProbComp α) :
    𝒟[do let tLo ← $ᵗ Compression
         let tHi ← $ᵗ Compression
         cont (splitTag tag tLo tHi)] =
    𝒟[do let table ← $ᵗ Compression; cont table] := by
  have h := evalDist_splitPred_generic (D := BitVec COMPRESSION_INPUT_LENGTH)
    (R := BitVec COMPRESSION_OUTPUT_LENGTH) (fun z => decide (tagByte z = tag)) cont
  have hsplit : ∀ (tLo tHi : Compression),
      (fun z : BitVec COMPRESSION_INPUT_LENGTH => if decide (tagByte z = tag) = true then tHi z else tLo z) =
      splitTag tag tLo tHi := fun tLo tHi => by
    funext z; simp [splitTag]
  simpa only [hsplit] using h

/-! ### Coordinate & Pair Uniformity Helpers (Without `Fintype` on Function Spaces) -/

theorem uniform_coord_bind {D R α : Type} [DecidableEq D] [Finite D] [Finite R]
    [Nonempty R] [SampleableType R] [SampleableType (D → R)]
    (index : D) (next : (D → R) → ProbComp α) :
    𝒟[do let values ← $ᵗ (D → R)
         let value ← $ᵗ R
         next (Function.update values index value)] =
    𝒟[do let values ← $ᵗ (D → R); next values] := by
  have marginal : 𝒟[do let value ← $ᵗ R
                        let values ← $ᵗ (D → R)
                        pure (Function.update values index value)] = 𝒟[$ᵗ (D → R)] := by
    simpa only [bind_pure] using evalDist_uniformSample_bind_update_map
      SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample index (fun values : D → R => values)
  trans 𝒟[do let value ← $ᵗ R
              let values ← $ᵗ (D → R)
              next (Function.update values index value)]
  · exact distribution_bind_comm _ _ _
  · trans 𝒟[(do let value ← $ᵗ R
                let values ← $ᵗ (D → R)
                pure (Function.update values index value)) >>= next]
    · simp only [bind_assoc, pure_bind]
    · rw [evalDist_bind_of_discrete, marginal, ← evalDist_bind_of_discrete]

theorem prEvent_uniform_bitvec_eq (w : Nat) (y : BitVec w) :
    (prEvent ((fun v : BitVec w => v = y) <$> ($ᵗ BitVec w))) = (1 : ENNReal) / 2 ^ w := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have hfilt : (Finset.univ.filter fun v : BitVec w => v = y) = {y} := by
    ext v; simp
  have hcard : Fintype.card (BitVec w) = 2 ^ w := by simp
  rw [hfilt, Finset.card_singleton, Nat.cast_one, hcard, Nat.cast_pow, Nat.cast_ofNat]

theorem prEvent_uniform_fun_bitvec_eval {D : Type} {w : Nat} [DecidableEq D] [Finite D]
    [SampleableType (D → BitVec w)] (a : D) (y : BitVec w) :
    (prEvent ((fun f : D → BitVec w => f a = y) <$> ($ᵗ (D → BitVec w)))) = (1 : ENNReal) / 2 ^ w := by
  have hcoord := uniform_coord_bind (D := D) (R := BitVec w) a (fun f => pure (f a))
  have hmap : 𝒟[(fun f : D → BitVec w => f a) <$> ($ᵗ (D → BitVec w))] = 𝒟[$ᵗ BitVec w] := by
    rw [map_eq_bind_pure_comp]
    change 𝒟[do let f ← $ᵗ (D → BitVec w); pure (f a)] = _
    rw [← hcoord]
    simp only [Function.update_self, bind_pure]
    exact OracleComp.evalDist_bind_const ($ᵗ (D → BitVec w)) ($ᵗ BitVec w)
  have hpr := (EvalDistEq.of_evalDist_eq hmap).prEvent_eq (fun v : BitVec w => v = y)
  simpa only [prEvent_map] using hpr.trans (prEvent_uniform_bitvec_eq w y)

theorem prEvent_uniform_fun_pair_eq {D : Type} {w : Nat} [DecidableEq D] [Finite D]
    [SampleableType (D → BitVec w)] (a₁ a₂ : D) (hne : a₁ ≠ a₂) :
    prEvent ((fun g : D → BitVec w => g a₁ = g a₂) <$> ($ᵗ (D → BitVec w))) = (1 : ENNReal) / 2 ^ w := by
  have hcoord := uniform_coord_bind (D := D) (R := BitVec w) a₁
    (fun g => pure (g a₁ = g a₂))
  have h1 : prEvent ((fun g : D → BitVec w => g a₁ = g a₂) <$> ($ᵗ (D → BitVec w))) =
      prEvent (id <$> (do let g ← $ᵗ (D → BitVec w)
                          let v ← $ᵗ BitVec w
                          pure (v = g a₂))) := by
    have hpr := (EvalDistEq.of_evalDist_eq hcoord).prEvent_eq id
    have hupd : ∀ (g : D → BitVec w) (v : BitVec w),
        (Function.update g a₁ v a₁ = Function.update g a₁ v a₂) = (v = g a₂) := fun g v => by
      rw [Function.update_self, Function.update_of_ne hne.symm]
    simp only [hupd] at hpr
    have hlhs : prEvent (id <$> (do let g ← $ᵗ (D → BitVec w); pure (g a₁ = g a₂))) =
        prEvent ((fun g : D → BitVec w => g a₁ = g a₂) <$> ($ᵗ (D → BitVec w))) := by
      rw [id_map, map_eq_bind_pure_comp]; rfl
    rw [← hlhs, ← hpr]
  rw [h1, prEvent_bind_eq_lintegral_of_discrete]
  have hconst : ∀ g : D → BitVec w,
      prEvent (id <$> (do let v ← $ᵗ BitVec w; pure (v = g a₂))) = (1 : ENNReal) / 2 ^ w := fun g => by
    have hrew : (id <$> (do let v ← $ᵗ BitVec w; pure (v = g a₂))) =
        (fun v : BitVec w => v = g a₂) <$> ($ᵗ BitVec w) := by
      rw [id_map, map_eq_bind_pure_comp]; rfl
    rw [hrew]
    exact prEvent_uniform_bitvec_eq w (g a₂)
  simp_rw [hconst]
  rw [MeasureTheory.lintegral_const]
  have hone : 𝒟[$ᵗ (D → BitVec w)] Set.univ = 1 := by
    have h := prEvent_true_add_prFail ($ᵗ (D → BitVec w))
    rw [OracleComp.prFail_eq_zero, add_zero, prEvent_true_eq_evalDist_apply_univ] at h
    exact h
  rw [hone, mul_one]

/-! ### Explicit 9-Step Leaf Chain (`0x00`, `0x20..0x27`) -/

/-- Domain separation tag for step `k ∈ Fin 9` of the leaf compression chain:
`0x00` for salt-binding step `0`, `0x20..0x27` for hardening steps `1..8`. -/
def leafStepTag (k : Fin 9) : BitVec 8 :=
  if k.val = 0 then 0x00#8 else BitVec.ofNat 8 (0x20 + (k.val - 1))

theorem leafStepTag_inj : Function.Injective leafStepTag := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem leafStepTag_8 : leafStepTag ⟨8, by decide⟩ = 0x27#8 := by decide

theorem leafStepTag_ne_8 {k : Fin 9} (hk : k.val < 8) : leafStepTag k ≠ 0x27#8 := by
  intro h
  have := leafStepTag_inj (h.trans leafStepTag_8.symm)
  have hv : k.val = 8 := congrArg Fin.val this
  omega

/-- Compression input at step `k ∈ 0..8` of the 9-step leaf chain (with fixed `perm`). -/
def leafChainInput (perm : Perm) (C : Compression) (s : Salt) (idx : Index) (entry : Entry) :
    Nat → BitVec 512
  | 0 => leafCall0Input (leafEHash perm entry) s idx
  | k + 1 => hardenInput (C (leafChainInput perm C s idx entry k)) (BitVec.ofNat 8 (0x20 + k))

/-- The 9th (tag `0x27`) compression input for a leaf, depending ONLY on tags `0x00, 0x20..0x26`. -/
def leafPre8 (perm : Perm) (C : Compression) (s : Salt) (idx : Index) (entry : Entry) : BitVec 512 :=
  leafChainInput perm C s idx entry 8

theorem tagByte_leafChainInput (perm : Perm) (C : Compression) (s : Salt) (idx : Index)
    (entry : Entry) (k : Fin 9) :
    tagByte (leafChainInput perm C s idx entry k.val) = leafStepTag k := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero => exact tagByte_leafCall0Input (leafEHash perm entry) s idx
  | succ j =>
    unfold leafChainInput leafStepTag
    simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] using
      tagByte_hardenInput (C (leafChainInput perm C s idx entry j)) (BitVec.ofNat 8 (0x20 + j))

theorem tagByte_leafPre8 (perm : Perm) (C : Compression) (s : Salt) (idx : Index) (entry : Entry) :
    tagByte (leafPre8 perm C s idx entry) = 0x27#8 :=
  (tagByte_leafChainInput perm C s idx entry ⟨8, by decide⟩).trans leafStepTag_8

theorem low256Input_leafChainInput_succ (perm : Perm) (C : Compression) (s : Salt) (idx : Index)
    (entry : Entry) (k : Nat) :
    low256Input (leafChainInput perm C s idx entry (k + 1)) =
      C (leafChainInput perm C s idx entry k) :=
  low256Input_hardenInput _ _

/-- Step `k` of `leafChainInput` depends ONLY on `C` at tags `{leafStepTag j | j < k}`! -/
theorem leafChainInput_congr_lt (perm : Perm) (C₁ C₂ : Compression) (s : Salt) (idx : Index)
    (entry : Entry) (k : Nat) (hk : k < 9)
    (hagree : ∀ z : BitVec 512, (∃ j : Fin 9, j.val < k ∧ tagByte z = leafStepTag j) → C₁ z = C₂ z) :
    leafChainInput perm C₁ s idx entry k = leafChainInput perm C₂ s idx entry k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have hprev := ih (by omega) (fun z ⟨m, hm, htz⟩ => hagree z ⟨m, by omega, htz⟩)
    have htag : tagByte (leafChainInput perm C₁ s idx entry j) = leafStepTag ⟨j, by omega⟩ :=
      tagByte_leafChainInput perm C₁ s idx entry ⟨j, by omega⟩
    have hc : C₁ (leafChainInput perm C₁ s idx entry j) =
        C₂ (leafChainInput perm C₂ s idx entry j) := by
      rw [← hprev]
      exact hagree _ ⟨⟨j, by omega⟩, by dsimp only; omega, htag⟩
    unfold leafChainInput
    rw [hc]

theorem leafPre8_congr_non27 (perm : Perm) (C₁ C₂ : Compression) (s : Salt) (idx : Index)
    (entry : Entry) (hagree : ∀ z : BitVec 512, tagByte z ≠ 0x27#8 → C₁ z = C₂ z) :
    leafPre8 perm C₁ s idx entry = leafPre8 perm C₂ s idx entry :=
  leafChainInput_congr_lt perm C₁ C₂ s idx entry 8 (by decide) fun z ⟨j, hj, htz⟩ =>
    hagree z (htz ▸ leafStepTag_ne_8 hj)

theorem leafDigest_eq_reduce21_leafPre8 (perm : Perm) (C : Compression) (s : Salt)
    (idx : Index) (entry : Entry) :
    leafDigest C perm s idx entry = reduce21 (C (leafPre8 perm C s idx entry)) := by
  unfold leafDigest harden8 harden8Raw harden4Raw leafPre8
  simp only [leafChainInput]

end CommitGolfCandidate
