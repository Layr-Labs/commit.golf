import CommitGolfCandidate.MixedRadixSpec
import CommitGolfCandidate.CompressionSampling
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-! Tight 120-bit statistical hiding proof for pure-compression Merkle trees with
120-bit domain-tagged salts (`0x00..0x07` leaf absorption, `0x20..0x77` hardening/internal/cap).

Key proof structure (avoiding any factor-of-2 triangle loss):
1. Condition on the fixed permutation `π` and Stage-1 lazy cache `(challenge, cache₁)` with
   at most `t₁` queries and Stage-2 budget `t₂` (`t₁ + t₂ ≤ budget`).
2. Couple `Real(m₀)` and `Real(m₁)` directly via 8 disjoint-tag involutions `Φ₀..Φ₇`
   swapping `C(x_{i,j}^{(0)}) ↔ C(x_{i,j}^{(1)})` on tags `0x00..0x07` for hidden leaves `i ∉ I`.
3. Under the good event `G` (no Stage-1 hit, no leaf-to-leaf 256-bit collision in `y_{i,0..6}`):
   - `Φ` is a measure-preserving involution on the remaining uncached compression cells;
   - `(rt, proof)` under `(m₀, C)` equals `(rt, proof)` under `(m₁, Φ C)`;
   - `C` and `Φ C` agree everywhere outside the marked set `M(salts, y)` (queries on tag `0x00`
     hitting `(i ∉ I, salts i)` or tags `0x01..0x07` hitting `y_{i,j-1}`).
4. By VCVio's `UntilBad` (`measureETVDist_simulateQ_run_le_prEvent_bad`), Stage 2 distinguishes
   `C` from `Φ C` with probability at most the hit probability on `M(salts, y)`, which by
   tag-disjointness is at most `t₂ / 2^120`.
5. Combining with Stage-1 hit (`≤ t₁ / 2^120`) and honest leaf-to-leaf 256-bit collisions
   (`≤ 7 * 2^48 / (2 * 2^256) < 1 / 2^120`) yields `TVDist ≤ (t₁ + t₂ + 1) / 2^120 ≤ (budget + 1) / 2^120`. -/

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

private theorem hFlagged_step_support (oracle : Oracle) (marked : World.Domain → Bool)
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

private theorem hFlagged_stay_true (o : Oracle) (marked : World.Domain → Bool) {α : Type}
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

private theorem prob_eq_one_of_forall_mem_support {α : Type} (mx : ProbComp α) (p : α → Prop)
    (h : ∀ x ∈ support mx, p x) : prEvent (p <$> mx) = 1 := by
  have hcongr : prEvent (p <$> mx) = Pr{let _ ← mx}[True] :=
    prEvent_congr_of_support mx p (fun _ => True) fun x hx => ⟨fun _ => trivial, fun _ => h x hx⟩
  rw [hcongr]
  have hadd := prEvent_true_add_prFail mx
  rw [OracleComp.prFail_eq_zero, add_zero] at hadd
  exact hadd

/-- Also: if `left` and `right` agree outside `marked`, then the bad-hit probability itself is
IDENTICAL in `left` and `right`! -/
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

/-! ### Finite Programming of Distinct Cells Preserves `$ᵗ Compression` -/

/-- Monomorphic read/update on `Compression` with `CompressionInput` / `Digest` types. -/
def compGet (table : Compression) (x : CompressionInput) : Digest := table x

def updateComp (table : Compression) (x : CompressionInput) (y : Digest) : Compression :=
  Function.update table x y

theorem updateComp_self (table : Compression) (x : CompressionInput) (y : Digest) :
    compGet (updateComp table x y) x = y := by
  unfold compGet updateComp
  exact Function.update_self (f := table) x y

theorem updateComp_of_ne (table : Compression) {x z : CompressionInput} (y : Digest) (hne : z ≠ x) :
    compGet (updateComp table x y) z = compGet table z := by
  unfold compGet updateComp
  exact Function.update_of_ne (f := table) hne y

/-- Helper: mapping a uniform sample across an equivalence preserves uniformity. -/
private theorem evalDist_uniformSample_equiv {α β : Type} [SampleableType α] [SampleableType β]
    [Fintype α] [Fintype β] (e : α ≃ β) :
    𝒟[e <$> ($ᵗ α)] = 𝒟[$ᵗ β] := by
  have h := evalDist_bind_bijective_uniform_cross ($ᵗ α) ($ᵗ β)
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample
    e e.bijective (fun b => pure b)
  simpa only [bind_pure, map_eq_bind_pure_comp, Function.comp_def] using h

/-- Program a list of `(input, answer)` pairs into `table` (head overrides tail). -/
def programCells : List (CompressionInput × Digest) → Compression → Compression
  | [], table => table
  | (x, y) :: rest, table => updateComp (programCells rest table) x y

theorem programCells_outside (cells : List (CompressionInput × Digest)) (table : Compression) (x : CompressionInput)
    (hout : ∀ c ∈ cells, x ≠ c.1) :
    compGet (programCells cells table) x = compGet table x := by
  induction cells with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨a, b⟩
    rw [programCells, updateComp_of_ne _ _ (hout (a, b) (by simp))]
    exact ih (fun d hd => hout d (by simp [hd]))

theorem programCells_mem (cells : List (CompressionInput × Digest)) (hnodup : (cells.map Prod.fst).Nodup)
    (table : Compression) {x : CompressionInput} {y : Digest} (hmem : (x, y) ∈ cells) :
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

/-- Programming any `Nodup` list of keys with i.i.d. uniform values preserves `$ᵗ Compression`. -/
theorem evalDist_program_nodup {α : Type} (xs : List (CompressionInput)) (hnodup : xs.Nodup)
    (cont : (Fin xs.length → Digest) → Compression → ProbComp α) :
    𝒟[do let vals ← $ᵗ (Fin xs.length → Digest)
         let table ← $ᵗ Compression
         cont vals (programCells (List.ofFn fun k : Fin xs.length => (xs[k], vals k)) table)] =
    𝒟[do let table ← $ᵗ Compression
         cont (fun k => compGet table xs[k]) table] := by
  induction xs generalizing α with
  | nil =>
    simp only [List.length_nil, List.ofFn_zero, programCells]
    have hconst : ∀ table : Compression,
        𝒟[do let vals ← $ᵗ (Fin 0 → Digest); cont vals table] =
        𝒟[cont (fun k => compGet table [][k]) table] := by
      intro table
      have heq : (fun vals : Fin 0 → Digest => cont vals table) =
          fun _ => cont (fun k => compGet table [][k]) table := by
        funext vals; congr 1; funext i; exact Fin.elim0 i
      rw [heq]
      exact OracleComp.evalDist_bind_const ($ᵗ (Fin 0 → Digest)) _
    have hcomm := distribution_bind_comm ($ᵗ (Fin 0 → Digest)) ($ᵗ Compression)
      (fun vals table => cont vals table)
    exact hcomm.trans (_root_.evalDist_bind_congr _ _ _ hconst)
  | cons x rest ih =>
    simp only [List.nodup_cons] at hnodup
    let splitEquiv : Digest × (Fin rest.length → Digest) ≃ (Fin (rest.length + 1) → Digest) :=
      { toFun := fun ⟨v0, vs⟩ => Fin.cons v0 vs
        invFun := fun f => (f 0, fun k => f k.succ)
        left_inv := fun ⟨v0, vs⟩ => by simp
        right_inv := fun f => by ext i; cases i using Fin.cases <;> simp }
    have hstep1 : 𝒟[do let vals ← $ᵗ (Fin (rest.length + 1) → Digest)
                       let table ← $ᵗ Compression
                       cont vals (programCells (List.ofFn fun k : Fin (rest.length + 1) => ((x :: rest)[k], vals k)) table)] =
        𝒟[do let v0 ← $ᵗ Digest
             let vs ← $ᵗ (Fin rest.length → Digest)
             let table ← $ᵗ Compression
             cont (Fin.cons v0 vs)
               (updateComp (programCells (List.ofFn fun k : Fin rest.length => (rest[k], vs k)) table) x v0)] := by
      have hbi := evalDist_bind_bijective_uniform_cross
        ($ᵗ (Digest × (Fin rest.length → Digest)))
        ($ᵗ (Fin (rest.length + 1) → Digest))
        SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample
        splitEquiv splitEquiv.bijective
        (fun vals => do
          let table ← $ᵗ Compression
          cont vals (programCells (List.ofFn fun k : Fin (rest.length + 1) => ((x :: rest)[k], vals k)) table))
      rw [← hbi, SampleableType.uniformSample_prod_eq_bind]
      simp only [bind_assoc, pure_bind, splitEquiv, Equiv.coe_fn_mk,
        List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, programCells]
      rfl
    have hstep2 : 𝒟[do let v0 ← $ᵗ Digest
                       let vs ← $ᵗ (Fin rest.length → Digest)
                       let table ← $ᵗ Compression
                       cont (Fin.cons v0 vs)
                         (updateComp (programCells (List.ofFn fun k : Fin rest.length => (rest[k], vs k)) table) x v0)] =
        𝒟[do let vs ← $ᵗ (Fin rest.length → Digest)
             let table ← $ᵗ Compression
             let v0 ← $ᵗ Digest
             cont (Fin.cons v0 vs)
               (updateComp (programCells (List.ofFn fun k : Fin rest.length => (rest[k], vs k)) table) x v0)] := by
      rw [distribution_bind_comm ($ᵗ Digest) ($ᵗ (Fin rest.length → Digest))]
      apply _root_.evalDist_bind_congr; intro vs
      exact distribution_bind_comm ($ᵗ Digest) ($ᵗ Compression) _
    have hstep3 : 𝒟[do let vs ← $ᵗ (Fin rest.length → Digest)
                       let table ← $ᵗ Compression
                       let v0 ← $ᵗ Digest
                       cont (Fin.cons v0 vs)
                         (updateComp (programCells (List.ofFn fun k : Fin rest.length => (rest[k], vs k)) table) x v0)] =
        𝒟[do let table ← $ᵗ Compression
             let v0 ← $ᵗ Digest
             cont (Fin.cons v0 (fun k => compGet table rest[k])) (updateComp table x v0)] :=
      ih hnodup.2 (fun vs t => do let v0 ← $ᵗ Digest; cont (Fin.cons v0 vs) (updateComp t x v0))
    have hstep4 : 𝒟[do let table ← $ᵗ Compression
                       let v0 ← $ᵗ Digest
                       cont (Fin.cons v0 (fun k => compGet table rest[k])) (updateComp table x v0)] =
        𝒟[do let v0 ← $ᵗ Digest
             let table ← $ᵗ Compression
             cont (fun k => compGet (updateComp table x v0) (x :: rest)[k]) (updateComp table x v0)] := by
      rw [distribution_bind_comm ($ᵗ Compression) ($ᵗ Digest)]
      apply _root_.evalDist_bind_congr; intro v0
      apply _root_.evalDist_bind_congr; intro table
      have hfin : Fin.cons v0 (fun k : Fin rest.length => compGet table rest[k]) =
          fun k : Fin (rest.length + 1) => compGet (updateComp table x v0) (x :: rest)[k] := by
        funext k
        cases k using Fin.cases with
        | zero =>
          change v0 = compGet (updateComp table x v0) x
          exact (updateComp_self table x v0).symm
        | succ k' =>
          change compGet table rest[k'] = compGet (updateComp table x v0) rest[k']
          have hne : rest[k'] ≠ x := fun h => hnodup.1 (h ▸ List.getElem_mem k'.isLt)
          exact (updateComp_of_ne table v0 hne).symm
      exact congrArg (fun f => 𝒟[cont f (updateComp table x v0)]) hfin
    have hstep5 : 𝒟[do let v0 ← $ᵗ Digest
                       let table ← $ᵗ Compression
                       cont (fun k => compGet (updateComp table x v0) (x :: rest)[k]) (updateComp table x v0)] =
        𝒟[do let table ← $ᵗ Compression
             cont (fun k => compGet table (x :: rest)[k]) table] :=
      compression_table_update_bind x (fun t => cont (fun k => compGet t (x :: rest)[k]) t)
    exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))

/-! ### Marked Query Predicate and Per-Query `1 / 2^120` Hit Bound -/

/-- Single-arrow table of hidden leaf intermediate digests (avoids nested-arrow `SampleableType` blowup). -/
abbrev MidTable := Index × Fin 7 → Digest

/-- Conservative marked predicate for hidden leaves `i ∉ positions`. -/
def hidingMarked (positions : Positions) (salts : Index → Salt)
    (mid : MidTable) : World.Domain → Bool
  | .inr (.inl v) =>
      let t := (tagByte v).toNat
      if t = 0 then
        let idxNat := (v.extractLsb' 440 24).toNat
        if h : idxNat < LENGTH then
          decide ((⟨idxNat, h⟩ : Index) ∉ positions ∧ v.extractLsb' 320 120 = salts ⟨idxNat, h⟩)
        else false
      else if h1 : 1 ≤ t ∧ t ≤ 7 then
        decide (∃ i : Index, i ∉ positions ∧ low256Input v = mid (i, ⟨t - 1, by omega⟩))
      else false
  | _ => false

/-- Resampling one coordinate of a uniform function preserves its distribution (stated generically
with `[Finite]` only, never instantiating `Fintype` on the huge function space). -/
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

/-- Probability that a single uniform `BitVec w` equals a fixed `y` is `1 / 2^w`. -/
private theorem prEvent_uniform_bitvec_eq (w : Nat) (y : BitVec w) :
    (prEvent ((fun v : BitVec w => v = y) <$> ($ᵗ BitVec w))) = (1 : ENNReal) / 2 ^ w := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have hfilt : (Finset.univ.filter fun v : BitVec w => v = y) = {y} := by
    ext v; simp
  have hcard : Fintype.card (BitVec w) = 2 ^ w := by simp
  rw [hfilt, Finset.card_singleton, Nat.cast_one, hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- Evaluating a uniform function `D → BitVec w` at a fixed coordinate `a` gives exact `1 / 2^w`,
without ever constructing `Fintype (D → BitVec w)`. -/
private theorem prEvent_uniform_fun_bitvec_eval {D : Type} {w : Nat} [DecidableEq D] [Finite D]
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

/-- Generic marginalization of first component of an independent pair draw. -/
private theorem prEvent_pair_fst {A B : Type} (ma : ProbComp A) (mb : ProbComp B) (p : A → Prop) :
    prEvent ((fun x : A × B => p x.1) <$> (do let a ← ma; let b ← mb; pure (a, b))) =
      prEvent (p <$> ma) := by
  have hfst : 𝒟[Prod.fst <$> (do let a ← ma; let b ← mb; pure (a, b))] = 𝒟[ma] := by
    simp only [map_bind, map_pure]
    have hconst : ∀ a : A, 𝒟[mb >>= fun _ => pure a] = 𝒟[pure a] := fun a =>
      OracleComp.evalDist_bind_const mb (pure a)
    simpa only [bind_pure] using _root_.evalDist_bind_congr ma _ _ hconst
  simpa only [prEvent_map] using (EvalDistEq.of_evalDist_eq hfst).prEvent_eq p

/-- Generic marginalization of second component of an independent pair draw. -/
private theorem prEvent_pair_snd {A B : Type} (ma : ProbComp A) (mb : ProbComp B) (p : B → Prop) :
    prEvent ((fun x : A × B => p x.2) <$> (do let a ← ma; let b ← mb; pure (a, b))) =
      prEvent (p <$> mb) := by
  have hsnd : 𝒟[Prod.snd <$> (do let a ← ma; let b ← mb; pure (a, b))] = 𝒟[mb] := by
    simp only [map_bind, map_pure, bind_pure]
    exact OracleComp.evalDist_bind_const ma mb
  simpa only [prEvent_map] using (EvalDistEq.of_evalDist_eq hsnd).prEvent_eq p

/-- Generic pair collision probability in `D → BitVec w` (`a₁ ≠ a₂`), via `uniform_coord_bind`
(never instantiates `Fintype (D → BitVec w)`!). -/
private theorem prEvent_uniform_fun_pair_eq {D : Type} {w : Nat} [DecidableEq D] [Finite D]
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

/-- Generic private-coin swap lemma: `Countable` is only needed on `unifSpec.Range coins`! -/
private theorem prEvent_swap_coins {A β : Type} (ma : ProbComp A) (coins : unifSpec.Domain)
    (f : A → unifSpec.Range coins → ProbComp β) (p : β → Prop) :
    prEvent (p <$> (do let a ← ma; let c ← (liftM (unifSpec.query coins) : ProbComp _); f a c)) =
    prEvent (p <$> (do let c ← (liftM (unifSpec.query coins) : ProbComp _); let a ← ma; f a c)) := by
  have hswap := (distribution_bind_comm (liftM (unifSpec.query coins) : ProbComp _) ma
    (fun c a => f a c)).symm
  exact (EvalDistEq.of_evalDist_eq hswap).prEvent_eq p

/-- Joint uniform draw of `(salts, mid)`. -/
def hidingSecretDraw : ProbComp ((Index → Salt) × MidTable) := do
  let s ← $ᵗ (Index → Salt)
  let m ← $ᵗ MidTable
  pure (s, m)

/-- For ANY fixed query `q`, `Pr_{(salts, mid)}[hidingMarked positions salts mid q = true] ≤ 1 / 2^120`. -/
theorem single_query_hiding_marked_prob (positions : Positions) (q : World.Domain) :
    Pr{let p ← hidingSecretDraw}[hidingMarked positions p.1 p.2 q = true] ≤
      (1 : ENNReal) / 2 ^ 120 := by
  classical
  rcases q with coins | pub
  · simp [hidingMarked]
  · rcases pub with v | perm
    · simp only [hidingMarked]
      by_cases ht0 : (tagByte v).toNat = 0
      · simp only [ht0, ↓reduceIte]
        by_cases hidx : (v.extractLsb' 440 24).toNat < LENGTH
        · simp only [hidx, ↓reduceDIte, decide_eq_true_eq]
          let idx : Index := ⟨(v.extractLsb' 440 24).toNat, hidx⟩
          have hdrop : Pr{let p ← hidingSecretDraw}[idx ∉ positions ∧ v.extractLsb' 320 120 = p.1 idx] ≤
              Pr{let s ← $ᵗ (Index → Salt)}[s idx = v.extractLsb' 320 120] := by
            have h1 : Pr{let p ← hidingSecretDraw}[idx ∉ positions ∧ v.extractLsb' 320 120 = p.1 idx] ≤
                Pr{let p ← hidingSecretDraw}[p.1 idx = v.extractLsb' 320 120] :=
              prEvent_mono _ _ _ fun _ h => h.2.symm
            exact h1.trans_eq (prEvent_pair_fst ($ᵗ (Index → Salt)) ($ᵗ MidTable)
              (fun s => s idx = v.extractLsb' 320 120))
          exact hdrop.trans_eq (prEvent_uniform_fun_bitvec_eval idx (v.extractLsb' 320 120))
        · simp only [hidx, ↓reduceDIte, Bool.false_eq_true]
          rw [prEvent_eq_zero_of_forall_not _ _ fun _ h => h]
          exact zero_le
      · simp only [ht0, ↓reduceIte]
        by_cases ht17 : 1 ≤ (tagByte v).toNat ∧ (tagByte v).toNat ≤ 7
        · simp only [ht17, and_self, ↓reduceDIte, decide_eq_true_eq]
          let stage : Fin 7 := ⟨(tagByte v).toNat - 1, by omega⟩
          have hproj : Pr{let p ← hidingSecretDraw}[∃ i : Index, i ∉ positions ∧ low256Input v = p.2 (i, stage)] =
              Pr{let m ← $ᵗ MidTable}[∃ i : Index, i ∉ positions ∧ low256Input v = m (i, stage)] :=
            prEvent_pair_snd ($ᵗ (Index → Salt)) ($ᵗ MidTable)
              (fun m => ∃ i : Index, i ∉ positions ∧ low256Input v = m (i, stage))
          rw [hproj]
          have heach : ∀ i : Index,
              Pr{let m ← $ᵗ MidTable}[i ∉ positions ∧ low256Input v = m (i, stage)] ≤
              (1 : ENNReal) / 2 ^ 256 := by
            intro i
            refine (prEvent_mono _ _ _ fun m h => h.2.symm).trans_eq ?_
            exact prEvent_uniform_fun_bitvec_eval (D := Index × Fin 7) (w := 256)
              (i, stage) (low256Input v)
          calc Pr{let m ← $ᵗ MidTable}[∃ i : Index, i ∉ positions ∧ low256Input v = m (i, stage)]
              ≤ (Fintype.card Index : ENNReal) * ((1 : ENNReal) / 2 ^ 256) :=
                prEvent_exists_le_card_mul _ _ heach
            _ = (LENGTH : ENNReal) / 2 ^ 256 := by
                rw [Fintype.card_fin, mul_one_div]
            _ ≤ (1 : ENNReal) / 2 ^ 120 := by
                rw [ENNReal.div_le_iff (by positivity) (by finiteness)]
                have hmul : (1 : ENNReal) / 2 ^ 120 * 2 ^ 256 = 2 ^ 136 := by
                  rw [show (2 : ENNReal) ^ 256 = 2 ^ 120 * 2 ^ 136 by rw [← pow_add]]
                  rw [one_div, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]
                rw [hmul]
                have hlt : LENGTH ≤ 2 ^ 136 := by unfold LENGTH LOG_LENGTH; norm_num
                exact_mod_cast hlt
        · simp only [ht17, ↓reduceDIte, Bool.false_eq_true]
          rw [prEvent_eq_zero_of_forall_not _ _ fun _ h => h]
          exact zero_le
    · simp [hidingMarked]

/-- Generic expected hit bound for ANY secret distribution `secretDraw` and predicate `marked`
with per-query hit probability `≤ pSingle` against ANY adaptive `t₂`-query computation.
Stated polymorphically over `Secret` so the kernel never unfolds large function spaces. -/
theorem flagged_hit_bound_generic {Secret α : Type} (oracle : Oracle)
    (secretDraw : ProbComp Secret) (marked : Secret → World.Domain → Bool)
    (hcoins : ∀ p c, marked p (.inl c) = false)
    (pSingle : ENNReal)
    (hsingle : ∀ q : PublicSpec.Domain,
      Pr{let p ← secretDraw}[marked p (.inr q) = true] ≤ pSingle)
    (computation : OracleComp World α) (t₂ : Nat) (bounded : PublicQueryBound computation t₂) :
    Pr{let p ← secretDraw
       let result ← hFlaggedRun oracle (marked p) computation}[result.2.2 = true] ≤
      (t₂ : ENNReal) * pSingle := by
  classical
  induction computation using OracleComp.inductionOn generalizing t₂ with
  | pure value =>
    simp [hFlaggedRun]
  | query_bind query next ih =>
    change Oracle.callCost query ≤ t₂ ∧
      (∀ answer, PublicQueryBound (next answer) (t₂ - Oracle.callCost query)) at bounded
    rcases query with coins | pub
    · have hstep : ∀ p : Secret,
          hFlaggedRun oracle (marked p)
            ((liftM (World.query (.inl coins)) : OracleComp World _) >>= next) =
          (liftM (unifSpec.query coins) : ProbComp _) >>= fun a =>
            hFlaggedRun oracle (marked p) (next a) := by
        intro p
        simp only [hFlaggedRun, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind, hFlaggedHandler_run, hcoins,
          Bool.or_false, Oracle.world, QueryImpl.add_apply_inl, bind_assoc, pure_bind]
        rfl
      simp_rw [hstep]
      have hswap := prEvent_swap_coins secretDraw coins
        (fun p a => hFlaggedRun oracle (marked p) (next a))
        (fun result => result.2.2 = true)
      have hlhs : prEvent (secretDraw >>= fun p =>
            (fun result => result.2.2 = true) <$>
              ((liftM (unifSpec.query coins) : ProbComp _) >>= fun a =>
                hFlaggedRun oracle (marked p) (next a))) =
          prEvent ((fun result => result.2.2 = true) <$>
            (do let p ← secretDraw
                let a ← (liftM (unifSpec.query coins) : ProbComp _)
                hFlaggedRun oracle (marked p) (next a))) := by
        simp only [map_bind]
      change prEvent (secretDraw >>= fun p =>
          (fun result => result.2.2 = true) <$>
            ((liftM (unifSpec.query coins) : ProbComp _) >>= fun a =>
              hFlaggedRun oracle (marked p) (next a))) ≤ _
      rw [hlhs, hswap]
      apply prEvent_bind_le_of_forall_le
      intro a
      simpa only [map_bind] using ih a t₂ (by simpa [Oracle.callCost] using bounded.2 a)
    · have hpos : 1 ≤ t₂ := bounded.1
      let a := oracle.answer (m := Id) pub
      let stepComp : OracleComp World α := (liftM (World.query (.inr pub)) : OracleComp World _) >>= next
      have hpoint : ∀ p : Secret,
          Pr{let result ← hFlaggedRun oracle (marked p) stepComp}[result.2.2 = true] ≤
          ({p | marked p (.inr pub) = true} : Set _).indicator (fun _ => (1 : ENNReal)) p +
          Pr{let result ← hFlaggedRun oracle (marked p) (next a)}[result.2.2 = true] := by
        intro p
        cases hmk : marked p (.inr pub) with
        | true =>
          rw [Set.indicator_of_mem (show p ∈ {p | marked p (.inr pub) = true} from hmk)]
          exact (prEvent_le_one _).trans le_self_add
        | false =>
          rw [Set.indicator_of_notMem (show p ∉ {p | marked p (.inr pub) = true} by simp [hmk]),
            zero_add]
          have heq : hFlaggedRun oracle (marked p) stepComp =
              hFlaggedRun oracle (marked p) (next a) := by
            simp only [stepComp, hFlaggedRun, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, StateT.run_bind, hFlaggedHandler_run, hmk, Bool.or_false,
              Oracle.world, QueryImpl.add_apply_inr, bind_assoc, pure_bind]
            rcases pub with x | (x | x) <;> rfl
          rw [heq]
      rw [← map_bind (f := fun result : α × Unit × Bool => result.2.2 = true)]
      rw [prEvent_bind_eq_lintegral_of_discrete]
      calc ∫⁻ p, Pr{let result ← hFlaggedRun oracle (marked p) stepComp}[result.2.2 = true] ∂𝒟[secretDraw]
          ≤ ∫⁻ p, (({p | marked p (.inr pub) = true} : Set _).indicator (fun _ => (1 : ENNReal)) p +
              Pr{let result ← hFlaggedRun oracle (marked p) (next a)}[result.2.2 = true]) ∂𝒟[secretDraw] :=
            MeasureTheory.lintegral_mono hpoint
        _ = Pr{let p ← secretDraw}[marked p (.inr pub) = true] +
            Pr{let p ← secretDraw
               let result ← hFlaggedRun oracle (marked p) (next a)}[result.2.2 = true] := by
            rw [MeasureTheory.lintegral_add_left Measurable.of_discrete,
              MeasureTheory.lintegral_indicator MeasurableSet.of_discrete,
              prEvent_eq_evalDist_of_discrete,
              ← map_bind (f := fun result : α × Unit × Bool => result.2.2 = true),
              prEvent_bind_eq_lintegral_of_discrete]
            simp [MeasureTheory.lintegral_const]
        _ ≤ pSingle + ((t₂ - 1 : Nat) : ENNReal) * pSingle :=
            add_le_add (hsingle pub) (ih a (t₂ - 1) (bounded.2 a))
        _ = (t₂ : ENNReal) * pSingle := by
            conv_lhs => arg 1; rw [← one_mul pSingle]
            rw [← add_mul]
            congr 1
            have : (1 : Nat) + (t₂ - 1) = t₂ := by omega
            exact_mod_cast this

/-- Expected Stage-2 hit probability under an independent uniform draw of `(salts, mid)`
against ANY fixed oracle `oracle` and ANY adaptive computation of budget `t₂`: at most `t₂ / 2^120`. -/
theorem flagged_hiding_hit_bound (oracle : Oracle) (positions : Positions) {α : Type}
    (computation : OracleComp World α) (t₂ : Nat) (bounded : PublicQueryBound computation t₂) :
    Pr{let p ← hidingSecretDraw
       let result ← hFlaggedRun oracle (hidingMarked positions p.1 p.2) computation}[result.2.2 = true] ≤
      (t₂ : ENNReal) / 2 ^ 120 := by
  have h := flagged_hit_bound_generic oracle hidingSecretDraw
    (fun p => hidingMarked positions p.1 p.2)
    (fun _ _ => rfl)
    ((1 : ENNReal) / 2 ^ 120)
    (fun q => single_query_hiding_marked_prob positions (.inr q))
    computation t₂ bounded
  rw [mul_one_div] at h
  exact h

/-! ### Pairwise Injectivity Bound for `mid : MidTable` -/

def MidInj (mid : MidTable) : Prop :=
  ∀ (j : Fin 7) (i₁ i₂ : Index), i₁ ≠ i₂ → mid (i₁, j) ≠ mid (i₂, j)

/-- Generic pairwise-injectivity failure bound over abstract finite `I, J`, avoiding
instantiating large concrete product `Fintype`s during elaboration. -/
private theorem not_midInj_prob_generic {I J : Type} {w : Nat}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [SampleableType (I × J → BitVec w)]
    {nI nJ : Nat} (hI : Fintype.card I = nI) (hJ : Fintype.card J = nJ) :
    prEvent ((fun mid : I × J → BitVec w =>
        ¬ ∀ (j : J) (i₁ i₂ : I), i₁ ≠ i₂ → mid (i₁, j) ≠ mid (i₂, j)) <$>
      ($ᵗ (I × J → BitVec w))) ≤
      ((nJ * nI * nI : Nat) : ENNReal) / 2 ^ w := by
  classical
  have hmono : prEvent ((fun mid : I × J → BitVec w =>
        ¬ ∀ (j : J) (i₁ i₂ : I), i₁ ≠ i₂ → mid (i₁, j) ≠ mid (i₂, j)) <$>
        ($ᵗ (I × J → BitVec w))) ≤
      prEvent ((fun mid : I × J → BitVec w =>
        ∃ j : J, ∃ i₁ : I, ∃ i₂ : I, i₁ ≠ i₂ ∧ mid (i₁, j) = mid (i₂, j)) <$>
        ($ᵗ (I × J → BitVec w))) := by
    apply prEvent_mono
    intro mid hbad
    push Not at hbad
    exact hbad
  refine hmono.trans ?_
  have hj : ∀ j : J,
      prEvent ((fun mid : I × J → BitVec w =>
        ∃ i₁ : I, ∃ i₂ : I, i₁ ≠ i₂ ∧ mid (i₁, j) = mid (i₂, j)) <$>
        ($ᵗ (I × J → BitVec w))) ≤
      (Fintype.card I : ENNReal) * ((Fintype.card I : ENNReal) * ((1 : ENNReal) / 2 ^ w)) := by
    intro j
    apply prEvent_exists_le_card_mul
    intro i₁
    apply prEvent_exists_le_card_mul
    intro i₂
    by_cases hne : i₁ = i₂
    · rw [prEvent_eq_zero_of_forall_not _ _ fun _ h => h.1 hne]
      exact zero_le
    · have hne' : (i₁, j) ≠ (i₂, j) := fun h => hne (congrArg Prod.fst h)
      exact (prEvent_mono _ _ _ fun _ h => h.2).trans_eq
        (prEvent_uniform_fun_pair_eq (D := I × J) (w := w) (i₁, j) (i₂, j) hne')
  calc prEvent ((fun mid : I × J → BitVec w =>
          ∃ j : J, ∃ i₁ : I, ∃ i₂ : I, i₁ ≠ i₂ ∧ mid (i₁, j) = mid (i₂, j)) <$>
          ($ᵗ (I × J → BitVec w)))
      ≤ (Fintype.card J : ENNReal) *
          ((Fintype.card I : ENNReal) * ((Fintype.card I : ENNReal) * ((1 : ENNReal) / 2 ^ w))) :=
        prEvent_exists_le_card_mul _ _ hj
    _ = ((nJ * nI * nI : Nat) : ENNReal) / 2 ^ w := by
        rw [hI, hJ, ← mul_assoc, ← mul_assoc, mul_one_div]
        congr 1; push_cast; ring

/-- Probability that `¬ MidInj mid` under uniform `mid ← $ᵗ MidTable`
is at most `7 * LENGTH^2 / 2^256`. -/
theorem not_midInj_prob_le :
    (prEvent ((fun mid : MidTable => ¬ MidInj mid) <$> ($ᵗ MidTable))) ≤
      ((7 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256 :=
  not_midInj_prob_generic (I := Index) (J := Fin 7) (w := 256)
    (Fintype.card_fin LENGTH) (Fintype.card_fin 7)

end CommitGolfCandidate
