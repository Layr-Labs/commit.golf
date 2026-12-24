import CommitGolfCandidate.SpecScheme

/-! Complete 120-bit statistical hiding proof for the pure mixed-radix Merkle scheme
(`spec_hiding_theorem`), achieving `TVDist ≤ HIDING_ERROR openingSize queryBudget`
with ZERO factor-of-2 triangle loss via exact 8-stage compression programming and
direct coupling of `m₀` and `m₁` under `hOracle_change_distance_le_hit`. -/

namespace CommitGolfCandidate

local instance hidingProofDiscreteSpace {α : Type} : MeasurableSpace α := ⊤
open CommitGolf OracleComp OracleSpec OracleComp.DeferredSampling

/-! ### Part 1: Two-Stage Query Budget & Counted Lazy Cache Coverage -/

private theorem some_supported_world {α : Type} (computation : OracleComp World α) :
    ∃ result, result ∈ support computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact ⟨value, by simp⟩
  | query_bind query _ ih =>
    obtain ⟨result, reached⟩ := ih default
    exact ⟨result, (mem_support_bind_iff _ _ _).mpr
      ⟨default, mem_support_query query default, reached⟩⟩

private theorem counted_query_support {α : Type} (query : World.Domain)
    (next : World.Range query → OracleComp World α) (answer : World.Range query)
    (result : α × Nat) (reached : result ∈ support (Hiding.counted (next answer))) :
    (result.1, Oracle.callCost query + result.2) ∈ support
      (Hiding.counted ((liftM (World.query query) : OracleComp World _) >>= next)) := by
  rw [Hiding.counted, costDist, instrumentedRun, simulateQ_bind, simulateQ_query, WriterT.run_bind]
  refine (mem_support_bind_iff _ _ _).mpr
    ⟨(answer, (Multiplicative.ofAdd (Oracle.callCost query) : Multiplicative Nat)), ?_, ?_⟩
  · simp [QueryImpl.withAddCost, QueryImpl.withCost]
  · change (result.1, Oracle.callCost query + result.2) ∈ support
      ((fun value : α × Nat => (value.1, Oracle.callCost query + value.2)) <$>
        Hiding.counted (next answer))
    rw [support_map]
    exact ⟨result, reached, by simp [Nat.add_comm]⟩

theorem public_query_bound_of_counted_support {α : Type} (computation : OracleComp World α)
    (budget : Nat) (bounded : ∀ result ∈ support (Hiding.counted computation), result.2 ≤ budget) :
    PublicQueryBound computation budget := by
  induction computation using OracleComp.inductionOn generalizing budget with
  | pure _ => trivial
  | query_bind query next ih =>
    change Oracle.callCost query ≤ budget ∧
      (∀ answer, PublicQueryBound (next answer) (budget - Oracle.callCost query))
    constructor
    · obtain ⟨result, reached⟩ := some_supported_world (Hiding.counted (next default))
      have bound := bounded _ (counted_query_support query next default result reached)
      change Oracle.callCost query + result.2 ≤ budget at bound
      omega
    · intro answer
      apply ih answer
      intro result reached
      have bound := bounded _ (counted_query_support query next answer result reached)
      change Oracle.callCost query + result.2 ≤ budget at bound
      omega

theorem hiding_observe_query_bound {AdversaryState Output : Type} {openingSize budget : Nat}
    (adversary : Hiding.HidingAdversary AdversaryState Output openingSize)
    (bounded : Hiding.QueryBound adversary budget)
    (first : Hiding.HidingChallenge AdversaryState openingSize × Nat)
    (reached : first ∈ support (Hiding.counted adversary.choose))
    (root : Commitment) (proof : Proof) :
    PublicQueryBound (adversary.observe first.1.aux root proof) (budget - first.2) := by
  apply public_query_bound_of_counted_support
  intro last observed
  have bound := (bounded first reached).2 root proof last observed
  omega

private theorem compression_run_bind_h (perm : Perm) {α β : Type}
    (first : OracleComp World α) (next : α → OracleComp World β) (cache : CompressionCache) :
    compressionRun perm (first >>= next) cache =
      (compressionRun perm first cache >>= fun r => compressionRun perm (next r.1) r.2) := by
  simp [compressionRun, simulateQ_bind, StateT.run_bind]

private theorem compression_run_map_h (perm : Perm) {α β : Type} (f : α → β)
    (comp : OracleComp World α) (cache : CompressionCache) :
    compressionRun perm (f <$> comp) cache =
      (fun r => (f r.1, r.2)) <$> compressionRun perm comp cache := by
  simp [compressionRun]

private theorem fixed_oracle_run_bind_h (oracle : Oracle) {α β : Type}
    (comp : OracleComp World α) (next : α → OracleComp World β) :
    fixedOracleRun oracle (comp >>= next) =
      (fixedOracleRun oracle comp >>= fun v => fixedOracleRun oracle (next v)) := by
  simp only [fixedOracleRun, oracle_run_bind, map_bind, map_pure, bind_map_left]
  simp only [map_eq_bind_pure_comp]
  apply bind_congr; intro x; cases x
  apply bind_congr; intro y; cases y
  rfl

/-- Lazy execution of `Hiding.counted comp` simultaneously tracks the exact syntactic public
call count `calls` AND bounds the populated cache domain by `known.card + calls`. -/
theorem compression_cache_covered_counted (perm : Perm) {α : Type}
    (comp : OracleComp World α) (cache : CompressionCache)
    (known : Finset (CompressionInput)) (covered : ∀ x, cache x ≠ none → x ∈ known)
    (res : (α × Nat) × CompressionCache)
    (reached : res ∈ support (compressionRun perm (Hiding.counted comp) cache)) :
    ∃ keys : Finset (CompressionInput), keys.card ≤ known.card + res.1.2 ∧
      ∀ x, res.2 x ≠ none → x ∈ keys := by
  classical
  induction comp using OracleComp.inductionOn generalizing cache known res with
  | pure value =>
    have hcnt : Hiding.counted (pure value : OracleComp World α) = pure (value, 0) := by
      simp [Hiding.counted, costDist, instrumentedRun]
      rfl
    rw [hcnt, compression_run_pure, support_pure, Set.mem_singleton_iff] at reached
    subst res
    exact ⟨known, by simp, covered⟩
  | query_bind query next ih =>
    have hcnt : Hiding.counted ((liftM (World.query query) : OracleComp World _) >>= next) =
        (liftM (World.query query) : OracleComp World _) >>= fun a =>
          (fun p : α × Nat => (p.1, Oracle.callCost query + p.2)) <$> Hiding.counted (next a) := by
      rw [Hiding.counted, costDist, instrumentedRun, simulateQ_bind, simulateQ_query, WriterT.run_bind]
      have hq : (QueryImpl.withAddCost (QueryImpl.ofLift World (OracleComp World)) Oracle.callCost query).run =
          (liftM (World.query query) : OracleComp World _) >>= fun a =>
            pure (a, (Multiplicative.ofAdd (Oracle.callCost query) : Multiplicative Nat)) := by
        rw [QueryImpl.withAddCost, QueryImpl.withCost, QueryImpl.withTraceBefore_apply, WriterT.run_bind]
        change ((pure (PUnit.unit, Multiplicative.ofAdd (Oracle.callCost query))) >>=
          fun (x : PUnit × Multiplicative Nat) =>
            ((liftM (World.query query) : OracleComp World _) >>=
              fun a => pure (a, (1 : Multiplicative Nat))) >>=
            fun (y : World.Range query × Multiplicative Nat) =>
              pure (y.1, x.2 * y.2)) = _
        simp only [bind_assoc, pure_bind, mul_one]
      have hcont : ((OracleSpec.query query).cont <$>
          (QueryImpl.ofLift World (OracleComp World)).withAddCost Oracle.callCost
            (OracleSpec.query query).input).run =
          (QueryImpl.withAddCost (QueryImpl.ofLift World (OracleComp World)) Oracle.callCost query).run := by
        change (id <$> (QueryImpl.withAddCost (QueryImpl.ofLift World (OracleComp World)) Oracle.callCost query)).run = _
        rw [id_map]
      change (((OracleSpec.query query).cont <$>
          (QueryImpl.ofLift World (OracleComp World)).withAddCost Oracle.callCost
            (OracleSpec.query query).input).run >>= fun x => _) = _
      rw [hcont, hq]
      simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
      apply bind_congr; intro a
      change ((simulateQ (QueryImpl.withAddCost (QueryImpl.ofLift World (OracleComp World)) Oracle.callCost)
        (next a)).run >>= fun (p : α × Multiplicative Nat) =>
          pure (p.1, Multiplicative.ofAdd (Oracle.callCost query) * p.2)) =
        ((simulateQ (QueryImpl.withAddCost (QueryImpl.ofLift World (OracleComp World)) Oracle.callCost)
          (next a)).run >>= fun (p : α × Nat) => pure (p.1, Oracle.callCost query + p.2))
      apply bind_congr; intro p
      rfl
    rw [hcnt] at reached
    rcases query with coins | pub
    · rw [compression_run_private, mem_support_bind_iff] at reached
      obtain ⟨a, _, htail⟩ := reached
      rw [compression_run_map_h, support_map] at htail
      obtain ⟨r, hr, rfl⟩ := htail
      obtain ⟨keys, hcard, hcov⟩ := ih a cache known covered r hr
      exact ⟨keys, by simpa [Oracle.callCost] using hcard, hcov⟩
    · rcases pub with input | permQ
      · rw [compression_run_compress] at reached
        cases hcached : cache input with
        | some ans =>
          rw [hcached] at reached; dsimp only at reached
          rw [compression_run_map_h, support_map] at reached
          obtain ⟨r, hr, rfl⟩ := reached
          obtain ⟨keys, hcard, hcov⟩ := ih ans cache known covered r hr
          have hcost : Oracle.callCost (.inr (.inl input)) = 1 := rfl
          exact ⟨keys, by
            dsimp only; rw [hcost]
            exact hcard.trans (Nat.add_le_add_left (Nat.le_add_left _ _) _), hcov⟩
        | none =>
          rw [hcached] at reached; dsimp only at reached
          rw [mem_support_bind_iff] at reached
          obtain ⟨ans, _, htail⟩ := reached
          rw [compression_run_map_h, support_map] at htail
          obtain ⟨r, hr, rfl⟩ := htail
          have nextCov : ∀ x, (cache.cacheQuery input ans) x ≠ none → x ∈ insert input known := by
            intro x hx
            by_cases same : x = input
            · exact same ▸ Finset.mem_insert_self _ _
            · rw [QueryCache.cacheQuery_of_ne _ _ same] at hx
              exact Finset.mem_insert_of_mem (covered x hx)
          obtain ⟨keys, hcard, hcov⟩ := ih ans (cache.cacheQuery input ans) (insert input known) nextCov r hr
          have hins := Finset.card_insert_le input known
          have hcost : Oracle.callCost (.inr (.inl input)) = 1 := rfl
          exact ⟨keys, by
            dsimp only; rw [hcost]
            exact hcard.trans ((Nat.add_le_add_right hins r.1.2).trans_eq (Nat.add_assoc _ _ _)), hcov⟩
      · rcases permQ with input | input
        · rw [compression_run_permute, compression_run_map_h, support_map] at reached
          obtain ⟨r, hr, rfl⟩ := reached
          obtain ⟨keys, hcard, hcov⟩ := ih (perm input) cache known covered r hr
          exact ⟨keys, by simp only [Oracle.callCost]; omega, hcov⟩
        · rw [compression_run_inverse, compression_run_map_h, support_map] at reached
          obtain ⟨r, hr, rfl⟩ := reached
          obtain ⟨keys, hcard, hcov⟩ := ih (perm.symm input) cache known covered r hr
          exact ⟨keys, by simp only [Oracle.callCost]; omega, hcov⟩

/-- Staged lazy-eager equivalence preserving the exact counted first-stage call count. -/
theorem staged_compression_sampling_counted (perm : Perm) {α β : Type}
    (first : OracleComp World α) (next : α → OracleComp World β) :
    𝒟[do let table ← $ᵗ Compression
         fixedOracleRun ⟨table, perm⟩ (first >>= next)] =
    𝒟[do let (fc, cache) ← compressionRun perm (Hiding.counted first) ∅
         let table ← $ᵗ Compression
         fixedOracleRun ⟨tableExtending cache table, perm⟩ (next fc.1)] := by
  have h1 : first >>= next = (Hiding.counted first) >>= fun fc => next fc.1 := by
    have hf : Prod.fst <$> Hiding.counted first = first :=
      fst_map_costDist first ⟨Oracle.callCost⟩
    conv_lhs => rw [← hf, bind_map_left]
  rw [h1, ← compression_sampling_empty, compression_run_bind_h, map_bind]
  apply _root_.evalDist_bind_congr
  rintro ⟨fc, cache⟩
  exact compression_sampling_equivalence perm (next fc.1) cache

/-! ### Part 2: Exact Salt Splitting & Zero-Error 8-Stage Table Programming -/

noncomputable def hiddenIndices (positions : Positions) : List Index :=
  (Finset.univ.filter (· ∉ positions)).toList

theorem hiddenIndices_nodup (positions : Positions) : (hiddenIndices positions).Nodup :=
  Finset.nodup_toList _

theorem mem_hiddenIndices (positions : Positions) (i : Index) :
    i ∈ hiddenIndices positions ↔ i ∉ positions := by
  simp [hiddenIndices]

def mergeSalts (positions : Positions) (sOpen sHid : Index → Salt) : Index → Salt :=
  fun i => if i ∈ positions then sOpen i else sHid i

private def mergeList {D R : Type} [DecidableEq D] : List D → (D → R) → (D → R) → (D → R)
  | [], sOpen, _ => sOpen
  | a :: rest, sOpen, sHid => Function.update (mergeList rest sOpen sHid) a (sHid a)

private theorem mergeList_eq_ite {D R : Type} [DecidableEq D]
    (xs : List D) (sOpen sHid : D → R) (d : D) :
    mergeList xs sOpen sHid d = if d ∈ xs then sHid d else sOpen d := by
  induction xs with
  | nil => simp [mergeList]
  | cons a rest ih =>
    unfold mergeList
    by_cases hda : d = a
    · subst d; simp
    · simp [hda, ih]

/-- Splitting a uniform function `D → R` into two independent uniform draws merged on `xs`
preserves exact uniformity (stated generically with `[Finite]` only). -/
private theorem evalDist_mergeList {D R α : Type} [DecidableEq D] [Finite D] [Finite R]
    [Nonempty R] [SampleableType R] [SampleableType (D → R)]
    (xs : List D) (hnodup : xs.Nodup) (cont : (D → R) → ProbComp α) :
    𝒟[do let sOpen ← $ᵗ (D → R)
         let sHid ← $ᵗ (D → R)
         cont (mergeList xs sOpen sHid)] =
    𝒟[do let s ← $ᵗ (D → R); cont s] := by
  induction xs generalizing α with
  | nil =>
    simp only [mergeList]
    apply _root_.evalDist_bind_congr; intro sOpen
    exact OracleComp.evalDist_bind_const ($ᵗ (D → R)) (cont sOpen)
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnodup
    have hstep1 :
        𝒟[do let sOpen ← $ᵗ (D → R)
             let sHid ← $ᵗ (D → R)
             cont (mergeList (a :: rest) sOpen sHid)] =
        𝒟[do let sOpen ← $ᵗ (D → R)
             let sHid ← $ᵗ (D → R)
             let v ← $ᵗ R
             cont (Function.update (mergeList rest sOpen sHid) a v)] := by
      apply _root_.evalDist_bind_congr; intro sOpen
      rw [← uniform_coord_bind (D := D) (R := R) a (fun sHid => cont (mergeList (a :: rest) sOpen sHid))]
      apply _root_.evalDist_bind_congr; intro sHid
      apply _root_.evalDist_bind_congr; intro v
      have hrest : mergeList rest sOpen (Function.update sHid a v) = mergeList rest sOpen sHid := by
        funext d
        rw [mergeList_eq_ite, mergeList_eq_ite]
        split_ifs with hd
        · exact Function.update_of_ne (fun h => hnodup.1 (by rwa [← h])) _ _
        · rfl
      simp only [mergeList, Function.update_self, hrest]
    have hstep2 :
        𝒟[do let sOpen ← $ᵗ (D → R)
             let sHid ← $ᵗ (D → R)
             let v ← $ᵗ R
             cont (Function.update (mergeList rest sOpen sHid) a v)] =
        𝒟[do let s ← $ᵗ (D → R)
             let v ← $ᵗ R
             cont (Function.update s a v)] :=
      ih hnodup.2 (fun s => do let v ← $ᵗ R; cont (Function.update s a v))
    exact hstep1.trans (hstep2.trans (uniform_coord_bind a cont))

theorem evalDist_mergeSalts {α : Type} (positions : Positions)
    (cont : (Index → Salt) → ProbComp α) :
    𝒟[do let sOpen ← $ᵗ (Index → Salt)
         let sHid ← $ᵗ (Index → Salt)
         cont (mergeSalts positions sOpen sHid)] =
    𝒟[do let s ← $ᵗ (Index → Salt); cont s] := by
  have heq : ∀ sOpen sHid, mergeList (hiddenIndices positions) sOpen sHid = mergeSalts positions sOpen sHid := by
    intro sOpen sHid; funext i
    rw [mergeList_eq_ite]
    unfold mergeSalts
    by_cases hi : i ∈ positions <;> simp [hi, mem_hiddenIndices]
  simp_rw [← heq]
  exact evalDist_mergeList (hiddenIndices positions) (hiddenIndices_nodup positions) cont

/-- Unified zero-error programming lemma: programming a uniform `Compression` table at
`(key f d, f d)` for `d ∈ xs` (`xs.Nodup`) preserves exact uniformity for any `key` and
continuation `cont` that do not inspect `f` on `xs`. Requires NO injectivity on `key`
and NO `Fintype (D → Digest)`! -/
theorem evalDist_program_fun_ignore {D α : Type} [DecidableEq D] [Finite D]
    [SampleableType (D → Digest)]
    (xs : List D) (hnodup : xs.Nodup) (key : (D → Digest) → D → CompressionInput)
    (hkey_ignore : ∀ f g : D → Digest, (∀ d, d ∉ xs → f d = g d) → key f = key g)
    (cont : (D → Digest) → Compression → ProbComp α)
    (hignore : ∀ f g : D → Digest, (∀ d, d ∉ xs → f d = g d) → cont f = cont g) :
    𝒟[do let f ← $ᵗ (D → Digest)
         let table ← $ᵗ Compression
         cont f (programCells (xs.map fun d => (key f d, f d)) table)] =
    𝒟[do let f ← $ᵗ (D → Digest)
         let table ← $ᵗ Compression
         cont f table] := by
  induction xs generalizing α with
  | nil => simp [programCells]
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnodup
    have hstep1 :
        𝒟[do let f ← $ᵗ (D → Digest)
             let table ← $ᵗ Compression
             cont f (programCells ((a :: rest).map fun d => (key f d, f d)) table)] =
        𝒟[do let f ← $ᵗ (D → Digest)
             let v ← $ᵗ Digest
             let table ← $ᵗ Compression
             cont f (updateComp (programCells (rest.map fun d => (key f d, f d)) table) (key f a) v)] := by
      rw [← uniform_coord_bind (D := D) (R := Digest) a
        (fun f => do let table ← $ᵗ Compression
                     cont f (programCells ((a :: rest).map fun d => (key f d, f d)) table))]
      apply _root_.evalDist_bind_congr; intro f
      apply _root_.evalDist_bind_congr; intro v
      have hout : ∀ d, d ∉ (a :: rest) → Function.update f a v d = f d := fun d hd =>
        Function.update_of_ne (fun h => hd (by subst h; exact List.mem_cons_self)) _ _
      have hkf : key (Function.update f a v) = key f := hkey_ignore _ _ hout
      have hcf : cont (Function.update f a v) = cont f := hignore _ _ hout
      have hmap : (rest.map fun d => (key f d, Function.update f a v d)) =
          (rest.map fun d => (key f d, f d)) :=
        List.map_congr_left fun d hd => by
          congr 1; exact Function.update_of_ne (fun h => hnodup.1 (by rwa [← h])) _ _
      simp only [List.map_cons, programCells, Function.update_self, hkf, hcf, hmap]
    have hstep2 :
        𝒟[do let f ← $ᵗ (D → Digest)
             let v ← $ᵗ Digest
             let table ← $ᵗ Compression
             cont f (updateComp (programCells (rest.map fun d => (key f d, f d)) table) (key f a) v)] =
        𝒟[do let f ← $ᵗ (D → Digest)
             let table ← $ᵗ Compression
             let v ← $ᵗ Digest
             cont f (updateComp (programCells (rest.map fun d => (key f d, f d)) table) (key f a) v)] := by
      apply _root_.evalDist_bind_congr; intro f
      exact distribution_bind_comm ($ᵗ Digest) ($ᵗ Compression) _
    have hstep3 :
        𝒟[do let f ← $ᵗ (D → Digest)
             let table ← $ᵗ Compression
             let v ← $ᵗ Digest
             cont f (updateComp (programCells (rest.map fun d => (key f d, f d)) table) (key f a) v)] =
        𝒟[do let f ← $ᵗ (D → Digest)
             let table ← $ᵗ Compression
             let v ← $ᵗ Digest
             cont f (updateComp table (key f a) v)] :=
      ih hnodup.2
        (fun f g hfg => hkey_ignore f g fun d hd => hfg d (fun hr => hd (List.mem_cons_of_mem a hr)))
        (fun f t => do let v ← $ᵗ Digest; cont f (updateComp t (key f a) v))
        (fun f g hfg => by
          have hall : ∀ d, d ∉ a :: rest → f d = g d := fun d hd =>
            hfg d (fun hr => hd (List.mem_cons_of_mem a hr))
          have hk : key f = key g := hkey_ignore f g hall
          have hc : cont f = cont g := hignore f g hall
          funext t; rw [hk, hc])
    have hstep4 :
        𝒟[do let f ← $ᵗ (D → Digest)
             let table ← $ᵗ Compression
             let v ← $ᵗ Digest
             cont f (updateComp table (key f a) v)] =
        𝒟[do let f ← $ᵗ (D → Digest)
             let table ← $ᵗ Compression
             cont f table] := by
      apply _root_.evalDist_bind_congr; intro f
      rw [distribution_bind_comm ($ᵗ Compression) ($ᵗ Digest)]
      exact compression_table_update_bind (key f a) (cont f)
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- Disjoint cell lists commute when applied to any compression table. -/
private theorem programCells_comm_disjoint (cells1 cells2 : List (CompressionInput × Digest))
    (hdisj : ∀ c₁ ∈ cells1, ∀ c₂ ∈ cells2, c₁.1 ≠ c₂.1) (table : Compression) :
    programCells cells1 (programCells cells2 table) =
      programCells cells2 (programCells cells1 table) := by
  induction cells1 with
  | nil => rfl
  | cons c1 rest1 ih =>
    rcases c1 with ⟨x1, y1⟩
    simp only [programCells]
    rw [ih (fun a ha b hb => hdisj a (by simp [ha]) b hb)]
    have hcomm_one : ∀ (cs : List (CompressionInput × Digest)) (t : Compression),
        (∀ c ∈ cs, x1 ≠ c.1) →
        updateComp (programCells cs t) x1 y1 = programCells cs (updateComp t x1 y1) := by
      intro cs
      induction cs with
      | nil => intro t _; rfl
      | cons c rest ih2 =>
        intro t hne
        rcases c with ⟨x, y⟩
        simp only [programCells]
        have hx : x1 ≠ x := hne (x, y) (by simp)
        rw [← ih2 t (fun d hd => hne d (by simp [hd]))]
        unfold updateComp
        exact Function.update_comm (f := programCells rest t) hx.symm y y1
    exact hcomm_one cells2 (programCells rest1 table) (fun c hc => hdisj (x1, y1) (by simp) c hc)

def stageInput (m : Message) (sHid : Index → Salt) (mid : MidTable) (s : Fin 8) (i : Index) : CompressionInput :=
  if h : s.val = 0 then
    leafCall0Input (sHid i) i (m i)
  else
    leafCallJInput (mid (i, ⟨s.val - 1, by omega⟩)) (m i) s.val

theorem tagByte_stageInput (m : Message) (sHid : Index → Salt) (mid : MidTable) (s : Fin 8) (i : Index) :
    tagByte (stageInput m sHid mid s i) = BitVec.ofNat 8 s.val := by
  unfold stageInput
  split_ifs with h0
  · rw [h0]; exact tagByte_leafCall0Input _ _ _
  · exact tagByte_leafCallJInput _ _ _

noncomputable def stageCells (m : Message) (positions : Positions) (sHid : Index → Salt)
    (mid : MidTable) (y7 : Index → Digest) (s : Fin 8) : List (CompressionInput × Digest) :=
  (hiddenIndices positions).map fun i =>
    (stageInput m sHid mid s i, if h : s.val < 7 then mid (i, ⟨s.val, h⟩) else y7 i)

noncomputable def progStages (m : Message) (positions : Positions) (sHid : Index → Salt)
    (mid : MidTable) (y7 : Index → Digest) : Nat → Compression → Compression
  | 0, table => table
  | k + 1, table =>
      if h : k < 8 then
        programCells (stageCells m positions sHid mid y7 ⟨k, h⟩)
          (progStages m positions sHid mid y7 k table)
      else
        progStages m positions sHid mid y7 k table

noncomputable def progTable (m : Message) (positions : Positions) (sHid : Index → Salt)
    (mid : MidTable) (y7 : Index → Digest) (table : Compression) : Compression :=
  progStages m positions sHid mid y7 8 table

private theorem progStages_comm_cells (m : Message) (positions : Positions) (sHid : Index → Salt)
    (mid : MidTable) (y7 : Index → Digest) (k : Nat) (cells : List (CompressionInput × Digest))
    (htag : ∀ c ∈ cells, k ≤ (tagByte c.1).toNat) (table : Compression) :
    programCells cells (progStages m positions sHid mid y7 k table) =
      progStages m positions sHid mid y7 k (programCells cells table) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold progStages
    split_ifs with hk
    · have hdisj : ∀ c₁ ∈ cells, ∀ c₂ ∈ stageCells m positions sHid mid y7 ⟨k, hk⟩, c₁.1 ≠ c₂.1 := by
        intro c₁ hc1 c₂ hc2 heq
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc2
        have ht1 := htag c₁ hc1
        have ht2 : (tagByte (stageInput m sHid mid ⟨k, hk⟩ i)).toNat = k := by
          rw [tagByte_stageInput, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        dsimp only at heq
        rw [heq, ht2] at ht1; omega
      rw [programCells_comm_disjoint _ _ hdisj,
        ih (fun c hc => Nat.le_of_succ_le (htag c hc))]
    · exact ih (fun c hc => Nat.le_of_succ_le (htag c hc))

private theorem progStages_congr_mid (m : Message) (positions : Positions) (sHid : Index → Salt)
    (y7 : Index → Digest) (k : Nat) (hk : k ≤ 7) (mid₁ mid₂ : MidTable)
    (hagree : ∀ (i : Index) (j : Fin 7), j.val < k → mid₁ (i, j) = mid₂ (i, j)) :
    progStages m positions sHid mid₁ y7 k = progStages m positions sHid mid₂ y7 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext table
    have hk8 : k < 8 := by omega
    have hk7 : k < 7 := by omega
    simp only [progStages, hk8, ↓reduceDIte]
    have hprev := congrFun (ih (by omega) (fun i j hj => hagree i j (by omega))) table
    rw [hprev]
    congr 1
    unfold stageCells
    apply List.map_congr_left
    intro i _
    simp only [hk7, ↓reduceDIte]
    refine Prod.ext ?_ (hagree i ⟨k, hk7⟩ (by dsimp only; omega))
    unfold stageInput
    split_ifs with h0
    · rfl
    · exact congrArg (fun d => leafCallJInput d (m i) k) (hagree i ⟨k - 1, by omega⟩ (by dsimp only; omega))

private theorem progStages_congr_y7 (m : Message) (positions : Positions) (sHid : Index → Salt)
    (mid : MidTable) (k : Nat) (hk : k ≤ 7) (y7₁ y7₂ : Index → Digest) :
    progStages m positions sHid mid y7₁ k = progStages m positions sHid mid y7₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext table
    have hk8 : k < 8 := by omega
    have hk7 : k < 7 := by omega
    simp only [progStages, hk8, ↓reduceDIte]
    rw [congrFun (ih (by omega)) table]
    congr 1
    unfold stageCells
    apply List.map_congr_left
    intro i _
    simp only [hk7, ↓reduceDIte]

/-- Exact zero-error distribution theorem: programming all 8 hidden-leaf stages of `table`
with fresh uniform `(mid, y7)` preserves `$ᵗ Compression` with ZERO statistical distance! -/
theorem evalDist_progTable (m : Message) (positions : Positions) (sHid : Index → Salt)
    {α : Type} (cont : Compression → ProbComp α) :
    𝒟[do let mid ← $ᵗ MidTable
         let y7 ← $ᵗ (Index → Digest)
         let table ← $ᵗ Compression
         cont (progTable m positions sHid mid y7 table)] =
    𝒟[do let table ← $ᵗ Compression; cont table] := by
  have hpeel7 :
      𝒟[do let mid ← $ᵗ MidTable
           let y7 ← $ᵗ (Index → Digest)
           let table ← $ᵗ Compression
           cont (progTable m positions sHid mid y7 table)] =
      𝒟[do let mid ← $ᵗ MidTable
           let table ← $ᵗ Compression
           cont (progStages m positions sHid mid (fun _ => 0) 7 table)] := by
    apply _root_.evalDist_bind_congr; intro mid
    have hcomm : ∀ (y7 : Index → Digest) (table : Compression),
        progTable m positions sHid mid y7 table =
        progStages m positions sHid mid (fun _ => 0) 7
          (programCells ((hiddenIndices positions).map fun i =>
            (stageInput m sHid mid ⟨7, by decide⟩ i, y7 i)) table) := by
      intro y7 table
      conv_lhs => unfold progTable; rw [progStages]
      simp only [show (7 : Nat) < 8 by decide, ↓reduceDIte]
      have hsc : stageCells m positions sHid mid y7 ⟨7, by decide⟩ =
          (hiddenIndices positions).map fun i => (stageInput m sHid mid ⟨7, by decide⟩ i, y7 i) := by
        unfold stageCells
        apply List.map_congr_left; intro i _
        simp
      rw [hsc, progStages_comm_cells m positions sHid mid y7 7 _ (fun c hc => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
          dsimp only
          rw [tagByte_stageInput]; decide)]
      rw [progStages_congr_y7 m positions sHid mid 7 (le_refl _) y7 (fun _ => 0)]
    simp_rw [hcomm]
    have hdrop := evalDist_program_fun_ignore (D := Index)
      (hiddenIndices positions) (hiddenIndices_nodup positions)
      (fun _ i => stageInput m sHid mid ⟨7, by decide⟩ i) (fun _ _ _ => rfl)
      (fun _ t => cont (progStages m positions sHid mid (fun _ => 0) 7 t)) (fun _ _ _ => rfl)
    exact hdrop.trans (OracleComp.evalDist_bind_const ($ᵗ (Index → Digest)) _)
  refine hpeel7.trans ?_
  have hpeel_k : ∀ k ≤ 7,
      𝒟[do let mid ← $ᵗ MidTable
           let table ← $ᵗ Compression
           cont (progStages m positions sHid mid (fun _ => 0) k table)] =
      𝒟[do let table ← $ᵗ Compression; cont table] := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [progStages]
      exact OracleComp.evalDist_bind_const ($ᵗ MidTable) _
    | succ k ih =>
      intro hk
      have hk8 : k < 8 := by omega
      have hk7 : k < 7 := by omega
      let stage : Fin 7 := ⟨k, hk7⟩
      let xs : List (Index × Fin 7) := (hiddenIndices positions).map (fun i => (i, stage))
      have hxs_nodup : xs.Nodup :=
        (hiddenIndices_nodup positions).map fun _ _ h => (Prod.mk.inj h).1
      have hcomm : ∀ (mid : MidTable) (table : Compression),
          progStages m positions sHid mid (fun _ => 0) (k + 1) table =
          progStages m positions sHid mid (fun _ => 0) k
            (programCells (xs.map fun p => (stageInput m sHid mid ⟨k, hk8⟩ p.1, mid p)) table) := by
        intro mid table
        simp only [progStages, hk8, ↓reduceDIte]
        have hsc : stageCells m positions sHid mid (fun _ => 0) ⟨k, hk8⟩ =
            xs.map fun p => (stageInput m sHid mid ⟨k, hk8⟩ p.1, mid p) := by
          unfold stageCells
          simp only [xs, List.map_map, Function.comp_def, hk7, ↓reduceDIte, stage]
        rw [hsc, progStages_comm_cells m positions sHid mid (fun _ => 0) k _ (fun c hc => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
          rw [tagByte_stageInput, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
      simp_rw [hcomm]
      have hkey_ign : ∀ mid₁ mid₂ : MidTable, (∀ p, p ∉ xs → mid₁ p = mid₂ p) →
          (fun p : Index × Fin 7 => stageInput m sHid mid₁ ⟨k, hk8⟩ p.1) =
          (fun p : Index × Fin 7 => stageInput m sHid mid₂ ⟨k, hk8⟩ p.1) := by
        intro mid₁ mid₂ hfg; funext p; unfold stageInput
        split_ifs with h0
        · rfl
        · exact congrArg (fun d => leafCallJInput d (m p.1) k) (hfg _ fun hmem => by
            obtain ⟨i, _, hEq⟩ := List.mem_map.mp hmem
            have hne0 : k ≠ 0 := h0
            have hval : k = k - 1 := congrArg (fun q : Index × Fin 7 => q.2.val) hEq
            omega)
      have hcont_ign : ∀ mid₁ mid₂ : MidTable, (∀ p, p ∉ xs → mid₁ p = mid₂ p) →
          (fun t => cont (progStages m positions sHid mid₁ (fun _ => 0) k t)) =
          (fun t => cont (progStages m positions sHid mid₂ (fun _ => 0) k t)) := by
        intro mid₁ mid₂ hfg; funext t
        exact congrArg cont (congrFun (progStages_congr_mid m positions sHid (fun _ => 0) k (by omega) mid₁ mid₂
          fun i j hj => hfg (i, j) fun hmem => by
            obtain ⟨i', _, hEq⟩ := List.mem_map.mp hmem
            have hval : k = j.val := congrArg (fun q : Index × Fin 7 => q.2.val) hEq
            omega) t)
      have hstep := evalDist_program_fun_ignore (D := Index × Fin 7) xs hxs_nodup
        (fun mid p => stageInput m sHid mid ⟨k, hk8⟩ p.1) hkey_ign
        (fun mid t => cont (progStages m positions sHid mid (fun _ => 0) k t)) hcont_ign
      exact hstep.trans (ih (by omega))
  exact hpeel_k 7 (le_refl _)

/-! ### Part 3: Good Event, Ideal Transcript Agreement, and Direct Zero-Triangle Coupling -/

/-- Step `j ∈ 0..6` of `leafAbsorb` for an opened leaf under `C_base`. -/
def leafAbsorbStep (compress : Compression) (salt : Salt) (idx : Index) (entry : Entry) : Nat → Digest
  | 0 => compress (leafCall0Input salt idx entry)
  | j + 1 => compress (leafCallJInput (leafAbsorbStep compress salt idx entry j) entry (j + 1))

def openedHit (C_base : Compression) (m₀ : Message) (sOpen : Index → Salt)
    (positions : Positions) (mid : MidTable) : Prop :=
  ∃ (j : Fin 7) (i i' : Index),
    i ∈ positions ∧ i' ∉ positions ∧ leafAbsorbStep C_base (sOpen i) i (m₀ i) j.val = mid (i', j)

private theorem openedHit_prob_generic {I J : Type} {w : Nat}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [SampleableType (I × J → BitVec w)]
    {nI nJ : Nat} (hI : Fintype.card I = nI) (hJ : Fintype.card J = nJ)
    (target : I → J → BitVec w) (P : I → I → Prop) :
    prEvent ((fun mid : I × J → BitVec w =>
        ∃ (j : J) (i i' : I), P i i' ∧ target i j = mid (i', j)) <$>
      ($ᵗ (I × J → BitVec w))) ≤
      ((nJ * nI * nI : Nat) : ENNReal) / 2 ^ w := by
  classical
  have hbit : ∀ (a : I × J) (y : BitVec w),
      prEvent ((fun f : I × J → BitVec w => f a = y) <$> ($ᵗ (I × J → BitVec w))) =
        (1 : ENNReal) / 2 ^ w := by
    intro a y
    have hcoord := uniform_coord_bind (D := I × J) (R := BitVec w) a (fun f => pure (f a))
    have hmap : 𝒟[(fun f : I × J → BitVec w => f a) <$> ($ᵗ (I × J → BitVec w))] = 𝒟[$ᵗ BitVec w] := by
      rw [map_eq_bind_pure_comp]
      change 𝒟[do let f ← $ᵗ (I × J → BitVec w); pure (f a)] = _
      rw [← hcoord]
      simp only [Function.update_self, bind_pure]
      exact OracleComp.evalDist_bind_const ($ᵗ (I × J → BitVec w)) ($ᵗ BitVec w)
    have hpr := (EvalDistEq.of_evalDist_eq hmap).prEvent_eq (fun v : BitVec w => v = y)
    have hbv : prEvent ((fun v : BitVec w => v = y) <$> ($ᵗ BitVec w)) = (1 : ENNReal) / 2 ^ w := by
      rw [SampleableType.prEvent_uniformSample]
      have hfilt : (Finset.univ.filter fun v : BitVec w => v = y) = {y} := by ext v; simp
      have hcard : Fintype.card (BitVec w) = 2 ^ w := by simp
      rw [hfilt, Finset.card_singleton, Nat.cast_one, hcard, Nat.cast_pow, Nat.cast_ofNat]
    simpa only [prEvent_map] using hpr.trans hbv
  have hj : ∀ j : J,
      prEvent ((fun mid : I × J → BitVec w =>
        ∃ i i' : I, P i i' ∧ target i j = mid (i', j)) <$> ($ᵗ (I × J → BitVec w))) ≤
      (Fintype.card I : ENNReal) * ((Fintype.card I : ENNReal) * ((1 : ENNReal) / 2 ^ w)) := by
    intro j
    apply prEvent_exists_le_card_mul; intro i
    apply prEvent_exists_le_card_mul; intro i'
    exact (prEvent_mono _ _ _ fun _ h => h.2.symm).trans_eq (hbit (i', j) (target i j))
  calc prEvent ((fun mid : I × J → BitVec w =>
          ∃ (j : J) (i i' : I), P i i' ∧ target i j = mid (i', j)) <$> ($ᵗ (I × J → BitVec w)))
      ≤ (Fintype.card J : ENNReal) *
          ((Fintype.card I : ENNReal) * ((Fintype.card I : ENNReal) * ((1 : ENNReal) / 2 ^ w))) :=
        prEvent_exists_le_card_mul _ _ hj
    _ = ((nJ * nI * nI : Nat) : ENNReal) / 2 ^ w := by
        rw [hI, hJ, ← mul_assoc, ← mul_assoc, mul_one_div]
        congr 1; push_cast; ring

theorem openedHit_prob_le (C_base : Compression) (m₀ : Message) (sOpen : Index → Salt)
    (positions : Positions) :
    Pr{let p ← hidingSecretDraw}[openedHit C_base m₀ sOpen positions p.2] ≤
      ((7 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256 := by
  have hproj : 𝒟[Prod.snd <$> hidingSecretDraw] = 𝒟[$ᵗ MidTable] := by
    unfold hidingSecretDraw
    simp only [map_bind, map_pure, bind_pure]
    exact OracleComp.evalDist_bind_const ($ᵗ (Index → Salt)) ($ᵗ MidTable)
  have heq := (EvalDistEq.of_evalDist_eq hproj).prEvent_eq (openedHit C_base m₀ sOpen positions)
  simp only [prEvent_map] at heq
  rw [heq]
  have hmono : Pr{let mid ← $ᵗ MidTable}[openedHit C_base m₀ sOpen positions mid] ≤
      prEvent ((fun mid : MidTable =>
        ∃ (j : Fin 7) (i i' : Index),
          (i ∈ positions ∧ i' ∉ positions) ∧
          leafAbsorbStep C_base (sOpen i) i (m₀ i) j.val = mid (i', j)) <$> ($ᵗ MidTable)) := by
    apply prEvent_mono
    rintro mid ⟨j, i, i', hi, hi', hEq⟩
    exact ⟨j, i, i', ⟨hi, hi'⟩, hEq⟩
  exact hmono.trans (openedHit_prob_generic (I := Index) (J := Fin 7) (w := 256)
    (Fintype.card_fin LENGTH) (Fintype.card_fin 7)
    (fun i j => leafAbsorbStep C_base (sOpen i) i (m₀ i) j.val)
    (fun i i' => i ∈ positions ∧ i' ∉ positions))

def CacheClean (keys : Finset (CompressionInput)) (positions : Positions)
    (sHid : Index → Salt) (mid : MidTable) : Prop :=
  ∀ x ∈ keys, hidingMarked positions sHid mid (.inr (.inl x)) = false

theorem not_cacheClean_prob_le (keys : Finset (CompressionInput)) (positions : Positions) :
    Pr{let p ← hidingSecretDraw}[¬ CacheClean keys positions p.1 p.2] ≤
      (keys.card : ENNReal) / 2 ^ 120 := by
  classical
  have hmono : Pr{let p ← hidingSecretDraw}[¬ CacheClean keys positions p.1 p.2] ≤
      Pr{let p ← hidingSecretDraw}[∃ x : keys, hidingMarked positions p.1 p.2 (.inr (.inl x.1)) = true] := by
    apply prEvent_mono
    intro p hbad
    unfold CacheClean at hbad
    push Not at hbad
    obtain ⟨x, hx, hne⟩ := hbad
    exact ⟨⟨x, hx⟩, by cases hm : hidingMarked positions p.1 p.2 (.inr (.inl x)) <;> simp_all⟩
  calc Pr{let p ← hidingSecretDraw}[¬ CacheClean keys positions p.1 p.2]
      ≤ (Fintype.card keys : ENNReal) * ((1 : ENNReal) / 2 ^ 120) :=
        hmono.trans (prEvent_exists_le_card_mul _ _ fun x =>
          single_query_hiding_marked_prob positions (.inr (.inl x.1)))
    _ = (keys.card : ENNReal) / 2 ^ 120 := by
        rw [Fintype.card_coe, mul_one_div]

def HidingGood (C_base : Compression) (keys : Finset (CompressionInput))
    (m₀ : Message) (sOpen : Index → Salt) (positions : Positions)
    (p : (Index → Salt) × MidTable) : Prop :=
  MidInj p.2 ∧ ¬ openedHit C_base m₀ sOpen positions p.2 ∧ CacheClean keys positions p.1 p.2

theorem not_hidingGood_prob_le (C_base : Compression) (keys : Finset (CompressionInput))
    (m₀ : Message) (sOpen : Index → Salt) (positions : Positions) :
    Pr{let p ← hidingSecretDraw}[¬ HidingGood C_base keys m₀ sOpen positions p] ≤
      ((14 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256 + (keys.card : ENNReal) / 2 ^ 120 := by
  classical
  have hsub : Pr{let p ← hidingSecretDraw}[¬ HidingGood C_base keys m₀ sOpen positions p] ≤
      Pr{let p ← hidingSecretDraw}[¬ MidInj p.2] +
      Pr{let p ← hidingSecretDraw}[openedHit C_base m₀ sOpen positions p.2] +
      Pr{let p ← hidingSecretDraw}[¬ CacheClean keys positions p.1 p.2] := by
    have h1 : Pr{let p ← hidingSecretDraw}[¬ HidingGood C_base keys m₀ sOpen positions p] ≤
        Pr{let p ← hidingSecretDraw}[(¬ MidInj p.2 ∨ openedHit C_base m₀ sOpen positions p.2) ∨
          ¬ CacheClean keys positions p.1 p.2] := by
      apply prEvent_mono; intro p h; unfold HidingGood at h; tauto
    refine h1.trans ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) le_rfl))
  have hmid : Pr{let p ← hidingSecretDraw}[¬ MidInj p.2] ≤
      ((7 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256 := by
    have hproj : 𝒟[Prod.snd <$> hidingSecretDraw] = 𝒟[$ᵗ MidTable] := by
      unfold hidingSecretDraw; simp only [map_bind, map_pure, bind_pure]
      exact OracleComp.evalDist_bind_const ($ᵗ (Index → Salt)) ($ᵗ MidTable)
    have heq := (EvalDistEq.of_evalDist_eq hproj).prEvent_eq (fun mid => ¬ MidInj mid)
    simp only [prEvent_map] at heq
    rw [heq]; exact not_midInj_prob_le
  refine hsub.trans ?_
  have hadd := add_le_add (add_le_add hmid (openedHit_prob_le C_base m₀ sOpen positions))
    (not_cacheClean_prob_le keys positions)
  refine hadd.trans_eq ?_
  congr 1
  rw [← ENNReal.add_div]
  congr 1
  have hnat : 7 * LENGTH * LENGTH + 7 * LENGTH * LENGTH = 14 * LENGTH * LENGTH := by ring
  exact_mod_cast hnat

/-! ### Deterministic Agreement Outside `hidingMarked` and Ideal Transcript Equality -/

private theorem hidingMarked_of_tag0 (positions : Positions) (sHid : Index → Salt) (mid : MidTable)
    (v : CompressionInput) (ht : (tagByte v).toNat = 0) :
    hidingMarked positions sHid mid (.inr (.inl v)) =
      if h : (v.extractLsb' 440 24).toNat < LENGTH then
        decide ((⟨(v.extractLsb' 440 24).toNat, h⟩ : Index) ∉ positions ∧
          v.extractLsb' 320 120 = sHid ⟨(v.extractLsb' 440 24).toNat, h⟩)
      else false := by
  unfold hidingMarked; dsimp only
  simp only [ht, ↓reduceIte]

private theorem hidingMarked_of_tag17 (positions : Positions) (sHid : Index → Salt) (mid : MidTable)
    (v : CompressionInput) (h1 : 1 ≤ (tagByte v).toNat ∧ (tagByte v).toNat ≤ 7) :
    hidingMarked positions sHid mid (.inr (.inl v)) = true ↔
      ∃ i : Index, i ∉ positions ∧ low256Input v = mid (i, ⟨(tagByte v).toNat - 1, by omega⟩) := by
  unfold hidingMarked; dsimp only
  have h0 : (tagByte v).toNat ≠ 0 := by omega
  simp only [h0, ↓reduceIte, h1]
  exact decide_eq_true_iff

theorem stageInput_marked (m : Message) (positions : Positions) (sHid : Index → Salt)
    (mid : MidTable) (s : Fin 8) (i : Index) (hi : i ∉ positions) :
    hidingMarked positions sHid mid (.inr (.inl (stageInput m sHid mid s i))) = true := by
  have htag : (tagByte (stageInput m sHid mid s i)).toNat = s.val := by
    rw [tagByte_stageInput, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases h0 : s.val = 0
  · rw [hidingMarked_of_tag0 positions sHid mid _ (htag.trans h0)]
    unfold stageInput
    simp only [h0, ↓reduceDIte, leafCall0Input_index, i.isLt, leafCall0Input_salt,
      Fin.eta, hi, not_false_eq_true, and_self, decide_true]
  · have h17 : 1 ≤ (tagByte (stageInput m sHid mid s i)).toNat ∧
        (tagByte (stageInput m sHid mid s i)).toNat ≤ 7 := by omega
    refine (hidingMarked_of_tag17 positions sHid mid _ h17).mpr ⟨i, hi, ?_⟩
    unfold stageInput
    simp only [h0, ↓reduceDIte, low256Input_leafCallJInput]
    exact congrArg (fun j : Fin 7 => mid (i, j)) (Fin.ext (by
      dsimp only
      rw [tagByte_leafCallJInput, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))

theorem progTable_outside_marked (m : Message) (positions : Positions) (sHid : Index → Salt)
    (mid : MidTable) (y7 : Index → Digest) (table : Compression) (x : CompressionInput)
    (hunm : hidingMarked positions sHid mid (.inr (.inl x)) = false) :
    progTable m positions sHid mid y7 table x = table x := by
  have hgo : ∀ k ≤ 8, progStages m positions sHid mid y7 k table x = table x := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk8 : k < 8 := by omega
      simp only [progStages, hk8, ↓reduceDIte]
      change compGet (programCells (stageCells m positions sHid mid y7 ⟨k, hk8⟩)
        (progStages m positions sHid mid y7 k table)) x = table x
      rw [programCells_outside _ _ x (fun c hc hEq => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
        have hi' : i ∉ positions := (mem_hiddenIndices positions i).mp hi
        have hmk := stageInput_marked m positions sHid mid ⟨k, hk8⟩ i hi'
        dsimp only at hEq
        rw [← hEq, hunm] at hmk; cases hmk)]
      exact ih (by omega)
  exact hgo 8 (le_refl _)

theorem progTable_agree_highTag (m : Message) (positions : Positions) (sHid : Index → Salt)
    (mid : MidTable) (y7 : Index → Digest) (table : Compression) (x : CompressionInput)
    (htag : 8 ≤ (tagByte x).toNat) :
    progTable m positions sHid mid y7 table x = table x := by
  apply progTable_outside_marked
  unfold hidingMarked
  have h0 : (tagByte x).toNat ≠ 0 := by omega
  have h17 : ¬ (1 ≤ (tagByte x).toNat ∧ (tagByte x).toNat ≤ 7) := by omega
  simp [h0, h17]

theorem progTable_at_stageInput (m : Message) (positions : Positions) (sHid : Index → Salt)
    (mid : MidTable) (y7 : Index → Digest) (table : Compression) (hinj : MidInj mid)
    (s : Fin 8) (i : Index) (hi : i ∉ positions) :
    progTable m positions sHid mid y7 table (stageInput m sHid mid s i) =
      if h : s.val < 7 then mid (i, ⟨s.val, h⟩) else y7 i := by
  have hts : (tagByte (stageInput m sHid mid s i)).toNat = s.val := by
    rw [tagByte_stageInput, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have habove : ∀ k, s.val + 1 ≤ k → k ≤ 8 →
      progStages m positions sHid mid y7 k table (stageInput m sHid mid s i) =
      progStages m positions sHid mid y7 (s.val + 1) table (stageInput m sHid mid s i) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hlo hhi
      by_cases heq : k + 1 = s.val + 1
      · rw [heq]
      · have hk8 : k < 8 := by omega
        simp only [progStages, hk8, ↓reduceDIte]
        change compGet (programCells (stageCells m positions sHid mid y7 ⟨k, hk8⟩) _) _ = _
        rw [programCells_outside _ _ _ (fun c hc hEq => by
          obtain ⟨i', _, rfl⟩ := List.mem_map.mp hc
          have htk : (tagByte (stageInput m sHid mid ⟨k, hk8⟩ i')).toNat = k := by
            rw [tagByte_stageInput, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          dsimp only at hEq
          rw [← hEq, hts] at htk; omega)]
        exact ih (by omega) (by omega)
  unfold progTable
  rw [habove 8 (by omega) (le_refl _)]
  simp only [progStages, s.isLt, ↓reduceDIte]
  have hnodup : ((stageCells m positions sHid mid y7 s).map Prod.fst).Nodup := by
    unfold stageCells
    rw [List.map_map]
    apply (hiddenIndices_nodup positions).map
    intro a b hab
    simp only [Function.comp_def] at hab
    unfold stageInput at hab
    by_cases h0 : s.val = 0
    · simp only [h0, ↓reduceDIte] at hab
      have hidx := congrArg (fun v : CompressionInput => (v.extractLsb' 440 24).toNat) hab
      rw [leafCall0Input_index, leafCall0Input_index] at hidx
      exact Fin.ext hidx
    · simp only [h0, ↓reduceDIte] at hab
      have hlow := congrArg low256Input hab
      rw [low256Input_leafCallJInput, low256Input_leafCallJInput] at hlow
      by_contra hne
      exact hinj ⟨s.val - 1, by omega⟩ a b hne hlow
  have hmem : (stageInput m sHid mid s i, if h : s.val < 7 then mid (i, ⟨s.val, h⟩) else y7 i) ∈
      stageCells m positions sHid mid y7 s := by
    unfold stageCells
    exact List.mem_map.mpr ⟨i, (mem_hiddenIndices positions i).mpr hi, rfl⟩
  exact programCells_mem _ hnodup _ hmem

/-- Ideal proof corresponding to `idealLeafFn` (depends ONLY on `C_base, m₀, sOpen, positions, y7`). -/
def specOpenIdeal (C_base : Compression) (m₀ : Message) (sOpen : Index → Salt)
    (positions : Positions) (y7 : Index → Digest) : Proof :=
  let sorted := positions.sort (· ≤ ·)
  let active0 := sorted.map Fin.val
  let saltList := sorted.map sOpen
  let (lowSibs, capSibs) := collectSiblings (treeNode C_base (idealLeafFn C_base m₀ sOpen positions y7)) active0
  specEncodeProof saltList lowSibs capSibs

def specRootIdeal (C_base : Compression) (m₀ : Message) (sOpen : Index → Salt)
    (positions : Positions) (y7 : Index → Digest) : Commitment :=
  treeNode C_base (idealLeafFn C_base m₀ sOpen positions y7) DEPTH 0

private theorem collectSiblings_congr (f g : Nat → Nat → Digest)
    (hfg : ∀ h ≤ DEPTH, ∀ u, f h u = g h u) (xs : List Nat) :
    collectSiblings f xs = collectSiblings g xs := by
  unfold collectSiblings
  apply Prod.ext <;> dsimp only
  · apply List.flatMap_congr; intro h hh
    apply List.map_congr_left; intro u _
    have hlt : h < CAP_START := List.mem_range.mp hh
    exact hfg h (by unfold CAP_START at hlt; unfold DEPTH LOG_LENGTH; omega) u
  · apply List.flatMap_congr; intro d hd
    apply List.map_congr_left; intro u _
    have hlt : d < DEPTH - CAP_START := List.mem_range.mp hd
    exact hfg (CAP_START + d) (by unfold CAP_START DEPTH LOG_LENGTH at hlt ⊢; omega) u

/-- Under `HidingGood`, for BOTH messages `m ∈ {m₀, m₁}` agreeing on `positions`, the
programmed oracle produces the EXACT same `(specRoot, specOpen) = (specRootIdeal, specOpenIdeal)`! -/
theorem spec_commit_open_eq_ideal (cache₁ : CompressionCache) (keys₁ : Finset (CompressionInput))
    (hcov₁ : ∀ x, cache₁ x ≠ none → x ∈ keys₁) (table : Compression)
    (m₀ m : Message) (sOpen : Index → Salt) (positions : Positions)
    (hagree : ∀ i ∈ positions, m i = m₀ i) (y7 : Index → Digest)
    (p : (Index → Salt) × MidTable)
    (hgood : HidingGood (tableExtending cache₁ table) keys₁ m₀ sOpen positions p) :
    let C_base : Compression := tableExtending cache₁ table
    let C_prog : Compression := tableExtending cache₁ (progTable m positions p.1 p.2 y7 table)
    let salts := mergeSalts positions sOpen p.1
    (specRoot C_prog m salts, specOpen C_prog m salts positions) =
      (specRootIdeal C_base m₀ sOpen positions y7, specOpenIdeal C_base m₀ sOpen positions y7) := by
  intro C_base C_prog salts
  obtain ⟨hinj, hnoOpen, hclean⟩ := hgood
  have hagree_unm : ∀ x : CompressionInput, hidingMarked positions p.1 p.2 (.inr (.inl x)) = false →
      C_prog x = C_base x := by
    intro x hx
    simp only [C_prog, C_base, tableExtending]
    cases cache₁ x <;> simp [progTable_outside_marked m positions p.1 p.2 y7 table x hx]
  have hagree_hi : ∀ x : CompressionInput, 8 ≤ (tagByte x).toNat → C_prog x = C_base x := by
    intro x hx
    apply hagree_unm
    unfold hidingMarked
    have h0 : (tagByte x).toNat ≠ 0 := by omega
    have h17 : ¬ (1 ≤ (tagByte x).toNat ∧ (tagByte x).toNat ≤ 7) := by omega
    simp [h0, h17]
  have hharden4_eq : ∀ y tb, 8 ≤ tb → tb + 3 < 256 →
      harden4 C_prog y tb = harden4 C_base y tb := by
    intro y tb hlo hhi
    have htag : ∀ d k, 8 ≤ tb + k → tb + k < 256 →
        C_prog (hardenInput d (BitVec.ofNat 8 (tb + k))) =
        C_base (hardenInput d (BitVec.ofNat 8 (tb + k))) := by
      intro d k h1 h2
      apply hagree_hi
      rw [tagByte_hardenInput, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]; exact h1
    unfold harden4 harden4Raw
    dsimp only
    apply congrArg reduce17
    trans C_base (hardenInput (C_prog (hardenInput (C_prog (hardenInput (C_prog (hardenInput y (BitVec.ofNat 8 tb))) (BitVec.ofNat 8 (tb + 1)))) (BitVec.ofNat 8 (tb + 2)))) (BitVec.ofNat 8 (tb + 3)))
    · exact htag _ 3 (by omega) (by omega)
    · apply congrArg (fun d => C_base (hardenInput d (BitVec.ofNat 8 (tb + 3))))
      trans C_base (hardenInput (C_prog (hardenInput (C_prog (hardenInput y (BitVec.ofNat 8 tb))) (BitVec.ofNat 8 (tb + 1)))) (BitVec.ofNat 8 (tb + 2)))
      · exact htag _ 2 (by omega) (by omega)
      · apply congrArg (fun d => C_base (hardenInput d (BitVec.ofNat 8 (tb + 2))))
        trans C_base (hardenInput (C_prog (hardenInput y (BitVec.ofNat 8 tb))) (BitVec.ofNat 8 (tb + 1)))
        · exact htag _ 1 (by omega) (by omega)
        · apply congrArg (fun d => C_base (hardenInput d (BitVec.ofNat 8 (tb + 1))))
          have c0 := htag y 0 (by omega) (by omega)
          simp only [Nat.add_zero] at c0
          exact c0
  have hleaf_eq : honestLeafFn C_prog m salts = idealLeafFn C_base m₀ sOpen positions y7 := by
    funext u
    unfold honestLeafFn idealLeafFn
    by_cases hu : u < LENGTH
    · simp only [hu, ↓reduceDIte]
      by_cases hpos : (⟨u, hu⟩ : Index) ∈ positions
      · simp only [hpos, ↓reduceIte]
        set idx : Index := ⟨u, hu⟩
        have hs_eq : salts idx = sOpen idx := by simp [salts, mergeSalts, hpos]
        have hm_eq : m idx = m₀ idx := hagree idx hpos
        rw [hs_eq, hm_eq]
        have hstep : ∀ j ≤ 7,
            leafAbsorbStep C_prog (sOpen idx) idx (m₀ idx) j =
            leafAbsorbStep C_base (sOpen idx) idx (m₀ idx) j := by
          intro j
          induction j with
          | zero =>
            intro _
            unfold leafAbsorbStep
            apply hagree_unm
            have htag0 : (tagByte (leafCall0Input (sOpen idx) idx (m₀ idx))).toNat = 0 := by
              rw [tagByte_leafCall0Input]; rfl
            rw [hidingMarked_of_tag0 positions p.1 p.2 _ htag0]
            simp only [leafCall0Input_index, idx.isLt, ↓reduceDIte, Fin.eta,
              hpos, not_true_eq_false, false_and, decide_false]
          | succ j ih =>
            intro hj
            have hprev := ih (by omega)
            unfold leafAbsorbStep
            rw [hprev]
            apply hagree_unm
            have htagj : (tagByte (leafCallJInput (leafAbsorbStep C_base (sOpen idx) idx (m₀ idx) j) (m₀ idx) (j + 1))).toNat = j + 1 := by
              rw [tagByte_leafCallJInput, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have h17 : 1 ≤ (tagByte (leafCallJInput (leafAbsorbStep C_base (sOpen idx) idx (m₀ idx) j) (m₀ idx) (j + 1))).toNat ∧
                (tagByte (leafCallJInput (leafAbsorbStep C_base (sOpen idx) idx (m₀ idx) j) (m₀ idx) (j + 1))).toNat ≤ 7 := by omega
            rw [Bool.eq_false_iff]
            intro hmk
            obtain ⟨i', hi', heq⟩ := (hidingMarked_of_tag17 positions p.1 p.2 _ h17).mp hmk
            rw [low256Input_leafCallJInput] at heq
            refine hnoOpen ⟨⟨j, by omega⟩, idx, i', hpos, hi', ?_⟩
            refine heq.trans ?_
            exact congrArg (fun k : Fin 7 => p.2 (i', k)) (Fin.ext (by dsimp only; omega))
        have habs : leafAbsorb C_prog (sOpen idx) idx (m₀ idx) =
            leafAbsorb C_base (sOpen idx) idx (m₀ idx) := by
          have h7 := hstep 7 (le_refl _)
          simpa only [leafAbsorb, leafAbsorbStep] using h7
        unfold leafDigest
        rw [habs]
        exact hharden4_eq _ 0x20 (by decide) (by decide)
      · simp only [hpos, ↓reduceIte]
        set idx : Index := ⟨u, hu⟩
        have hs_eq : salts idx = p.1 idx := by simp [salts, mergeSalts, hpos]
        rw [hs_eq]
        have hstage_eval : ∀ s : Fin 8,
            C_prog (stageInput m p.1 p.2 s idx) =
              if h : s.val < 7 then p.2 (idx, ⟨s.val, h⟩) else y7 idx := by
          intro s
          have hmk := stageInput_marked m positions p.1 p.2 s idx hpos
          have hnone : cache₁ (stageInput m p.1 p.2 s idx) = none := by
            by_contra hne
            have hmem := hcov₁ _ hne
            have hcl := hclean _ hmem
            rw [hmk] at hcl; cases hcl
          simp only [C_prog, tableExtending, hnone, Option.getD_none]
          exact progTable_at_stageInput m positions p.1 p.2 y7 table hinj s idx hpos
        have habs : leafAbsorb C_prog (p.1 idx) idx (m idx) = y7 idx := by
          have e0 : C_prog (leafCall0Input (p.1 idx) idx (m idx)) = (p.2 (idx, ⟨0, by decide⟩) : BitVec COMPRESSION_OUTPUT_LENGTH) := by
            simpa only [stageInput, ↓reduceDIte, show (0 : Nat) < 7 by decide] using hstage_eval ⟨0, by decide⟩
          have e1 : C_prog (leafCallJInput (p.2 (idx, ⟨0, by decide⟩)) (m idx) 1) = (p.2 (idx, ⟨1, by decide⟩) : BitVec COMPRESSION_OUTPUT_LENGTH) := by
            simpa only [stageInput, Nat.one_ne_zero, ↓reduceDIte, show (1 : Nat) < 7 by decide] using hstage_eval ⟨1, by decide⟩
          have e2 : C_prog (leafCallJInput (p.2 (idx, ⟨1, by decide⟩)) (m idx) 2) = (p.2 (idx, ⟨2, by decide⟩) : BitVec COMPRESSION_OUTPUT_LENGTH) := by
            simpa only [stageInput, OfNat.ofNat_ne_zero, ↓reduceDIte, show (2 : Nat) < 7 by decide] using hstage_eval ⟨2, by decide⟩
          have e3 : C_prog (leafCallJInput (p.2 (idx, ⟨2, by decide⟩)) (m idx) 3) = (p.2 (idx, ⟨3, by decide⟩) : BitVec COMPRESSION_OUTPUT_LENGTH) := by
            simpa only [stageInput, OfNat.ofNat_ne_zero, ↓reduceDIte, show (3 : Nat) < 7 by decide] using hstage_eval ⟨3, by decide⟩
          have e4 : C_prog (leafCallJInput (p.2 (idx, ⟨3, by decide⟩)) (m idx) 4) = (p.2 (idx, ⟨4, by decide⟩) : BitVec COMPRESSION_OUTPUT_LENGTH) := by
            simpa only [stageInput, OfNat.ofNat_ne_zero, ↓reduceDIte, show (4 : Nat) < 7 by decide] using hstage_eval ⟨4, by decide⟩
          have e5 : C_prog (leafCallJInput (p.2 (idx, ⟨4, by decide⟩)) (m idx) 5) = (p.2 (idx, ⟨5, by decide⟩) : BitVec COMPRESSION_OUTPUT_LENGTH) := by
            simpa only [stageInput, OfNat.ofNat_ne_zero, ↓reduceDIte, show (5 : Nat) < 7 by decide] using hstage_eval ⟨5, by decide⟩
          have e6 : C_prog (leafCallJInput (p.2 (idx, ⟨5, by decide⟩)) (m idx) 6) = (p.2 (idx, ⟨6, by decide⟩) : BitVec COMPRESSION_OUTPUT_LENGTH) := by
            simpa only [stageInput, OfNat.ofNat_ne_zero, ↓reduceDIte, show (6 : Nat) < 7 by decide] using hstage_eval ⟨6, by decide⟩
          have e7 : C_prog (leafCallJInput (p.2 (idx, ⟨6, by decide⟩)) (m idx) 7) = (y7 idx : BitVec COMPRESSION_OUTPUT_LENGTH) := by
            simpa only [stageInput, OfNat.ofNat_ne_zero, ↓reduceDIte, lt_self_iff_false] using hstage_eval ⟨7, by decide⟩
          unfold leafAbsorb; dsimp only
          rw [e0, e1, e2, e3, e4, e5, e6, e7]
        unfold leafDigest
        rw [habs]
        exact hharden4_eq _ 0x20 (by decide) (by decide)
    · simp only [hu, ↓reduceDIte]
  have htree_eq : ∀ h ≤ DEPTH, ∀ u,
      treeNode C_prog (honestLeafFn C_prog m salts) h u =
      treeNode C_base (idealLeafFn C_base m₀ sOpen positions y7) h u := by
    intro h
    induction h with
    | zero => intro _ u; simp only [treeNode, hleaf_eq]
    | succ h ih =>
      intro hh u
      simp only [treeNode, ih (by omega)]
      unfold parentDigest
      by_cases h1 : h + 1 < CAP_START
      · simp only [h1, ↓reduceIte]
        let L := treeNode C_base (idealLeafFn C_base m₀ sOpen positions y7) h (2 * u)
        let R := treeNode C_base (idealLeafFn C_base m₀ sOpen positions y7) h (2 * u + 1)
        have hp : C_prog (packPair31 L R (BitVec.ofNat 8 (0x10 + (h + 1 - 1)))) =
            C_base (packPair31 L R (BitVec.ofNat 8 (0x10 + (h + 1 - 1)))) := by
          apply hagree_hi
          have h17 : h + 1 < 17 := h1
          rw [tagByte_packPair31, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        have h17 : h + 1 < 17 := h1
        change harden4 C_prog (C_prog (packPair31 L R (BitVec.ofNat 8 (0x10 + (h + 1 - 1))))) (0x20 + 4 * (h + 1)) =
          harden4 C_base (C_base (packPair31 L R (BitVec.ofNat 8 (0x10 + (h + 1 - 1))))) (0x20 + 4 * (h + 1))
        trans harden4 C_prog (C_base (packPair31 L R (BitVec.ofNat 8 (0x10 + (h + 1 - 1))))) (0x20 + 4 * (h + 1))
        · exact congrArg (fun d => harden4 C_prog d (0x20 + 4 * (h + 1))) hp
        · exact hharden4_eq _ (0x20 + 4 * (h + 1)) (by omega) (by omega)
      · simp only [h1, ↓reduceIte]
        by_cases h2 : h + 1 < DEPTH
        · simp only [h2, ↓reduceIte]
          apply congrArg mask248
          apply hagree_hi
          have hge17 : 17 ≤ h + 1 := by unfold CAP_START at h1; omega
          have hlt24 : h + 1 < 24 := by unfold DEPTH LOG_LENGTH at h2; omega
          have hlt256 : 0x70 + (h + 1 - CAP_START) < 256 := by unfold CAP_START; omega
          rw [tagByte_packPair31, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
          unfold CAP_START; omega
        · simp only [h2, ↓reduceIte]
          apply hagree_hi
          have hlt256 : 0x70 + (DEPTH - CAP_START) < 256 := by decide
          rw [tagByte_packPair31, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
          decide
  apply Prod.ext
  · exact htree_eq DEPTH (le_refl _) 0
  · dsimp only
    unfold specOpen specOpenIdeal
    dsimp only
    have hs_map : (positions.sort (· ≤ ·)).map salts = (positions.sort (· ≤ ·)).map sOpen :=
      List.map_congr_left fun i hi => by
        have hmem : i ∈ positions := (Finset.mem_sort _).mp hi
        simp [salts, mergeSalts, hmem]
    have hcs : collectSiblings (treeNode C_prog (honestLeafFn C_prog m salts)) ((positions.sort (· ≤ ·)).map Fin.val) =
        collectSiblings (treeNode C_base (idealLeafFn C_base m₀ sOpen positions y7)) ((positions.sort (· ≤ ·)).map Fin.val) :=
      collectSiblings_congr _ _ htree_eq _
    rw [hs_map, hcs]

/-! ### Averaged Bad-Event Coupling Over Countable (Finite) Secret Space Without `Fintype` -/

private theorem measureTVDist_bind_le_averaged_ennreal {Secret Output : Type}
    (secretDraw : ProbComp Secret) (left right : Secret → ProbComp Output)
    (badProb : Secret → ENNReal)
    (hbound_le : ∀ s, badProb s ≤ 2)
    (hdist : ∀ s, measureTVDist (left s) (right s) ≤ (badProb s).toReal) :
    measureTVDist (secretDraw >>= left) (secretDraw >>= right) ≤
      (∑' s : Secret, Pr{let k ← secretDraw}[k = s] * badProb s).toReal := by
  have hsum_le : (∑' s : Secret, Pr{let k ← secretDraw}[k = s] * badProb s) ≤ 2 := by
    calc (∑' s : Secret, Pr{let k ← secretDraw}[k = s] * badProb s)
        ≤ ∑' s : Secret, Pr{let k ← secretDraw}[k = s] * 2 :=
          ENNReal.tsum_le_tsum fun s => mul_le_mul_right (hbound_le s) _
      _ = (∑' s : Secret, Pr{let k ← secretDraw}[k = s]) * 2 := ENNReal.tsum_mul_right
      _ ≤ 1 * 2 := by
          apply mul_le_mul_left _ 2
          have h1 : (∑' s : Secret, Pr{let k ← secretDraw}[k = s]) = Pr{let _ ← secretDraw}[True] := by
            rw [OracleComp.prEvent_eq_tsum_ite]
            simp
          rw [h1]; exact prEvent_le_one _
      _ = 2 := one_mul 2
  have hsum_ne_top : (∑' s : Secret, Pr{let k ← secretDraw}[k = s] * badProb s) ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) hsum_le
  have hterm_ne_top : ∀ s : Secret, Pr{let k ← secretDraw}[k = s] * badProb s ≠ ⊤ := fun s =>
    ENNReal.mul_ne_top (prEvent_ne_top _) (ne_top_of_le_ne_top (by norm_num) (hbound_le s))
  have hsummable_rhs : Summable (fun s : Secret => (Pr{let k ← secretDraw}[k = s] * badProb s).toReal) :=
    ENNReal.summable_toReal hsum_ne_top
  have hsummable_lhs : Summable (fun s : Secret => (Pr{let k ← secretDraw}[k = s]).toReal * measureTVDist (left s) (right s)) := by
    refine Summable.of_nonneg_of_le (fun s => mul_nonneg ENNReal.toReal_nonneg (measureTVDist_nonneg _ _)) ?_ hsummable_rhs
    intro s
    rw [ENNReal.toReal_mul]
    exact mul_le_mul_of_nonneg_left (hdist s) ENNReal.toReal_nonneg
  refine (measureTVDist_bind_left_le_tsum secretDraw left right).trans ?_
  calc ∑' s : Secret, (Pr{let k ← secretDraw}[k = s]).toReal * measureTVDist (left s) (right s)
      ≤ ∑' s : Secret, (Pr{let k ← secretDraw}[k = s] * badProb s).toReal :=
        hsummable_lhs.tsum_le_tsum (fun s => by
          rw [ENNReal.toReal_mul]
          exact mul_le_mul_of_nonneg_left (hdist s) ENNReal.toReal_nonneg) hsummable_rhs
    _ = (∑' s : Secret, Pr{let k ← secretDraw}[k = s] * badProb s).toReal :=
        (ENNReal.tsum_toReal_eq hterm_ne_top).symm

/-! ### Part 4: Pure Reference Scheme Hiding Theorem (`spec_hiding_theorem`) -/

def specCommitOpen (compress : Compression) (message : Message) (salts : Index → Salt)
    (positions : Positions) : Commitment × Proof :=
  (specRoot compress message salts, specOpen compress message salts positions)

def specHidingFixed (oracle : Oracle) {AdversaryState Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary AdversaryState Output openingSize)
    (selectSecond : Bool) : ProbComp Output := do
  let challenge ← fixedOracleRun oracle adversary.choose
  let message := if selectSecond then challenge.message₁ else challenge.message₀
  let salts ← $ᵗ (Index → Salt)
  let (rt, pf) := specCommitOpen oracle.compression message salts challenge.positions
  fixedOracleRun oracle (adversary.observe challenge.aux rt pf)

def specRunHiding {AdversaryState Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary AdversaryState Output openingSize)
    (selectSecond : Bool) : ProbComp Output := do
  let oracle ← Oracle.sample
  specHidingFixed oracle adversary selectSecond

def specStagedObs {Output : Type} (perm : Perm) (cache₁ : CompressionCache)
    (message : Message) (positions : Positions)
    (observe : Commitment → Proof → OracleComp World Output) : ProbComp Output := do
  let table ← $ᵗ Compression
  let salts ← $ᵗ (Index → Salt)
  let C := tableExtending cache₁ table
  let (rt, pf) := specCommitOpen C message salts positions
  fixedOracleRun ⟨C, perm⟩ (observe rt pf)

private theorem prEvent_bind_eq_tsum_general {Secret α : Type}
    (draw : ProbComp Secret) (g : Secret → ProbComp α) (q : α → Prop) :
    (∑' s : Secret, Pr{let k ← draw}[k = s] * Pr{let r ← g s}[q r]) =
      Pr{let s ← draw; let r ← g s}[q r] := by
  symm
  simpa only [map_bind] using OracleComp.prEvent_bind_eq_tsum draw g q

private theorem evalDist_staged_eq_coupled {Output : Type} (m : Message) (positions : Positions)
    (f : Compression → (Index → Salt) → ProbComp Output) :
    𝒟[do let table ← $ᵗ Compression
         let salts ← $ᵗ (Index → Salt)
         f table salts] =
    𝒟[do let sOpen ← $ᵗ (Index → Salt)
         let y7 ← $ᵗ (Index → Digest)
         let table ← $ᵗ Compression
         let p ← hidingSecretDraw
         f (progTable m positions p.1 p.2 y7 table) (mergeSalts positions sOpen p.1)] := by
  have h0 : 𝒟[do let table ← $ᵗ Compression; let salts ← $ᵗ (Index → Salt); f table salts] =
      𝒟[do let salts ← $ᵗ (Index → Salt); let table ← $ᵗ Compression; f table salts] :=
    (distribution_bind_comm ($ᵗ (Index → Salt)) ($ᵗ Compression) (fun salts table => f table salts)).symm
  have h1 : 𝒟[do let salts ← $ᵗ (Index → Salt); let table ← $ᵗ Compression; f table salts] =
      𝒟[do let sOpen ← $ᵗ (Index → Salt); let sHid ← $ᵗ (Index → Salt); let table ← $ᵗ Compression
           f table (mergeSalts positions sOpen sHid)] :=
    (evalDist_mergeSalts positions (fun salts => do let table ← $ᵗ Compression; f table salts)).symm
  have h2 : 𝒟[do let sOpen ← $ᵗ (Index → Salt); let sHid ← $ᵗ (Index → Salt); let table ← $ᵗ Compression
                 f table (mergeSalts positions sOpen sHid)] =
      𝒟[do let sOpen ← $ᵗ (Index → Salt); let sHid ← $ᵗ (Index → Salt)
           let mid ← $ᵗ MidTable; let y7 ← $ᵗ (Index → Digest); let table ← $ᵗ Compression
           f (progTable m positions sHid mid y7 table) (mergeSalts positions sOpen sHid)] :=
    _root_.evalDist_bind_congr _ _ _ fun sOpen =>
      _root_.evalDist_bind_congr _ _ _ fun sHid =>
        (evalDist_progTable m positions sHid (fun C => f C (mergeSalts positions sOpen sHid))).symm
  have h3 : 𝒟[do let sOpen ← $ᵗ (Index → Salt); let sHid ← $ᵗ (Index → Salt)
                 let mid ← $ᵗ MidTable; let y7 ← $ᵗ (Index → Digest); let table ← $ᵗ Compression
                 f (progTable m positions sHid mid y7 table) (mergeSalts positions sOpen sHid)] =
      𝒟[do let sOpen ← $ᵗ (Index → Salt); let y7 ← $ᵗ (Index → Digest); let table ← $ᵗ Compression
           let sHid ← $ᵗ (Index → Salt); let mid ← $ᵗ MidTable
           f (progTable m positions sHid mid y7 table) (mergeSalts positions sOpen sHid)] := by
    apply _root_.evalDist_bind_congr; intro sOpen
    have s1 := _root_.evalDist_bind_congr ($ᵗ (Index → Salt)) _ _ fun sHid =>
      distribution_bind_comm ($ᵗ MidTable) ($ᵗ (Index → Digest))
        (fun mid y7 => do let table ← $ᵗ Compression
                          f (progTable m positions sHid mid y7 table) (mergeSalts positions sOpen sHid))
    have s2 := distribution_bind_comm ($ᵗ (Index → Salt)) ($ᵗ (Index → Digest))
      (fun sHid y7 => do let mid ← $ᵗ MidTable; let table ← $ᵗ Compression
                         f (progTable m positions sHid mid y7 table) (mergeSalts positions sOpen sHid))
    have s3 := _root_.evalDist_bind_congr ($ᵗ (Index → Digest)) _ _ fun y7 =>
      _root_.evalDist_bind_congr ($ᵗ (Index → Salt)) _ _ fun sHid =>
        distribution_bind_comm ($ᵗ MidTable) ($ᵗ Compression)
          (fun mid table => f (progTable m positions sHid mid y7 table) (mergeSalts positions sOpen sHid))
    have s4 := _root_.evalDist_bind_congr ($ᵗ (Index → Digest)) _ _ fun y7 =>
      distribution_bind_comm ($ᵗ (Index → Salt)) ($ᵗ Compression)
        (fun sHid table => do let mid ← $ᵗ MidTable
                              f (progTable m positions sHid mid y7 table) (mergeSalts positions sOpen sHid))
    exact s1.trans (s2.trans (s3.trans s4))
  have h4 : 𝒟[do let sOpen ← $ᵗ (Index → Salt); let y7 ← $ᵗ (Index → Digest); let table ← $ᵗ Compression
                 let sHid ← $ᵗ (Index → Salt); let mid ← $ᵗ MidTable
                 f (progTable m positions sHid mid y7 table) (mergeSalts positions sOpen sHid)] =
      𝒟[do let sOpen ← $ᵗ (Index → Salt); let y7 ← $ᵗ (Index → Digest); let table ← $ᵗ Compression
           let p ← hidingSecretDraw
           f (progTable m positions p.1 p.2 y7 table) (mergeSalts positions sOpen p.1)] := by
    unfold hidingSecretDraw
    simp only [bind_assoc, pure_bind]
  exact h0.trans (h1.trans (h2.trans (h3.trans h4)))

/-- Direct zero-triangle bound conditional on a fixed Stage-1 cache `(cache₁, keys₁)` and
Stage-2 budget `t₂`:
`TVDist ≤ (14 * LENGTH^2 / 2^256) + keys₁.card / 2^120 + t₂ / 2^120`. -/
theorem spec_staged_obs_distance {Output : Type} (perm : Perm) (cache₁ : CompressionCache)
    (keys₁ : Finset (CompressionInput)) (hcov₁ : ∀ x, cache₁ x ≠ none → x ∈ keys₁)
    (m₀ m₁ : Message) (positions : Positions) (hagree : ∀ i ∈ positions, m₀ i = m₁ i)
    (observe : Commitment → Proof → OracleComp World Output)
    (t₂ : Nat) (hobs_qb : ∀ rt pf, PublicQueryBound (observe rt pf) t₂) :
    measureTVDist (specStagedObs perm cache₁ m₀ positions observe)
      (specStagedObs perm cache₁ m₁ positions observe) ≤
      (((14 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256 +
       (keys₁.card : ENNReal) / 2 ^ 120 + (t₂ : ENNReal) / 2 ^ 120).toReal := by
  let obsRun (m : Message) (C : Compression) (s : Index → Salt) : ProbComp Output :=
    let (rt, pf) := specCommitOpen C m s positions
    fixedOracleRun ⟨C, perm⟩ (observe rt pf)
  let coupled (m : Message) : ProbComp Output := do
    let sOpen ← $ᵗ (Index → Salt)
    let y7 ← $ᵗ (Index → Digest)
    let table ← $ᵗ Compression
    let p ← hidingSecretDraw
    obsRun m (tableExtending cache₁ (progTable m positions p.1 p.2 y7 table))
      (mergeSalts positions sOpen p.1)
  have hcoupled_eq : ∀ m : Message,
      𝒟[specStagedObs perm cache₁ m positions observe] = 𝒟[coupled m] := fun m =>
    evalDist_staged_eq_coupled m positions (fun C s => obsRun m (tableExtending cache₁ C) s)
  -- Now bound `measureTVDist (coupled m₀) (coupled m₁)` conditioned on `(sOpen, y7, table)`!
  have hdist : measureTVDist (coupled m₀) (coupled m₁) ≤
      (((14 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256 +
       (keys₁.card : ENNReal) / 2 ^ 120 + (t₂ : ENNReal) / 2 ^ 120).toReal := by
    apply measureTVDist_bind_left_le_of_forall_le ($ᵗ (Index → Salt)) _ _ ENNReal.toReal_nonneg
    intro sOpen
    apply measureTVDist_bind_left_le_of_forall_le ($ᵗ (Index → Digest)) _ _ ENNReal.toReal_nonneg
    intro y7
    apply measureTVDist_bind_left_le_of_forall_le ($ᵗ Compression) _ _ ENNReal.toReal_nonneg
    intro table
    classical
    let C_base : Compression := tableExtending cache₁ table
    let oracleBase : Oracle := ⟨C_base, perm⟩
    let rt_id := specRootIdeal C_base m₀ sOpen positions y7
    let pf_id := specOpenIdeal C_base m₀ sOpen positions y7
    let comp₂ := observe rt_id pf_id
    let goodP (p : (Index → Salt) × MidTable) : Prop :=
      HidingGood C_base keys₁ m₀ sOpen positions p
    let badProb (p : (Index → Salt) × MidTable) : ENNReal :=
      (if ¬ goodP p then 1 else 0) +
      Pr{let r ← hFlaggedRun oracleBase (hidingMarked positions p.1 p.2) comp₂}[r.2.2 = true]
    have hbad_le2 : ∀ p, badProb p ≤ 2 := fun p => by
      have h1 : (if ¬ goodP p then (1 : ENNReal) else 0) ≤ 1 := by split_ifs <;> simp
      exact (add_le_add h1 (prEvent_le_one _)).trans (by norm_num)
    have hpoint : ∀ p : (Index → Salt) × MidTable,
        measureTVDist
          (obsRun m₀ (tableExtending cache₁ (progTable m₀ positions p.1 p.2 y7 table))
            (mergeSalts positions sOpen p.1))
          (obsRun m₁ (tableExtending cache₁ (progTable m₁ positions p.1 p.2 y7 table))
            (mergeSalts positions sOpen p.1)) ≤ (badProb p).toReal := by
      intro p
      by_cases hg : goodP p
      · have h0 := spec_commit_open_eq_ideal cache₁ keys₁ hcov₁ table m₀ m₀ sOpen positions
          (fun _ _ => rfl) y7 p hg
        have h1 := spec_commit_open_eq_ideal cache₁ keys₁ hcov₁ table m₀ m₁ sOpen positions
          (fun i hi => (hagree i hi).symm) y7 p hg
        let o₀ : Oracle := ⟨tableExtending cache₁ (progTable m₀ positions p.1 p.2 y7 table), perm⟩
        let o₁ : Oracle := ⟨tableExtending cache₁ (progTable m₁ positions p.1 p.2 y7 table), perm⟩
        have hworld_eq : ∀ (C₁ C₂ : Compression) (q : World.Domain),
            (∀ x : CompressionInput, q = .inr (.inl x) → C₁ x = C₂ x) →
            (⟨C₁, perm⟩ : Oracle).world q = (⟨C₂, perm⟩ : Oracle).world q := by
          intro C₁ C₂ q hC
          rcases q with coins | pub
          · unfold Oracle.world; simp only [QueryImpl.add_apply_inl]
          · rcases pub with x | (x | x)
            · unfold Oracle.world; simp only [QueryImpl.add_apply_inr]
              exact congrArg (fun d => (pure d : ProbComp _)) (hC x rfl)
            · unfold Oracle.world; simp only [QueryImpl.add_apply_inr]; rfl
            · unfold Oracle.world; simp only [QueryImpl.add_apply_inr]; rfl
        have heq01 : ∀ q, hidingMarked positions p.1 p.2 q = false → o₀.world q = o₁.world q := by
          intro q hq
          apply hworld_eq
          intro x hx; subst hx
          simp only [tableExtending]
          cases cache₁ x <;>
            simp [progTable_outside_marked m₀ positions p.1 p.2 y7 table x hq,
                  progTable_outside_marked m₁ positions p.1 p.2 y7 table x hq]
        have heq0b : ∀ q, hidingMarked positions p.1 p.2 q = false → o₀.world q = oracleBase.world q := by
          intro q hq
          apply hworld_eq
          intro x hx; subst hx
          simp only [C_base, tableExtending]
          cases cache₁ x <;>
            simp [progTable_outside_marked m₀ positions p.1 p.2 y7 table x hq]
        dsimp only [obsRun]
        rw [show specCommitOpen o₀.compression m₀ (mergeSalts positions sOpen p.1) positions = (rt_id, pf_id) from h0,
            show specCommitOpen o₁.compression m₁ (mergeSalts positions sOpen p.1) positions = (rt_id, pf_id) from h1]
        have htv := hOracle_change_distance_le_hit o₀ o₁ (hidingMarked positions p.1 p.2) heq01 comp₂
        rw [hFlagged_hit_eq o₀ oracleBase (hidingMarked positions p.1 p.2) heq0b comp₂] at htv
        have hbp : badProb p = Pr{let r ← hFlaggedRun oracleBase (hidingMarked positions p.1 p.2) comp₂}[r.2.2 = true] := by
          simp [badProb, hg]
        rw [hbp]
        exact htv
      · have hge1 : (1 : ENNReal) ≤ badProb p := by
          simp only [badProb, hg, not_false_eq_true, ↓reduceIte]
          exact le_self_add
        have hfin : badProb p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (hbad_le2 p)
        exact (measureTVDist_le_one _ _).trans (by
          simpa using ENNReal.toReal_mono hfin hge1)
    have havg := measureTVDist_bind_le_averaged_ennreal hidingSecretDraw _ _ badProb hbad_le2 hpoint
    have hsplit : (∑' p, Pr{let k ← hidingSecretDraw}[k = p] * badProb p) =
        Pr{let p ← hidingSecretDraw}[¬ goodP p] +
        Pr{let p ← hidingSecretDraw
           let r ← hFlaggedRun oracleBase (hidingMarked positions p.1 p.2) comp₂}[r.2.2 = true] := by
      simp_rw [badProb, mul_add]
      rw [ENNReal.tsum_add]
      have hleft : (∑' p, Pr{let k ← hidingSecretDraw}[k = p] * if ¬ goodP p then 1 else 0) =
          Pr{let p ← hidingSecretDraw}[¬ goodP p] := by
        rw [OracleComp.prEvent_eq_tsum_ite]
        apply tsum_congr; intro p
        by_cases hg : ¬ goodP p <;> simp [hg]
      have hright := prEvent_bind_eq_tsum_general hidingSecretDraw
        (fun p => hFlaggedRun oracleBase (hidingMarked positions p.1 p.2) comp₂)
        (fun r : Output × Unit × Bool => r.2.2 = true)
      exact congrArg₂ (· + ·) hleft hright
    have htot : Pr{let p ← hidingSecretDraw}[¬ goodP p] +
        Pr{let p ← hidingSecretDraw
           let r ← hFlaggedRun oracleBase (hidingMarked positions p.1 p.2) comp₂}[r.2.2 = true] ≤
        ((14 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256 +
        (keys₁.card : ENNReal) / 2 ^ 120 + (t₂ : ENNReal) / 2 ^ 120 := by
      rw [add_assoc]
      have h1 := not_hidingGood_prob_le C_base keys₁ m₀ sOpen positions
      have h2 := flagged_hiding_hit_bound oracleBase positions comp₂ t₂ (hobs_qb rt_id pf_id)
      rw [← add_assoc]
      exact add_le_add h1 h2
    refine havg.trans ?_
    rw [hsplit]
    exact ENNReal.toReal_mono (by finiteness) htot
  simpa only [measureTVDist, hcoupled_eq m₀, hcoupled_eq m₁] using hdist

private theorem fixed_oracle_run_coins (oracle : Oracle) {α : Type} (coins : ProbComp α) :
    fixedOracleRun oracle (liftM coins : OracleComp World α) = coins := by
  rw [fixedOracleRun, oracle_run_coins, Functor.map_map]
  exact id_map coins

private def treeNodeQ (leafQ : Nat → OracleComp World Digest) : Nat → Nat → OracleComp World Digest
  | 0, u => leafQ u
  | h + 1, u => do
      let L ← treeNodeQ leafQ h (2 * u)
      let R ← treeNodeQ leafQ h (2 * u + 1)
      parentDigestQ (h + 1) L R

private def honestLeafQ (message : Message) (salts : Index → Salt) (u : Nat) :
    OracleComp World Digest :=
  if h : u < LENGTH then leafDigestQ (salts ⟨u, h⟩) ⟨u, h⟩ (message ⟨u, h⟩) else pure 0

private theorem fixed_treeNodeQ (oracle : Oracle) (message : Message) (salts : Index → Salt)
    (h u : Nat) :
    fixedOracleRun oracle (treeNodeQ (honestLeafQ message salts) h u) =
      pure (treeNode oracle.compression (honestLeafFn oracle.compression message salts) h u) := by
  induction h generalizing u with
  | zero =>
    unfold treeNodeQ treeNode honestLeafQ honestLeafFn
    split_ifs
    · exact fixed_leafDigestQ oracle _ _ _
    · exact fixed_oracle_run_pure oracle 0
  | succ h ih =>
    unfold treeNodeQ treeNode
    simp only [fixed_oracle_run_bind_h, ih, pure_bind, fixed_parentDigestQ]

private def collectSiblingsQ (message : Message) (salts : Index → Salt) (active0 : List Nat) :
    OracleComp World (List Digest × List Digest) := do
  let lowNested ← (List.range CAP_START).mapM fun h =>
    (sibsAt active0 h).mapM fun u => treeNodeQ (honestLeafQ message salts) h u
  let capNested ← (List.range (DEPTH - CAP_START)).mapM fun d =>
    (sibsAt active0 (CAP_START + d)).mapM fun u =>
      treeNodeQ (honestLeafQ message salts) (CAP_START + d) u
  pure (lowNested.flatten, capNested.flatten)

private theorem fixed_collectSiblingsQ (oracle : Oracle) (message : Message)
    (salts : Index → Salt) (active0 : List Nat) :
    fixedOracleRun oracle (collectSiblingsQ message salts active0) =
      pure (collectSiblings (treeNode oracle.compression (honestLeafFn oracle.compression message salts)) active0) := by
  unfold collectSiblingsQ collectSiblings
  have hlow : fixedOracleRun oracle
      ((List.range CAP_START).mapM fun h =>
        (sibsAt active0 h).mapM fun u => treeNodeQ (honestLeafQ message salts) h u) =
      pure ((List.range CAP_START).map fun h =>
        (sibsAt active0 h).map fun u =>
          treeNode oracle.compression (honestLeafFn oracle.compression message salts) h u) :=
    fixed_mapM oracle _ _ _ fun h _ =>
      fixed_mapM oracle _ _ _ fun u _ => fixed_treeNodeQ oracle message salts h u
  have hcap : fixedOracleRun oracle
      ((List.range (DEPTH - CAP_START)).mapM fun d =>
        (sibsAt active0 (CAP_START + d)).mapM fun u =>
          treeNodeQ (honestLeafQ message salts) (CAP_START + d) u) =
      pure ((List.range (DEPTH - CAP_START)).map fun d =>
        (sibsAt active0 (CAP_START + d)).map fun u =>
          treeNode oracle.compression (honestLeafFn oracle.compression message salts) (CAP_START + d) u) :=
    fixed_mapM oracle _ _ _ fun d _ =>
      fixed_mapM oracle _ _ _ fun u _ => fixed_treeNodeQ oracle message salts (CAP_START + d) u
  have hflat : ∀ {α β : Type} (l : List α) (f : α → List β), (l.map f).flatten = l.flatMap f := by
    intro α β l f; induction l with | nil => rfl | cons a r ih => simp [ih]
  simp only [fixed_oracle_run_bind_h, hlow, hcap, pure_bind, fixed_oracle_run_pure, hflat]

private def specCommitOpenQ (message : Message) (salts : Index → Salt)
    (positions : Positions) : OracleComp World (Commitment × Proof) := do
  let rt ← treeNodeQ (honestLeafQ message salts) DEPTH 0
  let sorted := positions.sort (· ≤ ·)
  let active0 := sorted.map Fin.val
  let saltList := sorted.map salts
  let (lowSibs, capSibs) ← collectSiblingsQ message salts active0
  pure (rt, specEncodeProof saltList lowSibs capSibs)

private theorem fixed_specCommitOpenQ (oracle : Oracle) (message : Message)
    (salts : Index → Salt) (positions : Positions) :
    fixedOracleRun oracle (specCommitOpenQ message salts positions) =
      pure (specCommitOpen oracle.compression message salts positions) := by
  unfold specCommitOpenQ specCommitOpen specRoot specOpen
  simp only [fixed_oracle_run_bind_h, fixed_treeNodeQ, fixed_collectSiblingsQ, pure_bind,
    fixed_oracle_run_pure]

private def specHidingCont {Output : Type} (message : Message) (positions : Positions)
    (observe : Commitment → Proof → OracleComp World Output) : OracleComp World Output := do
  let salts ← (liftM ($ᵗ (Index → Salt)) : OracleComp World (Index → Salt))
  let (rt, pf) ← specCommitOpenQ message salts positions
  observe rt pf

private theorem fixed_specHidingCont {Output : Type} (oracle : Oracle) (message : Message)
    (positions : Positions) (observe : Commitment → Proof → OracleComp World Output) :
    fixedOracleRun oracle (specHidingCont message positions observe) =
      (do let salts ← $ᵗ (Index → Salt)
          let (rt, pf) := specCommitOpen oracle.compression message salts positions
          fixedOracleRun oracle (observe rt pf)) := by
  unfold specHidingCont
  rw [fixed_oracle_run_bind_h, fixed_oracle_run_coins]
  apply bind_congr; intro salts
  rw [fixed_oracle_run_bind_h, fixed_specCommitOpenQ, pure_bind]

private theorem hiding_ennreal_bound_le_target (keysCard fcCalls queryBudget : Nat)
    (hkeys : keysCard ≤ fcCalls) (hfc : fcCalls ≤ queryBudget) :
    (((14 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256 +
     (keysCard : ENNReal) / 2 ^ 120 + ((queryBudget - fcCalls : Nat) : ENNReal) / 2 ^ 120).toReal ≤
      ((queryBudget : ℝ) + 1) / 2 ^ HIDING_SECURITY_BITS := by
  have hcoll : ((14 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256 ≤ (1 : ENNReal) / 2 ^ 120 := by
    rw [ENNReal.div_le_iff (by positivity) (by finiteness)]
    have hmul : (1 : ENNReal) / 2 ^ 120 * 2 ^ 256 = 2 ^ 136 := by
      rw [show (2 : ENNReal) ^ 256 = 2 ^ 120 * 2 ^ 136 by rw [← pow_add]]
      rw [one_div, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]
    rw [hmul]
    have hlt : 14 * LENGTH * LENGTH ≤ 2 ^ 136 := by unfold LENGTH LOG_LENGTH; norm_num
    exact_mod_cast hlt
  have hsum : ((14 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256 +
      (keysCard : ENNReal) / 2 ^ 120 + ((queryBudget - fcCalls : Nat) : ENNReal) / 2 ^ 120 ≤
      ((queryBudget + 1 : Nat) : ENNReal) / 2 ^ 120 := by
    have h1 := add_le_add (add_le_add hcoll (le_refl ((keysCard : ENNReal) / 2 ^ 120)))
      (le_refl (((queryBudget - fcCalls : Nat) : ENNReal) / 2 ^ 120))
    refine h1.trans ?_
    rw [← ENNReal.add_div, ← ENNReal.add_div]
    apply ENNReal.div_le_div_right
    have hnat : 1 + keysCard + (queryBudget - fcCalls) ≤ queryBudget + 1 := by omega
    exact_mod_cast hnat
  refine (ENNReal.toReal_mono (by finiteness) hsum).trans_eq ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  unfold HIDING_SECURITY_BITS
  push_cast
  rfl

/-- Final 120-bit statistical hiding theorem for the pure reference scheme (`specRunHiding`):
matches `HIDING_ERROR openingSize queryBudget` for every opening size and every adaptive
two-stage adversary with shared public-query budget `queryBudget`. -/
theorem spec_hiding_theorem {AdversaryState Output : Type} {openingSize queryBudget : Nat}
    (adversary : Hiding.HidingAdversary AdversaryState Output openingSize)
    (bounded : Hiding.QueryBound adversary queryBudget) :
    measureTVDist (specRunHiding adversary false) (specRunHiding adversary true) ≤
      HIDING_ERROR openingSize queryBudget := by
  unfold HIDING_ERROR
  apply le_min (measureTVDist_le_one _ _)
  let staged (perm : Perm) (sel : Bool) : ProbComp Output := do
    let (fc, cache₁) ← compressionRun perm (Hiding.counted adversary.choose) ∅
    let msg := if sel then fc.1.message₁ else fc.1.message₀
    specStagedObs perm cache₁ msg fc.1.positions (adversary.observe fc.1.aux)
  have hstaged_eq : ∀ sel : Bool,
      𝒟[specRunHiding adversary sel] =
      𝒟[($ᵗ Perm) >>= fun perm => staged perm sel] := by
    intro sel
    unfold specRunHiding specHidingFixed Oracle.sample
    simp only [bind_assoc, pure_bind]
    have hcomm := distribution_bind_comm ($ᵗ Compression) ($ᵗ Perm)
      (fun table perm => do
        let challenge ← fixedOracleRun ⟨table, perm⟩ adversary.choose
        let message := if sel then challenge.message₁ else challenge.message₀
        let salts ← $ᵗ (Index → Salt)
        let (rt, pf) := specCommitOpen table message salts challenge.positions
        fixedOracleRun ⟨table, perm⟩ (adversary.observe challenge.aux rt pf))
    refine hcomm.trans (_root_.evalDist_bind_congr ($ᵗ Perm) _ _ fun perm => ?_)
    have hlift : ∀ table : Compression,
        (do let challenge ← fixedOracleRun ⟨table, perm⟩ adversary.choose
            let message := if sel then challenge.message₁ else challenge.message₀
            let salts ← $ᵗ (Index → Salt)
            let (rt, pf) := specCommitOpen table message salts challenge.positions
            fixedOracleRun ⟨table, perm⟩ (adversary.observe challenge.aux rt pf)) =
        fixedOracleRun ⟨table, perm⟩ (adversary.choose >>= fun challenge =>
          specHidingCont (if sel then challenge.message₁ else challenge.message₀)
            challenge.positions (adversary.observe challenge.aux)) := by
      intro table
      rw [fixed_oracle_run_bind_h]
      apply bind_congr; intro challenge
      exact (fixed_specHidingCont ⟨table, perm⟩ _ _ _).symm
    simp_rw [hlift]
    rw [staged_compression_sampling_counted perm adversary.choose]
    dsimp only [staged, specStagedObs]
    apply _root_.evalDist_bind_congr; rintro ⟨fc, cache₁⟩
    apply _root_.evalDist_bind_congr; intro table
    exact congrArg evalDist (fixed_specHidingCont ⟨tableExtending cache₁ table, perm⟩ _ _ _)
  have hdist : measureTVDist (($ᵗ Perm) >>= fun perm => staged perm false)
      (($ᵗ Perm) >>= fun perm => staged perm true) ≤
      ((queryBudget : ℝ) + 1) / 2 ^ HIDING_SECURITY_BITS := by
    apply measureTVDist_bind_left_le_of_forall_le ($ᵗ Perm) _ _ (by positivity)
    intro perm
    dsimp only [staged]
    rw [bind_eq_attach_bind (compressionRun perm (Hiding.counted adversary.choose) ∅)]
    rw [bind_eq_attach_bind (compressionRun perm (Hiding.counted adversary.choose) ∅)]
    apply measureTVDist_bind_left_le_of_forall_le _ _ _ (by positivity)
    rintro ⟨⟨fc, cache₁⟩, reached⟩
    obtain ⟨keys₁, hkeys_card, hcov₁⟩ := compression_cache_covered_counted perm adversary.choose
      ∅ ∅ (fun x hx => absurd (by rfl) hx) (fc, cache₁) reached
    simp only [Finset.card_empty, zero_add] at hkeys_card
    have hfc_supp : fc ∈ support (Hiding.counted adversary.choose) := by
      have hproj : fc ∈ support
          ((simulateQ (compressionHandler perm) (Hiding.counted adversary.choose)).run' ∅) := by
        rw [StateT.run'_eq, support_map]
        exact ⟨(fc, cache₁), reached, rfl⟩
      exact support_simulateQ_run'_subset (compressionHandler perm)
        (Hiding.counted adversary.choose) ∅ hproj
    have hfc_le : fc.2 ≤ queryBudget := (bounded fc hfc_supp).1
    have hobs_qb := hiding_observe_query_bound adversary bounded fc hfc_supp
    have hagree : ∀ i ∈ fc.1.positions, fc.1.message₀ i = fc.1.message₁ i := fun i hi =>
      congrFun fc.1.agree ⟨i, hi⟩
    have hstep := spec_staged_obs_distance perm cache₁ keys₁ hcov₁
      fc.1.message₀ fc.1.message₁ fc.1.positions hagree (adversary.observe fc.1.aux)
      (queryBudget - fc.2) hobs_qb
    exact hstep.trans (hiding_ennreal_bound_le_target keys₁.card fc.2 queryBudget hkeys_card hfc_le)
  simpa only [measureTVDist, hstaged_eq false, hstaged_eq true] using hdist

end CommitGolfCandidate

