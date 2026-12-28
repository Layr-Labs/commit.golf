import CommitGolfCandidate.SpecScheme

/-! Complete 120-bit statistical hiding proof (`spec_hiding_theorem`) for our hybrid
Design Beta-Clean Merkle tree (salt-free 2-call permutation leaf hashing `leafEHash` +
9-step hardened compression leaf chain `0x00, 0x20..0x27` with 117-bit salts +
3-class binary compression tree `h=1..16` + 4-ary permutation cap `l=0..4`).

Proof architecture (zero factor-of-2 triangle loss, zero `Fintype Compression`):
1. If `queryBudget ≥ 2^120`, `HIDING_ERROR = 1`, trivial by `measureTVDist_le_one`.
2. For `queryBudget < 2^120`, fix `perm : Perm`, run Stage 1 lazily `(fc, cache₁)`,
   and apply exact 1-stage programming (`prog27`, zero error via `evalDist_splitTag 0x27`)
   to replace hidden leaves' tag-`0x27` outputs by fresh uniform `y8 : Index → Digest`.
3. Under `Good27` (no `x_8` hit in `cache₁`, no hidden-hidden or open-hidden `x_8`
   collision), both `m₀` and `m₁` yield the identical `sHid`-independent ideal transcript
   `(rt_id, pf_id)` and agree outside `marked27`. By `hOracle_change_distance_le_hit` and
   `hFlagged_hit_eq`, `TVDist` is bounded by the bad-event + `marked27`-hit probability
   under the unprogrammed base oracle.
4. Lift `(idealCommitOpen, observe)` to lazy `compressionRun` (`cache₁ → cache₂ → cache₃`)
   and commute `sHid` past `cache₃`.
5. Split on `CacheHasCollision cache₃` (bounded by `compression_collision_bound` with
   budget `queryBudget + 17 * LENGTH`). When `¬ CacheHasCollision cache₃`:
   - Complete 9-step hidden chains must lie entirely inside `advKeys` (`|advKeys| ≤ queryBudget`),
     giving at most `⌊queryBudget / 9⌋` salt targets, hit prob `≤ (queryBudget / 9) / 2^117`.
   - Unchained hits and fresh-vs-cached collisions hit a fixed set of `≤ 2 * |allKeys|` digests
     on a fresh tag-`k` cell (`evalDist_splitTag`), prob `≤ 32 * LENGTH * |allKeys| / 2^256`.
   - Fresh-vs-fresh hidden collisions occur with prob `≤ 16 * LENGTH^2 / 2^256`.
6. Total for all `queryBudget < 2^120` is strictly below `(queryBudget + 1) / 2^120`. -/

namespace CommitGolfCandidate

local instance hidingProofDiscreteSpace {α : Type} : MeasurableSpace α := ⊤
open CommitGolf OracleComp OracleSpec OracleComp.DeferredSampling

/-! ### Part 0: Polymorphic `prEvent` & `tableExtending` Helpers (Zero `Fintype Compression`) -/

private theorem hFlaggedHandler_run' (oracle : Oracle) (marked : World.Domain → Bool)
    (query : World.Domain) (state : Unit × Bool) :
    (hFlaggedHandler oracle marked query).run state =
      (do let answer ← oracle.world query
          pure (answer, (state.1, state.2 || marked query))) := rfl

private theorem prEvent_bind_congr_le {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) := by
  have hl := OracleComp.prEvent_bind_eq_tsum mx f id
  have hr := OracleComp.prEvent_bind_eq_tsum mx g id
  simp only [id_map] at hl hr
  rw [hl, hr]
  apply ENNReal.tsum_le_tsum; intro a
  by_cases ha : a ∈ support mx
  · exact mul_le_mul_right (h a ha) _
  · have h0 : Pr{let x ← mx}[x = a] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun x hx heq => ha (heq ▸ hx)
    rw [h0, zero_mul, zero_mul]

private theorem prEvent_bind_congr_eq {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) = prEvent (g a)) :
    prEvent (mx >>= f) = prEvent (mx >>= g) :=
  le_antisymm (prEvent_bind_congr_le mx f g fun a ha => (h a ha).le)
    (prEvent_bind_congr_le mx g f fun a ha => (h a ha).ge)

private theorem prEvent_do_mono {α : Type} (mx : ProbComp α) (p q : α → Prop)
    (h : ∀ a ∈ support mx, p a → q a) :
    Pr{let a ← mx}[p a] ≤ Pr{let a ← mx}[q a] :=
  prEvent_mono_of_support mx p q h

private theorem prEvent_do_or_le {α : Type} (mx : ProbComp α) (p q : α → Prop) :
    Pr{let a ← mx}[p a ∨ q a] ≤ Pr{let a ← mx}[p a] + Pr{let a ← mx}[q a] :=
  prEvent_or_le mx p q

private theorem prEvent_bind_le_const_of_support {α : Type} (mx : ProbComp α)
    (f : α → ProbComp Prop) (ε : ENNReal)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ ε) :
    prEvent (mx >>= f) ≤ ε := by
  have h1 : prEvent (id <$> (mx >>= f)) ≤ ε :=
    prEvent_bind_le_of_forall_le_of_support mx f id fun a ha => by simpa only [id_map] using h a ha
  simpa only [id_map] using h1

private theorem bind_pure_eq_map {α β : Type} (mx : ProbComp α) (f : α → β) :
    (mx >>= fun a => pure (f a)) = f <$> mx := by
  rw [map_eq_bind_pure_comp]; rfl

private def liftCoins {α : Type} (c : ProbComp α) : OracleComp World α := liftM c

private theorem compression_run_liftCoins (perm : Perm) {α : Type}
    (c : ProbComp α) (cache : CompressionCache) :
    compressionRun perm (liftCoins c) cache = (fun a => (a, cache)) <$> c := by
  unfold liftCoins
  induction c using OracleComp.inductionOn generalizing cache with
  | pure v =>
    change compressionRun perm (pure v) cache = pure (v, cache)
    exact compression_run_pure perm v cache
  | query_bind q next ih =>
    change compressionRun perm ((liftM (World.query (.inl q)) : OracleComp World _) >>=
      fun a => (liftM (next a) : OracleComp World α)) cache =
      ((liftM (unifSpec.query q) : ProbComp _) >>= fun a => (fun b => (b, cache)) <$> next a)
    rw [compression_run_private]
    apply bind_congr; intro a
    exact ih a cache

private theorem public_query_bound_liftCoins_bind {α β : Type}
    (c : ProbComp α) (k : α → OracleComp World β) (b : Nat)
    (hk : ∀ a, PublicQueryBound (k a) b) :
    PublicQueryBound (liftCoins c >>= k) b := by
  have h0 : PublicQueryBound (liftCoins c) 0 := by
    unfold liftCoins
    induction c using OracleComp.inductionOn with
    | pure _ => trivial
    | query_bind q _ ih => exact ⟨Nat.zero_le _, fun a => ih a⟩
  have := public_query_bound_bind h0 hk
  simpa only [Nat.zero_add] using this

attribute [local irreducible] liftCoins

private theorem two_pow_depth_eq_length : 2 ^ DEPTH = LENGTH := by
  rw [DEPTH, LENGTH]

private theorem tableExtending_of_some (c : CompressionCache) (t : Compression)
    (x : BitVec COMPRESSION_INPUT_LENGTH) (y : Digest) (h : c x = some y) :
    tableExtending c t x = y := by
  change (c x).getD (t x) = y
  rw [h]; rfl

private theorem ne_none_of_eq_some {α : Type} {o : Option α} {v : α} (h : o = some v) :
    o ≠ none := by
  rw [h]; exact Option.some_ne_none v

/-! ### Part 1: Counted Lazy Cache Coverage, Monotonicity & Sampling Bridges -/

private theorem some_supported_world {α : Type} (computation : OracleComp World α) :
    ∃ result, result ∈ support computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact ⟨value, by simp⟩
  | query_bind query _ ih =>
    obtain ⟨result, reached⟩ := ih default
    exact ⟨result, (mem_support_bind_iff _ _ _).mpr
      ⟨default, mem_support_query query default, reached⟩⟩

private theorem counted_pure_eq {α : Type} (value : α) :
    Hiding.counted (pure value : OracleComp World α) = pure (value, 0) := by
  simp [Hiding.counted, costDist, instrumentedRun]
  rfl

private theorem counted_query_bind_eq {α : Type} (query : World.Domain)
    (next : World.Range query → OracleComp World α) :
    Hiding.counted ((liftM (World.query query) : OracleComp World _) >>= next) =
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

private theorem counted_query_support {α : Type} (query : World.Domain)
    (next : World.Range query → OracleComp World α) (answer : World.Range query)
    (result : α × Nat) (reached : result ∈ support (Hiding.counted (next answer))) :
    (result.1, Oracle.callCost query + result.2) ∈ support
      (Hiding.counted ((liftM (World.query query) : OracleComp World _) >>= next)) := by
  rw [counted_query_bind_eq]
  refine (mem_support_bind_iff _ _ _).mpr ⟨answer, mem_support_query query answer, ?_⟩
  rw [support_map]
  exact ⟨result, reached, rfl⟩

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
      omega
    · intro answer
      apply ih answer
      intro result reached
      have bound := bounded _ (counted_query_support query next answer result reached)
      omega

theorem public_query_bound_counted {α : Type} (comp : OracleComp World α) (budget : Nat)
    (hb : PublicQueryBound comp budget) : PublicQueryBound (Hiding.counted comp) budget := by
  induction comp using OracleComp.inductionOn generalizing budget with
  | pure v => rw [counted_pure_eq]; trivial
  | query_bind q next ih =>
    rw [counted_query_bind_eq]
    change Oracle.callCost q ≤ budget ∧
      (∀ a, PublicQueryBound ((fun p : α × Nat => (p.1, Oracle.callCost q + p.2)) <$>
        Hiding.counted (next a)) (budget - Oracle.callCost q))
    refine ⟨hb.1, fun a => ?_⟩
    rw [map_eq_bind_pure_comp]
    simp only [Function.comp_def]
    have h1 : PublicQueryBound (Hiding.counted (next a) >>= fun x => pure (x.1, Oracle.callCost q + x.2))
        ((budget - Oracle.callCost q) + 0) :=
      public_query_bound_bind (ih a (budget - Oracle.callCost q) (hb.2 a))
        (fun _ => show PublicQueryBound (pure _ : OracleComp World _) 0 from trivial)
    simpa only [Nat.add_zero] using h1

theorem public_query_bound_counted_bind {α β : Type} (first : OracleComp World α)
    (next : α × Nat → OracleComp World β) (budget extra : Nat)
    (hnext : ∀ fc ∈ support (Hiding.counted first),
      fc.2 ≤ budget ∧ PublicQueryBound (next fc) (extra + (budget - fc.2))) :
    PublicQueryBound (Hiding.counted first >>= next) (extra + budget) := by
  induction first using OracleComp.inductionOn generalizing next budget with
  | pure v =>
    rw [counted_pure_eq, pure_bind]
    have h0 := (hnext (v, 0) (by rw [counted_pure_eq]; simp)).2
    simpa only [Nat.sub_zero] using h0
  | query_bind q k ih =>
    rw [counted_query_bind_eq, bind_assoc]
    have hq_le : Oracle.callCost q ≤ budget := by
      obtain ⟨r, hr⟩ := some_supported_world (Hiding.counted (k default))
      have hb := (hnext _ (counted_query_support q k default r hr)).1
      dsimp only at hb; omega
    change Oracle.callCost q ≤ extra + budget ∧
      (∀ a, PublicQueryBound
        (((fun p : α × Nat => (p.1, Oracle.callCost q + p.2)) <$> Hiding.counted (k a)) >>= next)
        (extra + budget - Oracle.callCost q))
    refine ⟨by omega, fun a => ?_⟩
    rw [bind_map_left]
    have hsub : extra + budget - Oracle.callCost q = extra + (budget - Oracle.callCost q) := by omega
    rw [hsub]
    apply ih a (fun p => next (p.1, Oracle.callCost q + p.2)) (budget - Oracle.callCost q)
    intro fc hfc
    have hmem := counted_query_support q k a fc hfc
    obtain ⟨h1, h2⟩ := hnext _ hmem
    dsimp only at h1 h2
    refine ⟨by omega, ?_⟩
    simpa only [show budget - Oracle.callCost q - fc.2 = budget - (Oracle.callCost q + fc.2) by omega] using h2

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

private theorem fixed_oracle_run_coins (oracle : Oracle) {α : Type} (coins : ProbComp α) :
    fixedOracleRun oracle (liftM coins : OracleComp World α) = coins := by
  rw [fixedOracleRun, oracle_run_coins, Functor.map_map]
  exact id_map coins

/-- Cache monotonicity: `compressionRun` never overwrites or removes existing cache entries. -/
theorem compression_cache_mono (perm : Perm) {α : Type}
    (comp : OracleComp World α) (cache : CompressionCache)
    (res : α × CompressionCache) (reached : res ∈ support (compressionRun perm comp cache)) :
    ∀ x y, cache x = some y → res.2 x = some y := by
  induction comp using OracleComp.inductionOn generalizing cache res with
  | pure value =>
    rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at reached
    subst res; intro x y h; exact h
  | query_bind query next ih =>
    rcases query with coins | pub
    · rw [compression_run_private, mem_support_bind_iff] at reached
      obtain ⟨a, _, htail⟩ := reached
      exact ih a cache res htail
    · rcases pub with input | permQ
      · rw [compression_run_compress] at reached
        cases hcached : cache input with
        | some ans =>
          rw [hcached] at reached; dsimp only at reached
          exact ih ans cache res reached
        | none =>
          rw [hcached] at reached; dsimp only at reached
          rw [mem_support_bind_iff] at reached
          obtain ⟨ans, _, htail⟩ := reached
          intro x y hxy
          have hne : x ≠ input := fun h => by rw [h, hcached] at hxy; cases hxy
          exact ih ans (cache.cacheQuery input ans) res htail x y
            (by rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hxy)
      · rcases permQ with input | input
        · rw [compression_run_permute] at reached
          exact ih (perm input) cache res reached
        · rw [compression_run_inverse] at reached
          exact ih (perm.symm input) cache res reached

/-- Every key newly added to the cache during `Hiding.counted comp` is covered by a Finset
of size at most the counted call count `res.1.2`. -/
theorem compression_cache_new_covered (perm : Perm) {α : Type}
    (comp : OracleComp World α) (cache : CompressionCache)
    (res : (α × Nat) × CompressionCache)
    (reached : res ∈ support (compressionRun perm (Hiding.counted comp) cache)) :
    ∃ newKeys : Finset (BitVec 512), newKeys.card ≤ res.1.2 ∧
      ∀ x, cache x = none → res.2 x ≠ none → x ∈ newKeys := by
  classical
  induction comp using OracleComp.inductionOn generalizing cache res with
  | pure value =>
    rw [counted_pure_eq, compression_run_pure, support_pure, Set.mem_singleton_iff] at reached
    subst res
    exact ⟨∅, by simp, fun x h1 h2 => absurd h1 h2⟩
  | query_bind query next ih =>
    rw [counted_query_bind_eq] at reached
    rcases query with coins | pub
    · rw [compression_run_private, mem_support_bind_iff] at reached
      obtain ⟨a, _, htail⟩ := reached
      rw [compression_run_map_h, support_map] at htail
      obtain ⟨r, hr, rfl⟩ := htail
      obtain ⟨ks, hcard, hcov⟩ := ih a cache r hr
      exact ⟨ks, by simpa [Oracle.callCost] using hcard, hcov⟩
    · rcases pub with input | permQ
      · rw [compression_run_compress] at reached
        cases hcached : cache input with
        | some ans =>
          rw [hcached] at reached; dsimp only at reached
          rw [compression_run_map_h, support_map] at reached
          obtain ⟨r, hr, rfl⟩ := reached
          obtain ⟨ks, hcard, hcov⟩ := ih ans cache r hr
          exact ⟨ks, by dsimp only; change ks.card ≤ 1 + r.1.2; omega, hcov⟩
        | none =>
          rw [hcached] at reached; dsimp only at reached
          rw [mem_support_bind_iff] at reached
          obtain ⟨ans, _, htail⟩ := reached
          rw [compression_run_map_h, support_map] at htail
          obtain ⟨r, hr, rfl⟩ := htail
          obtain ⟨ks, hcard, hcov⟩ := ih ans (cache.cacheQuery input ans) r hr
          refine ⟨insert input ks, ?_, ?_⟩
          · have hins : (insert (input : BitVec 512) ks).card ≤ ks.card + 1 := Finset.card_insert_le _ _
            have hcost : Oracle.callCost (.inr (.inl input)) = 1 := rfl
            dsimp only; rw [hcost]; omega
          · intro x hx0 hx1
            by_cases same : x = input
            · exact same ▸ Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hcov x
                (by rw [QueryCache.cacheQuery_of_ne _ _ same]; exact hx0) hx1)
      · rcases permQ with input | input
        · rw [compression_run_permute, compression_run_map_h, support_map] at reached
          obtain ⟨r, hr, rfl⟩ := reached
          obtain ⟨ks, hcard, hcov⟩ := ih (perm input) cache r hr
          exact ⟨ks, by simp only [Oracle.callCost]; omega, hcov⟩
        · rw [compression_run_inverse, compression_run_map_h, support_map] at reached
          obtain ⟨r, hr, rfl⟩ := reached
          obtain ⟨ks, hcard, hcov⟩ := ih (perm.symm input) cache r hr
          exact ⟨ks, by simp only [Oracle.callCost]; omega, hcov⟩

/-- Generalized lazy-eager equivalence carrying an arbitrary post-computation `post` that may
inspect the completed `Compression` table. -/
theorem compression_sampling_post (perm : Perm) {α β : Type}
    (comp : OracleComp World α) (cache : CompressionCache)
    (post : α → Compression → ProbComp β) :
    𝒟[do let table ← $ᵗ Compression
         let a ← fixedOracleRun ⟨tableExtending cache table, perm⟩ comp
         post a (tableExtending cache table)] =
    𝒟[do let (a, cache') ← compressionRun perm comp cache
         let table ← $ᵗ Compression
         post a (tableExtending cache' table)] := by
  classical
  induction comp using OracleComp.inductionOn generalizing cache with
  | pure value =>
    simp only [fixed_oracle_run_pure, pure_bind, compression_run_pure]
  | query_bind query next ih =>
    rcases query with coins | pub
    · simp only [fixed_oracle_run_private, compression_run_private, bind_assoc]
      trans 𝒟[do let a ← (liftM (unifSpec.query coins) : ProbComp _)
                 let table ← $ᵗ Compression
                 let v ← fixedOracleRun ⟨tableExtending cache table, perm⟩ (next a)
                 post v (tableExtending cache table)]
      · exact (distribution_bind_comm (liftM (unifSpec.query coins) : ProbComp _)
          ($ᵗ Compression) _).symm
      · exact _root_.evalDist_bind_congr _ _ _ fun a => ih a cache
    · simp only [fixed_oracle_run_public]
      rcases pub with input | permQ
      · rw [compression_run_compress]
        cases cached : cache input with
        | some ans =>
          dsimp only
          have hrep : ∀ table : Compression,
              Oracle.answer (m := Id) ⟨tableExtending cache table, perm⟩ (.inl input) = ans := by
            intro table; change (cache input).getD (table input) = ans; rw [cached]; rfl
          simp_rw [hrep]
          exact ih ans cache
        | none =>
          dsimp only
          simp only [bind_assoc]
          let cont : Compression → ProbComp β := fun table => do
            let v ← fixedOracleRun ⟨tableExtending cache table, perm⟩
              (next (tableExtending cache table input))
            post v (tableExtending cache table)
          trans 𝒟[do let ans ← $ᵗ Digest
                     let table ← $ᵗ Compression
                     cont (Function.update table input ans)]
          · exact (compression_table_update_bind input cont).symm
          · apply _root_.evalDist_bind_congr; intro ans
            have hupd : ∀ table : Compression,
                cont (Function.update table input ans) =
                (do let v ← fixedOracleRun ⟨tableExtending (cache.cacheQuery input ans) table, perm⟩ (next ans)
                    post v (tableExtending (cache.cacheQuery input ans) table)) := by
              intro table
              have h1 := tableExtending_update_of_none cache table cached ans
              have h2 := tableExtending_cacheQuery cache table input ans
              have h3 : tableExtending cache (Function.update table input ans) input = ans := by
                change (cache input).getD (Function.update table input ans input) = ans
                rw [cached, Option.getD_none]
                exact Function.update_self input (ans : BitVec COMPRESSION_OUTPUT_LENGTH) table
              simp only [cont, h3, ← h1, h2]
            simp_rw [hupd]
            exact ih ans (cache.cacheQuery input ans)
      · rcases permQ with input | input
        · rw [compression_run_permute]; exact ih (perm input) cache
        · rw [compression_run_inverse]; exact ih (perm.symm input) cache

/-- Helper: stepping a single deterministic compression query `x` inside `hFlaggedRun`
absorbs `marked (.inr (.inl x)) = true` into the disjunction `bad`. -/
private theorem prEvent_flagged_step_compress {α : Type} (C : Compression) (perm : Perm)
    (marked : World.Domain → Bool) (x : BitVec COMPRESSION_INPUT_LENGTH)
    (next : World.Range (.inr (.inl x)) → OracleComp World α) (bad : Prop) :
    let step : OracleComp World α :=
      (liftM (World.query (.inr (.inl x))) : OracleComp World _) >>= next
    Pr{let r ← hFlaggedRun ⟨C, perm⟩ marked step}[bad ∨ r.2.2 = true] =
    Pr{let r ← hFlaggedRun ⟨C, perm⟩ marked (next (C x))}[
      (bad ∨ marked (.inr (.inl x)) = true) ∨ r.2.2 = true] := by
  intro step
  cases hmk : marked (.inr (.inl x)) with
  | true =>
    have hlhs : Pr{let r ← hFlaggedRun ⟨C, perm⟩ marked step}[bad ∨ r.2.2 = true] = 1 := by
      apply prob_eq_one_of_forall_mem_support
      intro r hr
      right
      change r ∈ support ((simulateQ (hFlaggedHandler ⟨C, perm⟩ marked)
        ((liftM (World.query (.inr (.inl x))) : OracleComp World _) >>= next)).run ((), false)) at hr
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨⟨a, st'⟩, hstep, htail⟩ := hr
      have hst' : st'.2 = true := by
        simpa [hmk] using hFlagged_step_support ⟨C, perm⟩ marked (.inr (.inl x)) ((), false) (a, st') hstep
      exact hFlagged_stay_true ⟨C, perm⟩ marked (next a) st' r hst' htail
    have hrhs : Pr{let r ← hFlaggedRun ⟨C, perm⟩ marked (next (C x))}[(bad ∨ true = true) ∨ r.2.2 = true] = 1 :=
      prob_eq_one_of_forall_mem_support _ _ fun _ _ => Or.inl (Or.inr rfl)
    rw [hlhs, hrhs]
  | false =>
    have hrun : hFlaggedRun ⟨C, perm⟩ marked step =
        hFlaggedRun ⟨C, perm⟩ marked (next (C x)) := by
      unfold hFlaggedRun step
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, hFlaggedHandler_run', hmk, Bool.or_false]
      have hw : (⟨C, perm⟩ : Oracle).world (.inr (.inl x)) = pure (C x) := rfl
      rw [hw, pure_bind, pure_bind]
    rw [hrun]
    exact prEvent_congr_of_support _ _ _ fun r _ => by simp

/-- Lift `hFlaggedRun` hit + `bad` event to lazy `compressionRun` of `Hiding.counted comp`. -/
theorem compression_sampling_flagged_counted_le (perm : Perm) {α : Type}
    (comp : OracleComp World α) (cache : CompressionCache)
    (marked : Compression → World.Domain → Bool)
    (hcoins : ∀ C c, marked C (.inl c) = false)
    (hperm : ∀ C p, marked C (.inr (.inr p)) = false)
    (bad : Compression → Prop) :
    Pr{let table ← $ᵗ Compression
       let r ← hFlaggedRun ⟨tableExtending cache table, perm⟩ (marked (tableExtending cache table)) comp}[
      bad (tableExtending cache table) ∨ r.2.2 = true] ≤
    Pr{let p ← compressionRun perm (Hiding.counted comp) cache
       let table ← $ᵗ Compression}[
      bad (tableExtending p.2 table) ∨
        ∃ x, p.2 x ≠ none ∧ marked (tableExtending p.2 table) (.inr (.inl x)) = true] := by
  classical
  induction comp using OracleComp.inductionOn generalizing cache bad with
  | pure value =>
    simp only [hFlaggedRun, simulateQ_pure, StateT.run_pure, map_pure, pure_bind,
      counted_pure_eq, compression_run_pure]
    rw [bind_pure_eq_map]
    apply prEvent_do_mono
    intro table _ h
    rcases h with hb | hfalse
    · exact Or.inl hb
    · cases hfalse
  | query_bind query next ih =>
    rw [counted_query_bind_eq]
    rcases query with coins | pub
    · have hstep_l : ∀ table : Compression,
          hFlaggedRun ⟨tableExtending cache table, perm⟩ (marked (tableExtending cache table))
            ((liftM (World.query (.inl coins)) : OracleComp World _) >>= next) =
          (liftM (unifSpec.query coins) : ProbComp _) >>= fun a =>
            hFlaggedRun ⟨tableExtending cache table, perm⟩ (marked (tableExtending cache table)) (next a) := by
        intro table
        unfold hFlaggedRun
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, StateT.run_bind, hFlaggedHandler_run', hcoins, Bool.or_false]
        have hw : (⟨tableExtending cache table, perm⟩ : Oracle).world (.inl coins) =
            (liftM (unifSpec.query coins) : ProbComp _) := rfl
        rw [hw, bind_assoc]
        apply bind_congr; intro a
        rw [pure_bind]
      simp_rw [hstep_l]
      rw [compression_run_private]
      have hcomm :
          Pr{let table ← $ᵗ Compression
             let r ← ((liftM (unifSpec.query coins) : ProbComp _) >>= fun a =>
               hFlaggedRun ⟨tableExtending cache table, perm⟩ (marked (tableExtending cache table)) (next a))}[
            bad (tableExtending cache table) ∨ r.2.2 = true] =
          Pr{let a ← (liftM (unifSpec.query coins) : ProbComp _)
             let table ← $ᵗ Compression
             let r ← hFlaggedRun ⟨tableExtending cache table, perm⟩ (marked (tableExtending cache table)) (next a)}[
            bad (tableExtending cache table) ∨ r.2.2 = true] := by
        have h := (distribution_bind_comm (liftM (unifSpec.query coins) : ProbComp _) ($ᵗ Compression)
          (fun a table => (fun r : α × Unit × Bool => bad (tableExtending cache table) ∨ r.2.2 = true) <$>
            hFlaggedRun ⟨tableExtending cache table, perm⟩ (marked (tableExtending cache table)) (next a))).symm
        have hpr := (EvalDistEq.of_evalDist_eq h).prEvent_eq id
        simpa only [id_map, map_bind] using hpr
      rw [hcomm]
      simp only [bind_assoc, compression_run_map_h, bind_map_left]
      apply prEvent_bind_congr_le; intro a _
      exact ih a cache bad
    · rcases pub with input | permQ
      · rw [compression_run_compress]
        cases hcached : cache input with
        | some ans =>
          dsimp only
          rw [compression_run_map_h, bind_map_left]
          have hstep :
              Pr{let table ← $ᵗ Compression
                 let r ← hFlaggedRun ⟨tableExtending cache table, perm⟩ (marked (tableExtending cache table))
                   ((liftM (World.query (.inr (.inl input))) : OracleComp World _) >>= next)}[
                bad (tableExtending cache table) ∨ r.2.2 = true] =
              Pr{let table ← $ᵗ Compression
                 let r ← hFlaggedRun ⟨tableExtending cache table, perm⟩ (marked (tableExtending cache table)) (next ans)}[
                (bad (tableExtending cache table) ∨ marked (tableExtending cache table) (.inr (.inl input)) = true) ∨ r.2.2 = true] := by
            apply prEvent_bind_congr_eq; intro table _
            have hval : tableExtending cache table input = ans :=
              tableExtending_of_some cache table input ans hcached
            simpa only [hval] using
              prEvent_flagged_step_compress (tableExtending cache table) perm
                (marked (tableExtending cache table)) input next (bad (tableExtending cache table))
          refine hstep.le.trans ((ih ans cache (fun C => bad C ∨ marked C (.inr (.inl input)) = true)).trans ?_)
          apply prEvent_bind_congr_le; intro res hres
          apply prEvent_do_mono; intro table _ h
          rcases h with (hb | hmk) | hex
          · exact Or.inl hb
          · refine Or.inr ⟨input, ?_, hmk⟩
            exact ne_none_of_eq_some (compression_cache_mono perm _ cache res hres input ans hcached)
          · exact Or.inr hex
        | none =>
          dsimp only
          have hupd_step :
              Pr{let table ← $ᵗ Compression
                 let r ← hFlaggedRun ⟨tableExtending cache table, perm⟩ (marked (tableExtending cache table))
                   ((liftM (World.query (.inr (.inl input))) : OracleComp World _) >>= next)}[
                bad (tableExtending cache table) ∨ r.2.2 = true] =
              Pr{let ans ← $ᵗ (CompressionSpec.Range input)
                 let table ← $ᵗ Compression
                 let r ← hFlaggedRun ⟨tableExtending (cache.cacheQuery input ans) table, perm⟩
                   (marked (tableExtending (cache.cacheQuery input ans) table)) (next ans)}[
                (bad (tableExtending (cache.cacheQuery input ans) table) ∨
                 marked (tableExtending (cache.cacheQuery input ans) table) (.inr (.inl input)) = true) ∨ r.2.2 = true] := by
            have h1 := (EvalDistEq.of_evalDist_eq (compression_table_update_bind input
              (fun table => (fun r : α × Unit × Bool => bad (tableExtending cache table) ∨ r.2.2 = true) <$>
                hFlaggedRun ⟨tableExtending cache table, perm⟩ (marked (tableExtending cache table))
                  ((liftM (World.query (.inr (.inl input))) : OracleComp World _) >>= next)))).prEvent_eq id
            simp only [id_map] at h1
            rw [← h1]
            apply prEvent_bind_congr_eq; intro ans _
            apply prEvent_bind_congr_eq; intro table _
            have hte : tableExtending cache (Function.update table input ans) =
                tableExtending (cache.cacheQuery input ans) table := by
              rw [← tableExtending_update_of_none cache table hcached ans, tableExtending_cacheQuery]
            have hval : tableExtending (cache.cacheQuery input ans) table input = ans :=
              tableExtending_of_some _ table input ans (QueryCache.cacheQuery_self cache input ans)
            rw [hte]
            simpa only [hval] using
              prEvent_flagged_step_compress (tableExtending (cache.cacheQuery input ans) table) perm
                (marked (tableExtending (cache.cacheQuery input ans) table)) input next
                (bad (tableExtending (cache.cacheQuery input ans) table))
          rw [hupd_step]
          simp only [bind_assoc, compression_run_map_h, bind_map_left]
          apply prEvent_bind_congr_le; intro ans _
          refine (ih ans (cache.cacheQuery input ans) (fun C => bad C ∨ marked C (.inr (.inl input)) = true)).trans ?_
          apply prEvent_bind_congr_le; intro res hres
          apply prEvent_do_mono; intro table _ h
          rcases h with (hb | hmk) | hex
          · exact Or.inl hb
          · refine Or.inr ⟨input, ?_, hmk⟩
            exact ne_none_of_eq_some (compression_cache_mono perm _ (cache.cacheQuery input ans) res hres input ans
              (QueryCache.cacheQuery_self cache input ans))
          · exact Or.inr hex
      · rcases permQ with input | input
        · have hstep_l : ∀ table : Compression,
              hFlaggedRun ⟨tableExtending cache table, perm⟩ (marked (tableExtending cache table))
                ((liftM (World.query (.inr (.inr (.inl input)))) : OracleComp World _) >>= next) =
              hFlaggedRun ⟨tableExtending cache table, perm⟩ (marked (tableExtending cache table)) (next (perm input)) := by
            intro table
            unfold hFlaggedRun
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
              id_map, StateT.run_bind, hFlaggedHandler_run', hperm, Bool.or_false]
            have hw : (⟨tableExtending cache table, perm⟩ : Oracle).world (.inr (.inr (.inl input))) =
                pure (perm input) := rfl
            rw [hw, pure_bind, pure_bind]
          simp_rw [hstep_l]
          rw [compression_run_permute, compression_run_map_h, bind_map_left]
          exact ih (perm input) cache bad
        · have hstep_l : ∀ table : Compression,
              hFlaggedRun ⟨tableExtending cache table, perm⟩ (marked (tableExtending cache table))
                ((liftM (World.query (.inr (.inr (.inr input)))) : OracleComp World _) >>= next) =
              hFlaggedRun ⟨tableExtending cache table, perm⟩ (marked (tableExtending cache table)) (next (perm.symm input)) := by
            intro table
            unfold hFlaggedRun
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
              id_map, StateT.run_bind, hFlaggedHandler_run', hperm, Bool.or_false]
            have hw : (⟨tableExtending cache table, perm⟩ : Oracle).world (.inr (.inr (.inr input))) =
                pure (perm.symm input) := rfl
            rw [hw, pure_bind, pure_bind]
          simp_rw [hstep_l]
          rw [compression_run_inverse, compression_run_map_h, bind_map_left]
          exact ih (perm.symm input) cache bad

/-! ### Part 2: Ideal 9-Step Tree, Single-Pass `buildTreeQ` & Open-Leaf Key Invariant -/

/-- Ideal leaf function overriding hidden leaves' final tag-`0x27` output with `y8`. -/
def idealLeafFn9 (C : Compression) (perm : Perm) (m₀ : Message) (sOpen : Index → Salt)
    (positions : Positions) (y8 : Index → Digest) (u : Nat) : Digest :=
  if h : u < LENGTH then
    if (⟨u, h⟩ : Index) ∈ positions then
      leafDigest C perm (sOpen ⟨u, h⟩) ⟨u, h⟩ (m₀ ⟨u, h⟩)
    else
      reduce21 (y8 ⟨u, h⟩)
  else 0

def specOpenFromTree (binTree capTree : Nat → Nat → Digest) (sOpen : Index → Salt)
    (positions : Positions) : Proof :=
  let sorted := positions.sort (· ≤ ·)
  let active0 := sorted.map Fin.val
  let saltList := sorted.map sOpen
  let (lowSibs, capSibs) := collectSiblings binTree capTree active0
  specEncodeProof (mLow0 active0) (mLow5 active0) saltList lowSibs capSibs

def specRootIdeal9 (C : Compression) (perm : Perm) (m₀ : Message) (sOpen : Index → Salt)
    (positions : Positions) (y8 : Index → Digest) : Commitment :=
  cap4Node perm (treeNode C (idealLeafFn9 C perm m₀ sOpen positions y8) CAP_START) 4 0

def specOpenIdeal9 (C : Compression) (perm : Perm) (m₀ : Message) (sOpen : Index → Salt)
    (positions : Positions) (y8 : Index → Digest) : Proof :=
  let binTree := treeNode C (idealLeafFn9 C perm m₀ sOpen positions y8)
  let capTree := cap4Node perm (binTree CAP_START)
  specOpenFromTree binTree capTree sOpen positions

def idealLeafQ9 (m₀ : Message) (sOpen : Index → Salt) (positions : Positions)
    (y8 : Index → Digest) (u : Nat) : OracleComp World Digest :=
  if h : u < LENGTH then
    if (⟨u, h⟩ : Index) ∈ positions then
      leafDigestQ (sOpen ⟨u, h⟩) ⟨u, h⟩ (m₀ ⟨u, h⟩)
    else
      pure (reduce21 (y8 ⟨u, h⟩))
  else pure 0

private def maybeParentQ (h : Nat) (L R : Digest) : OracleComp World Digest :=
  if h ≤ CAP_START then parentDigestQ h L R else pure 0

/-- Single-pass binary-tree evaluator visiting each node up to `CAP_START` once (`≤ 17 * 2^h - 6` queries). -/
def buildTreeQ (leafQ : Nat → OracleComp World Digest) : Nat → Nat → OracleComp World (Nat → Nat → Digest)
  | 0, u => do
      let d ← leafQ u
      pure (fun _ _ => d)
  | h + 1, u => do
      let tL ← buildTreeQ leafQ h (2 * u)
      let tR ← buildTreeQ leafQ h (2 * u + 1)
      let d ← maybeParentQ (h + 1) (tL h (2 * u)) (tR h (2 * u + 1))
      pure (fun h' u' =>
        if h' = h + 1 then d
        else if u' < (2 * u + 1) * 2 ^ (h - h') then tL h' u' else tR h' u')

private theorem fixed_buildTreeQ (oracle : Oracle)
    (leafQ : Nat → OracleComp World Digest) (leafFn : Nat → Digest)
    (hleaf : ∀ u, fixedOracleRun oracle (leafQ u) = pure (leafFn u)) (h u : Nat) :
    ∃ T : Nat → Nat → Digest,
      fixedOracleRun oracle (buildTreeQ leafQ h u) = pure T ∧
      ∀ h' ≤ h, h' ≤ CAP_START → ∀ u', u * 2 ^ (h - h') ≤ u' → u' < (u + 1) * 2 ^ (h - h') →
        T h' u' = treeNode oracle.compression leafFn h' u' := by
  induction h generalizing u with
  | zero =>
    refine ⟨fun _ _ => leafFn u, ?_, ?_⟩
    · unfold buildTreeQ
      rw [fixed_oracle_run_bind_h, hleaf u, pure_bind, fixed_oracle_run_pure]
    · intro h' hh' _ u' hlo hhi
      have hh0 : h' = 0 := by omega
      have hu' : u' = u := by simp [hh0] at hlo hhi; omega
      subst hh0; subst hu'
      rfl
  | succ h ih =>
    obtain ⟨tL, htL, hspecL⟩ := ih (2 * u)
    obtain ⟨tR, htR, hspecR⟩ := ih (2 * u + 1)
    let d := if h + 1 ≤ CAP_START then
      parentDigest oracle.compression (h + 1) (tL h (2 * u)) (tR h (2 * u + 1)) else 0
    refine ⟨fun h' u' => if h' = h + 1 then d else if u' < (2 * u + 1) * 2 ^ (h - h') then tL h' u' else tR h' u', ?_, ?_⟩
    · unfold buildTreeQ
      rw [fixed_oracle_run_bind_h, htL, pure_bind, fixed_oracle_run_bind_h, htR, pure_bind,
        fixed_oracle_run_bind_h]
      unfold maybeParentQ
      by_cases hcap : h + 1 ≤ CAP_START
      · simp only [hcap, ↓reduceIte, fixed_parentDigestQ, pure_bind, fixed_oracle_run_pure, d]
      · simp only [hcap, ↓reduceIte, fixed_oracle_run_pure, pure_bind, d]
    · intro h' hh' hcap' u' hlo hhi
      by_cases heq : h' = h + 1
      · subst heq
        simp only [Nat.sub_self, pow_zero, mul_one] at hlo hhi
        have hu' : u' = u := by omega
        subst u'
        simp only [↓reduceIte, d, hcap', treeNode]
        have hL0 := hspecL h (le_refl _) (by omega) (2 * u) (by simp) (by simp)
        have hR0 := hspecR h (le_refl _) (by omega) (2 * u + 1) (by simp) (by simp)
        rw [hL0, hR0]
      · have hle : h' ≤ h := by omega
        have hpow : 2 ^ (h + 1 - h') = 2 * 2 ^ (h - h') := by
          rw [show h + 1 - h' = (h - h') + 1 by omega, pow_succ, Nat.mul_comm]
        rw [hpow] at hlo hhi
        simp only [heq, ↓reduceIte]
        split_ifs with hlt
        · exact hspecL h' hle hcap' u' (by nlinarith) hlt
        · exact hspecR h' hle hcap' u' (by omega) (by nlinarith)

private theorem cap4Node_congr_lt (perm : Perm) (f g : Nat → Digest)
    (hfg : ∀ u < 2 ^ (DEPTH - CAP_START), f u = g u) :
    ∀ l ≤ 4, ∀ u < 2 ^ (8 - 2 * l), cap4Node perm f l u = cap4Node perm g l u := by
  intro l
  induction l with
  | zero =>
    intro _ u hu
    exact hfg u (by simpa [DEPTH, CAP_START, LOG_LENGTH] using hu)
  | succ l ih =>
    intro hl u hu
    unfold cap4Node
    have hlt : ∀ j < 4, 4 * u + j < 2 ^ (8 - 2 * l) := fun j hj => by
      have hpow : 2 ^ (8 - 2 * l) = 4 * 2 ^ (8 - 2 * (l + 1)) := by
        rw [show 8 - 2 * l = (8 - 2 * (l + 1)) + 2 by omega, pow_add]; ring
      omega
    rw [ih (by omega) (4 * u) (hlt 0 (by decide)),
        ih (by omega) (4 * u + 1) (hlt 1 (by decide)),
        ih (by omega) (4 * u + 2) (hlt 2 (by decide)),
        ih (by omega) (4 * u + 3) (hlt 3 (by decide))]

private theorem nat_xor_one_lt_of_even_bound {v B : Nat} (hv : v < B) (heven : 2 ∣ B) :
    v ^^^ 1 < B := by
  obtain ⟨m, rfl⟩ := heven
  have hxor : v ^^^ 1 = if v % 2 = 0 then v + 1 else v - 1 := by
    by_cases h0 : v % 2 = 0
    · simp only [h0, ↓reduceIte]
      have hv2 : v = 2 * (v / 2) := by omega
      conv_lhs => rw [hv2]
      have h : (2 * (v / 2)) ^^^ 1 = 2 * (v / 2) + 1 := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp [Nat.testBit_xor]
        | succ j =>
          rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          simp [show 1 / 2 = 0 by decide, show (2 * (v / 2) + 1) / 2 = v / 2 by omega,
            show 2 * (v / 2) / 2 = v / 2 by omega]
      omega
    · simp only [h0, ↓reduceIte]
      have hv2 : v = 2 * (v / 2) + 1 := by omega
      conv_lhs => rw [hv2]
      have h : (2 * (v / 2) + 1) ^^^ 1 = 2 * (v / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp [Nat.testBit_xor]
        | succ j =>
          rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          simp [show 1 / 2 = 0 by decide, show (2 * (v / 2) + 1) / 2 = v / 2 by omega,
            show 2 * (v / 2) / 2 = v / 2 by omega]
      omega
  rw [hxor]; split_ifs <;> omega

private theorem octopusStep_sibs_lt {active : List Nat} {B : Nat} (heven : 2 ∣ B)
    (hlt : ∀ u ∈ active, u < B) : ∀ u ∈ (octopusStep active).2, u < B := by
  induction active using octopusStep.induct with
  | case1 => intro _ h; simp [octopusStep] at h
  | case2 u =>
    intro x hx; simp [octopusStep] at hx; subst hx
    exact nat_xor_one_lt_of_even_bound (hlt u (by simp)) heven
  | case3 u v rest hpair ih =>
    intro x hx; simp only [octopusStep, hpair, and_self, ↓reduceIte] at hx
    exact ih (fun y hy => hlt y (by simp [hy])) x hx
  | case4 u v rest hnp ih =>
    intro x hx; simp only [octopusStep, hnp, ↓reduceIte, List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact nat_xor_one_lt_of_even_bound (hlt u (by simp)) heven
    · exact ih (fun y hy => hlt y (by simp [hy])) x hrest

private theorem sibsAt_lt_pow (active0 : List Nat) (h0 : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (h : Nat) (hh : h < DEPTH) : ∀ u ∈ sibsAt active0 h, u < 2 ^ (DEPTH - h) := by
  apply octopusStep_sibs_lt (dvd_pow_self 2 (by omega))
  exact activeAt_lt h0 h (le_of_lt hh)

private theorem slot4Consume_sib_eq (c : Nat) (l : List Nat) :
    ∀ x ∈ (slot4Consume c l).1, x = c := by
  cases l with
  | nil => simp [slot4Consume]
  | cons a t => unfold slot4Consume; dsimp only; split_ifs <;> simp

private theorem octopus4Step_sibs_lt {active : List Nat} {B : Nat} (h4 : 4 ∣ B)
    (hlt : ∀ u ∈ active, u < B) : ∀ u ∈ (octopus4Step active).2, u < B := by
  induction active using octopus4Step.induct with
  | case1 => intro _ h; simp [octopus4Step] at h
  | case2 u rest g sp ih =>
    dsimp only [g, sp] at ih
    intro x hx
    rw [octopus4Step] at hx
    simp only [List.mem_append] at hx
    rcases hx with h1 | h2
    · unfold group4Split at h1
      simp only [List.mem_append] at h1
      have hu : u < B := hlt u (by simp)
      obtain ⟨m, rfl⟩ := h4
      rcases h1 with ((h0 | h1') | h2') | h3'
      · have := slot4Consume_sib_eq _ _ x h0; omega
      · have := slot4Consume_sib_eq _ _ x h1'; omega
      · have := slot4Consume_sib_eq _ _ x h2'; omega
      · have := slot4Consume_sib_eq _ _ x h3'; omega
    · exact ih (fun y hy => hlt y ((group4Split_sublist _ _).subset hy)) x h2

private theorem sibs4At_lt_pow (active0 : List Nat) (h0 : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (l : Nat) (hl : l < 4) : ∀ u ∈ sibs4At active0 l, u < 2 ^ (8 - 2 * l) := by
  have h4 : 4 ∣ 2 ^ (8 - 2 * l) := by
    rw [show 8 - 2 * l = (6 - 2 * l) + 2 by omega, pow_add]
    exact dvd_mul_left 4 _
  exact octopus4Step_sibs_lt h4 (active4At_lt h0 l (by omega))

private theorem collectSiblings_congr_lt (f1 g1 f2 g2 : Nat → Nat → Digest) (active0 : List Nat)
    (h0 : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (h1 : ∀ h < CAP_START, ∀ u < 2 ^ (DEPTH - h), f1 h u = g1 h u)
    (h2 : ∀ l < 4, ∀ u < 2 ^ (8 - 2 * l), f2 l u = g2 l u) :
    collectSiblings f1 f2 active0 = collectSiblings g1 g2 active0 := by
  unfold collectSiblings
  apply Prod.ext <;> dsimp only
  · congr 1
    · apply List.flatMap_congr; intro h hh
      have hlt : h < CAP_START := List.mem_range.mp hh
      have hhD : h < DEPTH := by unfold CAP_START at hlt; unfold DEPTH LOG_LENGTH; omega
      apply List.map_congr_left; intro u hu
      exact h1 h hlt u (sibsAt_lt_pow active0 h0 h hhD u hu)
    · apply List.map_congr_left; intro u hu
      exact h2 0 (by decide) u (sibs4At_lt_pow active0 h0 0 (by decide) u hu)
  · apply List.flatMap_congr; intro d hd
    have hlt : d < 3 := List.mem_range.mp hd
    apply List.map_congr_left; intro u hu
    exact h2 (1 + d) (by omega) u (sibs4At_lt_pow active0 h0 (1 + d) (by omega) u hu)

private theorem qb_compQ (x : BitVec 512) : PublicQueryBound (compQ x) 1 := by
  change 1 ≤ 1 ∧ ∀ _, True; exact ⟨le_refl _, fun _ => trivial⟩

private theorem qb_permQ (x : PermState) : PublicQueryBound (permQ x) 1 := by
  change 1 ≤ 1 ∧ ∀ _, True; exact ⟨le_refl _, fun _ => trivial⟩

private theorem qb_compQ_bind (x : BitVec 512) {α : Type}
    (k : Digest → OracleComp World α) (b : Nat) (hk : ∀ d, PublicQueryBound (k d) b) :
    PublicQueryBound (compQ x >>= k) (b + 1) :=
  (public_query_bound_bind (qb_compQ x) hk).mono (by omega)

private theorem qb_permQ_bind (x : PermState) {α : Type}
    (k : PermState → OracleComp World α) (b : Nat) (hk : ∀ s, PublicQueryBound (k s) b) :
    PublicQueryBound (permQ x >>= k) (b + 1) :=
  (public_query_bound_bind (qb_permQ x) hk).mono (by omega)

private theorem qb_leafEHashQ (e : Entry) : PublicQueryBound (leafEHashQ e) 2 := by
  unfold leafEHashQ
  apply qb_permQ_bind _ _ 1; intro _
  apply qb_permQ_bind _ _ 0; intro _
  trivial

private theorem qb_harden4Q (y0 : Digest) (tb : Nat) : PublicQueryBound (harden4Q y0 tb) 4 := by
  unfold harden4Q
  apply qb_compQ_bind _ _ 3; intro _
  apply qb_compQ_bind _ _ 2; intro _
  apply qb_compQ_bind _ _ 1; intro _
  apply qb_compQ_bind _ _ 0; intro _
  trivial

private theorem qb_harden5Q (y0 : Digest) (tb : Nat) : PublicQueryBound (harden5Q y0 tb) 5 := by
  unfold harden5Q
  apply qb_compQ_bind _ _ 4; intro _
  apply qb_compQ_bind _ _ 3; intro _
  apply qb_compQ_bind _ _ 2; intro _
  apply qb_compQ_bind _ _ 1; intro _
  apply qb_compQ_bind _ _ 0; intro _
  trivial

private theorem qb_harden8Q (y0 : Digest) (tb : Nat) : PublicQueryBound (harden8Q y0 tb) 8 := by
  unfold harden8Q
  apply qb_compQ_bind _ _ 7; intro _
  apply qb_compQ_bind _ _ 6; intro _
  apply qb_compQ_bind _ _ 5; intro _
  apply qb_compQ_bind _ _ 4; intro _
  apply qb_compQ_bind _ _ 3; intro _
  apply qb_compQ_bind _ _ 2; intro _
  apply qb_compQ_bind _ _ 1; intro _
  apply qb_compQ_bind _ _ 0; intro _
  trivial

private theorem qb_leafDigestQ (s : Salt) (idx : Index) (e : Entry) :
    PublicQueryBound (leafDigestQ s idx e) 11 := by
  unfold leafDigestQ leafDigestWithEH
  refine (public_query_bound_bind (public_query_bound_bind (qb_leafEHashQ e) fun _ =>
    qb_compQ_bind _ _ 8 fun _ =>
      public_query_bound_bind (qb_harden8Q _ _) fun _ =>
        (show PublicQueryBound (pure _ : OracleComp World _) 0 from trivial)) fun _ =>
    (show PublicQueryBound (pure _ : OracleComp World _) 0 from trivial)).mono (by omega)

private theorem qb_parentDigestQ (parentH : Nat) (L R : Digest) :
    PublicQueryBound (parentDigestQ parentH L R) 6 := by
  unfold parentDigestQ
  apply qb_compQ_bind _ _ 5; intro _
  split_ifs
  · exact (qb_harden4Q _ _).mono (by decide)
  · exact qb_harden5Q _ _

private theorem qb_buildTreeQ (m₀ : Message) (sOpen : Index → Salt) (positions : Positions)
    (y8 : Index → Digest) (h u : Nat) :
    PublicQueryBound (buildTreeQ (idealLeafQ9 m₀ sOpen positions y8) h u) (17 * 2 ^ h - 6) := by
  induction h generalizing u with
  | zero =>
    have h11 : 17 * 2 ^ 0 - 6 = 11 := by decide
    rw [h11]
    unfold buildTreeQ idealLeafQ9
    split_ifs
    · exact (public_query_bound_bind (qb_leafDigestQ _ _ _) fun _ =>
        (show PublicQueryBound (pure _ : OracleComp World _) 0 from trivial)).mono (by decide)
    · exact (public_query_bound_bind (show PublicQueryBound (pure _ : OracleComp World _) 0 from trivial) fun _ =>
        (show PublicQueryBound (pure _ : OracleComp World _) 0 from trivial)).mono (by decide)
    · exact (public_query_bound_bind (show PublicQueryBound (pure _ : OracleComp World _) 0 from trivial) fun _ =>
        (show PublicQueryBound (pure _ : OracleComp World _) 0 from trivial)).mono (by decide)
  | succ h ih =>
    unfold buildTreeQ
    have hpow : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have hsum : (17 * 2 ^ h - 6) + ((17 * 2 ^ h - 6) + (6 + 0)) ≤ 17 * 2 ^ (h + 1) - 6 := by
      rw [pow_succ]; omega
    refine (public_query_bound_bind (ih (2 * u)) fun _ =>
      public_query_bound_bind (ih (2 * u + 1)) fun _ =>
        public_query_bound_bind ?_ fun _ =>
          (show PublicQueryBound (pure _ : OracleComp World _) 0 from trivial)).mono hsum
    unfold maybeParentQ
    split_ifs
    · exact qb_parentDigestQ _ _ _
    · exact (show PublicQueryBound (pure _ : OracleComp World _) 0 from trivial).mono (by decide)

private theorem fixed_idealLeafQ9 (oracle : Oracle) (m₀ : Message) (sOpen : Index → Salt)
    (positions : Positions) (y8 : Index → Digest) (u : Nat) :
    fixedOracleRun oracle (idealLeafQ9 m₀ sOpen positions y8 u) =
      pure (idealLeafFn9 oracle.compression oracle.permutation m₀ sOpen positions y8 u) := by
  unfold idealLeafQ9 idealLeafFn9
  split_ifs
  · exact fixed_leafDigestQ oracle _ _ _
  · exact fixed_oracle_run_pure oracle _
  · exact fixed_oracle_run_pure oracle _

/-! ### Open-Leaf Key Invariant Across `buildTreeQ` -/

def IsLeafTag (x : BitVec 512) : Prop :=
  ∃ k : Fin 9, tagByte x = leafStepTag k

def IsOpenLeafKey (perm : Perm) (cache : CompressionCache) (m₀ : Message) (sOpen : Index → Salt)
    (positions : Positions) (x : BitVec 512) : Prop :=
  ∃ i : Index, i ∈ positions ∧ ∃ k : Fin 9,
    x = leafChainInput perm (tableExtending cache (fun _ => 0)) (sOpen i) i (m₀ i) k.val ∧
    ∀ j : Fin 9, j.val ≤ k.val →
      cache (leafChainInput perm (tableExtending cache (fun _ => 0)) (sOpen i) i (m₀ i) j.val) ≠ none

private theorem leafChainInput_mono_cache (perm : Perm) {c₁ c₂ : CompressionCache}
    (hmono : ∀ x y, c₁ x = some y → c₂ x = some y) (s : Salt) (idx : Index) (e : Entry)
    (k : Nat) (hk : k < 9)
    (hc : ∀ j : Nat, j < k → c₁ (leafChainInput perm (tableExtending c₁ (fun _ => 0)) s idx e j) ≠ none) :
    ∀ t : Compression,
      leafChainInput perm (tableExtending c₂ t) s idx e k =
      leafChainInput perm (tableExtending c₁ (fun _ => 0)) s idx e k := by
  intro t
  induction k with
  | zero => rfl
  | succ j ih =>
    have hprev := ih (by omega) (fun m hm => hc m (by omega))
    have hcj := hc j (by omega)
    cases hget : c₁ (leafChainInput perm (tableExtending c₁ (fun _ => 0)) s idx e j) with
    | none => exact absurd hget hcj
    | some y =>
      have hget2 := hmono _ y hget
      have hval : tableExtending c₂ t (leafChainInput perm (tableExtending c₂ t) s idx e j) =
          tableExtending c₁ (fun _ => 0) (leafChainInput perm (tableExtending c₁ (fun _ => 0)) s idx e j) := by
        rw [hprev, tableExtending_of_some c₂ t _ y hget2,
          tableExtending_of_some c₁ (fun _ => 0) _ y hget]
      conv_lhs => unfold leafChainInput
      conv_rhs => unfold leafChainInput
      rw [hval]

private theorem isOpenLeafKey_mono (perm : Perm) {c₁ c₂ : CompressionCache}
    (hmono : ∀ x y, c₁ x = some y → c₂ x = some y) {m₀ : Message} {sOpen : Index → Salt}
    {positions : Positions} {x : BitVec 512}
    (h : IsOpenLeafKey perm c₁ m₀ sOpen positions x) :
    IsOpenLeafKey perm c₂ m₀ sOpen positions x := by
  obtain ⟨i, hi, k, rfl, hcov⟩ := h
  have heq : ∀ j : Fin 9, j.val ≤ k.val →
      leafChainInput perm (tableExtending c₂ (fun _ => 0)) (sOpen i) i (m₀ i) j.val =
      leafChainInput perm (tableExtending c₁ (fun _ => 0)) (sOpen i) i (m₀ i) j.val := fun j hj =>
    leafChainInput_mono_cache perm hmono _ _ _ j.val j.isLt (fun m hm => hcov ⟨m, by omega⟩ (by dsimp only; omega)) _
  refine ⟨i, hi, k, (heq k (le_refl _)).symm, fun j hj => ?_⟩
  rw [heq j hj]
  cases hget : c₁ (leafChainInput perm (tableExtending c₁ (fun _ => 0)) (sOpen i) i (m₀ i) j.val) with
  | none => exact absurd hget (hcov j hj)
  | some y => exact ne_none_of_eq_some (hmono _ y hget)

private theorem compression_run_permQ (perm : Perm) (x : PermState) (c : CompressionCache) :
    compressionRun perm (permQ x) c = pure (perm x, c) := by
  have h1 : permQ x = ((liftM (World.query (.inr (.inr (.inl x)))) : OracleComp World _) >>=
      fun (d : World.Range (.inr (.inr (.inl x)))) => pure (d : PermState)) := (bind_pure _).symm
  rw [h1, compression_run_permute, compression_run_pure]

private theorem compression_run_leafEHashQ (perm : Perm) (entry : Entry) (c : CompressionCache) :
    compressionRun perm (leafEHashQ entry) c = pure (leafEHash perm entry, c) := by
  unfold leafEHashQ leafEHash
  simp only [compression_run_bind_h, compression_run_permQ, pure_bind, compression_run_pure]

private theorem compQ_support_cache (perm : Perm) (x : BitVec COMPRESSION_INPUT_LENGTH)
    (c₁ : CompressionCache) (res : Digest × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (compQ x) c₁)) :
    res.2 x = some res.1 ∧
    (∀ z y, c₁ z = some y → res.2 z = some y) ∧
    (∀ z, c₁ z = none → res.2 z ≠ none → z = x) := by
  have h1 : compressionRun perm (compQ x) c₁ =
      compressionRun perm ((liftM (World.query (.inr (.inl x))) : OracleComp World _) >>= pure) c₁ := by
    unfold compQ; rw [bind_pure]; rfl
  rw [h1, compression_run_compress] at hmem
  cases hc : c₁ x with
  | some ans =>
    rw [hc] at hmem; dsimp only at hmem
    change res ∈ support (compressionRun perm (pure ans) c₁) at hmem
    rw [compression_run_pure, support_pure] at hmem
    have hEq : res = (ans, c₁) := hmem; subst hEq
    exact ⟨hc, fun _ _ h => h, fun z h0 h1 => absurd h0 h1⟩
  | none =>
    rw [hc] at hmem; dsimp only at hmem
    obtain ⟨ans, _, htail⟩ := (mem_support_bind_iff _ _ _).mp hmem
    change res ∈ support (compressionRun perm (pure ans) (c₁.cacheQuery x ans)) at htail
    rw [compression_run_pure, support_pure] at htail
    have hEq : res = (ans, c₁.cacheQuery x ans) := htail; subst hEq
    refine ⟨QueryCache.cacheQuery_self c₁ x ans, ?_, ?_⟩
    · intro z y hzy
      have hne : z ≠ x := fun h => by rw [h, hc] at hzy; cases hzy
      rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hzy
    · intro z hz0 hz1
      by_contra hne
      rw [QueryCache.cacheQuery_of_ne _ _ hne] at hz1
      exact hz1 hz0

private theorem not_isLeafTag_of_parent_tag {t : Nat}
    (ht : (16 ≤ t ∧ t ≤ 31) ∨ (40 ≤ t ∧ t ≤ 164))
    {x : BitVec 512} (hx : tagByte x = BitVec.ofNat 8 t) : ¬ IsLeafTag x := by
  rintro ⟨k, hk⟩
  rw [hx] at hk
  have hn := congrArg BitVec.toNat hk
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
  fin_cases k <;> simp [leafStepTag] at hn <;> omega

private theorem parentDigestQ_no_leaf_keys (perm : Perm) (parentH : Nat)
    (h1 : 1 ≤ parentH) (h2 : parentH ≤ CAP_START) (L R : Digest) (c₁ : CompressionCache)
    (res : Digest × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (parentDigestQ parentH L R) c₁)) :
    ∀ x, c₁ x = none → res.2 x ≠ none → ¬ IsLeafTag x := by
  have hcomp_step : ∀ (c : CompressionCache) (x : BitVec 512) (r : Digest × CompressionCache),
      r ∈ support (compressionRun perm (compQ x) c) → ¬ IsLeafTag x →
      ∀ z, c z = none → r.2 z ≠ none → ¬ IsLeafTag z := fun c x r hr hnl z hz0 hz1 => by
    obtain ⟨_, _, hnew⟩ := compQ_support_cache perm x c r hr
    rw [hnew z hz0 hz1]; exact hnl
  have ht0 : ¬ IsLeafTag (packPair31 L R (BitVec.ofNat 8 (0x10 + (parentH - 1)))) :=
    not_isLeafTag_of_parent_tag (Or.inl ⟨by omega, by unfold CAP_START at h2; omega⟩)
      (tagByte_packPair31 L R _)
  have hhi : ∀ (d : Digest) (j : Nat), j < 5 →
      ¬ IsLeafTag (hardenInput d (BitVec.ofNat 8 (0x20 + 8 * parentH + j))) := fun d j hj =>
    not_isLeafTag_of_parent_tag (Or.inr ⟨by omega, by unfold CAP_START at h2; omega⟩)
      (tagByte_hardenInput d _)
  unfold parentDigestQ at hmem
  rw [compression_run_bind_h, mem_support_bind_iff] at hmem
  obtain ⟨r0, hr0, htail⟩ := hmem
  by_cases h12 : parentH < 12
  · simp only [h12, ↓reduceIte] at htail
    unfold harden4Q at htail
    simp only [compression_run_bind_h, mem_support_bind_iff] at htail
    obtain ⟨r1, hr1, r2, hr2, r3, hr3, r4, hr4, hfin⟩ := htail
    rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hfin
    subst res
    intro z hz0 hz4
    by_cases q0 : r0.2 z ≠ none
    · exact hcomp_step _ _ _ hr0 ht0 z hz0 q0
    · push Not at q0
      by_cases q1 : r1.2 z ≠ none
      · exact hcomp_step _ _ _ hr1 (by simpa using hhi r0.1 0 (by decide)) z q0 q1
      · push Not at q1
        by_cases q2 : r2.2 z ≠ none
        · exact hcomp_step _ _ _ hr2 (hhi r1.1 1 (by decide)) z q1 q2
        · push Not at q2
          by_cases q3 : r3.2 z ≠ none
          · exact hcomp_step _ _ _ hr3 (hhi r2.1 2 (by decide)) z q2 q3
          · push Not at q3
            exact hcomp_step _ _ _ hr4 (hhi r3.1 3 (by decide)) z q3 hz4
  · simp only [h12, ↓reduceIte] at htail
    unfold harden5Q at htail
    simp only [compression_run_bind_h, mem_support_bind_iff] at htail
    obtain ⟨r1, hr1, r2, hr2, r3, hr3, r4, hr4, r5, hr5, hfin⟩ := htail
    rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hfin
    subst res
    intro z hz0 hz5
    by_cases q0 : r0.2 z ≠ none
    · exact hcomp_step _ _ _ hr0 ht0 z hz0 q0
    · push Not at q0
      by_cases q1 : r1.2 z ≠ none
      · exact hcomp_step _ _ _ hr1 (by simpa using hhi r0.1 0 (by decide)) z q0 q1
      · push Not at q1
        by_cases q2 : r2.2 z ≠ none
        · exact hcomp_step _ _ _ hr2 (hhi r1.1 1 (by decide)) z q1 q2
        · push Not at q2
          by_cases q3 : r3.2 z ≠ none
          · exact hcomp_step _ _ _ hr3 (hhi r2.1 2 (by decide)) z q2 q3
          · push Not at q3
            by_cases q4 : r4.2 z ≠ none
            · exact hcomp_step _ _ _ hr4 (hhi r3.1 3 (by decide)) z q3 q4
            · push Not at q4
              exact hcomp_step _ _ _ hr5 (hhi r4.1 4 (by decide)) z q4 hz5

private theorem leafChainInput_step (perm : Perm) (C : Compression) (s : Salt) (idx : Index) (e : Entry)
    (k : Nat) (y : Digest) (hy : C (leafChainInput perm C s idx e k) = y) :
    leafChainInput perm C s idx e (k + 1) = hardenInput y (BitVec.ofNat 8 (0x20 + k)) := by
  conv_lhs => unfold leafChainInput
  rw [hy]

private theorem leafDigestQ_open_keys (perm : Perm) (m₀ : Message) (sOpen : Index → Salt)
    (positions : Positions) (idx : Index) (hidx : idx ∈ positions) (c₁ : CompressionCache)
    (res : Digest × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (leafDigestQ (sOpen idx) idx (m₀ idx)) c₁)) :
    (∀ k : Fin 9,
      res.2 (leafChainInput perm (tableExtending res.2 (fun _ => 0)) (sOpen idx) idx (m₀ idx) k.val) ≠ none) ∧
    (∀ x, c₁ x = none → res.2 x ≠ none → IsOpenLeafKey perm res.2 m₀ sOpen positions x) := by
  unfold leafDigestQ leafDigestWithEH harden8Q at hmem
  simp only [bind_assoc, compression_run_bind_h, compression_run_leafEHashQ, pure_bind,
    mem_support_bind_iff, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
  obtain ⟨r0, hr0, r1, hr1, r2, hr2, r3, hr3, r4, hr4, r5, hr5, r6, hr6, r7, hr7, r8, hr8, rfl⟩ := hmem
  dsimp only at hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 ⊢
  obtain ⟨hc0, hm0, hn0⟩ := compQ_support_cache perm _ c₁ r0 hr0
  obtain ⟨hc1, hm1, hn1⟩ := compQ_support_cache perm _ r0.2 r1 hr1
  obtain ⟨hc2, hm2, hn2⟩ := compQ_support_cache perm _ r1.2 r2 hr2
  obtain ⟨hc3, hm3, hn3⟩ := compQ_support_cache perm _ r2.2 r3 hr3
  obtain ⟨hc4, hm4, hn4⟩ := compQ_support_cache perm _ r3.2 r4 hr4
  obtain ⟨hc5, hm5, hn5⟩ := compQ_support_cache perm _ r4.2 r5 hr5
  obtain ⟨hc6, hm6, hn6⟩ := compQ_support_cache perm _ r5.2 r6 hr6
  obtain ⟨hc7, hm7, hn7⟩ := compQ_support_cache perm _ r6.2 r7 hr7
  obtain ⟨hc8, hm8, hn8⟩ := compQ_support_cache perm _ r7.2 r8 hr8
  let C := tableExtending r8.2 (fun _ => 0)
  have hf0 : r8.2 (leafCall0Input (leafEHash perm (m₀ idx)) (sOpen idx) idx) = some r0.1 :=
    hm8 _ _ (hm7 _ _ (hm6 _ _ (hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hc0)))))))
  have hf1 : r8.2 (hardenInput r0.1 (BitVec.ofNat 8 0x20)) = some r1.1 :=
    hm8 _ _ (hm7 _ _ (hm6 _ _ (hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ hc1))))))
  have hf2 : r8.2 (hardenInput r1.1 (BitVec.ofNat 8 (0x20 + 1))) = some r2.1 :=
    hm8 _ _ (hm7 _ _ (hm6 _ _ (hm5 _ _ (hm4 _ _ (hm3 _ _ hc2)))))
  have hf3 : r8.2 (hardenInput r2.1 (BitVec.ofNat 8 (0x20 + 2))) = some r3.1 :=
    hm8 _ _ (hm7 _ _ (hm6 _ _ (hm5 _ _ (hm4 _ _ hc3))))
  have hf4 : r8.2 (hardenInput r3.1 (BitVec.ofNat 8 (0x20 + 3))) = some r4.1 :=
    hm8 _ _ (hm7 _ _ (hm6 _ _ (hm5 _ _ hc4)))
  have hf5 : r8.2 (hardenInput r4.1 (BitVec.ofNat 8 (0x20 + 4))) = some r5.1 :=
    hm8 _ _ (hm7 _ _ (hm6 _ _ hc5))
  have hf6 : r8.2 (hardenInput r5.1 (BitVec.ofNat 8 (0x20 + 5))) = some r6.1 :=
    hm8 _ _ (hm7 _ _ hc6)
  have hf7 : r8.2 (hardenInput r6.1 (BitVec.ofNat 8 (0x20 + 6))) = some r7.1 :=
    hm8 _ _ hc7
  have hf8 : r8.2 (hardenInput r7.1 (BitVec.ofNat 8 (0x20 + 7))) = some r8.1 := hc8
  have hx0 : leafChainInput perm C (sOpen idx) idx (m₀ idx) 0 =
      leafCall0Input (leafEHash perm (m₀ idx)) (sOpen idx) idx := rfl
  have hx1 : leafChainInput perm C (sOpen idx) idx (m₀ idx) 1 = hardenInput r0.1 (BitVec.ofNat 8 0x20) :=
    leafChainInput_step perm C _ _ _ 0 r0.1 (by rw [hx0]; exact tableExtending_of_some r8.2 _ _ _ hf0)
  have hx2 : leafChainInput perm C (sOpen idx) idx (m₀ idx) 2 = hardenInput r1.1 (BitVec.ofNat 8 (0x20 + 1)) :=
    leafChainInput_step perm C _ _ _ 1 r1.1 (by rw [hx1]; exact tableExtending_of_some r8.2 _ _ _ hf1)
  have hx3 : leafChainInput perm C (sOpen idx) idx (m₀ idx) 3 = hardenInput r2.1 (BitVec.ofNat 8 (0x20 + 2)) :=
    leafChainInput_step perm C _ _ _ 2 r2.1 (by rw [hx2]; exact tableExtending_of_some r8.2 _ _ _ hf2)
  have hx4 : leafChainInput perm C (sOpen idx) idx (m₀ idx) 4 = hardenInput r3.1 (BitVec.ofNat 8 (0x20 + 3)) :=
    leafChainInput_step perm C _ _ _ 3 r3.1 (by rw [hx3]; exact tableExtending_of_some r8.2 _ _ _ hf3)
  have hx5 : leafChainInput perm C (sOpen idx) idx (m₀ idx) 5 = hardenInput r4.1 (BitVec.ofNat 8 (0x20 + 4)) :=
    leafChainInput_step perm C _ _ _ 4 r4.1 (by rw [hx4]; exact tableExtending_of_some r8.2 _ _ _ hf4)
  have hx6 : leafChainInput perm C (sOpen idx) idx (m₀ idx) 6 = hardenInput r5.1 (BitVec.ofNat 8 (0x20 + 5)) :=
    leafChainInput_step perm C _ _ _ 5 r5.1 (by rw [hx5]; exact tableExtending_of_some r8.2 _ _ _ hf5)
  have hx7 : leafChainInput perm C (sOpen idx) idx (m₀ idx) 7 = hardenInput r6.1 (BitVec.ofNat 8 (0x20 + 6)) :=
    leafChainInput_step perm C _ _ _ 6 r6.1 (by rw [hx6]; exact tableExtending_of_some r8.2 _ _ _ hf6)
  have hx8 : leafChainInput perm C (sOpen idx) idx (m₀ idx) 8 = hardenInput r7.1 (BitVec.ofNat 8 (0x20 + 7)) :=
    leafChainInput_step perm C _ _ _ 7 r7.1 (by rw [hx7]; exact tableExtending_of_some r8.2 _ _ _ hf7)
  have hall : ∀ k : Fin 9, r8.2 (leafChainInput perm C (sOpen idx) idx (m₀ idx) k.val) ≠ none := by
    intro k; fin_cases k
    · change r8.2 (leafChainInput perm C (sOpen idx) idx (m₀ idx) 0) ≠ none; rw [hx0]; exact ne_none_of_eq_some hf0
    · change r8.2 (leafChainInput perm C (sOpen idx) idx (m₀ idx) 1) ≠ none; rw [hx1]; exact ne_none_of_eq_some hf1
    · change r8.2 (leafChainInput perm C (sOpen idx) idx (m₀ idx) 2) ≠ none; rw [hx2]; exact ne_none_of_eq_some hf2
    · change r8.2 (leafChainInput perm C (sOpen idx) idx (m₀ idx) 3) ≠ none; rw [hx3]; exact ne_none_of_eq_some hf3
    · change r8.2 (leafChainInput perm C (sOpen idx) idx (m₀ idx) 4) ≠ none; rw [hx4]; exact ne_none_of_eq_some hf4
    · change r8.2 (leafChainInput perm C (sOpen idx) idx (m₀ idx) 5) ≠ none; rw [hx5]; exact ne_none_of_eq_some hf5
    · change r8.2 (leafChainInput perm C (sOpen idx) idx (m₀ idx) 6) ≠ none; rw [hx6]; exact ne_none_of_eq_some hf6
    · change r8.2 (leafChainInput perm C (sOpen idx) idx (m₀ idx) 7) ≠ none; rw [hx7]; exact ne_none_of_eq_some hf7
    · change r8.2 (leafChainInput perm C (sOpen idx) idx (m₀ idx) 8) ≠ none; rw [hx8]; exact ne_none_of_eq_some hf8
  refine ⟨hall, fun x hx0' hx8' => ?_⟩
  have hmk : ∀ k : Fin 9, x = leafChainInput perm C (sOpen idx) idx (m₀ idx) k.val →
      IsOpenLeafKey perm r8.2 m₀ sOpen positions x := fun k hxk => ⟨idx, hidx, k, hxk, fun j _ => hall j⟩
  by_cases q0 : r0.2 x ≠ none
  · exact hmk ⟨0, by decide⟩ (by rw [hn0 x hx0' q0, hx0])
  push Not at q0
  by_cases q1 : r1.2 x ≠ none
  · exact hmk ⟨1, by decide⟩ (by rw [hn1 x q0 q1, hx1])
  push Not at q1
  by_cases q2 : r2.2 x ≠ none
  · exact hmk ⟨2, by decide⟩ (by rw [hn2 x q1 q2, hx2])
  push Not at q2
  by_cases q3 : r3.2 x ≠ none
  · exact hmk ⟨3, by decide⟩ (by rw [hn3 x q2 q3, hx3])
  push Not at q3
  by_cases q4 : r4.2 x ≠ none
  · exact hmk ⟨4, by decide⟩ (by rw [hn4 x q3 q4, hx4])
  push Not at q4
  by_cases q5 : r5.2 x ≠ none
  · exact hmk ⟨5, by decide⟩ (by rw [hn5 x q4 q5, hx5])
  push Not at q5
  by_cases q6 : r6.2 x ≠ none
  · exact hmk ⟨6, by decide⟩ (by rw [hn6 x q5 q6, hx6])
  push Not at q6
  by_cases q7 : r7.2 x ≠ none
  · exact hmk ⟨7, by decide⟩ (by rw [hn7 x q6 q7, hx7])
  push Not at q7
  exact hmk ⟨8, by decide⟩ (by rw [hn8 x q7 hx8', hx8])

private theorem buildTreeQ_cache_invariants (perm : Perm) (m₀ : Message) (sOpen : Index → Salt)
    (positions : Positions) (y8 : Index → Digest) (h : Nat) (hh : h ≤ DEPTH) (u : Nat)
    (c₁ : CompressionCache) (res : (Nat → Nat → Digest) × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (buildTreeQ (idealLeafQ9 m₀ sOpen positions y8) h u) c₁)) :
    (∀ i : Index, i ∈ positions → u * 2 ^ h ≤ i.val → i.val < (u + 1) * 2 ^ h →
      ∀ k : Fin 9, res.2 (leafChainInput perm (tableExtending res.2 (fun _ => 0)) (sOpen i) i (m₀ i) k.val) ≠ none) ∧
    (∀ x, c₁ x = none → res.2 x ≠ none → IsLeafTag x → IsOpenLeafKey perm res.2 m₀ sOpen positions x) := by
  induction h generalizing u c₁ res with
  | zero =>
    unfold buildTreeQ idealLeafQ9 at hmem
    by_cases hu : u < LENGTH
    · by_cases hp : (⟨u, hu⟩ : Index) ∈ positions
      · simp only [hu, hp, ↓reduceDIte, ↓reduceIte, compression_run_bind_h, mem_support_bind_iff] at hmem
        obtain ⟨r0, hr0, hfin⟩ := hmem
        rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hfin
        subst res
        obtain ⟨hall, hopen⟩ := leafDigestQ_open_keys perm m₀ sOpen positions ⟨u, hu⟩ hp c₁ r0 hr0
        refine ⟨fun i _ hlo hhi k => ?_, fun x hx0 hx1 _ => hopen x hx0 hx1⟩
        have hiu : i = ⟨u, hu⟩ := Fin.ext (by simp only [pow_zero, mul_one] at hlo hhi; dsimp only; omega)
        subst hiu; exact hall k
      · simp only [hu, hp, ↓reduceDIte, ↓reduceIte, compression_run_pure,
          pure_bind, support_pure, Set.mem_singleton_iff] at hmem
        subst res
        refine ⟨fun i hi hlo hhi => ?_, fun x hx0 hx1 _ => absurd hx0 hx1⟩
        have hiu : i = ⟨u, hu⟩ := Fin.ext (by simp only [pow_zero, mul_one] at hlo hhi; dsimp only; omega)
        subst hiu; exact absurd hi hp
    · simp only [hu, ↓reduceDIte, compression_run_pure,
        pure_bind, support_pure, Set.mem_singleton_iff] at hmem
      subst res
      refine ⟨fun i _ hlo hhi => ?_, fun x hx0 hx1 _ => absurd hx0 hx1⟩
      have := i.isLt; simp at hlo hhi; omega
  | succ h ih =>
    unfold buildTreeQ at hmem
    simp only [compression_run_bind_h, mem_support_bind_iff] at hmem
    obtain ⟨rL, hrL, rR, hrR, rP, hrP, hfin⟩ := hmem
    rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hfin
    subst res
    obtain ⟨hL_open, hL_new⟩ := ih (by omega) (2 * u) c₁ rL hrL
    obtain ⟨hR_open, hR_new⟩ := ih (by omega) (2 * u + 1) rL.2 rR hrR
    have hP_no : ∀ x, rR.2 x = none → rP.2 x ≠ none → ¬ IsLeafTag x := by
      unfold maybeParentQ at hrP
      by_cases hcap : h + 1 ≤ CAP_START
      · simp only [hcap, ↓reduceIte] at hrP
        exact parentDigestQ_no_leaf_keys perm (h + 1) (by omega) hcap _ _ rR.2 rP hrP
      · simp only [hcap, ↓reduceIte, compression_run_pure, support_pure, Set.mem_singleton_iff] at hrP
        rw [hrP]; intro x hx0 hx1; exact absurd hx0 hx1
    have hmR := compression_cache_mono perm _ rL.2 rR hrR
    have hmP := compression_cache_mono perm _ rR.2 rP hrP
    have hmRP : ∀ x y, rL.2 x = some y → rP.2 x = some y := fun x y hxy => hmP x y (hmR x y hxy)
    refine ⟨fun i hi hlo hhi k => ?_, fun x hx0 hxP hlt => ?_⟩
    · rw [pow_succ, Nat.mul_comm (2 ^ h) 2] at hlo hhi
      by_cases hleft : i.val < (2 * u + 1) * 2 ^ h
      · have hL := hL_open i hi (by nlinarith) hleft
        have heq := leafChainInput_mono_cache perm hmRP (sOpen i) i (m₀ i) k.val k.isLt
          (fun m hm => hL ⟨m, by omega⟩) (fun _ => 0)
        rw [heq]
        cases hget : rL.2 (leafChainInput perm (tableExtending rL.2 (fun _ => 0)) (sOpen i) i (m₀ i) k.val) with
        | none => exact absurd hget (hL k)
        | some y => rw [hmRP _ y hget]; simp
      · have hR := hR_open i hi (by omega) (by nlinarith)
        have heq := leafChainInput_mono_cache perm hmP (sOpen i) i (m₀ i) k.val k.isLt
          (fun m hm => hR ⟨m, by omega⟩) (fun _ => 0)
        rw [heq]
        cases hget : rR.2 (leafChainInput perm (tableExtending rR.2 (fun _ => 0)) (sOpen i) i (m₀ i) k.val) with
        | none => exact absurd hget (hR k)
        | some y => rw [hmP _ y hget]; simp
    · by_cases hL : rL.2 x ≠ none
      · exact isOpenLeafKey_mono perm hmRP (hL_new x hx0 hL hlt)
      · push Not at hL
        by_cases hR : rR.2 x ≠ none
        · exact isOpenLeafKey_mono perm hmP (hR_new x hL hR hlt)
        · push Not at hR
          exact absurd hlt (hP_no x hR hxP)

attribute [local irreducible] buildTreeQ

private def specCommitOpenIdeal9Q (perm : Perm) (m₀ : Message) (sOpen : Index → Salt)
    (positions : Positions) (y8 : Index → Digest) : OracleComp World (Commitment × Proof) := do
  let T ← buildTreeQ (idealLeafQ9 m₀ sOpen positions y8) DEPTH 0
  let capTree := cap4Node perm (T CAP_START)
  pure (capTree 4 0, specOpenFromTree T capTree sOpen positions)

private theorem specCommitOpen_congr_trees (perm : Perm) (T B : Nat → Nat → Digest)
    (s : Index → Salt) (positions : Positions)
    (hB : ∀ h ≤ CAP_START, ∀ u < 2 ^ (DEPTH - h), T h u = B h u) :
    (cap4Node perm (T CAP_START) 4 0, specOpenFromTree T (cap4Node perm (T CAP_START)) s positions) =
    (cap4Node perm (B CAP_START) 4 0, specOpenFromTree B (cap4Node perm (B CAP_START)) s positions) := by
  have hcap_eq := cap4Node_congr_lt perm (T CAP_START) (B CAP_START) (hB CAP_START (le_refl _))
  apply Prod.ext
  · exact hcap_eq 4 (le_refl _) 0 (by decide)
  · unfold specOpenFromTree; dsimp only
    have hact : ∀ u ∈ (positions.sort (· ≤ ·)).map Fin.val, u < 2 ^ DEPTH := by
      intro u hu
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      rw [two_pow_depth_eq_length]; exact i.isLt
    rw [collectSiblings_congr_lt T B (cap4Node perm (T CAP_START)) (cap4Node perm (B CAP_START)) _ hact
      (fun h hh u hu => hB h (le_of_lt hh) u hu)
      (fun l hl u hu => hcap_eq l (le_of_lt hl) u hu)]

private theorem fixed_specCommitOpenIdeal9Q (oracle : Oracle) (m₀ : Message)
    (sOpen : Index → Salt) (positions : Positions) (y8 : Index → Digest) :
    fixedOracleRun oracle (specCommitOpenIdeal9Q oracle.permutation m₀ sOpen positions y8) =
      pure (specRootIdeal9 oracle.compression oracle.permutation m₀ sOpen positions y8,
            specOpenIdeal9 oracle.compression oracle.permutation m₀ sOpen positions y8) := by
  unfold specCommitOpenIdeal9Q specRootIdeal9 specOpenIdeal9
  obtain ⟨T, hT, hspec⟩ := fixed_buildTreeQ oracle (idealLeafQ9 m₀ sOpen positions y8)
    (idealLeafFn9 oracle.compression oracle.permutation m₀ sOpen positions y8)
    (fixed_idealLeafQ9 oracle m₀ sOpen positions y8) DEPTH 0
  rw [fixed_oracle_run_bind_h, hT, pure_bind, fixed_oracle_run_pure]
  exact congrArg pure (specCommitOpen_congr_trees oracle.permutation T
    (treeNode oracle.compression (idealLeafFn9 oracle.compression oracle.permutation m₀ sOpen positions y8))
    sOpen positions
    (fun h hh u hu => hspec h (by unfold CAP_START at hh; unfold DEPTH LOG_LENGTH; omega) hh u (by simp) (by simpa using hu)))

private theorem qb_specCommitOpenIdeal9Q (perm : Perm) (m₀ : Message) (sOpen : Index → Salt)
    (positions : Positions) (y8 : Index → Digest) :
    PublicQueryBound (specCommitOpenIdeal9Q perm m₀ sOpen positions y8) (17 * LENGTH) := by
  unfold specCommitOpenIdeal9Q
  have h1 := qb_buildTreeQ m₀ sOpen positions y8 DEPTH 0
  have hle : (17 * 2 ^ DEPTH - 6) + 0 ≤ 17 * LENGTH := by
    rw [Nat.add_zero, two_pow_depth_eq_length]; exact Nat.sub_le _ _
  exact (public_query_bound_bind h1 fun _ =>
    (show PublicQueryBound (pure _ : OracleComp World _) 0 from trivial)).mono hle

private theorem compression_cache_covered_of_qb (perm : Perm) {α : Type}
    (comp : OracleComp World α) (budget : Nat) (hqb : PublicQueryBound comp budget)
    (c₁ : CompressionCache) (res : α × CompressionCache)
    (hmem : res ∈ support (compressionRun perm comp c₁)) :
    ∃ newKeys : Finset (BitVec 512), newKeys.card ≤ budget ∧
      ∀ x, c₁ x = none → res.2 x ≠ none → x ∈ newKeys := by
  classical
  induction comp using OracleComp.inductionOn generalizing budget c₁ res with
  | pure value =>
    rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst res; exact ⟨∅, by simp, fun x h0 h1 => absurd h0 h1⟩
  | query_bind query next ih =>
    change Oracle.callCost query ≤ budget ∧
      (∀ answer, PublicQueryBound (next answer) (budget - Oracle.callCost query)) at hqb
    rcases query with coins | pub
    · rw [compression_run_private, mem_support_bind_iff] at hmem
      obtain ⟨a, _, htail⟩ := hmem
      exact ih a budget (by simpa [Oracle.callCost] using hqb.2 a) c₁ res htail
    · have hpos : 1 ≤ budget := hqb.1
      rcases pub with input | permQ
      · rw [compression_run_compress] at hmem
        cases hc : c₁ input with
        | some ans =>
          rw [hc] at hmem; dsimp only at hmem
          obtain ⟨ks, hcard, hcov⟩ := ih ans (budget - 1) (hqb.2 ans) c₁ res hmem
          exact ⟨ks, by omega, hcov⟩
        | none =>
          rw [hc] at hmem; dsimp only at hmem
          rw [mem_support_bind_iff] at hmem
          obtain ⟨ans, _, htail⟩ := hmem
          obtain ⟨ks, hcard, hcov⟩ := ih ans (budget - 1) (hqb.2 ans) (c₁.cacheQuery input ans) res htail
          refine ⟨insert input ks, (Finset.card_insert_le _ _).trans (by omega), fun x hx0 hx1 => ?_⟩
          by_cases same : x = input
          · exact same ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hcov x (by rw [QueryCache.cacheQuery_of_ne _ _ same]; exact hx0) hx1)
      · rcases permQ with input | input
        · rw [compression_run_permute] at hmem
          obtain ⟨ks, hcard, hcov⟩ := ih (perm input) (budget - 1) (hqb.2 _) c₁ res hmem
          exact ⟨ks, by omega, hcov⟩
        · rw [compression_run_inverse] at hmem
          obtain ⟨ks, hcard, hcov⟩ := ih (perm.symm input) (budget - 1) (hqb.2 _) c₁ res hmem
          exact ⟨ks, by omega, hcov⟩

/-! ### Part 3: Exact Salt Splitting & 1-Stage Tag-`0x23` Programming (`evalDist_prog23`) -/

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

theorem evalDist_program_fun_ignore {D α : Type} [DecidableEq D] [Finite D]
    [SampleableType (D → Digest)]
    (xs : List D) (hnodup : xs.Nodup) (key : D → BitVec 512)
    (cont : Compression → ProbComp α) :
    𝒟[do let f ← $ᵗ (D → Digest)
         let table ← $ᵗ Compression
         cont (programCells (xs.map fun d => (key d, f d)) table)] =
    𝒟[do let table ← $ᵗ Compression; cont table] := by
  induction xs generalizing α with
  | nil =>
    simp only [List.map_nil, programCells]
    exact OracleComp.evalDist_bind_const ($ᵗ (D → Digest)) _
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnodup
    have hstep1 :
        𝒟[do let f ← $ᵗ (D → Digest)
             let table ← $ᵗ Compression
             cont (programCells ((a :: rest).map fun d => (key d, f d)) table)] =
        𝒟[do let f ← $ᵗ (D → Digest)
             let v ← $ᵗ Digest
             let table ← $ᵗ Compression
             cont (updateComp (programCells (rest.map fun d => (key d, f d)) table) (key a) v)] := by
      rw [← uniform_coord_bind (D := D) (R := Digest) a
        (fun f => do let table ← $ᵗ Compression
                     cont (programCells ((a :: rest).map fun d => (key d, f d)) table))]
      apply _root_.evalDist_bind_congr; intro f
      apply _root_.evalDist_bind_congr; intro v
      have hmap : (rest.map fun d => (key d, Function.update f a v d)) =
          (rest.map fun d => (key d, f d)) :=
        List.map_congr_left fun d hd => by
          congr 1; exact Function.update_of_ne (fun h => hnodup.1 (by rwa [← h])) _ _
      simp only [List.map_cons, programCells, Function.update_self, hmap]
    have hstep2 :
        𝒟[do let f ← $ᵗ (D → Digest)
             let v ← $ᵗ Digest
             let table ← $ᵗ Compression
             cont (updateComp (programCells (rest.map fun d => (key d, f d)) table) (key a) v)] =
        𝒟[do let f ← $ᵗ (D → Digest)
             let table ← $ᵗ Compression
             let v ← $ᵗ Digest
             cont (updateComp (programCells (rest.map fun d => (key d, f d)) table) (key a) v)] := by
      apply _root_.evalDist_bind_congr; intro f
      exact distribution_bind_comm ($ᵗ Digest) ($ᵗ Compression) _
    have hstep3 :
        𝒟[do let f ← $ᵗ (D → Digest)
             let table ← $ᵗ Compression
             let v ← $ᵗ Digest
             cont (updateComp (programCells (rest.map fun d => (key d, f d)) table) (key a) v)] =
        𝒟[do let table ← $ᵗ Compression
             let v ← $ᵗ Digest
             cont (updateComp table (key a) v)] :=
      ih hnodup.2 (fun t => do let v ← $ᵗ Digest; cont (updateComp t (key a) v))
    have hstep4 :
        𝒟[do let table ← $ᵗ Compression
             let v ← $ᵗ Digest
             cont (updateComp table (key a) v)] =
        𝒟[do let table ← $ᵗ Compression; cont table] := by
      rw [distribution_bind_comm ($ᵗ Compression) ($ᵗ Digest)]
      exact compression_table_update_bind (key a) cont
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- 1-stage tag-`0x27` programming of hidden leaves' final compression outputs. -/
noncomputable def prog27 (perm : Perm) (cache₁ : CompressionCache) (m : Message) (positions : Positions)
    (sHid : Index → Salt) (y8 : Index → Digest) (table : Compression) : Compression :=
  let C_base := tableExtending cache₁ table
  programCells ((hiddenIndices positions).map fun i => (leafPre8 perm C_base (sHid i) i (m i), y8 i)) table

/-- Zero-error distributional invariance of 1-stage tag-`0x27` programming. -/
theorem evalDist_prog27 (perm : Perm) (cache₁ : CompressionCache) (m : Message) (positions : Positions)
    (sHid : Index → Salt) {α : Type} (cont : Compression → ProbComp α) :
    𝒟[do let y8 ← $ᵗ (Index → Digest)
         let table ← $ᵗ Compression
         cont (prog27 perm cache₁ m positions sHid y8 table)] =
    𝒟[do let table ← $ᵗ Compression; cont table] := by
  have h1 :
      𝒟[do let y8 ← $ᵗ (Index → Digest)
           let table ← $ᵗ Compression
           cont (prog27 perm cache₁ m positions sHid y8 table)] =
      𝒟[do let y8 ← $ᵗ (Index → Digest)
           let tLo ← $ᵗ Compression
           let tHi ← $ᵗ Compression
           cont (prog27 perm cache₁ m positions sHid y8 (splitTag 0x27#8 tLo tHi))] :=
    _root_.evalDist_bind_congr _ _ _ fun y8 => (evalDist_splitTag 0x27#8 _).symm
  have h2 :
      𝒟[do let y8 ← $ᵗ (Index → Digest)
           let tLo ← $ᵗ Compression
           let tHi ← $ᵗ Compression
           cont (prog27 perm cache₁ m positions sHid y8 (splitTag 0x27#8 tLo tHi))] =
      𝒟[do let tLo ← $ᵗ Compression
           let y8 ← $ᵗ (Index → Digest)
           let tHi ← $ᵗ Compression
           cont (splitTag 0x27#8 tLo (programCells
             ((hiddenIndices positions).map fun i =>
               (leafPre8 perm (tableExtending cache₁ tLo) (sHid i) i (m i), y8 i)) tHi))] := by
    rw [distribution_bind_comm ($ᵗ (Index → Digest)) ($ᵗ Compression)]
    apply _root_.evalDist_bind_congr; intro tLo
    apply _root_.evalDist_bind_congr; intro y8
    apply _root_.evalDist_bind_congr; intro tHi
    have hpre : ∀ i : Index,
        leafPre8 perm (tableExtending cache₁ (splitTag 0x27#8 tLo tHi)) (sHid i) i (m i) =
        leafPre8 perm (tableExtending cache₁ tLo) (sHid i) i (m i) := fun i =>
      leafPre8_congr_non27 perm _ _ _ _ _ fun z hz => by
        simp only [tableExtending, splitTag_eq_lo 0x27#8 tLo tHi z hz]
    unfold prog27; dsimp only
    have hmap : ((hiddenIndices positions).map fun i =>
        (leafPre8 perm (tableExtending cache₁ (splitTag 0x27#8 tLo tHi)) (sHid i) i (m i), y8 i)) =
        ((hiddenIndices positions).map fun i =>
          (leafPre8 perm (tableExtending cache₁ tLo) (sHid i) i (m i), y8 i)) :=
      List.map_congr_left fun i _ => by rw [hpre i]
    rw [hmap, programCells_splitTag 0x27#8 _ (fun c hc => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      exact tagByte_leafPre8 perm _ _ _ _)]
  have h3 :
      𝒟[do let tLo ← $ᵗ Compression
           let y8 ← $ᵗ (Index → Digest)
           let tHi ← $ᵗ Compression
           cont (splitTag 0x27#8 tLo (programCells
             ((hiddenIndices positions).map fun i =>
               (leafPre8 perm (tableExtending cache₁ tLo) (sHid i) i (m i), y8 i)) tHi))] =
      𝒟[do let tLo ← $ᵗ Compression
           let tHi ← $ᵗ Compression
           cont (splitTag 0x27#8 tLo tHi)] :=
    _root_.evalDist_bind_congr _ _ _ fun tLo =>
      evalDist_program_fun_ignore (hiddenIndices positions) (hiddenIndices_nodup positions)
        (fun i => leafPre8 perm (tableExtending cache₁ tLo) (sHid i) i (m i))
        (fun tHi => cont (splitTag 0x27#8 tLo tHi))
  exact h1.trans (h2.trans (h3.trans (evalDist_splitTag 0x27#8 cont)))

/-! ### Part 4: `marked27`, `Good27`, and Deterministic Ideal Transcript Agreement -/

/-- Marked predicate: compression queries hitting `leafPre8` of any hidden leaf under `m₀` or `m₁`. -/
noncomputable def marked27 (perm : Perm) (C_base : Compression) (m₀ m₁ : Message) (positions : Positions)
    (sHid : Index → Salt) : World.Domain → Bool
  | .inr (.inl v) =>
      letI := Classical.dec
      decide (∃ i : Index, i ∉ positions ∧
        (v = leafPre8 perm C_base (sHid i) i (m₀ i) ∨ v = leafPre8 perm C_base (sHid i) i (m₁ i)))
  | _ => false

def Good27 (perm : Perm) (C_base : Compression) (cache₁ : CompressionCache) (m₀ m₁ : Message)
    (sOpen : Index → Salt) (positions : Positions) (sHid : Index → Salt) : Prop :=
  (∀ x, cache₁ x ≠ none → marked27 perm C_base m₀ m₁ positions sHid (.inr (.inl x)) = false) ∧
  (∀ b : Bool, ∀ i₁ i₂ : Index, i₁ ∉ positions → i₂ ∉ positions → i₁ ≠ i₂ →
    leafPre8 perm C_base (sHid i₁) i₁ (if b then m₁ i₁ else m₀ i₁) ≠
    leafPre8 perm C_base (sHid i₂) i₂ (if b then m₁ i₂ else m₀ i₂)) ∧
  (∀ b : Bool, ∀ i i' : Index, i ∈ positions → i' ∉ positions →
    leafPre8 perm C_base (sOpen i) i (m₀ i) ≠
    leafPre8 perm C_base (sHid i') i' (if b then m₁ i' else m₀ i'))

private theorem prog27_outside_marked (perm : Perm) (cache₁ : CompressionCache) (m₀ m₁ : Message) (b : Bool)
    (positions : Positions) (sHid : Index → Salt) (y8 : Index → Digest) (table : Compression)
    (x : BitVec 512)
    (hunm : marked27 perm (tableExtending cache₁ table) m₀ m₁ positions sHid (.inr (.inl x)) = false) :
    prog27 perm cache₁ (if b then m₁ else m₀) positions sHid y8 table x = table x := by
  unfold prog27
  change compGet (programCells _ table) x = compGet table x
  apply programCells_outside
  intro c hc hEq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  have hi' : i ∉ positions := (mem_hiddenIndices positions i).mp hi
  dsimp only at hEq
  unfold marked27 at hunm
  simp only [decide_eq_false_iff_not] at hunm
  apply hunm
  refine ⟨i, hi', ?_⟩
  cases b
  · exact Or.inl hEq
  · exact Or.inr hEq

private theorem prog27_agree_non27 (perm : Perm) (cache₁ : CompressionCache) (m : Message) (positions : Positions)
    (sHid : Index → Salt) (y8 : Index → Digest) (table : Compression) (x : BitVec 512)
    (htag : tagByte x ≠ 0x27#8) :
    prog27 perm cache₁ m positions sHid y8 table x = table x := by
  unfold prog27
  change compGet (programCells _ table) x = compGet table x
  apply programCells_outside
  intro c hc hEq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  dsimp only at hEq
  rw [hEq, tagByte_leafPre8] at htag
  exact htag rfl

private theorem collectSiblings_congr_binCap (f1 g1 f2 g2 : Nat → Nat → Digest)
    (h1 : ∀ h < CAP_START, ∀ u, f1 h u = g1 h u)
    (h2 : ∀ l < 4, ∀ u, f2 l u = g2 l u) (xs : List Nat) :
    collectSiblings f1 f2 xs = collectSiblings g1 g2 xs := by
  unfold collectSiblings
  apply Prod.ext <;> dsimp only
  · congr 1
    · apply List.flatMap_congr; intro h hh
      apply List.map_congr_left; intro u _
      exact h1 h (List.mem_range.mp hh) u
    · apply List.map_congr_left; intro u _
      exact h2 0 (by decide) u
  · apply List.flatMap_congr; intro d hd
    apply List.map_congr_left; intro u _
    have hlt : d < 3 := List.mem_range.mp hd
    exact h2 (1 + d) (by omega) u

theorem spec_commit_open_eq_ideal9 (perm : Perm) (cache₁ : CompressionCache) (table : Compression)
    (m₀ m₁ : Message) (b : Bool) (sOpen sHid : Index → Salt) (positions : Positions)
    (hagree : ∀ i ∈ positions, m₀ i = m₁ i) (y8 : Index → Digest)
    (hgood : Good27 perm (tableExtending cache₁ table) cache₁ m₀ m₁ sOpen positions sHid) :
    let m := if b then m₁ else m₀
    let C_base := tableExtending cache₁ table
    let C_prog := tableExtending cache₁ (prog27 perm cache₁ m positions sHid y8 table)
    let salts := mergeSalts positions sOpen sHid
    (specRoot C_prog perm m salts, specOpen C_prog perm m salts positions) =
      (specRootIdeal9 C_base perm m₀ sOpen positions y8, specOpenIdeal9 C_base perm m₀ sOpen positions y8) := by
  intro m C_base C_prog salts
  obtain ⟨hclean, hhid_inj, hopen_disj⟩ := hgood
  have hmi : ∀ j : Index, m j = if b then m₁ j else m₀ j := fun j => by cases b <;> rfl
  have hnon27 : ∀ x : BitVec 512, tagByte x ≠ 0x27#8 → C_prog x = C_base x := by
    intro x hx
    simp only [C_prog, C_base, tableExtending]
    cases cache₁ x <;> simp [prog27_agree_non27 perm cache₁ m positions sHid y8 table x hx]
  have hpre8_eq : ∀ (s : Salt) (i : Index) (e : Entry),
      leafPre8 perm C_prog s i e = leafPre8 perm C_base s i e := fun s i e =>
    leafPre8_congr_non27 perm C_prog C_base s i e hnon27
  have hleaf_eq : honestLeafFn C_prog perm m salts = idealLeafFn9 C_base perm m₀ sOpen positions y8 := by
    funext u
    unfold honestLeafFn idealLeafFn9
    by_cases hu : u < LENGTH
    · simp only [hu, ↓reduceDIte]
      set idx : Index := ⟨u, hu⟩
      by_cases hpos : idx ∈ positions
      · simp only [hpos, ↓reduceIte]
        have hs : salts idx = sOpen idx := by simp [salts, mergeSalts, hpos]
        have hm : m idx = m₀ idx := by cases b <;> simp [m]; exact (hagree idx hpos).symm
        rw [hs, hm, leafDigest_eq_reduce21_leafPre8, leafDigest_eq_reduce21_leafPre8, hpre8_eq]
        apply congrArg reduce21
        simp only [C_prog, C_base, tableExtending]
        cases cache₁ (leafPre8 perm C_base (sOpen idx) idx (m₀ idx)) with
        | some ans => rfl
        | none =>
          simp only [Option.getD_none]
          unfold prog27
          change compGet (programCells _ table) _ = compGet table _
          apply programCells_outside
          intro c hc hEq
          obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hc
          dsimp only at hEq
          rw [hmi] at hEq
          exact hopen_disj b idx i' hpos ((mem_hiddenIndices positions i').mp hi') hEq
      · simp only [hpos, ↓reduceIte]
        have hs : salts idx = sHid idx := by simp [salts, mergeSalts, hpos]
        rw [hs, leafDigest_eq_reduce21_leafPre8, hpre8_eq]
        apply congrArg reduce21
        have hnone : cache₁ (leafPre8 perm C_base (sHid idx) idx (m idx)) = none := by
          by_contra hne
          have hcl := hclean _ hne
          unfold marked27 at hcl
          simp only [decide_eq_false_iff_not] at hcl
          apply hcl
          refine ⟨idx, hpos, ?_⟩
          cases b
          · exact Or.inl rfl
          · exact Or.inr rfl
        simp only [C_prog, tableExtending, hnone, Option.getD_none]
        unfold prog27
        have hnodup : (((hiddenIndices positions).map fun i =>
            (leafPre8 perm C_base (sHid i) i (m i), y8 i)).map Prod.fst).Nodup := by
          rw [List.map_map]
          apply (hiddenIndices_nodup positions).map_on
          intro a ha b' hb' heq
          simp only [Function.comp_apply] at heq
          rw [hmi, hmi] at heq
          by_contra hne
          exact hhid_inj b a b' ((mem_hiddenIndices positions a).mp ha)
            ((mem_hiddenIndices positions b').mp hb') hne heq
        have hmem : (leafPre8 perm C_base (sHid idx) idx (m idx), y8 idx) ∈
            (hiddenIndices positions).map fun i => (leafPre8 perm C_base (sHid i) i (m i), y8 i) :=
          List.mem_map.mpr ⟨idx, (mem_hiddenIndices positions idx).mpr hpos, rfl⟩
        exact programCells_mem _ hnodup table hmem
    · simp only [hu, ↓reduceDIte]
  have htree_eq : ∀ h ≤ CAP_START, ∀ u,
      treeNode C_prog (honestLeafFn C_prog perm m salts) h u =
      treeNode C_base (idealLeafFn9 C_base perm m₀ sOpen positions y8) h u := by
    intro h
    induction h with
    | zero => intro _ u; simp only [treeNode, hleaf_eq]
    | succ h ih =>
      intro hh u
      simp only [treeNode, ih (by omega)]
      unfold parentDigest
      let Cp : BitVec 512 → Digest := C_prog
      let Cb : BitVec 512 → Digest := C_base
      have hp : ∀ L R, Cp (packPair31 L R (BitVec.ofNat 8 (0x10 + (h + 1 - 1)))) =
          Cb (packPair31 L R (BitVec.ofNat 8 (0x10 + (h + 1 - 1)))) := by
        intro L R
        apply hnon27
        rw [tagByte_packPair31]
        intro heq
        have hn := congrArg BitVec.toNat heq
        have h16 : h + 1 ≤ 16 := hh
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
        change 0x10 + (h + 1 - 1) = 39 at hn; omega
      have htag : ∀ x j, j < 5 → Cp (hardenInput x (BitVec.ofNat 8 (0x20 + 8 * (h + 1) + j))) =
          Cb (hardenInput x (BitVec.ofNat 8 (0x20 + 8 * (h + 1) + j))) := by
        intro x j hj
        apply hnon27
        rw [tagByte_hardenInput]
        intro heq
        have hn := congrArg BitVec.toNat heq
        have h16 : h + 1 ≤ 16 := hh
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
        change 0x20 + 8 * (h + 1) + j = 39 at hn; omega
      have hh4 : ∀ d, harden4 Cp d (0x20 + 8 * (h + 1)) = harden4 Cb d (0x20 + 8 * (h + 1)) := by
        intro d; unfold harden4 harden4Raw; dsimp only
        apply congrArg reduce17
        rw [htag _ 3 (by decide), htag _ 2 (by decide), htag _ 1 (by decide)]
        have h0 := htag d 0 (by decide); simp only [Nat.add_zero] at h0; rw [h0]
      have hh5 : ∀ d, harden5 Cp d (0x20 + 8 * (h + 1)) = harden5 Cb d (0x20 + 8 * (h + 1)) := by
        intro d; unfold harden5 harden5Raw harden4Raw; dsimp only
        apply congrArg reduce47
        rw [htag _ 4 (by decide), htag _ 3 (by decide), htag _ 2 (by decide), htag _ 1 (by decide)]
        have h0 := htag d 0 (by decide); simp only [Nat.add_zero] at h0; rw [h0]
      change (if h + 1 < 12 then harden4 Cp (Cp _) _ else harden5 Cp (Cp _) _) =
             (if h + 1 < 12 then harden4 Cb (Cb _) _ else harden5 Cb (Cb _) _)
      rw [hp]; split_ifs
      · exact hh4 _
      · exact hh5 _
  have hcap_base : treeNode C_prog (honestLeafFn C_prog perm m salts) CAP_START =
      treeNode C_base (idealLeafFn9 C_base perm m₀ sOpen positions y8) CAP_START :=
    funext fun u => htree_eq CAP_START (le_refl _) u
  apply Prod.ext
  · unfold specRoot specRootIdeal9; rw [hcap_base]
  · unfold specOpen specOpenIdeal9 specOpenFromTree; dsimp only
    have hs_map : (positions.sort (· ≤ ·)).map salts = (positions.sort (· ≤ ·)).map sOpen :=
      List.map_congr_left fun i hi => by simp [salts, mergeSalts, (Finset.mem_sort _).mp hi]
    rw [hs_map, hcap_base]
    rw [collectSiblings_congr_binCap _ _ _ _ (fun h hh u => htree_eq h (le_of_lt hh) u) (fun _ _ _ => rfl)]

/-! ### Part 5: Post-Cache Three-Case Bound Under `¬ CacheHasCollision cache₃` -/

/-- Event A: some hidden `(i, sHid i)` has a complete cached 9-step chain inside `advKeys`. -/
def EventCompleteChain (perm : Perm) (cache₃ : CompressionCache) (advKeys : Finset (BitVec 512))
    (m₀ m₁ : Message) (positions : Positions) (sHid : Index → Salt) : Prop :=
  ∃ i : Index, i ∉ positions ∧ ∃ b : Bool, ∀ k : Fin 9,
    let x := leafChainInput perm (tableExtending cache₃ (fun _ => 0)) (sHid i) i (if b then m₁ i else m₀ i) k.val
    x ∈ advKeys ∧ cache₃ x ≠ none

/-- Event B: some fresh tag-`k` evaluation hits `targetDigests`. -/
def EventUnchainedHit (perm : Perm) (cache₃ : CompressionCache) (targetDigests : Finset Digest)
    (m₀ m₁ : Message) (sHid : Index → Salt) (table : Compression) : Prop :=
  let C := tableExtending cache₃ table
  ∃ b : Bool, ∃ i : Index, ∃ k : Fin 8,
    let xk := leafChainInput perm C (sHid i) i (if b then m₁ i else m₀ i) k.val
    cache₃ xk = none ∧ table xk ∈ targetDigests

/-- Event C: two distinct indices collide on a fresh tag-`k` evaluation. -/
def EventFreshCollision (perm : Perm) (cache₃ : CompressionCache) (m₀ m₁ : Message)
    (sHid : Index → Salt) (table : Compression) : Prop :=
  let C := tableExtending cache₃ table
  ∃ b : Bool, ∃ i₁ i₂ : Index, i₁ ≠ i₂ ∧ ∃ k : Fin 8,
    let x1 := leafChainInput perm C (sHid i₁) i₁ (if b then m₁ i₁ else m₀ i₁) k.val
    let x2 := leafChainInput perm C (sHid i₂) i₂ (if b then m₁ i₂ else m₀ i₂) k.val
    x1 ≠ x2 ∧ table x1 = table x2

/-- Injectivity of cached lookups through `tableExtending` (no Range-typed values cross between
different queries, which keeps kernel checking cheap). -/
theorem cache_inj_of_tableExtending_eq' (cache₃ : CompressionCache)
    (hnoColl : ¬ CacheHasCollision cache₃) (t : Compression)
    (x1 x2 : BitVec COMPRESSION_INPUT_LENGTH)
    (h1n : cache₃ x1 ≠ none) (h2n : cache₃ x2 ≠ none)
    (hlow : tableExtending cache₃ t x1 = tableExtending cache₃ t x2) :
    x1 = x2 := by
  cases hg1 : cache₃ x1 with
  | none => exact absurd hg1 h1n
  | some y1 =>
    cases hg2 : cache₃ x2 with
    | none => exact absurd hg2 h2n
    | some y2 =>
      have hy : y1 = y2 := (tableExtending_of_some cache₃ t x1 y1 hg1).symm.trans
        (hlow.trans (tableExtending_of_some cache₃ t x2 y2 hg2))
      exact cache_lookup_eq_of_noCollision hnoColl hg1 ⟨y2, hg2, by rw [hy]⟩

/-- Deterministic reduction: under `¬ CacheHasCollision cache₃`, any failure of `Good27` or
hit of `marked27` in `cache₃` implies `EventCompleteChain ∨ EventUnchainedHit ∨ EventFreshCollision`. -/
theorem post_cache_bad_implies_events (perm : Perm)
    (cache₁ cache₃ : CompressionCache) (hmono₁₃ : ∀ x y, cache₁ x = some y → cache₃ x = some y)
    (advKeys allKeys : Finset (BitVec 512))
    (m₀ m₁ : Message) (sOpen sHid : Index → Salt) (positions : Positions) (table : Compression)
    (hall_cov : ∀ x, cache₃ x ≠ none → x ∈ allKeys)
    (hadv_sub : ∀ x, cache₃ x ≠ none → x ∉ advKeys → IsLeafTag x →
      IsOpenLeafKey perm cache₃ m₀ sOpen positions x)
    (hopen_cov : ∀ i : Index, i ∈ positions → ∀ k : Fin 9,
      cache₃ (leafChainInput perm (tableExtending cache₃ (fun _ => 0)) (sOpen i) i (m₀ i) k.val) ≠ none)
    (hnoColl : ¬ CacheHasCollision cache₃)
    (hbad : ¬ Good27 perm (tableExtending cache₃ table) cache₁ m₀ m₁ sOpen positions sHid ∨
      ∃ x, cache₃ x ≠ none ∧
        marked27 perm (tableExtending cache₃ table) m₀ m₁ positions sHid (.inr (.inl x)) = true) :
    let targetDigests : Finset Digest :=
      allKeys.image low256Input ∪ allKeys.image (fun z => (cache₃ z).getD 0)
    EventCompleteChain perm cache₃ advKeys m₀ m₁ positions sHid ∨
    EventUnchainedHit perm cache₃ targetDigests m₀ m₁ sHid table ∨
    EventFreshCollision perm cache₃ m₀ m₁ sHid table := by
  classical
  intro targetDigests
  let C := tableExtending cache₃ table
  let C0 := tableExtending cache₃ (fun _ => 0)
  have hnoColl_eq : ∀ x₁ x₂ y, cache₃ x₁ = some y → cache₃ x₂ = some y → x₁ = x₂ :=
    fun _ _ y h1 h2 => cache_lookup_eq_of_noCollision hnoColl h1 ⟨y, h2, HEq.rfl⟩
  -- Helper: handle a hit `cache₃ (leafPre8 perm C (sHid i) i (msg b i)) ≠ none` for `i ∉ positions`
  have hhit_case : ∀ (b : Bool) (i : Index), i ∉ positions →
      cache₃ (leafPre8 perm C (sHid i) i (if b then m₁ i else m₀ i)) ≠ none →
      EventCompleteChain perm cache₃ advKeys m₀ m₁ positions sHid ∨
      EventUnchainedHit perm cache₃ targetDigests m₀ m₁ sHid table := by
    intro b i hi h8
    let e := if b then m₁ i else m₀ i
    by_cases hall9 : ∀ k : Fin 9, cache₃ (leafChainInput perm C (sHid i) i e k.val) ≠ none
    · left
      have heq0 : ∀ k : Fin 9,
          leafChainInput perm C0 (sHid i) i e k.val = leafChainInput perm C (sHid i) i e k.val := by
        intro k
        have hgo : ∀ m < 9, leafChainInput perm C0 (sHid i) i e m = leafChainInput perm C (sHid i) i e m := by
          intro m
          induction m with
          | zero => intro _; simp only [leafChainInput]
          | succ j ih =>
            intro hj
            have hprev := ih (by omega)
            have hcj := hall9 ⟨j, by omega⟩
            cases hget : cache₃ (leafChainInput perm C (sHid i) i e j) with
            | none => exact absurd hget hcj
            | some y =>
              conv_lhs => unfold leafChainInput
              conv_rhs => unfold leafChainInput
              rw [hprev]
              simp only [C0, C, tableExtending, hget, Option.getD_some]
        exact hgo k.val k.isLt
      have hnot_open : ∀ k : Fin 9, ¬ IsOpenLeafKey perm cache₃ m₀ sOpen positions (leafChainInput perm C0 (sHid i) i e k.val) := by
        intro k ⟨i', hi', k', heqk, hcov'⟩
        have htag : leafStepTag k = leafStepTag k' := by
          have := congrArg tagByte heqk
          rwa [tagByte_leafChainInput, tagByte_leafChainInput] at this
        have hkk : k = k' := leafStepTag_inj htag
        subst hkk
        have hind : ∀ (m : Nat) (hm : m < 9),
            (∀ j : Fin 9, j.val ≤ m → cache₃ (leafChainInput perm C0 (sOpen i') i' (m₀ i') j.val) ≠ none) →
            leafChainInput perm C0 (sHid i) i e m = leafChainInput perm C0 (sOpen i') i' (m₀ i') m → False := by
          intro m
          induction m with
          | zero =>
            intro _ _ heq0'
            have hidx := congrArg (fun v : BitVec 512 => (v.extractLsb' 384 24).toNat) heq0'
            unfold leafChainInput at hidx
            rw [leafCall0Input_index, leafCall0Input_index] at hidx
            have : i = i' := Fin.ext hidx
            exact hi (this ▸ hi')
          | succ j ih =>
            intro hj hcov_m heqs
            have hlow := congrArg low256Input heqs
            rw [low256Input_leafChainInput_succ, low256Input_leafChainInput_succ] at hlow
            have h1 : cache₃ (leafChainInput perm C0 (sHid i) i e j) ≠ none := by
              rw [heq0 ⟨j, by omega⟩]; exact hall9 ⟨j, by omega⟩
            have h2 := hcov_m ⟨j, by omega⟩ (by dsimp only; omega)
            exact ih (by omega) (fun r hr => hcov_m r (by omega))
              (cache_inj_of_tableExtending_eq' cache₃ hnoColl (fun _ => 0) _ _ h1 h2 hlow)
        exact hind k.val k.isLt hcov' heqk
      refine ⟨i, hi, b, fun k => ?_⟩
      have hne : cache₃ (leafChainInput perm C0 (sHid i) i e k.val) ≠ none := by
        rw [heq0 k]; exact hall9 k
      refine ⟨?_, hne⟩
      by_contra hnot
      have hlt : IsLeafTag (leafChainInput perm C0 (sHid i) i e k.val) := ⟨k, tagByte_leafChainInput perm _ _ _ _ k⟩
      exact hnot_open k (hadv_sub _ hne hnot hlt)
    · right
      push Not at hall9
      obtain ⟨k0, hk0⟩ := hall9
      -- Find largest k < 8 with cache₃ (x_k) = none and cache₃ (x_{k+1}) ≠ none
      have hexist : ∃ k : Fin 8,
          cache₃ (leafChainInput perm C (sHid i) i e k.val) = none ∧
          cache₃ (leafChainInput perm C (sHid i) i e (k.val + 1)) ≠ none := by
        have hclimb : ∀ d, d ≤ 8 →
            cache₃ (leafChainInput perm C (sHid i) i e (8 - d)) = none →
            ∃ k : Fin 8,
              cache₃ (leafChainInput perm C (sHid i) i e k.val) = none ∧
              cache₃ (leafChainInput perm C (sHid i) i e (k.val + 1)) ≠ none := by
          intro d
          induction d with
          | zero => intro _ h0; exact absurd h0 h8
          | succ d ih =>
            intro hd hnone
            by_cases hnxt : cache₃ (leafChainInput perm C (sHid i) i e (8 - d)) = none
            · exact ih (by omega) hnxt
            · refine ⟨⟨8 - (d + 1), by omega⟩, hnone, ?_⟩
              have heq_idx : 8 - (d + 1) + 1 = 8 - d := by omega
              rw [heq_idx]; exact hnxt
        have hk0_lt : k0.val < 8 := by
          by_contra hge
          have h8' : k0.val = 8 := by omega
          rw [h8'] at hk0; exact h8 hk0
        have heq_k0 : 8 - (8 - k0.val) = k0.val := by omega
        exact hclimb (8 - k0.val) (by omega) (by rw [heq_k0]; exact hk0)
      obtain ⟨k, hnone, hnext_ne⟩ := hexist
      refine ⟨b, i, k, hnone, ?_⟩
      have hmem_all : leafChainInput perm C (sHid i) i e (k.val + 1) ∈ allKeys := hall_cov _ hnext_ne
      have hlow : low256Input (leafChainInput perm C (sHid i) i e (k.val + 1)) =
          table (leafChainInput perm C (sHid i) i e k.val) := by
        rw [low256Input_leafChainInput_succ]
        change (cache₃ (leafChainInput perm C (sHid i) i e k.val)).getD (table (leafChainInput perm C (sHid i) i e k.val)) = _
        rw [hnone]; rfl
      rw [← hlow]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmem_all)
  -- Dispatch on the source of `hbad`
  rcases hbad with hng | ⟨x, hx3, hmk⟩
  · unfold Good27 at hng
    by_cases h1 : ∀ x, cache₁ x ≠ none → marked27 perm C m₀ m₁ positions sHid (.inr (.inl x)) = false
    · by_cases h2 : ∀ b : Bool, ∀ i₁ i₂ : Index, i₁ ∉ positions → i₂ ∉ positions → i₁ ≠ i₂ →
          leafPre8 perm C (sHid i₁) i₁ (if b then m₁ i₁ else m₀ i₁) ≠
          leafPre8 perm C (sHid i₂) i₂ (if b then m₁ i₂ else m₀ i₂)
      · -- Clause 3 failed: open-hidden collision
        have h3 : ¬ ∀ b : Bool, ∀ i i' : Index, i ∈ positions → i' ∉ positions →
            leafPre8 perm C (sOpen i) i (m₀ i) ≠
            leafPre8 perm C (sHid i') i' (if b then m₁ i' else m₀ i') := fun h3 => hng ⟨h1, h2, h3⟩
        push Not at h3
        obtain ⟨b, i, i', hi, hi', hEq⟩ := h3
        have hopen_eq : leafPre8 perm C (sOpen i) i (m₀ i) = leafPre8 perm C0 (sOpen i) i (m₀ i) :=
          leafChainInput_mono_cache perm (fun _ _ h => h) (sOpen i) i (m₀ i) 8 (by decide)
            (fun m hm => hopen_cov i hi ⟨m, by omega⟩) table
        have hne3 : cache₃ (leafPre8 perm C (sHid i') i' (if b then m₁ i' else m₀ i')) ≠ none := by
          rw [← hEq, hopen_eq]; exact hopen_cov i hi ⟨8, by decide⟩
        rcases hhit_case b i' hi' hne3 with hA | hB
        · exact Or.inl hA
        · exact Or.inr (Or.inl hB)
      · -- Clause 2 failed: hidden-hidden collision
        push Not at h2
        obtain ⟨b, i₁, i₂, hi₁, hi₂, hne, hEq8⟩ := h2
        let e1 := if b then m₁ i₁ else m₀ i₁
        let e2 := if b then m₁ i₂ else m₀ i₂
        have hne0 : leafChainInput perm C (sHid i₁) i₁ e1 0 ≠ leafChainInput perm C (sHid i₂) i₂ e2 0 := by
          intro h0
          have hidx := congrArg (fun v : BitVec 512 => (v.extractLsb' 384 24).toNat) h0
          unfold leafChainInput at hidx
          rw [leafCall0Input_index, leafCall0Input_index] at hidx
          exact hne (Fin.ext hidx)
        -- Find first k < 8 where inputs differ yet outputs match
        have hex : ∃ k : Fin 8,
            leafChainInput perm C (sHid i₁) i₁ e1 k.val ≠ leafChainInput perm C (sHid i₂) i₂ e2 k.val ∧
            C (leafChainInput perm C (sHid i₁) i₁ e1 k.val) = C (leafChainInput perm C (sHid i₂) i₂ e2 k.val) := by
          have hclimb : ∀ m, m ≤ 8 →
              leafChainInput perm C (sHid i₁) i₁ e1 m = leafChainInput perm C (sHid i₂) i₂ e2 m →
              ∃ k : Fin 8,
                leafChainInput perm C (sHid i₁) i₁ e1 k.val ≠ leafChainInput perm C (sHid i₂) i₂ e2 k.val ∧
                C (leafChainInput perm C (sHid i₁) i₁ e1 k.val) = C (leafChainInput perm C (sHid i₂) i₂ e2 k.val) := by
            intro m
            induction m with
            | zero => intro _ h0; exact absurd h0 hne0
            | succ j ih =>
              intro hj heqs
              by_cases hprev : leafChainInput perm C (sHid i₁) i₁ e1 j = leafChainInput perm C (sHid i₂) i₂ e2 j
              · exact ih (by omega) hprev
              · refine ⟨⟨j, by omega⟩, hprev, ?_⟩
                have hlow := congrArg low256Input heqs
                rwa [low256Input_leafChainInput_succ, low256Input_leafChainInput_succ] at hlow
          exact hclimb 8 (le_refl _) hEq8
        obtain ⟨k, hxk_ne, hCk_eq⟩ := hex
        set x1 := leafChainInput perm C (sHid i₁) i₁ e1 k.val
        set x2 := leafChainInput perm C (sHid i₂) i₂ e2 k.val
        cases hc1 : cache₃ x1 with
        | none =>
          cases hc2 : cache₃ x2 with
          | none =>
            right; right
            refine ⟨b, i₁, i₂, hne, k, hxk_ne, ?_⟩
            simpa only [C, tableExtending, hc1, hc2, Option.getD_none] using hCk_eq
          | some y2 =>
            right; left
            refine ⟨b, i₁, k, hc1, ?_⟩
            have hte : table x1 = y2 := by
              simpa only [C, tableExtending, hc1, hc2, Option.getD_none, Option.getD_some] using hCk_eq
            rw [hte]
            have hx2_all : x2 ∈ allKeys := hall_cov x2 (by rw [hc2]; simp)
            have hy2_eq : y2 = (cache₃ x2).getD 0 := by simp [hc2]
            rw [hy2_eq]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx2_all)
        | some y1 =>
          cases hc2 : cache₃ x2 with
          | none =>
            right; left
            refine ⟨b, i₂, k, hc2, ?_⟩
            have hte : table x2 = y1 := by
              simpa only [C, tableExtending, hc1, hc2, Option.getD_none, Option.getD_some] using hCk_eq.symm
            rw [hte]
            have hx1_all : x1 ∈ allKeys := hall_cov x1 (by rw [hc1]; simp)
            have hy1_eq : y1 = (cache₃ x1).getD 0 := by simp [hc1]
            rw [hy1_eq]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx1_all)
          | some y2 =>
            exact absurd (cache_inj_of_tableExtending_eq' cache₃ hnoColl table x1 x2
              (by rw [hc1]; exact Option.some_ne_none _) (by rw [hc2]; exact Option.some_ne_none _)
              hCk_eq) hxk_ne
    · -- Clause 1 failed: hit in cache₁ ⊆ cache₃
      push Not at h1
      obtain ⟨x, hx1, hmk⟩ := h1
      cases hg1 : cache₁ x with
      | none => exact absurd hg1 hx1
      | some y =>
        have hx3 : cache₃ x ≠ none := ne_none_of_eq_some (hmono₁₃ x y hg1)
        have hmk_true : marked27 perm C m₀ m₁ positions sHid (.inr (.inl x)) = true :=
          Bool.eq_true_of_not_eq_false hmk
        unfold marked27 at hmk_true
        simp only [decide_eq_true_eq] at hmk_true
        obtain ⟨i, hi, rfl | rfl⟩ := hmk_true
        · rcases hhit_case false i hi hx3 with hA | hB
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
        · rcases hhit_case true i hi hx3 with hA | hB
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
  · -- Clause 4: hit in cache₃
    unfold marked27 at hmk
    simp only [decide_eq_true_eq] at hmk
    obtain ⟨i, hi, rfl | rfl⟩ := hmk
    · rcases hhit_case false i hi hx3 with hA | hB
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
    · rcases hhit_case true i hi hx3 with hA | hB
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)

/-! ### Quantitative Bounds on Events A, B, C -/

private theorem cache_eq_of_tableExtending_eq (cache₃ : CompressionCache)
    (hnoColl : ¬ CacheHasCollision cache₃)
    (x1 x2 : BitVec COMPRESSION_INPUT_LENGTH)
    (h1n : cache₃ x1 ≠ none) (h2n : cache₃ x2 ≠ none)
    (hlow : tableExtending cache₃ (fun _ => 0) x1 = tableExtending cache₃ (fun _ => 0) x2) :
    x1 = x2 := by
  cases hg1 : cache₃ x1 with
  | none => exact absurd hg1 h1n
  | some y1 =>
    cases hg2 : cache₃ x2 with
    | none => exact absurd hg2 h2n
    | some y2 =>
      have h1e : tableExtending cache₃ (fun _ => 0) x1 = y1 :=
        tableExtending_of_some cache₃ (fun _ => 0) x1 y1 hg1
      have h2e : tableExtending cache₃ (fun _ => 0) x2 = y2 :=
        tableExtending_of_some cache₃ (fun _ => 0) x2 y2 hg2
      have hy : y1 = y2 := h1e.symm.trans (hlow.trans h2e)
      exact cache_lookup_eq_of_noCollision hnoColl hg1 ⟨y2, hg2, by rw [hy]⟩

private theorem eventCompleteChain_card_bound (perm : Perm) (cache₃ : CompressionCache) (advKeys : Finset (BitVec 512))
    (hnoColl : ¬ CacheHasCollision cache₃) (m₀ m₁ : Message) (positions : Positions) :
    ∃ chainPairs : Finset (Index × Salt),
      9 * chainPairs.card ≤ advKeys.card ∧
      ∀ (i : Index) (s : Salt),
        (i ∉ positions ∧ ∃ b : Bool, ∀ k : Fin 9,
          let x := leafChainInput perm (tableExtending cache₃ (fun _ => 0)) s i (if b then m₁ i else m₀ i) k.val
          x ∈ advKeys ∧ cache₃ x ≠ none) →
        (i, s) ∈ chainPairs := by
  classical
  let C0 := tableExtending cache₃ (fun _ => 0)
  let hasChain (p : Index × Salt) : Prop :=
    p.1 ∉ positions ∧ ∃ b : Bool, ∀ k : Fin 9,
      let x := leafChainInput perm C0 p.2 p.1 (if b then m₁ p.1 else m₀ p.1) k.val
      x ∈ advKeys ∧ cache₃ x ≠ none
  have hLpos : 0 < LENGTH := by unfold LENGTH LOG_LENGTH; positivity
  let candPairs : Finset (Index × Salt) :=
    advKeys.image fun x =>
      let idxNat := (x.extractLsb' 384 24).toNat
      if h : idxNat < LENGTH then (⟨idxNat, h⟩, x.extractLsb' 256 117) else (⟨0, hLpos⟩, 0#117)
  let chainPairs : Finset (Index × Salt) := candPairs.filter (fun p => hasChain p)
  have hmem_chain : ∀ (i : Index) (s : Salt), hasChain (i, s) → (i, s) ∈ chainPairs := by
    intro i s hcs
    refine Finset.mem_filter.mpr ⟨?_, hcs⟩
    obtain ⟨_, b, hall⟩ := hcs
    have hx0 : leafCall0Input (leafEHash perm (if b then m₁ i else m₀ i)) s i ∈ advKeys :=
      (hall ⟨0, Nat.zero_lt_succ 8⟩).1
    refine Finset.mem_image.mpr ⟨leafCall0Input (leafEHash perm (if b then m₁ i else m₀ i)) s i, hx0, ?_⟩
    simp only [leafCall0Input_index, i.isLt, ↓reduceDIte, leafCall0Input_salt, Fin.eta]
  have hcard9_aux : ∀ (S : Finset (Index × Salt)), (∀ p ∈ S, hasChain p) → 9 * S.card ≤ advKeys.card := by
    intro S hS
    let wit (p : Index × Salt) : Bool :=
      if h : ∃ b : Bool, ∀ k : Fin 9,
          leafChainInput perm C0 p.2 p.1 (if b then m₁ p.1 else m₀ p.1) k.val ∈ advKeys ∧
          cache₃ (leafChainInput perm C0 p.2 p.1 (if b then m₁ p.1 else m₀ p.1) k.val) ≠ none
      then Classical.choose h else false
    let f : (Index × Salt) × Fin 9 → BitVec 512 := fun ⟨p, k⟩ =>
      leafChainInput perm C0 p.2 p.1 (if wit p then m₁ p.1 else m₀ p.1) k.val
    have hspec : ∀ p ∈ S, ∀ k : Fin 9,
        f (p, k) ∈ advKeys ∧ cache₃ (f (p, k)) ≠ none := by
      intro p hp k
      have hcp : ∃ b : Bool, ∀ k : Fin 9,
          leafChainInput perm C0 p.2 p.1 (if b then m₁ p.1 else m₀ p.1) k.val ∈ advKeys ∧
          cache₃ (leafChainInput perm C0 p.2 p.1 (if b then m₁ p.1 else m₀ p.1) k.val) ≠ none :=
        (hS p hp).2
      have hwit : wit p = Classical.choose hcp := by simp only [wit, hcp, ↓reduceDIte]
      dsimp only [f]
      rw [hwit]
      exact Classical.choose_spec hcp k
    let dom : Finset ((Index × Salt) × Fin 9) := S ×ˢ (Finset.univ : Finset (Fin 9))
    have hmaps : Set.MapsTo f (dom : Set _) (advKeys : Set _) := by
      intro ⟨p, k⟩ hpk
      simp only [dom, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hpk
      exact (hspec p hpk k).1
    have hinj : Set.InjOn f (dom : Set _) := by
      intro ⟨p₁, k₁⟩ h1 ⟨p₂, k₂⟩ h2 heq
      simp only [dom, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at h1 h2
      have htag : leafStepTag k₁ = leafStepTag k₂ := by
        have := congrArg tagByte heq
        rwa [tagByte_leafChainInput, tagByte_leafChainInput] at this
      have hk : k₁ = k₂ := leafStepTag_inj htag
      subst hk
      have hback : ∀ (m : Nat) (hm : m < 9),
          leafChainInput perm C0 p₁.2 p₁.1 (if wit p₁ then m₁ p₁.1 else m₀ p₁.1) m =
          leafChainInput perm C0 p₂.2 p₂.1 (if wit p₂ then m₁ p₂.1 else m₀ p₂.1) m →
          p₁ = p₂ := by
        intro m
        induction m with
        | zero =>
          intro _ h0
          unfold leafChainInput at h0
          have hidx := congrArg (fun v : BitVec 512 => (v.extractLsb' 384 24).toNat) h0
          have hsalt := congrArg (fun v : BitVec 512 => v.extractLsb' 256 117) h0
          rw [leafCall0Input_index, leafCall0Input_index] at hidx
          rw [leafCall0Input_salt, leafCall0Input_salt] at hsalt
          exact Prod.ext (Fin.ext hidx) hsalt
        | succ j ih =>
          intro hj hs
          have hlow := congrArg low256Input hs
          rw [low256Input_leafChainInput_succ, low256Input_leafChainInput_succ] at hlow
          exact ih (by omega) (cache_eq_of_tableExtending_eq cache₃ hnoColl _ _
            (hspec p₁ h1 ⟨j, by omega⟩).2 (hspec p₂ h2 ⟨j, by omega⟩).2 hlow)
      exact Prod.ext (hback k₁.val k₁.isLt heq) rfl
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    simp only [dom, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
    omega
  exact ⟨chainPairs, hcard9_aux chainPairs fun _ hp => (Finset.mem_filter.mp hp).2, hmem_chain⟩

/-- Event A bound: at most `advKeys.card / 9` distinct `(i, s)` pairs can own a complete
9-step chain in `advKeys` under `¬ CacheHasCollision cache₃`, giving hit prob
`≤ (advKeys.card / 9) / 2^117`. -/
theorem eventCompleteChain_prob_le (perm : Perm) (cache₃ : CompressionCache) (advKeys : Finset (BitVec 512))
    (hnoColl : ¬ CacheHasCollision cache₃) (m₀ m₁ : Message) (positions : Positions) :
    Pr{let sHid ← $ᵗ (Index → Salt)}[EventCompleteChain perm cache₃ advKeys m₀ m₁ positions sHid] ≤
      ((advKeys.card / 9 : Nat) : ENNReal) / 2 ^ 117 := by
  obtain ⟨chainPairs, hcard9, hmem_chain⟩ :=
    eventCompleteChain_card_bound perm cache₃ advKeys hnoColl m₀ m₁ positions
  have hsub : Pr{let sHid ← $ᵗ (Index → Salt)}[EventCompleteChain perm cache₃ advKeys m₀ m₁ positions sHid] ≤
      Pr{let sHid ← $ᵗ (Index → Salt)}[∃ p : chainPairs, sHid p.1.1 = p.1.2] := by
    apply prEvent_do_mono
    rintro sHid _ ⟨i, hi, b, hall⟩
    exact ⟨⟨(i, sHid i), hmem_chain i (sHid i) ⟨hi, b, hall⟩⟩, rfl⟩
  calc Pr{let sHid ← $ᵗ (Index → Salt)}[EventCompleteChain perm cache₃ advKeys m₀ m₁ positions sHid]
      ≤ (Fintype.card chainPairs : ENNReal) * ((1 : ENNReal) / 2 ^ 117) :=
        hsub.trans (prEvent_exists_le_card_mul _ _ fun p =>
          (prEvent_uniform_fun_bitvec_eval (D := Index) (w := 117) p.1.1 p.1.2).le)
    _ = (chainPairs.card : ENNReal) / 2 ^ 117 := by rw [Fintype.card_coe, mul_one_div]
    _ ≤ ((advKeys.card / 9 : Nat) : ENNReal) / 2 ^ 117 := by
        apply ENNReal.div_le_div_right
        exact_mod_cast (show chainPairs.card ≤ advKeys.card / 9 by omega)

/-- Event B bound: for any fixed `sHid`, each `(b, i, k)` evaluates a fresh uniform 256-bit
digest on tag `leafStepTag k` (independent of `x_k` via `evalDist_splitTag`), so hitting
`targetDigests` has prob `≤ 16 * LENGTH * targetDigests.card / 2^256`. -/
theorem eventUnchainedHit_prob_le (perm : Perm) (cache₃ : CompressionCache) (targetDigests : Finset Digest)
    (m₀ m₁ : Message) (sHid : Index → Salt) :
    Pr{let table ← $ᵗ Compression}[EventUnchainedHit perm cache₃ targetDigests m₀ m₁ sHid table] ≤
      ((16 * LENGTH * targetDigests.card : Nat) : ENNReal) / 2 ^ 256 := by
  have hsingle : ∀ (b : Bool) (i : Index) (k : Fin 8),
      Pr{let table ← $ᵗ Compression}[
        cache₃ (leafChainInput perm (tableExtending cache₃ table) (sHid i) i (if b then m₁ i else m₀ i) k.val) = none ∧
        table (leafChainInput perm (tableExtending cache₃ table) (sHid i) i (if b then m₁ i else m₀ i) k.val) ∈ targetDigests] ≤
      (targetDigests.card : ENNReal) / 2 ^ 256 := by
    intro b i k
    let tag := leafStepTag ⟨k.val, by omega⟩
    let e := if b then m₁ i else m₀ i
    have hsplit := (EvalDistEq.of_evalDist_eq (evalDist_splitTag tag
      (fun table => pure (cache₃ (leafChainInput perm (tableExtending cache₃ table) (sHid i) i e k.val) = none ∧
        table (leafChainInput perm (tableExtending cache₃ table) (sHid i) i e k.val) ∈ targetDigests)))).prEvent_eq id
    have hlhs_eq : prEvent (id <$> (do let table ← $ᵗ Compression; pure (
        cache₃ (leafChainInput perm (tableExtending cache₃ table) (sHid i) i e k.val) = none ∧
        table (leafChainInput perm (tableExtending cache₃ table) (sHid i) i e k.val) ∈ targetDigests))) =
      Pr{let table ← $ᵗ Compression}[
        cache₃ (leafChainInput perm (tableExtending cache₃ table) (sHid i) i e k.val) = none ∧
        table (leafChainInput perm (tableExtending cache₃ table) (sHid i) i e k.val) ∈ targetDigests] := by
      rw [id_map, bind_pure_eq_map]
    rw [← hlhs_eq, ← hsplit, id_map]
    apply prEvent_bind_le_const_of_support; intro tLo _
    let xk := leafChainInput perm (tableExtending cache₃ tLo) (sHid i) i e k.val
    have hxk_eq : ∀ tHi : Compression,
        leafChainInput perm (tableExtending cache₃ (splitTag tag tLo tHi)) (sHid i) i e k.val = xk := fun tHi =>
      leafChainInput_congr_lt perm _ _ _ _ _ k.val (by omega) fun z ⟨j, hj, htz⟩ => by
        have hne : tagByte z ≠ tag := by
          rw [htz]; intro heq
          have hEq := leafStepTag_inj heq
          have : j.val = k.val := congrArg Fin.val hEq
          omega
        simp only [tableExtending, splitTag_eq_lo tag tLo tHi z hne]
    have htag_xk : tagByte xk = tag := tagByte_leafChainInput perm _ _ _ _ ⟨k.val, by omega⟩
    have hrew : prEvent (do
        let tHi ← $ᵗ Compression
        pure (cache₃ (leafChainInput perm (tableExtending cache₃ (splitTag tag tLo tHi)) (sHid i) i e k.val) = none ∧
              splitTag tag tLo tHi (leafChainInput perm (tableExtending cache₃ (splitTag tag tLo tHi)) (sHid i) i e k.val) ∈ targetDigests)) =
        Pr{let tHi ← $ᵗ Compression}[cache₃ xk = none ∧ tHi xk ∈ targetDigests] := by
      rw [bind_pure_eq_map]
      exact prEvent_congr_of_support ($ᵗ Compression) _ _ fun tHi _ => by
        have h1' : (leafChainInput perm (tableExtending cache₃ (splitTag tag tLo tHi)) (sHid i) i e k.val : BitVec COMPRESSION_INPUT_LENGTH) =
            (xk : BitVec COMPRESSION_INPUT_LENGTH) := hxk_eq tHi
        rw [h1', splitTag_eq_hi tag tLo tHi xk htag_xk]
    rw [hrew]
    have hsub : Pr{let tHi ← $ᵗ Compression}[cache₃ xk = none ∧ tHi xk ∈ targetDigests] ≤
        Pr{let tHi ← $ᵗ Compression}[∃ y : targetDigests, tHi xk = y.1] :=
      prEvent_do_mono _ _ _ fun tHi _ h => ⟨⟨tHi xk, h.2⟩, rfl⟩
    calc Pr{let tHi ← $ᵗ Compression}[cache₃ xk = none ∧ tHi xk ∈ targetDigests]
        ≤ (Fintype.card targetDigests : ENNReal) * ((1 : ENNReal) / 2 ^ 256) :=
          hsub.trans (prEvent_exists_le_card_mul _ _ fun y =>
            (prEvent_uniform_fun_bitvec_eval (D := BitVec COMPRESSION_INPUT_LENGTH) (w := 256) xk y.1).le)
      _ = (targetDigests.card : ENNReal) / 2 ^ 256 := by rw [Fintype.card_coe, mul_one_div]
  calc Pr{let table ← $ᵗ Compression}[EventUnchainedHit perm cache₃ targetDigests m₀ m₁ sHid table]
      ≤ (Fintype.card Bool : ENNReal) *
          ((Fintype.card Index : ENNReal) *
            ((Fintype.card (Fin 8) : ENNReal) * ((targetDigests.card : ENNReal) / 2 ^ 256))) :=
        prEvent_exists_le_card_mul _ _ fun b =>
          prEvent_exists_le_card_mul _ _ fun i =>
            prEvent_exists_le_card_mul _ _ fun k => hsingle b i k
    _ = ((16 * LENGTH * targetDigests.card : Nat) : ENNReal) / 2 ^ 256 := by
        simp only [Fintype.card_bool, Fintype.card_fin, Nat.cast_ofNat]
        rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
        congr 1; push_cast; ring

/-- Event C bound: for any fixed `sHid`, each `(b, i₁, i₂, k)` with `x₁ ≠ x₂` evaluates two
distinct fresh cells on tag `leafStepTag k`, colliding with prob `≤ 1 / 2^256`. -/
theorem eventFreshCollision_prob_le (perm : Perm) (cache₃ : CompressionCache) (m₀ m₁ : Message)
    (sHid : Index → Salt) :
    Pr{let table ← $ᵗ Compression}[EventFreshCollision perm cache₃ m₀ m₁ sHid table] ≤
      ((16 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256 := by
  have hsingle : ∀ (b : Bool) (i₁ i₂ : Index) (k : Fin 8),
      Pr{let table ← $ᵗ Compression}[
        let C := tableExtending cache₃ table
        let x1 := leafChainInput perm C (sHid i₁) i₁ (if b then m₁ i₁ else m₀ i₁) k.val
        let x2 := leafChainInput perm C (sHid i₂) i₂ (if b then m₁ i₂ else m₀ i₂) k.val
        x1 ≠ x2 ∧ table x1 = table x2] ≤
      (1 : ENNReal) / 2 ^ 256 := by
    intro b i₁ i₂ k
    let tag := leafStepTag ⟨k.val, by omega⟩
    let e1 := if b then m₁ i₁ else m₀ i₁
    let e2 := if b then m₁ i₂ else m₀ i₂
    have hsplit := (EvalDistEq.of_evalDist_eq (evalDist_splitTag tag
      (fun table => pure (
        let C := tableExtending cache₃ table
        let x1 := leafChainInput perm C (sHid i₁) i₁ e1 k.val
        let x2 := leafChainInput perm C (sHid i₂) i₂ e2 k.val
        x1 ≠ x2 ∧ table x1 = table x2)))).prEvent_eq id
    have hlhs_eq : prEvent (id <$> (do let table ← $ᵗ Compression; pure (
        let C := tableExtending cache₃ table
        let x1 := leafChainInput perm C (sHid i₁) i₁ e1 k.val
        let x2 := leafChainInput perm C (sHid i₂) i₂ e2 k.val
        x1 ≠ x2 ∧ table x1 = table x2))) =
      Pr{let table ← $ᵗ Compression}[
        let C := tableExtending cache₃ table
        let x1 := leafChainInput perm C (sHid i₁) i₁ e1 k.val
        let x2 := leafChainInput perm C (sHid i₂) i₂ e2 k.val
        x1 ≠ x2 ∧ table x1 = table x2] := by
      rw [id_map, bind_pure_eq_map]
    rw [← hlhs_eq, ← hsplit, id_map]
    apply prEvent_bind_le_const_of_support; intro tLo _
    let x1 := leafChainInput perm (tableExtending cache₃ tLo) (sHid i₁) i₁ e1 k.val
    let x2 := leafChainInput perm (tableExtending cache₃ tLo) (sHid i₂) i₂ e2 k.val
    have hx1_eq : ∀ tHi : Compression,
        leafChainInput perm (tableExtending cache₃ (splitTag tag tLo tHi)) (sHid i₁) i₁ e1 k.val = x1 := fun tHi =>
      leafChainInput_congr_lt perm _ _ _ _ _ k.val (by omega) fun z ⟨j, hj, htz⟩ => by
        have hne : tagByte z ≠ tag := by
          rw [htz]; intro heq; have : j.val = k.val := congrArg Fin.val (leafStepTag_inj heq); omega
        simp only [tableExtending, splitTag_eq_lo tag tLo tHi z hne]
    have hx2_eq : ∀ tHi : Compression,
        leafChainInput perm (tableExtending cache₃ (splitTag tag tLo tHi)) (sHid i₂) i₂ e2 k.val = x2 := fun tHi =>
      leafChainInput_congr_lt perm _ _ _ _ _ k.val (by omega) fun z ⟨j, hj, htz⟩ => by
        have hne : tagByte z ≠ tag := by
          rw [htz]; intro heq; have : j.val = k.val := congrArg Fin.val (leafStepTag_inj heq); omega
        simp only [tableExtending, splitTag_eq_lo tag tLo tHi z hne]
    have htag1 : tagByte x1 = tag := tagByte_leafChainInput perm _ _ _ _ ⟨k.val, by omega⟩
    have htag2 : tagByte x2 = tag := tagByte_leafChainInput perm _ _ _ _ ⟨k.val, by omega⟩
    have hrew : prEvent (do
        let tHi ← $ᵗ Compression
        pure (let C := tableExtending cache₃ (splitTag tag tLo tHi)
              let a1 := leafChainInput perm C (sHid i₁) i₁ e1 k.val
              let a2 := leafChainInput perm C (sHid i₂) i₂ e2 k.val
              a1 ≠ a2 ∧ splitTag tag tLo tHi a1 = splitTag tag tLo tHi a2)) =
        Pr{let tHi ← $ᵗ Compression}[x1 ≠ x2 ∧ tHi x1 = tHi x2] := by
      rw [bind_pure_eq_map]
      exact prEvent_congr_of_support ($ᵗ Compression) _ _ fun tHi _ => by
        have h1 := hx1_eq tHi
        have h2 := hx2_eq tHi
        dsimp only
        rw [h1, h2, splitTag_eq_hi tag tLo tHi x1 htag1, splitTag_eq_hi tag tLo tHi x2 htag2]
    rw [hrew]
    by_cases hne : x1 = x2
    · rw [prEvent_eq_zero_of_forall_not _ _ fun _ h => h.1 hne]; exact zero_le
    · exact (prEvent_do_mono _ _ _ fun _ _ h => h.2).trans_eq
        (prEvent_uniform_fun_pair_eq (D := BitVec COMPRESSION_INPUT_LENGTH) (w := 256) x1 x2 hne)
  calc Pr{let table ← $ᵗ Compression}[EventFreshCollision perm cache₃ m₀ m₁ sHid table]
      ≤ (Fintype.card Bool : ENNReal) *
          ((Fintype.card Index : ENNReal) *
            ((Fintype.card Index : ENNReal) *
              ((Fintype.card (Fin 8) : ENNReal) * ((1 : ENNReal) / 2 ^ 256)))) :=
        prEvent_exists_le_card_mul _ _ fun b =>
          prEvent_exists_le_card_mul _ _ fun i₁ =>
            prEvent_exists_le_card_mul _ _ fun i₂ => by
              by_cases hne : i₁ = i₂
              · rw [prEvent_eq_zero_of_forall_not _ _ fun _ h => h.1 hne]; exact zero_le
              · refine (prEvent_do_mono _ _ _ fun _ _ h => h.2).trans ?_
                exact prEvent_exists_le_card_mul _ _ fun k => hsingle b i₁ i₂ k
    _ = ((16 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256 := by
        simp only [Fintype.card_bool, Fintype.card_fin, Nat.cast_ofNat]
        rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
        congr 1; push_cast; ring

/-! ### Part 6: Averaging Helpers & Final `spec_hiding_theorem` -/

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
            rw [OracleComp.prEvent_eq_tsum_ite]; simp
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
    intro s; rw [ENNReal.toReal_mul]; exact mul_le_mul_of_nonneg_left (hdist s) ENNReal.toReal_nonneg
  refine (measureTVDist_bind_left_le_tsum secretDraw left right).trans ?_
  calc ∑' s : Secret, (Pr{let k ← secretDraw}[k = s]).toReal * measureTVDist (left s) (right s)
      ≤ ∑' s : Secret, (Pr{let k ← secretDraw}[k = s] * badProb s).toReal :=
        hsummable_lhs.tsum_le_tsum (fun s => by
          rw [ENNReal.toReal_mul]
          exact mul_le_mul_of_nonneg_left (hdist s) ENNReal.toReal_nonneg) hsummable_rhs
    _ = (∑' s : Secret, Pr{let k ← secretDraw}[k = s] * badProb s).toReal :=
        (ENNReal.tsum_toReal_eq hterm_ne_top).symm

private theorem prEvent_bind_eq_tsum_general {Secret α : Type}
    (draw : ProbComp Secret) (g : Secret → ProbComp α) (q : α → Prop) :
    (∑' s : Secret, Pr{let k ← draw}[k = s] * Pr{let r ← g s}[q r]) =
      Pr{let s ← draw; let r ← g s}[q r] := by
  symm
  simpa only [map_bind] using OracleComp.prEvent_bind_eq_tsum draw g q

def specCommitOpen (compress : Compression) (perm : Perm) (message : Message) (salts : Index → Salt)
    (positions : Positions) : Commitment × Proof :=
  (specRoot compress perm message salts, specOpen compress perm message salts positions)

def specHidingFixed (oracle : Oracle) {AdversaryState Output : Type} {openingSize : Nat}
    (adversary : Hiding.HidingAdversary AdversaryState Output openingSize)
    (selectSecond : Bool) : ProbComp Output := do
  let challenge ← fixedOracleRun oracle adversary.choose
  let message := if selectSecond then challenge.message₁ else challenge.message₀
  let salts ← $ᵗ (Index → Salt)
  let (rt, pf) := specCommitOpen oracle.compression oracle.permutation message salts challenge.positions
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
  let (rt, pf) := specCommitOpen C perm message salts positions
  fixedOracleRun ⟨C, perm⟩ (observe rt pf)

private def specCommitOpenQ (perm : Perm) (message : Message) (salts : Index → Salt)
    (positions : Positions) : OracleComp World (Commitment × Proof) := do
  let T ← buildTreeQ (fun u =>
    if h : u < LENGTH then leafDigestQ (salts ⟨u, h⟩) ⟨u, h⟩ (message ⟨u, h⟩) else pure 0) DEPTH 0
  let capTree := cap4Node perm (T CAP_START)
  pure (capTree 4 0, specOpenFromTree T capTree salts positions)

private theorem fixed_specCommitOpenQ (oracle : Oracle) (message : Message)
    (salts : Index → Salt) (positions : Positions) :
    fixedOracleRun oracle (specCommitOpenQ oracle.permutation message salts positions) =
      pure (specCommitOpen oracle.compression oracle.permutation message salts positions) := by
  have hleaf : ∀ u, fixedOracleRun oracle
      (if h : u < LENGTH then leafDigestQ (salts ⟨u, h⟩) ⟨u, h⟩ (message ⟨u, h⟩) else pure 0) =
      pure (honestLeafFn oracle.compression oracle.permutation message salts u) := by
    intro u; unfold honestLeafFn
    split_ifs
    · exact fixed_leafDigestQ oracle _ _ _
    · exact fixed_oracle_run_pure oracle 0
  unfold specCommitOpenQ specCommitOpen specRoot specOpen
  obtain ⟨T, hT, hspec⟩ := fixed_buildTreeQ oracle
    (fun u => if h : u < LENGTH then leafDigestQ (salts ⟨u, h⟩) ⟨u, h⟩ (message ⟨u, h⟩) else pure 0)
    (honestLeafFn oracle.compression oracle.permutation message salts) hleaf DEPTH 0
  rw [fixed_oracle_run_bind_h, hT, pure_bind, fixed_oracle_run_pure]
  exact congrArg pure (specCommitOpen_congr_trees oracle.permutation T
    (treeNode oracle.compression (honestLeafFn oracle.compression oracle.permutation message salts))
    salts positions
    (fun h hh u hu => hspec h (by unfold CAP_START at hh; unfold DEPTH LOG_LENGTH; omega) hh u (by simp) (by simpa using hu)))

private def specHidingCont {Output : Type} (perm : Perm) (message : Message) (positions : Positions)
    (observe : Commitment → Proof → OracleComp World Output) : OracleComp World Output := do
  let salts ← (liftM ($ᵗ (Index → Salt)) : OracleComp World (Index → Salt))
  let (rt, pf) ← specCommitOpenQ perm message salts positions
  observe rt pf

private theorem fixed_specHidingCont {Output : Type} (oracle : Oracle) (message : Message)
    (positions : Positions) (observe : Commitment → Proof → OracleComp World Output) :
    fixedOracleRun oracle (specHidingCont oracle.permutation message positions observe) =
      (do let salts ← $ᵗ (Index → Salt)
          let (rt, pf) := specCommitOpen oracle.compression oracle.permutation message salts positions
          fixedOracleRun oracle (observe rt pf)) := by
  unfold specHidingCont
  rw [fixed_oracle_run_bind_h, fixed_oracle_run_coins]
  apply bind_congr; intro salts
  rw [fixed_oracle_run_bind_h, fixed_specCommitOpenQ, pure_bind]

theorem staged_compression_sampling_counted (perm : Perm) {α β : Type}
    (first : OracleComp World α) (next : α → OracleComp World β) :
    𝒟[do let table ← $ᵗ Compression
         fixedOracleRun ⟨table, perm⟩ (first >>= next)] =
    𝒟[do let (fc, cache) ← compressionRun perm (Hiding.counted first) ∅
         let table ← $ᵗ Compression
         fixedOracleRun ⟨tableExtending cache table, perm⟩ (next fc.1)] := by
  have h1 : first >>= next = (Hiding.counted first) >>= fun fc => next fc.1 := by
    have hf : Prod.fst <$> Hiding.counted first = first := fst_map_costDist first ⟨Oracle.callCost⟩
    conv_lhs => rw [← hf, bind_map_left]
  rw [h1, ← compression_sampling_empty, compression_run_bind_h, map_bind]
  apply _root_.evalDist_bind_congr
  rintro ⟨fc, cache⟩
  exact compression_sampling_equivalence perm (next fc.1) cache

private theorem evalDist_staged_eq_prog27 {Output : Type} (perm : Perm) (cache₁ : CompressionCache)
    (m : Message) (positions : Positions)
    (f : Compression → (Index → Salt) → ProbComp Output) :
    𝒟[do let table ← $ᵗ Compression
         let salts ← $ᵗ (Index → Salt)
         f table salts] =
    𝒟[do let sOpen ← $ᵗ (Index → Salt)
         let y8 ← $ᵗ (Index → Digest)
         let sHid ← $ᵗ (Index → Salt)
         let table ← $ᵗ Compression
         f (prog27 perm cache₁ m positions sHid y8 table) (mergeSalts positions sOpen sHid)] := by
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
           let y8 ← $ᵗ (Index → Digest); let table ← $ᵗ Compression
           f (prog27 perm cache₁ m positions sHid y8 table) (mergeSalts positions sOpen sHid)] :=
    _root_.evalDist_bind_congr _ _ _ fun sOpen =>
      _root_.evalDist_bind_congr _ _ _ fun sHid =>
        (evalDist_prog27 perm cache₁ m positions sHid (fun C => f C (mergeSalts positions sOpen sHid))).symm
  have h3 : 𝒟[do let sOpen ← $ᵗ (Index → Salt); let sHid ← $ᵗ (Index → Salt)
                 let y8 ← $ᵗ (Index → Digest); let table ← $ᵗ Compression
                 f (prog27 perm cache₁ m positions sHid y8 table) (mergeSalts positions sOpen sHid)] =
      𝒟[do let sOpen ← $ᵗ (Index → Salt); let y8 ← $ᵗ (Index → Digest)
           let sHid ← $ᵗ (Index → Salt); let table ← $ᵗ Compression
           f (prog27 perm cache₁ m positions sHid y8 table) (mergeSalts positions sOpen sHid)] :=
    _root_.evalDist_bind_congr _ _ _ fun sOpen =>
      distribution_bind_comm ($ᵗ (Index → Salt)) ($ᵗ (Index → Digest)) _
  exact h0.trans (h1.trans (h2.trans h3))

/-- Exact combined 3-phase ideal computation (`choose → buildTreeQ → observe`) whose lazy
`compressionRun` has total public query budget `queryBudget + 17 * LENGTH`. -/
private def combinedIdealGame {AdversaryState Output : Type} {openingSize : Nat}
    (perm : Perm) (adversary : Hiding.HidingAdversary AdversaryState Output openingSize) :
    OracleComp World Unit := do
  let fc ← Hiding.counted adversary.choose
  let sOpen ← liftCoins ($ᵗ (Index → Salt))
  let y8 ← liftCoins ($ᵗ (Index → Digest))
  let (rt, pf) ← specCommitOpenIdeal9Q perm fc.1.message₀ sOpen fc.1.positions y8
  let _ ← Hiding.counted (adversary.observe fc.1.aux rt pf)
  pure ()

private theorem qb_combinedIdealGame {AdversaryState Output : Type} {openingSize queryBudget : Nat}
    (perm : Perm) (adversary : Hiding.HidingAdversary AdversaryState Output openingSize)
    (bounded : Hiding.QueryBound adversary queryBudget) :
    PublicQueryBound (combinedIdealGame perm adversary) (17 * LENGTH + queryBudget) := by
  unfold combinedIdealGame
  apply public_query_bound_counted_bind adversary.choose _ queryBudget (17 * LENGTH)
  intro fc hfc
  refine ⟨(bounded fc hfc).1, ?_⟩
  refine public_query_bound_liftCoins_bind ($ᵗ (Index → Salt)) _ _ fun sOpen => ?_
  refine public_query_bound_liftCoins_bind ($ᵗ (Index → Digest)) _ _ fun y8 => ?_
  refine public_query_bound_bind (qb_specCommitOpenIdeal9Q perm fc.1.message₀ sOpen fc.1.positions y8) fun r => ?_
  have hobs := public_query_bound_counted _ _ (hiding_observe_query_bound adversary bounded fc hfc r.1 r.2)
  exact (public_query_bound_bind hobs fun _ =>
    (show PublicQueryBound (pure () : OracleComp World Unit) 0 from trivial)).mono (by omega)

/-- Final arithmetic: for any `q < 2^120`, the sum of collision, 9-step chain, unchained hit,
and fresh-collision probabilities is `≤ (q + 1) / 2^120`. -/
private theorem hiding_117_analytic_bound (q : Nat) (hq : q < 2 ^ 120) :
    ((((17 * LENGTH + q) * (17 * LENGTH + q - 1) : Nat) : ENNReal) / (2 * 2 ^ 256) +
     (((q / 9 : Nat) : ENNReal) / 2 ^ 117 +
      (((16 * LENGTH * (2 * (q + 17 * LENGTH)) : Nat) : ENNReal) / 2 ^ 256 +
       ((16 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256))).toReal ≤
      ((q : ℝ) + 1) / 2 ^ HIDING_SECURITY_BITS := by
  have h1 : (((17 * LENGTH + q) * (17 * LENGTH + q - 1) : Nat) : ENNReal) / (2 * 2 ^ 256) ≤
      (((17 * LENGTH + q) * (17 * LENGTH + q) : Nat) : ENNReal) / 2 ^ 256 := by
    have hle1 : ((17 * LENGTH + q) * (17 * LENGTH + q - 1) : Nat) ≤ (17 * LENGTH + q) * (17 * LENGTH + q) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    have hdiv := ENNReal.div_le_div_right (Nat.cast_le.mpr hle1) (2 * 2 ^ 256 : ENNReal)
    refine hdiv.trans ?_
    exact ENNReal.div_le_div_left (by norm_num : (2 ^ 256 : ENNReal) ≤ 2 * 2 ^ 256) _
  have h2 : ((q / 9 : Nat) : ENNReal) / 2 ^ 117 =
      (((q / 9 * 2 ^ 139 : Nat) : ENNReal)) / 2 ^ 256 := by
    rw [show (2 : ENNReal) ^ 256 = 2 ^ 117 * 2 ^ 139 by rw [← pow_add]]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)]
  have hnat :
      (17 * LENGTH + q) * (17 * LENGTH + q) +
      q / 9 * 2 ^ 139 +
      16 * LENGTH * (2 * (q + 17 * LENGTH)) +
      16 * LENGTH * LENGTH ≤ (q + 1) * 2 ^ 136 := by
    set L := LENGTH
    have hL : L = 2 ^ 24 := by unfold L LENGTH LOG_LENGTH; rfl
    have hdiv9 : 9 * (q / 9) ≤ q := Nat.mul_div_le q 9
    have hq2 : q * q ≤ 2 ^ 120 * q := Nat.mul_le_mul_right q (le_of_lt hq)
    have h9chain : 9 * (q / 9 * 2 ^ 139) ≤ 8 * q * 2 ^ 136 := by
      have : 9 * (q / 9 * 2 ^ 139) = 9 * (q / 9) * (8 * 2 ^ 136) := by ring
      rw [this]
      calc 9 * (q / 9) * (8 * 2 ^ 136) ≤ q * (8 * 2 ^ 136) := Nat.mul_le_mul_right _ hdiv9
        _ = 8 * q * 2 ^ 136 := by ring
    have hcoeff : 9 * 2 ^ 120 + 18 * (17 * L) + 288 * L ≤ 2 ^ 136 := by rw [hL]; norm_num
    have hconst : 9 * (17 * L) * (17 * L) + 288 * L * (17 * L) + 144 * L * L ≤ 9 * 2 ^ 136 := by
      rw [hL]; norm_num
    have hq_part : 9 * q * q + (18 * (17 * L) + 288 * L) * q ≤ q * 2 ^ 136 := by
      calc 9 * q * q + (18 * (17 * L) + 288 * L) * q
          ≤ 9 * (2 ^ 120 * q) + (18 * (17 * L) + 288 * L) * q :=
            Nat.add_le_add_right (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 9 hq2) _
        _ = (9 * 2 ^ 120 + 18 * (17 * L) + 288 * L) * q := by ring
        _ ≤ 2 ^ 136 * q := Nat.mul_le_mul_right q hcoeff
        _ = q * 2 ^ 136 := Nat.mul_comm _ _
    have h9 : 9 * ((17 * L + q) * (17 * L + q) +
        q / 9 * 2 ^ 139 + 16 * L * (2 * (q + 17 * L)) + 16 * L * L) ≤ 9 * ((q + 1) * 2 ^ 136) := by
      have hexp : 9 * ((17 * L + q) * (17 * L + q) +
          q / 9 * 2 ^ 139 + 16 * L * (2 * (q + 17 * L)) + 16 * L * L) =
          9 * (q / 9 * 2 ^ 139) + (9 * q * q + (18 * (17 * L) + 288 * L) * q) +
          (9 * (17 * L) * (17 * L) + 288 * L * (17 * L) + 144 * L * L) := by ring
      rw [hexp]
      calc _ ≤ 8 * q * 2 ^ 136 + q * 2 ^ 136 + 9 * 2 ^ 136 :=
            Nat.add_le_add (Nat.add_le_add h9chain hq_part) hconst
        _ = 9 * ((q + 1) * 2 ^ 136) := by ring
    exact Nat.le_of_mul_le_mul_left h9 (by decide : 0 < 9)
  have hsum :
      (((17 * LENGTH + q) * (17 * LENGTH + q - 1) : Nat) : ENNReal) / (2 * 2 ^ 256) +
      (((q / 9 : Nat) : ENNReal) / 2 ^ 117 +
       (((16 * LENGTH * (2 * (q + 17 * LENGTH)) : Nat) : ENNReal) / 2 ^ 256 +
        ((16 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256)) ≤
      ((q + 1 : Nat) : ENNReal) / 2 ^ 120 := by
    refine (add_le_add h1 le_rfl).trans ?_
    rw [h2, ← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div]
    have hcast :
        (((17 * LENGTH + q) * (17 * LENGTH + q) : Nat) : ENNReal) +
        (((q / 9 * 2 ^ 139 : Nat) : ENNReal) +
         (((16 * LENGTH * (2 * (q + 17 * LENGTH)) : Nat) : ENNReal) +
          ((16 * LENGTH * LENGTH : Nat) : ENNReal))) ≤
        (((q + 1) * 2 ^ 136 : Nat) : ENNReal) := by
      exact_mod_cast (show (17 * LENGTH + q) * (17 * LENGTH + q) +
        (q / 9 * 2 ^ 139 + (16 * LENGTH * (2 * (q + 17 * LENGTH)) + 16 * LENGTH * LENGTH)) ≤
        (q + 1) * 2 ^ 136 by omega)
    refine (ENNReal.div_le_div_right hcast _).trans_eq ?_
    rw [show (2 : ENNReal) ^ 256 = 2 ^ 120 * 2 ^ 136 by rw [← pow_add]]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)]
  refine (ENNReal.toReal_mono (by finiteness) hsum).trans_eq ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  unfold HIDING_SECURITY_BITS
  push_cast
  rfl

/-- Final 120-bit statistical hiding theorem for our hybrid Design Beta-Clean reference
scheme (`specRunHiding`), matching `HIDING_ERROR openingSize queryBudget` for every
opening size and every adaptive two-stage adversary with shared public-query budget
`queryBudget`. -/
theorem spec_hiding_theorem {AdversaryState Output : Type} {openingSize queryBudget : Nat}
    (adversary : Hiding.HidingAdversary AdversaryState Output openingSize)
    (bounded : Hiding.QueryBound adversary queryBudget) :
    measureTVDist (specRunHiding adversary false) (specRunHiding adversary true) ≤
      HIDING_ERROR openingSize queryBudget := by
  unfold HIDING_ERROR
  by_cases hhuge : 2 ^ 120 ≤ queryBudget
  · have hge1 : (1 : ℝ) ≤ ((queryBudget : ℝ) + 1) / 2 ^ HIDING_SECURITY_BITS := by
      unfold HIDING_SECURITY_BITS
      have hpos : (0 : ℝ) < 2 ^ 120 := by positivity
      rw [le_div_iff₀ hpos, one_mul]
      have hq : (2 : ℝ) ^ 120 ≤ (queryBudget : ℝ) := by exact_mod_cast hhuge
      linarith
    rw [min_eq_left hge1]
    exact measureTVDist_le_one _ _
  push Not at hhuge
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
        let (rt, pf) := specCommitOpen table perm message salts challenge.positions
        fixedOracleRun ⟨table, perm⟩ (adversary.observe challenge.aux rt pf))
    refine hcomm.trans (_root_.evalDist_bind_congr ($ᵗ Perm) _ _ fun perm => ?_)
    have hlift : ∀ table : Compression,
        (do let challenge ← fixedOracleRun ⟨table, perm⟩ adversary.choose
            let message := if sel then challenge.message₁ else challenge.message₀
            let salts ← $ᵗ (Index → Salt)
            let (rt, pf) := specCommitOpen table perm message salts challenge.positions
            fixedOracleRun ⟨table, perm⟩ (adversary.observe challenge.aux rt pf)) =
        fixedOracleRun ⟨table, perm⟩ (adversary.choose >>= fun challenge =>
          specHidingCont perm (if sel then challenge.message₁ else challenge.message₀)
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
    classical
    -- Bound TVDist(staged perm false, staged perm true) by the averaged bad+hit probability
    -- over `(fc, cache₁, sOpen, y8, sHid, table)`!
    let stage1 := compressionRun perm (Hiding.counted adversary.choose) ∅
    -- Step 1: Pointwise bound for each `(fc, cache₁)` via `evalDist_prog27` + `UntilBad`
    let badAfterStage1 (p : (Hiding.HidingChallenge AdversaryState openingSize × Nat) × CompressionCache) : ENNReal :=
      Pr{let sOpen ← $ᵗ (Index → Salt)
         let y8 ← $ᵗ (Index → Digest)
         let sHid ← $ᵗ (Index → Salt)
         let table ← $ᵗ Compression
         let r ← hFlaggedRun ⟨tableExtending p.2 table, perm⟩
           (marked27 perm (tableExtending p.2 table) p.1.1.message₀ p.1.1.message₁ p.1.1.positions sHid)
           (adversary.observe p.1.1.aux
             (specRootIdeal9 (tableExtending p.2 table) perm p.1.1.message₀ sOpen p.1.1.positions y8)
             (specOpenIdeal9 (tableExtending p.2 table) perm p.1.1.message₀ sOpen p.1.1.positions y8))}[
        ¬ Good27 perm (tableExtending p.2 table) p.2 p.1.1.message₀ p.1.1.message₁ sOpen p.1.1.positions sHid ∨ r.2.2 = true]
    have hstage1_point : ∀ p : (Hiding.HidingChallenge AdversaryState openingSize × Nat) × CompressionCache,
        measureTVDist
          (specStagedObs perm p.2 p.1.1.message₀ p.1.1.positions (adversary.observe p.1.1.aux))
          (specStagedObs perm p.2 p.1.1.message₁ p.1.1.positions (adversary.observe p.1.1.aux)) ≤
          (badAfterStage1 p).toReal := by
      rintro ⟨fc, cache₁⟩
      let m₀ := fc.1.message₀
      let m₁ := fc.1.message₁
      let positions := fc.1.positions
      let observe := adversary.observe fc.1.aux
      have hagree : ∀ i ∈ positions, m₀ i = m₁ i := fun i hi => congrFun fc.1.agree ⟨i, hi⟩
      let obsRun (m : Message) (C : Compression) (s : Index → Salt) : ProbComp Output :=
        let (rt, pf) := specCommitOpen C perm m s positions
        fixedOracleRun ⟨C, perm⟩ (observe rt pf)
      let draw4 : ProbComp ((Index → Salt) × (Index → Digest) × (Index → Salt) × Compression) := do
        let sOpen ← $ᵗ (Index → Salt)
        let y8 ← $ᵗ (Index → Digest)
        let sHid ← $ᵗ (Index → Salt)
        let table ← $ᵗ Compression
        pure (sOpen, y8, sHid, table)
      let coupled (b : Bool) : ProbComp Output := do
        let ⟨sOpen, y8, sHid, table⟩ ← draw4
        let m := if b then m₁ else m₀
        obsRun m (tableExtending cache₁ (prog27 perm cache₁ m positions sHid y8 table))
          (mergeSalts positions sOpen sHid)
      have hce : ∀ b : Bool,
          𝒟[specStagedObs perm cache₁ (if b then m₁ else m₀) positions observe] = 𝒟[coupled b] := by
        intro b
        have h1 := evalDist_staged_eq_prog27 perm cache₁ (if b then m₁ else m₀) positions
          (fun C s => obsRun (if b then m₁ else m₀) (tableExtending cache₁ C) s)
        simpa only [specStagedObs, coupled, draw4, bind_assoc, pure_bind] using h1
      let bad4 (q : (Index → Salt) × (Index → Digest) × (Index → Salt) × Compression) : ENNReal :=
        let sOpen := q.1; let y8 := q.2.1; let sHid := q.2.2.1; let table := q.2.2.2
        let C := tableExtending cache₁ table
        let rt := specRootIdeal9 C perm m₀ sOpen positions y8
        let pf := specOpenIdeal9 C perm m₀ sOpen positions y8
        Pr{let r ← hFlaggedRun ⟨C, perm⟩ (marked27 perm C m₀ m₁ positions sHid) (observe rt pf)}[
          ¬ Good27 perm C cache₁ m₀ m₁ sOpen positions sHid ∨ r.2.2 = true]
      have h4_le : ∀ q, bad4 q ≤ 2 := fun q => (prEvent_le_one _).trans (by norm_num)
      have h4_pt : ∀ q,
          measureTVDist
            (obsRun m₀ (tableExtending cache₁ (prog27 perm cache₁ m₀ positions q.2.2.1 q.2.1 q.2.2.2))
              (mergeSalts positions q.1 q.2.2.1))
            (obsRun m₁ (tableExtending cache₁ (prog27 perm cache₁ m₁ positions q.2.2.1 q.2.1 q.2.2.2))
              (mergeSalts positions q.1 q.2.2.1)) ≤ (bad4 q).toReal := by
        rintro ⟨sOpen, y8, sHid, table⟩
        let C := tableExtending cache₁ table
        let rt := specRootIdeal9 C perm m₀ sOpen positions y8
        let pf := specOpenIdeal9 C perm m₀ sOpen positions y8
        by_cases hg : Good27 perm C cache₁ m₀ m₁ sOpen positions sHid
        · have h0 := spec_commit_open_eq_ideal9 perm cache₁ table m₀ m₁ false sOpen sHid positions hagree y8 hg
          have h1 := spec_commit_open_eq_ideal9 perm cache₁ table m₀ m₁ true sOpen sHid positions hagree y8 hg
          let o₀ : Oracle := ⟨tableExtending cache₁ (prog27 perm cache₁ m₀ positions sHid y8 table), perm⟩
          let o₁ : Oracle := ⟨tableExtending cache₁ (prog27 perm cache₁ m₁ positions sHid y8 table), perm⟩
          let ob : Oracle := ⟨C, perm⟩
          have hworld : ∀ (C₁ C₂ : Compression) (q : World.Domain),
              (∀ x : BitVec 512, q = .inr (.inl x) → C₁ x = C₂ x) →
              (⟨C₁, perm⟩ : Oracle).world q = (⟨C₂, perm⟩ : Oracle).world q := by
            intro C₁ C₂ q hC
            rcases q with coins | (x | (x | x))
            · unfold Oracle.world; simp only [QueryImpl.add_apply_inl]
            · unfold Oracle.world; simp only [QueryImpl.add_apply_inr]
              exact congrArg (fun d => (pure d : ProbComp _)) (hC x rfl)
            · unfold Oracle.world; simp only [QueryImpl.add_apply_inr]; rfl
            · unfold Oracle.world; simp only [QueryImpl.add_apply_inr]; rfl
          have heq01 : ∀ q, marked27 perm C m₀ m₁ positions sHid q = false → o₀.world q = o₁.world q := by
            intro q hq; apply hworld; intro x hx; subst hx
            have hp0 : prog27 perm cache₁ m₀ positions sHid y8 table x = table x :=
              prog27_outside_marked perm cache₁ m₀ m₁ false positions sHid y8 table x hq
            have hp1 : prog27 perm cache₁ m₁ positions sHid y8 table x = table x :=
              prog27_outside_marked perm cache₁ m₀ m₁ true positions sHid y8 table x hq
            simp only [o₀, o₁, tableExtending]
            cases cache₁ x <;> simp only [Option.getD_some, Option.getD_none, hp0, hp1]
          have heq0b : ∀ q, marked27 perm C m₀ m₁ positions sHid q = false → o₀.world q = ob.world q := by
            intro q hq; apply hworld; intro x hx; subst hx
            have hp0 : prog27 perm cache₁ m₀ positions sHid y8 table x = table x :=
              prog27_outside_marked perm cache₁ m₀ m₁ false positions sHid y8 table x hq
            simp only [o₀, ob, C, tableExtending]
            cases cache₁ x <;> simp only [Option.getD_some, Option.getD_none, hp0]
          dsimp only [obsRun]
          rw [show specCommitOpen o₀.compression perm m₀ (mergeSalts positions sOpen sHid) positions = (rt, pf) from h0,
              show specCommitOpen o₁.compression perm m₁ (mergeSalts positions sOpen sHid) positions = (rt, pf) from h1]
          have htv := hOracle_change_distance_le_hit o₀ o₁ (marked27 perm C m₀ m₁ positions sHid) heq01 (observe rt pf)
          rw [hFlagged_hit_eq o₀ ob (marked27 perm C m₀ m₁ positions sHid) heq0b (observe rt pf)] at htv
          have hbe : bad4 (sOpen, y8, sHid, table) =
              Pr{let r ← hFlaggedRun ob (marked27 perm C m₀ m₁ positions sHid) (observe rt pf)}[r.2.2 = true] := by
            dsimp only [bad4]
            exact prEvent_congr_of_support _ _ _ fun r _ =>
              ⟨fun h => h.resolve_left (not_not.mpr hg), Or.inr⟩
          rw [hbe]; exact htv
        · have hone : bad4 (sOpen, y8, sHid, table) = 1 :=
            prob_eq_one_of_forall_mem_support _ _ fun _ _ => Or.inl hg
          rw [hone, ENNReal.toReal_one]
          exact measureTVDist_le_one _ _
      have havg := measureTVDist_bind_le_averaged_ennreal draw4 _ _ bad4 h4_le h4_pt
      have hsum_eq : (∑' q, Pr{let k ← draw4}[k = q] * bad4 q) = badAfterStage1 (fc, cache₁) := by
        symm
        have hrew : badAfterStage1 (fc, cache₁) =
            Pr{let q ← draw4
               let r ← hFlaggedRun ⟨tableExtending cache₁ q.2.2.2, perm⟩
                 (marked27 perm (tableExtending cache₁ q.2.2.2) m₀ m₁ positions q.2.2.1)
                 (observe (specRootIdeal9 (tableExtending cache₁ q.2.2.2) perm m₀ q.1 positions q.2.1)
                          (specOpenIdeal9 (tableExtending cache₁ q.2.2.2) perm m₀ q.1 positions q.2.1))}[
              ¬ Good27 perm (tableExtending cache₁ q.2.2.2) cache₁ m₀ m₁ q.1 positions q.2.2.1 ∨ r.2.2 = true] := by
          simp only [badAfterStage1, draw4, bind_assoc, pure_bind, m₀, m₁, positions, observe]
        rw [hrew]
        have hts := OracleComp.prEvent_bind_eq_tsum draw4
            (fun q => (fun r : Output × Unit × Bool =>
              ¬ Good27 perm (tableExtending cache₁ q.2.2.2) cache₁ m₀ m₁ q.1 positions q.2.2.1 ∨ r.2.2 = true) <$>
              hFlaggedRun ⟨tableExtending cache₁ q.2.2.2, perm⟩
                (marked27 perm (tableExtending cache₁ q.2.2.2) m₀ m₁ positions q.2.2.1)
                (observe (specRootIdeal9 (tableExtending cache₁ q.2.2.2) perm m₀ q.1 positions q.2.1)
                         (specOpenIdeal9 (tableExtending cache₁ q.2.2.2) perm m₀ q.1 positions q.2.1)))
            id
        simpa only [id_map] using hts
      have hdist_c : measureTVDist (coupled false) (coupled true) ≤ (badAfterStage1 (fc, cache₁)).toReal := by
        rw [← hsum_eq]; exact havg
      have hce0 : 𝒟[specStagedObs perm cache₁ m₀ positions observe] = 𝒟[coupled false] := by
        simpa only [Bool.false_eq_true, ↓reduceIte] using hce false
      have hce1 : 𝒟[specStagedObs perm cache₁ m₁ positions observe] = 𝒟[coupled true] := by
        simpa only [↓reduceIte] using hce true
      unfold measureTVDist at hdist_c ⊢
      rw [hce0, hce1]
      exact hdist_c
    have havg1 := measureTVDist_bind_le_averaged_ennreal stage1
      (fun p => specStagedObs perm p.2 p.1.1.message₀ p.1.1.positions (adversary.observe p.1.1.aux))
      (fun p => specStagedObs perm p.2 p.1.1.message₁ p.1.1.positions (adversary.observe p.1.1.aux))
      badAfterStage1 (fun p => (prEvent_le_one _).trans (by norm_num)) hstage1_point
    -- Step 2: Lift `(idealCommitOpen, observe)` to lazy `compressionRun` and commute `sHid` past `cache₃`!
    let lazyTrace : ProbComp (
        ((Hiding.HidingChallenge AdversaryState openingSize × Nat) × CompressionCache) ×
        (Index → Salt) × (Index → Digest) ×
        ((Commitment × Proof) × CompressionCache) ×
        ((Output × Nat) × CompressionCache)) := do
      let p1 ← stage1
      let sOpen ← $ᵗ (Index → Salt)
      let y8 ← $ᵗ (Index → Digest)
      let p2 ← compressionRun perm (specCommitOpenIdeal9Q perm p1.1.1.message₀ sOpen p1.1.1.positions y8) p1.2
      let p3 ← compressionRun perm (Hiding.counted (adversary.observe p1.1.1.aux p2.1.1 p2.1.2)) p2.2
      pure (p1, sOpen, y8, p2, p3)
    have hlift_stage1 : ∀ p1 : (Hiding.HidingChallenge AdversaryState openingSize × Nat) × CompressionCache,
        badAfterStage1 p1 ≤
        Pr{let sOpen ← $ᵗ (Index → Salt)
           let y8 ← $ᵗ (Index → Digest)
           let p2 ← compressionRun perm (specCommitOpenIdeal9Q perm p1.1.1.message₀ sOpen p1.1.1.positions y8) p1.2
           let p3 ← compressionRun perm (Hiding.counted (adversary.observe p1.1.1.aux p2.1.1 p2.1.2)) p2.2
           let sHid ← $ᵗ (Index → Salt)
           let table ← $ᵗ Compression}[
          ¬ Good27 perm (tableExtending p3.2 table) p1.2 p1.1.1.message₀ p1.1.1.message₁ sOpen p1.1.1.positions sHid ∨
          ∃ x, p3.2 x ≠ none ∧ marked27 perm (tableExtending p3.2 table) p1.1.1.message₀ p1.1.1.message₁ p1.1.1.positions sHid (.inr (.inl x)) = true] := by
      intro p1
      simp only [badAfterStage1]
      apply prEvent_bind_congr_le; intro sOpen _
      apply prEvent_bind_congr_le; intro y8 _
      have hrhs_swap :
          Pr{let p2 ← compressionRun perm (specCommitOpenIdeal9Q perm p1.1.1.message₀ sOpen p1.1.1.positions y8) p1.2
             let p3 ← compressionRun perm (Hiding.counted (adversary.observe p1.1.1.aux p2.1.1 p2.1.2)) p2.2
             let sHid ← $ᵗ (Index → Salt)
             let table ← $ᵗ Compression}[
            ¬ Good27 perm (tableExtending p3.2 table) p1.2 p1.1.1.message₀ p1.1.1.message₁ sOpen p1.1.1.positions sHid ∨
            ∃ x, p3.2 x ≠ none ∧ marked27 perm (tableExtending p3.2 table) p1.1.1.message₀ p1.1.1.message₁ p1.1.1.positions sHid (.inr (.inl x)) = true] =
          Pr{let sHid ← $ᵗ (Index → Salt)
             let p2 ← compressionRun perm (specCommitOpenIdeal9Q perm p1.1.1.message₀ sOpen p1.1.1.positions y8) p1.2
             let p3 ← compressionRun perm (Hiding.counted (adversary.observe p1.1.1.aux p2.1.1 p2.1.2)) p2.2
             let table ← $ᵗ Compression}[
            ¬ Good27 perm (tableExtending p3.2 table) p1.2 p1.1.1.message₀ p1.1.1.message₁ sOpen p1.1.1.positions sHid ∨
            ∃ x, p3.2 x ≠ none ∧ marked27 perm (tableExtending p3.2 table) p1.1.1.message₀ p1.1.1.message₁ p1.1.1.positions sHid (.inr (.inl x)) = true] := by
        have h1 : ∀ p2 : (Commitment × Proof) × CompressionCache,
            𝒟[do let p3 ← compressionRun perm (Hiding.counted (adversary.observe p1.1.1.aux p2.1.1 p2.1.2)) p2.2
                 let sHid ← $ᵗ (Index → Salt)
                 (fun table : Compression =>
                   ¬ Good27 perm (tableExtending p3.2 table) p1.2 p1.1.1.message₀ p1.1.1.message₁ sOpen p1.1.1.positions sHid ∨
                   ∃ x, p3.2 x ≠ none ∧ marked27 perm (tableExtending p3.2 table) p1.1.1.message₀ p1.1.1.message₁ p1.1.1.positions sHid (.inr (.inl x)) = true) <$> ($ᵗ Compression)] =
            𝒟[do let sHid ← $ᵗ (Index → Salt)
                 let p3 ← compressionRun perm (Hiding.counted (adversary.observe p1.1.1.aux p2.1.1 p2.1.2)) p2.2
                 (fun table : Compression =>
                   ¬ Good27 perm (tableExtending p3.2 table) p1.2 p1.1.1.message₀ p1.1.1.message₁ sOpen p1.1.1.positions sHid ∨
                   ∃ x, p3.2 x ≠ none ∧ marked27 perm (tableExtending p3.2 table) p1.1.1.message₀ p1.1.1.message₁ p1.1.1.positions sHid (.inr (.inl x)) = true) <$> ($ᵗ Compression)] :=
          fun p2 => (distribution_bind_comm ($ᵗ (Index → Salt)) _ _).symm
        have h2 := _root_.evalDist_bind_congr
          (compressionRun perm (specCommitOpenIdeal9Q perm p1.1.1.message₀ sOpen p1.1.1.positions y8) p1.2)
          _ _ h1
        have h3 := (distribution_bind_comm ($ᵗ (Index → Salt))
          (compressionRun perm (specCommitOpenIdeal9Q perm p1.1.1.message₀ sOpen p1.1.1.positions y8) p1.2)
          (fun sHid p2 => do
            let p3 ← compressionRun perm (Hiding.counted (adversary.observe p1.1.1.aux p2.1.1 p2.1.2)) p2.2
            (fun table : Compression =>
              ¬ Good27 perm (tableExtending p3.2 table) p1.2 p1.1.1.message₀ p1.1.1.message₁ sOpen p1.1.1.positions sHid ∨
              ∃ x, p3.2 x ≠ none ∧ marked27 perm (tableExtending p3.2 table) p1.1.1.message₀ p1.1.1.message₁ p1.1.1.positions sHid (.inr (.inl x)) = true) <$> ($ᵗ Compression))).symm
        have h4 := (EvalDistEq.of_evalDist_eq (h2.trans h3)).prEvent_eq id
        simp only [id_map] at h4
        exact h4
      rw [hrhs_swap]
      apply prEvent_bind_congr_le; intro sHid _
      let post (rp : Commitment × Proof) (C : Compression) : ProbComp Prop :=
        (fun r : Output × Unit × Bool =>
          ¬ Good27 perm C p1.2 p1.1.1.message₀ p1.1.1.message₁ sOpen p1.1.1.positions sHid ∨ r.2.2 = true) <$>
          hFlaggedRun ⟨C, perm⟩ (marked27 perm C p1.1.1.message₀ p1.1.1.message₁ p1.1.1.positions sHid)
            (adversary.observe p1.1.1.aux rp.1 rp.2)
      have hpost_eq :
          Pr{let table ← $ᵗ Compression
             let r ← hFlaggedRun ⟨tableExtending p1.2 table, perm⟩
               (marked27 perm (tableExtending p1.2 table) p1.1.1.message₀ p1.1.1.message₁ p1.1.1.positions sHid)
               (adversary.observe p1.1.1.aux
                 (specRootIdeal9 (tableExtending p1.2 table) perm p1.1.1.message₀ sOpen p1.1.1.positions y8)
                 (specOpenIdeal9 (tableExtending p1.2 table) perm p1.1.1.message₀ sOpen p1.1.1.positions y8))}[
            ¬ Good27 perm (tableExtending p1.2 table) p1.2 p1.1.1.message₀ p1.1.1.message₁ sOpen p1.1.1.positions sHid ∨ r.2.2 = true] =
          Pr{let p2 ← compressionRun perm (specCommitOpenIdeal9Q perm p1.1.1.message₀ sOpen p1.1.1.positions y8) p1.2
             let table ← $ᵗ Compression
             let r ← hFlaggedRun ⟨tableExtending p2.2 table, perm⟩
               (marked27 perm (tableExtending p2.2 table) p1.1.1.message₀ p1.1.1.message₁ p1.1.1.positions sHid)
               (adversary.observe p1.1.1.aux p2.1.1 p2.1.2)}[
            ¬ Good27 perm (tableExtending p2.2 table) p1.2 p1.1.1.message₀ p1.1.1.message₁ sOpen p1.1.1.positions sHid ∨ r.2.2 = true] := by
        have h1 : ∀ table : Compression,
            (do let rp ← fixedOracleRun ⟨tableExtending p1.2 table, perm⟩
                  (specCommitOpenIdeal9Q perm p1.1.1.message₀ sOpen p1.1.1.positions y8)
                post rp (tableExtending p1.2 table)) =
            post (specRootIdeal9 (tableExtending p1.2 table) perm p1.1.1.message₀ sOpen p1.1.1.positions y8,
                  specOpenIdeal9 (tableExtending p1.2 table) perm p1.1.1.message₀ sOpen p1.1.1.positions y8)
                 (tableExtending p1.2 table) := fun table => by
          rw [fixed_specCommitOpenIdeal9Q, pure_bind]
        have h2 := (EvalDistEq.of_evalDist_eq
          (compression_sampling_post perm (specCommitOpenIdeal9Q perm p1.1.1.message₀ sOpen p1.1.1.positions y8) p1.2 post)).prEvent_eq id
        simp only [id_map, h1] at h2
        exact h2
      rw [hpost_eq]
      apply prEvent_bind_congr_le; intro p2 _
      exact compression_sampling_flagged_counted_le perm
        (adversary.observe p1.1.1.aux p2.1.1 p2.1.2) p2.2
        (fun C => marked27 perm C p1.1.1.message₀ p1.1.1.message₁ p1.1.1.positions sHid)
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun C => ¬ Good27 perm C p1.2 p1.1.1.message₀ p1.1.1.message₁ sOpen p1.1.1.positions sHid)
    -- Step 3: Split `lazyTrace` on `CacheHasCollision cache₃`!
    have htotal_prob :
        (∑' p1, Pr{let k ← stage1}[k = p1] * badAfterStage1 p1) ≤
        Pr{let tr ← lazyTrace}[CacheHasCollision tr.2.2.2.2.2] +
        Pr{let tr ← lazyTrace
           let sHid ← $ᵗ (Index → Salt)
           let table ← $ᵗ Compression}[
          ¬ CacheHasCollision tr.2.2.2.2.2 ∧
          (¬ Good27 perm (tableExtending tr.2.2.2.2.2 table) tr.1.2 tr.1.1.1.message₀ tr.1.1.1.message₁ tr.2.1 tr.1.1.1.positions sHid ∨
           ∃ x, tr.2.2.2.2.2 x ≠ none ∧
             marked27 perm (tableExtending tr.2.2.2.2.2 table) tr.1.1.1.message₀ tr.1.1.1.message₁ tr.1.1.1.positions sHid (.inr (.inl x)) = true)] := by
      have h1 : (∑' p1, Pr{let k ← stage1}[k = p1] * badAfterStage1 p1) ≤
          Pr{let tr ← lazyTrace
             let sHid ← $ᵗ (Index → Salt)
             let table ← $ᵗ Compression}[
            ¬ Good27 perm (tableExtending tr.2.2.2.2.2 table) tr.1.2 tr.1.1.1.message₀ tr.1.1.1.message₁ tr.2.1 tr.1.1.1.positions sHid ∨
            ∃ x, tr.2.2.2.2.2 x ≠ none ∧
              marked27 perm (tableExtending tr.2.2.2.2.2 table) tr.1.1.1.message₀ tr.1.1.1.message₁ tr.1.1.1.positions sHid (.inr (.inl x)) = true] := by
        have hle := ENNReal.tsum_le_tsum fun p1 => mul_le_mul_right (hlift_stage1 p1) (Pr{let k ← stage1}[k = p1])
        refine hle.trans_eq ?_
        have hsum := OracleComp.prEvent_bind_eq_tsum stage1
          (fun p1 => do
            let sOpen ← $ᵗ (Index → Salt)
            let y8 ← $ᵗ (Index → Digest)
            let p2 ← compressionRun perm (specCommitOpenIdeal9Q perm p1.1.1.message₀ sOpen p1.1.1.positions y8) p1.2
            let p3 ← compressionRun perm (Hiding.counted (adversary.observe p1.1.1.aux p2.1.1 p2.1.2)) p2.2
            let sHid ← $ᵗ (Index → Salt)
            (fun table : Compression =>
              ¬ Good27 perm (tableExtending p3.2 table) p1.2 p1.1.1.message₀ p1.1.1.message₁ sOpen p1.1.1.positions sHid ∨
              ∃ x, p3.2 x ≠ none ∧ marked27 perm (tableExtending p3.2 table) p1.1.1.message₀ p1.1.1.message₁ p1.1.1.positions sHid (.inr (.inl x)) = true) <$>
              ($ᵗ Compression))
          id
        simpa only [lazyTrace, id_map, bind_assoc, pure_bind] using hsum.symm
      refine h1.trans ?_
      have hsplit :
          Pr{let tr ← lazyTrace
             let sHid ← $ᵗ (Index → Salt)
             let table ← $ᵗ Compression}[
            ¬ Good27 perm (tableExtending tr.2.2.2.2.2 table) tr.1.2 tr.1.1.1.message₀ tr.1.1.1.message₁ tr.2.1 tr.1.1.1.positions sHid ∨
            ∃ x, tr.2.2.2.2.2 x ≠ none ∧
              marked27 perm (tableExtending tr.2.2.2.2.2 table) tr.1.1.1.message₀ tr.1.1.1.message₁ tr.1.1.1.positions sHid (.inr (.inl x)) = true] ≤
          Pr{let tr ← lazyTrace
             let sHid ← $ᵗ (Index → Salt)
             let table ← $ᵗ Compression}[CacheHasCollision tr.2.2.2.2.2] +
          Pr{let tr ← lazyTrace
             let sHid ← $ᵗ (Index → Salt)
             let table ← $ᵗ Compression}[
            ¬ CacheHasCollision tr.2.2.2.2.2 ∧
            (¬ Good27 perm (tableExtending tr.2.2.2.2.2 table) tr.1.2 tr.1.1.1.message₀ tr.1.1.1.message₁ tr.2.1 tr.1.1.1.positions sHid ∨
             ∃ x, tr.2.2.2.2.2 x ≠ none ∧
               marked27 perm (tableExtending tr.2.2.2.2.2 table) tr.1.1.1.message₀ tr.1.1.1.message₁ tr.1.1.1.positions sHid (.inr (.inl x)) = true)] := by
        let big := do
          let tr ← lazyTrace; let sHid ← $ᵗ (Index → Salt); let table ← $ᵗ Compression
          pure (tr, sHid, table)
        have hm := prEvent_do_mono big
          (fun z => let tr := z.1; let sHid := z.2.1; let table := z.2.2; let C := tableExtending tr.2.2.2.2.2 table
            ¬ Good27 perm C tr.1.2 tr.1.1.1.message₀ tr.1.1.1.message₁ tr.2.1 tr.1.1.1.positions sHid ∨
            ∃ x, tr.2.2.2.2.2 x ≠ none ∧ marked27 perm C tr.1.1.1.message₀ tr.1.1.1.message₁ tr.1.1.1.positions sHid (.inr (.inl x)) = true)
          (fun z => let tr := z.1; let sHid := z.2.1; let table := z.2.2; let C := tableExtending tr.2.2.2.2.2 table
            CacheHasCollision tr.2.2.2.2.2 ∨
            (¬ CacheHasCollision tr.2.2.2.2.2 ∧
              (¬ Good27 perm C tr.1.2 tr.1.1.1.message₀ tr.1.1.1.message₁ tr.2.1 tr.1.1.1.positions sHid ∨
               ∃ x, tr.2.2.2.2.2 x ≠ none ∧ marked27 perm C tr.1.1.1.message₀ tr.1.1.1.message₁ tr.1.1.1.positions sHid (.inr (.inl x)) = true)))
          (fun z _ h => by
            by_cases hc : CacheHasCollision z.1.2.2.2.2.2
            · exact Or.inl hc
            · exact Or.inr ⟨hc, h⟩)
        have hor := hm.trans (prEvent_do_or_le big _ _)
        have hbig_rew : ∀ q : _ → Prop,
            Pr{let z ← big}[q z] =
            Pr{let tr ← lazyTrace; let sHid ← $ᵗ (Index → Salt); let table ← $ᵗ Compression}[q (tr, sHid, table)] := fun q => by
          change prEvent (q <$> (lazyTrace >>= fun tr => ($ᵗ (Index → Salt)) >>= fun sHid =>
            ($ᵗ Compression) >>= fun table => pure (tr, sHid, table))) = _
          simp only [map_bind, map_pure]
          simp only [bind_pure_eq_map]
        rw [hbig_rew, hbig_rew, hbig_rew] at hor
        exact hor
      refine hsplit.trans (add_le_add ?_ le_rfl)
      have hdrop :
          Pr{let tr ← lazyTrace; let _ ← $ᵗ (Index → Salt); let _ ← $ᵗ Compression}[CacheHasCollision tr.2.2.2.2.2] =
          Pr{let tr ← lazyTrace}[CacheHasCollision tr.2.2.2.2.2] := by
        rw [show Pr{let tr ← lazyTrace}[CacheHasCollision tr.2.2.2.2.2] =
            prEvent (lazyTrace >>= fun tr => pure (CacheHasCollision tr.2.2.2.2.2)) by
          rw [map_eq_bind_pure_comp]; rfl]
        apply prEvent_bind_congr_eq; intro tr _
        have hc : 𝒟[do let _ ← $ᵗ (Index → Salt)
                       (fun _ : Compression => CacheHasCollision tr.2.2.2.2.2) <$> ($ᵗ Compression)] =
            𝒟[(pure (CacheHasCollision tr.2.2.2.2.2) : ProbComp Prop)] := by
          have h1 : 𝒟[(fun _ : Compression => CacheHasCollision tr.2.2.2.2.2) <$> ($ᵗ Compression)] =
              𝒟[(pure (CacheHasCollision tr.2.2.2.2.2) : ProbComp Prop)] := by
            rw [map_eq_bind_pure_comp]
            exact OracleComp.evalDist_bind_const ($ᵗ Compression) (pure (CacheHasCollision tr.2.2.2.2.2) : ProbComp Prop)
          rw [OracleComp.evalDist_bind_const ($ᵗ (Index → Salt)), h1]
        simpa only [id_map] using (EvalDistEq.of_evalDist_eq hc).prEvent_eq id
      exact hdrop.le
    -- Term 0: `CacheHasCollision` bounded directly by `compression_collision_bound`!
    have hterm0 : Pr{let tr ← lazyTrace}[CacheHasCollision tr.2.2.2.2.2] ≤
        (((17 * LENGTH + queryBudget) * (17 * LENGTH + queryBudget - 1) : Nat) : ENNReal) / (2 * 2 ^ 256) := by
      have hcache_eq :
          ((fun tr => tr.2.2.2.2.2) <$> lazyTrace) =
          (Prod.snd <$> compressionRun perm (combinedIdealGame perm adversary) ∅) := by
        unfold lazyTrace combinedIdealGame stage1
        simp only [compression_run_bind_h, compression_run_liftCoins, compression_run_pure,
          map_bind, map_pure, bind_map_left]
      have hpr : Pr{let tr ← lazyTrace}[CacheHasCollision tr.2.2.2.2.2] =
          prEvent ((fun r => CacheHasCollision r.2) <$> compressionRun perm (combinedIdealGame perm adversary) ∅) := by
        have h1 : (fun tr => CacheHasCollision tr.2.2.2.2.2) <$> lazyTrace =
            CacheHasCollision <$> ((fun tr => tr.2.2.2.2.2) <$> lazyTrace) :=
          (Functor.map_map _ _ _).symm
        have h2 : (fun r : Unit × CompressionCache => CacheHasCollision r.2) <$>
              compressionRun perm (combinedIdealGame perm adversary) ∅ =
            CacheHasCollision <$> (Prod.snd <$> compressionRun perm (combinedIdealGame perm adversary) ∅) :=
          (Functor.map_map _ _ _).symm
        change prEvent ((fun tr => CacheHasCollision tr.2.2.2.2.2) <$> lazyTrace) = _
        rw [h1, h2, hcache_eq]
      rw [hpr]
      exact compression_collision_bound perm (combinedIdealGame perm adversary)
        (17 * LENGTH + queryBudget) (qb_combinedIdealGame perm adversary bounded)
    -- Term 1: Pointwise bound on every supported trace with `¬ CacheHasCollision cache₃`
    have hterm1 :
        Pr{let tr ← lazyTrace
           let sHid ← $ᵗ (Index → Salt)
           let table ← $ᵗ Compression}[
          ¬ CacheHasCollision tr.2.2.2.2.2 ∧
          (¬ Good27 perm (tableExtending tr.2.2.2.2.2 table) tr.1.2 tr.1.1.1.message₀ tr.1.1.1.message₁ tr.2.1 tr.1.1.1.positions sHid ∨
           ∃ x, tr.2.2.2.2.2 x ≠ none ∧
             marked27 perm (tableExtending tr.2.2.2.2.2 table) tr.1.1.1.message₀ tr.1.1.1.message₁ tr.1.1.1.positions sHid (.inr (.inl x)) = true)] ≤
        ((queryBudget / 9 : Nat) : ENNReal) / 2 ^ 117 +
        (((16 * LENGTH * (2 * (queryBudget + 17 * LENGTH)) : Nat) : ENNReal) / 2 ^ 256 +
         ((16 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256) := by
      apply prEvent_bind_le_const_of_support
      rintro ⟨⟨fc, cache₁⟩, sOpen, y8, ⟨rp, cache₂⟩, ⟨out₂, cache₃⟩⟩ htr
      by_cases hnoColl : ¬ CacheHasCollision cache₃
      · -- Unpack support of the 3 lazy phases
        simp only [lazyTrace, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at htr
        obtain ⟨p1, hp1, sO', _, y8', _, p2, hp2, p3, hp3, hEq⟩ := htr
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hEq.symm
        -- Extract Stage-1, Stage-2, Stage-3 query counts & key covers
        have hfc_supp : fc ∈ support (Hiding.counted adversary.choose) := by
          have hproj : fc ∈ support ((simulateQ (compressionHandler perm) (Hiding.counted adversary.choose)).run' ∅) := by
            rw [StateT.run'_eq, support_map]; exact ⟨(fc, cache₁), hp1, rfl⟩
          exact support_simulateQ_run'_subset (compressionHandler perm) (Hiding.counted adversary.choose) ∅ hproj
        have hout_supp : out₂ ∈ support (Hiding.counted (adversary.observe fc.1.aux rp.1 rp.2)) := by
          have hproj : out₂ ∈ support ((simulateQ (compressionHandler perm)
              (Hiding.counted (adversary.observe fc.1.aux rp.1 rp.2))).run' cache₂) := by
            rw [StateT.run'_eq, support_map]; exact ⟨(out₂, cache₃), hp3, rfl⟩
          exact support_simulateQ_run'_subset (compressionHandler perm) _ cache₂ hproj
        have htot_q : fc.2 + out₂.2 ≤ queryBudget := (bounded fc hfc_supp).2 rp.1 rp.2 out₂ hout_supp
        obtain ⟨keys₁, hkeys₁_card, hkeys₁_cov⟩ := compression_cache_new_covered perm adversary.choose ∅ (fc, cache₁) hp1
        obtain ⟨keys₂_new, hkeys₂_card, hkeys₂_cov⟩ := compression_cache_covered_of_qb perm _
          (17 * LENGTH) (qb_specCommitOpenIdeal9Q perm fc.1.message₀ sOpen fc.1.positions y8) cache₁ (rp, cache₂) hp2
        obtain ⟨keys₃_new, hkeys₃_card, hkeys₃_cov⟩ := compression_cache_new_covered perm
          (adversary.observe fc.1.aux rp.1 rp.2) cache₂ (out₂, cache₃) hp3
        have hmono₁₂ := compression_cache_mono perm _ cache₁ (rp, cache₂) hp2
        have hmono₂₃ := compression_cache_mono perm _ cache₂ (out₂, cache₃) hp3
        have hmono₁₃ : ∀ x y, cache₁ x = some y → cache₃ x = some y := fun x y h => hmono₂₃ x y (hmono₁₂ x y h)
        -- Extract open-leaf invariants from `buildTreeQ` inside `specCommitOpenIdeal9Q`
        unfold specCommitOpenIdeal9Q at hp2
        simp only [compression_run_bind_h, mem_support_bind_iff] at hp2
        obtain ⟨rT, hrT, hTfin⟩ := hp2
        rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hTfin
        have hc2_eq : cache₂ = rT.2 := congrArg Prod.snd hTfin
        subst hc2_eq
        obtain ⟨hopen2, hnew2⟩ := buildTreeQ_cache_invariants perm fc.1.message₀ sOpen fc.1.positions y8
          DEPTH (le_refl _) 0 cache₁ rT hrT
        let advKeys : Finset (BitVec 512) := keys₁ ∪ keys₃_new
        let allKeys : Finset (BitVec 512) := keys₁ ∪ keys₂_new ∪ keys₃_new
        dsimp only at hkeys₁_card hkeys₃_card
        have hadv_card : advKeys.card ≤ queryBudget :=
          (Finset.card_union_le _ _).trans (by omega)
        have hall_card : allKeys.card ≤ queryBudget + 17 * LENGTH :=
          (Finset.card_union_le _ _).trans ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans (by omega))
        have hall_cov : ∀ x, cache₃ x ≠ none → x ∈ allKeys := by
          intro x hx3
          by_cases h1 : cache₁ x ≠ none
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hkeys₁_cov x rfl h1))
          · push Not at h1
            by_cases h2 : rT.2 x ≠ none
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hkeys₂_cov x h1 h2))
            · push Not at h2
              exact Finset.mem_union_right _ (hkeys₃_cov x h2 hx3)
        have hadv_sub : ∀ x, cache₃ x ≠ none → x ∉ advKeys → IsLeafTag x →
            IsOpenLeafKey perm cache₃ fc.1.message₀ sOpen fc.1.positions x := by
          intro x hx3 hnot hlt
          have hnot1 : cache₁ x = none := by
            by_contra hne; exact hnot (Finset.mem_union_left _ (hkeys₁_cov x rfl hne))
          have h2 : rT.2 x ≠ none := by
            by_contra hnone; exact hnot (Finset.mem_union_right _ (hkeys₃_cov x hnone hx3))
          exact isOpenLeafKey_mono perm hmono₂₃ (hnew2 x hnot1 h2 hlt)
        have hopen3 : ∀ i : Index, i ∈ fc.1.positions → ∀ k : Fin 9,
            cache₃ (leafChainInput perm (tableExtending cache₃ (fun _ => 0)) (sOpen i) i (fc.1.message₀ i) k.val) ≠ none := by
          intro i hi k
          have h2 := hopen2 i hi (by simp) (by rw [zero_add, one_mul, two_pow_depth_eq_length]; exact i.isLt)
          have heq := leafChainInput_mono_cache perm hmono₂₃ (sOpen i) i (fc.1.message₀ i) k.val k.isLt
            (fun m hm => h2 ⟨m, by omega⟩) (fun _ => 0)
          rw [heq]
          cases hg : rT.2 (leafChainInput perm (tableExtending rT.2 (fun _ => 0)) (sOpen i) i (fc.1.message₀ i) k.val) with
          | none => exact absurd hg (h2 k)
          | some y => exact ne_none_of_eq_some (hmono₂₃ _ y hg)
        let img1 : Finset Digest := allKeys.image low256Input
        let img2 : Finset Digest := allKeys.image (fun z => (cache₃ z).getD 0)
        let targetDigests : Finset Digest := img1 ∪ img2
        have htarget_card : targetDigests.card ≤ 2 * (queryBudget + 17 * LENGTH) := by
          have h1 := Finset.card_union_le img1 img2
          have h2 : img1.card ≤ allKeys.card := Finset.card_image_le
          have h3 : img2.card ≤ allKeys.card := Finset.card_image_le
          dsimp only [targetDigests]; omega
        let pairDraw := do let sHid ← $ᵗ (Index → Salt); let table ← $ᵗ Compression; pure (sHid, table)
        have hpair_rew : ∀ q : (Index → Salt) × Compression → Prop,
            Pr{let z ← pairDraw}[q z] =
            Pr{let sHid ← $ᵗ (Index → Salt); let table ← $ᵗ Compression}[q (sHid, table)] := fun q => by
          change prEvent (q <$> (($ᵗ (Index → Salt)) >>= fun sHid => ($ᵗ Compression) >>= fun table => pure (sHid, table))) = _
          simp only [map_bind, map_pure]
          simp only [bind_pure_eq_map]
        have hred :
            Pr{let sHid ← $ᵗ (Index → Salt)
               let table ← $ᵗ Compression}[
              ¬ CacheHasCollision cache₃ ∧
              (¬ Good27 perm (tableExtending cache₃ table) cache₁ fc.1.message₀ fc.1.message₁ sOpen fc.1.positions sHid ∨
               ∃ x, cache₃ x ≠ none ∧ marked27 perm (tableExtending cache₃ table) fc.1.message₀ fc.1.message₁ fc.1.positions sHid (.inr (.inl x)) = true)] ≤
            Pr{let q ← pairDraw}[
              EventCompleteChain perm cache₃ advKeys fc.1.message₀ fc.1.message₁ fc.1.positions q.1 ∨
              (EventUnchainedHit perm cache₃ targetDigests fc.1.message₀ fc.1.message₁ q.1 q.2 ∨
               EventFreshCollision perm cache₃ fc.1.message₀ fc.1.message₁ q.1 q.2)] := by
          have hmono := prEvent_do_mono pairDraw
            (fun q => let C := tableExtending cache₃ q.2
              ¬ CacheHasCollision cache₃ ∧
              (¬ Good27 perm C cache₁ fc.1.message₀ fc.1.message₁ sOpen fc.1.positions q.1 ∨
               ∃ x, cache₃ x ≠ none ∧ marked27 perm C fc.1.message₀ fc.1.message₁ fc.1.positions q.1 (.inr (.inl x)) = true))
            (fun q => EventCompleteChain perm cache₃ advKeys fc.1.message₀ fc.1.message₁ fc.1.positions q.1 ∨
              (EventUnchainedHit perm cache₃ targetDigests fc.1.message₀ fc.1.message₁ q.1 q.2 ∨
               EventFreshCollision perm cache₃ fc.1.message₀ fc.1.message₁ q.1 q.2))
            (fun q _ h => post_cache_bad_implies_events perm cache₁ cache₃ hmono₁₃ advKeys allKeys
              fc.1.message₀ fc.1.message₁ sOpen q.1 fc.1.positions q.2 hall_cov
              hadv_sub hopen3 hnoColl h.2)
          rw [hpair_rew] at hmono
          exact hmono
        refine hred.trans ((prEvent_do_or_le pairDraw _ _).trans (add_le_add ?_ ((prEvent_do_or_le pairDraw _ _).trans (add_le_add ?_ ?_))))
        · -- Event A
          have hfst : 𝒟[Prod.fst <$> pairDraw] = 𝒟[$ᵗ (Index → Salt)] := by
            simp only [pairDraw, map_bind, map_pure]
            have hc : ∀ s : Index → Salt, 𝒟[($ᵗ Compression) >>= fun _ => pure s] = 𝒟[pure s] := fun s =>
              OracleComp.evalDist_bind_const ($ᵗ Compression) (pure s)
            simpa only [bind_pure] using _root_.evalDist_bind_congr ($ᵗ (Index → Salt)) _ _ hc
          have hpr := (EvalDistEq.of_evalDist_eq hfst).prEvent_eq
            (EventCompleteChain perm cache₃ advKeys fc.1.message₀ fc.1.message₁ fc.1.positions)
          simp only [prEvent_map] at hpr
          rw [hpr]
          refine (eventCompleteChain_prob_le perm cache₃ advKeys hnoColl fc.1.message₀ fc.1.message₁ fc.1.positions).trans ?_
          apply ENNReal.div_le_div_right
          exact_mod_cast (Nat.div_le_div_right hadv_card)
        · -- Event B
          have hb : Pr{let q ← pairDraw}[EventUnchainedHit perm cache₃ targetDigests fc.1.message₀ fc.1.message₁ q.1 q.2] ≤
              ((16 * LENGTH * targetDigests.card : Nat) : ENNReal) / 2 ^ 256 := by
            rw [hpair_rew]
            exact prEvent_bind_le_const_of_support ($ᵗ (Index → Salt))
              (fun sHid => EventUnchainedHit perm cache₃ targetDigests fc.1.message₀ fc.1.message₁ sHid <$> ($ᵗ Compression))
              (((16 * LENGTH * targetDigests.card : Nat) : ENNReal) / 2 ^ 256)
              (fun sHid _ => eventUnchainedHit_prob_le perm cache₃ targetDigests fc.1.message₀ fc.1.message₁ sHid)
          refine hb.trans (ENNReal.div_le_div_right ?_ _)
          exact_mod_cast (Nat.mul_le_mul_left (16 * LENGTH) htarget_card)
        · -- Event C
          rw [hpair_rew]
          exact prEvent_bind_le_const_of_support ($ᵗ (Index → Salt))
            (fun sHid => EventFreshCollision perm cache₃ fc.1.message₀ fc.1.message₁ sHid <$> ($ᵗ Compression))
            (((16 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256)
            (fun sHid _ => eventFreshCollision_prob_le perm cache₃ fc.1.message₀ fc.1.message₁ sHid)
      · -- `CacheHasCollision cache₃` holds -> conjunction is False -> prob = 0
        apply prEvent_bind_le_const_of_support; intro sHid _
        rw [prEvent_eq_zero_of_forall_not _ _ fun _ h => hnoColl h.1]
        exact zero_le
    -- Combine Term 0 + Term 1 via `hiding_117_analytic_bound`!
    have hfinal_enn :
        (∑' p1, Pr{let k ← stage1}[k = p1] * badAfterStage1 p1) ≤
        (((17 * LENGTH + queryBudget) * (17 * LENGTH + queryBudget - 1) : Nat) : ENNReal) / (2 * 2 ^ 256) +
        (((queryBudget / 9 : Nat) : ENNReal) / 2 ^ 117 +
         (((16 * LENGTH * (2 * (queryBudget + 17 * LENGTH)) : Nat) : ENNReal) / 2 ^ 256 +
          ((16 * LENGTH * LENGTH : Nat) : ENNReal) / 2 ^ 256)) :=
      htotal_prob.trans (add_le_add hterm0 hterm1)
    exact havg1.trans ((ENNReal.toReal_mono (by finiteness) hfinal_enn).trans
      (hiding_117_analytic_bound queryBudget hhuge))
  simpa only [measureTVDist, hstaged_eq false, hstaged_eq true] using hdist

end CommitGolfCandidate
