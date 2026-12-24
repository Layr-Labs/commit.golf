import CommitGolfCandidate.MixedRadixSpec
import CommitGolfCandidate.CompressionSampling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Adaptive exponential birthday bound for 5-step hardened mixed-radix chains
(`M = 17 * 2^229`), 248-bit cap digests (`0x70..0x76`), and 256-bit intermediate/root
link integrity (`No256Link`), using pure compression ROM lazy sampling. -/

namespace CommitGolfCandidate
open CommitGolf OracleComp OracleSpec

/-! ### Tag Classification and Valid 5-Step Hardened Chains -/

/-- Monomorphic lookup on `CompressionCache`, fixing input/output types to `CompressionInput` and `Digest`. -/
def cacheGet (cache : CompressionCache) (x : CompressionInput) : Option Digest := cache x

private theorem cacheGet_empty (x : CompressionInput) : cacheGet ∅ x = none := rfl

private theorem cacheGet_cacheQuery_self (cache : CompressionCache) (x : CompressionInput) (y : Digest) :
    cacheGet (cache.cacheQuery x y) x = some y :=
  QueryCache.cacheQuery_self cache x y

private theorem cacheGet_cacheQuery_of_ne (cache : CompressionCache) {x k : CompressionInput}
    (y : Digest) (hne : k ≠ x) :
    cacheGet (cache.cacheQuery x y) k = cacheGet cache k :=
  QueryCache.cacheQuery_of_ne cache y hne

def isStage0Tag (h : Nat) (x : CompressionInput) : Prop :=
  h < CAP_START ∧
    (tagByte x).toNat = if h = 0 then 0x07 else 0x10 + (h - 1)

def isHardenTag (h s : Nat) (x : CompressionInput) : Prop :=
  h < CAP_START ∧ s < 4 ∧ (tagByte x).toNat = 0x20 + 4 * h + s

def isCapQuery (x : CompressionInput) : Prop :=
  0x70 ≤ (tagByte x).toNat ∧ (tagByte x).toNat ≤ 0x76

instance (h : Nat) (x : CompressionInput) : Decidable (isStage0Tag h x) := by
  unfold isStage0Tag; infer_instance

instance (h s : Nat) (x : CompressionInput) : Decidable (isHardenTag h s x) := by
  unfold isHardenTag; infer_instance

instance (x : CompressionInput) : Decidable (isCapQuery x) := by
  unfold isCapQuery; infer_instance

/-- `x` is a valid stage-4 hardening query for height `h < 17` whose 4 predecessor
calls (`stage 0 → harden 0 → harden 1 → harden 2`) are already populated in `cache`. -/
def HasValidPrefix (cache : CompressionCache) (h : Nat) (x4 : CompressionInput) : Prop :=
  h < CAP_START ∧
  ∃ (x0 : CompressionInput) (y0 y1 y2 y3 : Digest),
    isStage0Tag h x0 ∧
    cacheGet cache x0 = some y0 ∧
    cacheGet cache (hardenInput y0 (BitVec.ofNat 8 (0x20 + 4 * h))) = some y1 ∧
    cacheGet cache (hardenInput y1 (BitVec.ofNat 8 (0x20 + 4 * h + 1))) = some y2 ∧
    cacheGet cache (hardenInput y2 (BitVec.ofNat 8 (0x20 + 4 * h + 2))) = some y3 ∧
    x4 = hardenInput y3 (BitVec.ofNat 8 (0x20 + 4 * h + 3))

def IsValidStage4Prefix (cache : CompressionCache) (x4 : CompressionInput) : Prop :=
  ∃ h, HasValidPrefix cache h x4

/-- A completed valid stage-4 entry in `cache`. -/
def IsValidStage4 (cache : CompressionCache) (x4 : CompressionInput) : Prop :=
  cacheGet cache x4 ≠ none ∧ IsValidStage4Prefix cache x4

/-- A 248-bit collision among two distinct cap queries in `cache`. -/
def CacheHasCapCollision (cache : CompressionCache) : Prop :=
  ∃ (x₁ x₂ : CompressionInput) (y₁ y₂ : Digest),
    isCapQuery x₁ ∧ isCapQuery x₂ ∧ x₁ ≠ x₂ ∧
    cacheGet cache x₁ = some y₁ ∧ cacheGet cache x₂ = some y₂ ∧ low248 y₁ = low248 y₂

/-- A `reduce17Key` collision among two distinct completed valid stage-4 chains in `cache`. -/
def CacheHasHardenedCollision (cache : CompressionCache) : Prop :=
  ∃ (x₁ x₂ : CompressionInput) (y₁ y₂ : Digest),
    IsValidStage4 cache x₁ ∧ IsValidStage4 cache x₂ ∧ x₁ ≠ x₂ ∧
    cacheGet cache x₁ = some y₁ ∧ cacheGet cache x₂ = some y₂ ∧ reduce17Key y₁ = reduce17Key y₂

/-- Combined bad event on the final compression cache. -/
def CacheBad (cache : CompressionCache) : Prop :=
  CacheHasCollision cache ∨ CacheHasCapCollision cache ∨ CacheHasHardenedCollision cache

/-! ### Static 5-to-1 Disjointness of Valid Stage-4 Chains -/

/-- Packed witness for `IsValidStage4Prefix cache x4` so only one `Classical.choice` is needed. -/
private structure ValidPrefixWitness (cache : CompressionCache) (x4 : CompressionInput) where
  h : Nat
  x0 : CompressionInput
  y0 : Digest
  y1 : Digest
  y2 : Digest
  y3 : Digest
  hh : h < CAP_START
  hst0 : isStage0Tag h x0
  hc0 : cacheGet cache x0 = some y0
  hc1 : cacheGet cache (hardenInput y0 (BitVec.ofNat 8 (0x20 + 4 * h))) = some y1
  hc2 : cacheGet cache (hardenInput y1 (BitVec.ofNat 8 (0x20 + 4 * h + 1))) = some y2
  hc3 : cacheGet cache (hardenInput y2 (BitVec.ofNat 8 (0x20 + 4 * h + 2))) = some y3
  hx4 : x4 = hardenInput y3 (BitVec.ofNat 8 (0x20 + 4 * h + 3))

private noncomputable def chooseValidPrefix {cache : CompressionCache} {x4 : CompressionInput}
    (hp : IsValidStage4Prefix cache x4) : ValidPrefixWitness cache x4 :=
  Classical.choice (by
    obtain ⟨h, hh, x0, y0, y1, y2, y3, hst0, hc0, hc1, hc2, hc3, hx4⟩ := hp
    exact ⟨⟨h, x0, y0, y1, y2, y3, hh, hst0, hc0, hc1, hc2, hc3, hx4⟩⟩)

/-- Every valid stage-4 entry owns 5 pairwise-disjoint populated cache keys,
so `5 * |valid4| ≤ |keys|` (even without needing `¬ CacheHasCollision`, purely by tag disjointness
and determinism of `cache`!). -/
theorem five_mul_valid4_le_card {cache : CompressionCache}
    (keys : Finset (CompressionInput)) (covers : ∀ x, cacheGet cache x ≠ none → x ∈ keys)
    (v4 : Finset (CompressionInput)) (hv4 : ∀ x ∈ v4, IsValidStage4 cache x) :
    5 * v4.card ≤ keys.card := by
  classical
  let witness (x : {z // z ∈ v4}) : ValidPrefixWitness cache x.1 :=
    chooseValidPrefix (hv4 x.1 x.2).2
  let f : {x // x ∈ v4} × Fin 5 → CompressionInput := fun ⟨x, s⟩ =>
    match s.val with
    | 0 => (witness x).x0
    | 1 => hardenInput (witness x).y0 (BitVec.ofNat 8 (0x20 + 4 * (witness x).h))
    | 2 => hardenInput (witness x).y1 (BitVec.ofNat 8 (0x20 + 4 * (witness x).h + 1))
    | 3 => hardenInput (witness x).y2 (BitVec.ofNat 8 (0x20 + 4 * (witness x).h + 2))
    | _ => x.1
  have hmem : ∀ p : {x // x ∈ v4} × Fin 5, f p ∈ keys := by
    rintro ⟨x, ⟨s, hs⟩⟩
    apply covers
    dsimp only [f]
    match s with
    | 0 => simp [(witness x).hc0]
    | 1 => simp [(witness x).hc1]
    | 2 => simp [(witness x).hc2]
    | 3 => simp [(witness x).hc3]
    | 4 => exact (hv4 x.1 x.2).1
  have htag : ∀ (x : {z // z ∈ v4}) (s : Fin 5),
      (s.val = 0 → (tagByte (f (x, s))).toNat = if (witness x).h = 0 then 0x07 else 0x10 + ((witness x).h - 1)) ∧
      (1 ≤ s.val → (tagByte (f (x, s))).toNat = 0x20 + 4 * (witness x).h + (s.val - 1)) := by
    intro x ⟨s, hs⟩
    have hh : (witness x).h < 17 := (witness x).hh
    match s with
    | 0 => exact ⟨fun _ => (witness x).hst0.2, fun hge => by dsimp only at hge; omega⟩
    | 1 =>
      refine ⟨fun h0 => by dsimp only at h0; omega, fun _ => ?_⟩
      change (tagByte (hardenInput (witness x).y0 (BitVec.ofNat 8 (0x20 + 4 * (witness x).h)))).toNat = _
      rw [tagByte_hardenInput, BitVec.toNat_ofNat]; dsimp only; omega
    | 2 =>
      refine ⟨fun h0 => by dsimp only at h0; omega, fun _ => ?_⟩
      change (tagByte (hardenInput (witness x).y1 (BitVec.ofNat 8 (0x20 + 4 * (witness x).h + 1)))).toNat = _
      rw [tagByte_hardenInput, BitVec.toNat_ofNat]; dsimp only; omega
    | 3 =>
      refine ⟨fun h0 => by dsimp only at h0; omega, fun _ => ?_⟩
      change (tagByte (hardenInput (witness x).y2 (BitVec.ofNat 8 (0x20 + 4 * (witness x).h + 2)))).toNat = _
      rw [tagByte_hardenInput, BitVec.toNat_ofNat]; dsimp only; omega
    | 4 =>
      refine ⟨fun h0 => by dsimp only at h0; omega, fun _ => ?_⟩
      change (tagByte x.1).toNat = _
      conv_lhs => rw [(witness x).hx4]
      rw [tagByte_hardenInput, BitVec.toNat_ofNat]; dsimp only; omega
  have hinj : Function.Injective f := by
    rintro ⟨a, ⟨sa, hsa⟩⟩ ⟨b, ⟨sb, hsb⟩⟩ heq
    have hta := htag a ⟨sa, hsa⟩
    have htb := htag b ⟨sb, hsb⟩
    dsimp only at hta htb
    have htag_eq : (tagByte (f (a, ⟨sa, hsa⟩))).toNat = (tagByte (f (b, ⟨sb, hsb⟩))).toNat :=
      congrArg (fun z => (tagByte z).toNat) heq
    have ha_h : (witness a).h < 17 := (witness a).hh
    have hb_h : (witness b).h < 17 := (witness b).hh
    have hsame_s : sa = sb := by
      by_cases h0a : sa = 0 <;> by_cases h0b : sb = 0
      · omega
      · have h1 := hta.1 h0a; have h2 := htb.2 (by omega); split_ifs at h1 <;> omega
      · have h1 := hta.2 (by omega); have h2 := htb.1 h0b; split_ifs at h2 <;> omega
      · have h1 := hta.2 (by omega); have h2 := htb.2 (by omega); omega
    subst hsame_s
    have hsame_h : (witness a).h = (witness b).h := by
      by_cases h0 : sa = 0
      · have h1 := hta.1 h0; have h2 := htb.1 h0; split_ifs at h1 h2 <;> omega
      · have h1 := hta.2 (by omega); have h2 := htb.2 (by omega); omega
    have hcache_eq : ∀ u v y₁ y₂, u = v → cacheGet cache u = some y₁ →
        cacheGet cache v = some y₂ → y₁ = y₂ := by
      intro u v y₁ y₂ huv h1 h2; subst huv; rw [h1] at h2; exact Option.some.inj h2
    have hab : a.1 = b.1 := by
      have hc0a := (witness a).hc0; have hc1a := (witness a).hc1
      have hc2a := (witness a).hc2; have hc3a := (witness a).hc3
      have hc0b := (witness b).hc0; have hc1b := (witness b).hc1
      have hc2b := (witness b).hc2; have hc3b := (witness b).hc3
      have hsa5 : sa = 0 ∨ sa = 1 ∨ sa = 2 ∨ sa = 3 ∨ sa = 4 := by omega
      rcases hsa5 with rfl | rfl | rfl | rfl | rfl
      · have heq' : (witness a).x0 = (witness b).x0 := heq
        have hy0 : (witness a).y0 = (witness b).y0 := hcache_eq _ _ _ _ heq' hc0a hc0b
        have hy1 : (witness a).y1 = (witness b).y1 := hcache_eq _ _ _ _ (by rw [hy0, hsame_h]) hc1a hc1b
        have hy2 : (witness a).y2 = (witness b).y2 := hcache_eq _ _ _ _ (by rw [hy1, hsame_h]) hc2a hc2b
        have hy3 : (witness a).y3 = (witness b).y3 := hcache_eq _ _ _ _ (by rw [hy2, hsame_h]) hc3a hc3b
        rw [(witness a).hx4, (witness b).hx4, hy3, hsame_h]
      · have heq' : hardenInput (witness a).y0 (BitVec.ofNat 8 (0x20 + 4 * (witness a).h)) =
            hardenInput (witness b).y0 (BitVec.ofNat 8 (0x20 + 4 * (witness b).h)) := heq
        have hy1 : (witness a).y1 = (witness b).y1 := hcache_eq _ _ _ _ heq' hc1a hc1b
        have hy2 : (witness a).y2 = (witness b).y2 := hcache_eq _ _ _ _ (by rw [hy1, hsame_h]) hc2a hc2b
        have hy3 : (witness a).y3 = (witness b).y3 := hcache_eq _ _ _ _ (by rw [hy2, hsame_h]) hc3a hc3b
        rw [(witness a).hx4, (witness b).hx4, hy3, hsame_h]
      · have heq' : hardenInput (witness a).y1 (BitVec.ofNat 8 (0x20 + 4 * (witness a).h + 1)) =
            hardenInput (witness b).y1 (BitVec.ofNat 8 (0x20 + 4 * (witness b).h + 1)) := heq
        have hy2 : (witness a).y2 = (witness b).y2 := hcache_eq _ _ _ _ heq' hc2a hc2b
        have hy3 : (witness a).y3 = (witness b).y3 := hcache_eq _ _ _ _ (by rw [hy2, hsame_h]) hc3a hc3b
        rw [(witness a).hx4, (witness b).hx4, hy3, hsame_h]
      · have heq' : hardenInput (witness a).y2 (BitVec.ofNat 8 (0x20 + 4 * (witness a).h + 2)) =
            hardenInput (witness b).y2 (BitVec.ofNat 8 (0x20 + 4 * (witness b).h + 2)) := heq
        have hy3 : (witness a).y3 = (witness b).y3 := hcache_eq _ _ _ _ heq' hc3a hc3b
        rw [(witness a).hx4, (witness b).hx4, hy3, hsame_h]
      · exact heq
    exact Prod.ext (Subtype.ext hab) rfl
  have hcard : Fintype.card ({x // x ∈ v4} × Fin 5) ≤ keys.card := by
    have hle := Finset.card_le_card_of_injOn (s := Finset.univ) (t := keys) (fun p => f p)
      (fun p _ => hmem p) (fun p _ q _ h => hinj h)
    simpa only [Finset.card_univ] using hle
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hcard
  omega

/-! ### Single-Step Fresh-Query Bounds (`FreshFastBad` and `FreshHardenedColl`) -/

def FreshFastBad (cache : CompressionCache) (x : CompressionInput) (answer : Digest) : Prop :=
  CacheHasCollision (cache.cacheQuery x answer) ∨
  (∃ y, cacheGet cache y ≠ none ∧ low256Input y = answer) ∨
  (isCapQuery x ∧ ∃ y z, isCapQuery y ∧ y ≠ x ∧ cacheGet cache y = some z ∧ low248 z = low248 answer)

/-- At most `258 * keys.card / 2^256` chance of `FreshFastBad` on a uniform 256-bit answer. -/
theorem fresh_fast_bad_bound (cache : CompressionCache) (x : CompressionInput)
    (keys : Finset (CompressionInput)) (noColl : ¬ CacheHasCollision cache)
    (covers : ∀ k, cacheGet cache k ≠ none → k ∈ keys) :
    (prEvent ((fun answer => FreshFastBad cache x answer) <$> ($ᵗ Digest))) ≤
      ((258 * keys.card : Nat) : ENNReal) / 2 ^ 256 := by
  classical
  have h1 : (prEvent ((fun a => CacheHasCollision (cache.cacheQuery x a)) <$> ($ᵗ Digest))) ≤
      (keys.card : ENNReal) / 2 ^ 256 :=
    fresh_compression_collision_bound cache x keys noColl covers
  have h2 : (prEvent ((fun a => ∃ y, cacheGet cache y ≠ none ∧ low256Input y = a) <$> ($ᵗ Digest))) ≤
      (keys.card : ENNReal) / 2 ^ 256 := by
    rw [SampleableType.prEvent_uniformSample]
    have hsub : (Finset.univ.filter fun a : Digest => ∃ y, cacheGet cache y ≠ none ∧ low256Input y = a) ⊆
        keys.image low256Input := by
      intro a ha
      obtain ⟨y, hy, rfl⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_image_of_mem _ (covers y hy)
    have hcard : (Finset.univ.filter fun a : Digest => ∃ y, cacheGet cache y ≠ none ∧ low256Input y = a).card ≤
        keys.card := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hdom : Fintype.card Digest = 2 ^ 256 := by simp [Digest]
    rw [hdom, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _
  have h3 : (prEvent ((fun a => isCapQuery x ∧ ∃ y z, isCapQuery y ∧ y ≠ x ∧
        cacheGet cache y = some z ∧ low248 z = low248 a) <$> ($ᵗ Digest))) ≤
      ((256 * keys.card : Nat) : ENNReal) / 2 ^ 256 := by
    rw [SampleableType.prEvent_uniformSample]
    let S := Finset.univ.filter fun a : Digest =>
      isCapQuery x ∧ ∃ y z, isCapQuery y ∧ y ≠ x ∧ cacheGet cache y = some z ∧ low248 z = low248 a
    let g : CompressionInput → Finset (BitVec 248) := fun y =>
      match cacheGet cache y with | some z => {low248 z} | none => ∅
    let T : Finset (BitVec 248) := keys.biUnion g
    have hT_card : T.card ≤ keys.card := by
      calc T.card ≤ ∑ y ∈ keys, (g y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ keys, 1 := Finset.sum_le_sum fun y _ => by
              dsimp only [g]; cases cacheGet cache y <;> simp
        _ = keys.card := by simp
    have hS_sub : S ⊆ (Finset.univ (α := BitVec 8) ×ˢ T).image (fun p => p.1 ++ p.2) := by
      intro a ha
      obtain ⟨_, y, z, _, _, hcy, hlow⟩ := (Finset.mem_filter.mp ha).2
      have hyk : y ∈ keys := covers y (by simp [hcy])
      have hmemT : low248 a ∈ T := by
        rw [← hlow]
        exact Finset.mem_biUnion.mpr ⟨y, hyk, by simp [g, hcy]⟩
      refine Finset.mem_image.mpr ⟨(a.extractLsb' 248 8, low248 a),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hmemT⟩, ?_⟩
      exact BitVec.extractLsb'_append_extractLsb' (w := 8) (len := 248)
    have hS_card : S.card ≤ 256 * keys.card := by
      calc S.card ≤ ((Finset.univ (α := BitVec 8) ×ˢ T).image (fun p => p.1 ++ p.2)).card :=
            Finset.card_le_card hS_sub
        _ ≤ (Finset.univ (α := BitVec 8) ×ˢ T).card := Finset.card_image_le
        _ = 256 * T.card := by simp [Finset.card_product]
        _ ≤ 256 * keys.card := Nat.mul_le_mul_left 256 hT_card
    have hdom : Fintype.card Digest = 2 ^ 256 := by simp [Digest]
    rw [hdom, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr hS_card) _
  have hor1 := prEvent_or_le ($ᵗ Digest)
    (fun a => CacheHasCollision (cache.cacheQuery x a))
    (fun a => (∃ y, cacheGet cache y ≠ none ∧ low256Input y = a) ∨
      (isCapQuery x ∧ ∃ y z, isCapQuery y ∧ y ≠ x ∧ cacheGet cache y = some z ∧ low248 z = low248 a))
  have hor2 := prEvent_or_le ($ᵗ Digest)
    (fun a => ∃ y, cacheGet cache y ≠ none ∧ low256Input y = a)
    (fun a => isCapQuery x ∧ ∃ y z, isCapQuery y ∧ y ≠ x ∧ cacheGet cache y = some z ∧ low248 z = low248 a)
  have hor12 : prEvent ((fun answer => FreshFastBad cache x answer) <$> ($ᵗ Digest)) ≤
      prEvent ((fun a => CacheHasCollision (cache.cacheQuery x a)) <$> ($ᵗ Digest)) +
      prEvent ((fun a => ∃ y, cacheGet cache y ≠ none ∧ low256Input y = a) <$> ($ᵗ Digest)) +
      prEvent ((fun a => isCapQuery x ∧ ∃ y z, isCapQuery y ∧ y ≠ x ∧
        cacheGet cache y = some z ∧ low248 z = low248 a) <$> ($ᵗ Digest)) := by
    have h := hor1.trans (add_le_add le_rfl hor2)
    rw [← add_assoc] at h
    exact h
  calc (prEvent ((fun answer => FreshFastBad cache x answer) <$> ($ᵗ Digest)))
      ≤ (keys.card : ENNReal) / 2 ^ 256 + (keys.card : ENNReal) / 2 ^ 256 +
        ((256 * keys.card : Nat) : ENNReal) / 2 ^ 256 :=
        hor12.trans (add_le_add (add_le_add h1 h2) h3)
    _ = ((258 * keys.card : Nat) : ENNReal) / 2 ^ 256 := by
        rw [← ENNReal.add_div, ← ENNReal.add_div]
        congr 1
        push_cast
        ring

/-- For a fresh valid stage-4 query, the probability of a `reduce17Key` collision with any
of `k` existing valid stage-4 entries is at most `k * 7895161 / 2^256`. -/
def FreshHardenedHit (cache : CompressionCache) (v4 : Finset (CompressionInput)) (answer : Digest) : Prop :=
  ∃ y ∈ v4, ∃ z, cacheGet cache y = some z ∧ reduce17Key z = reduce17Key answer

theorem fresh_hardened_hit_bound (cache : CompressionCache) (v4 : Finset (CompressionInput)) :
    (prEvent ((FreshHardenedHit cache v4) <$> ($ᵗ Digest))) ≤
      ((v4.card * 7895161 : Nat) : ENNReal) / 2 ^ 256 := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  let S := Finset.univ.filter (FreshHardenedHit cache v4)
  let g : CompressionInput → Finset Digest := fun y =>
    match cacheGet cache y with
    | some z => Finset.univ.filter (fun a : Digest => reduce17Key a = reduce17Key z)
    | none => ∅
  have hsub : S ⊆ v4.biUnion g := by
    intro a ha
    obtain ⟨y, hy, z, hcy, heq⟩ := (Finset.mem_filter.mp ha).2
    refine Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩
    simp [g, hcy, heq.symm]
  have hcard : S.card ≤ v4.card * 7895161 := by
    calc S.card ≤ (v4.biUnion g).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ v4, (g y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ v4, 7895161 := Finset.sum_le_sum fun y _ => by
            dsimp only [g]
            cases cacheGet cache y with
            | none => exact Nat.zero_le _
            | some z => exact reduce17Key_fiber_card (reduce17Key z)
      _ = v4.card * 7895161 := by simp
  have hdom : Fintype.card Digest = 2 ^ 256 := by simp [Digest]
  rw [hdom, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _

/-! ### Preservation of `Valid4` Under Non-Bad Updates -/

/-- When `¬ FreshFastBad cache x answer` and `cache x = none`, any entry `y` that is either `x`
or already populated in `cache` cannot newly acquire a valid 5-step chain prefix. -/
theorem valid4_prefix_update_of_not_fast_bad {cache : CompressionCache} {x : CompressionInput} {answer : Digest}
    (hsafe : ¬ FreshFastBad cache x answer)
    {h : Nat} {y : CompressionInput} (hy_in : y = x ∨ cacheGet cache y ≠ none)
    (hnew : HasValidPrefix (cache.cacheQuery x answer) h y) :
    HasValidPrefix cache h y := by
  have hnoback : ∀ z, cacheGet cache z ≠ none → low256Input z ≠ answer := by
    intro z hz heq
    exact hsafe (Or.inr (Or.inl ⟨z, hz, heq⟩))
  obtain ⟨hh, x0, y0, y1, y2, y3, hst0, hc0, hc1, hc2, hc3, hy_eq⟩ := hnew
  let x1 := hardenInput y0 (BitVec.ofNat 8 (0x20 + 4 * h))
  let x2 := hardenInput y1 (BitVec.ofNat 8 (0x20 + 4 * h + 1))
  let x3 := hardenInput y2 (BitVec.ofNat 8 (0x20 + 4 * h + 2))
  have ht3y : x3 ≠ y := by
    intro hEq
    have := congrArg (fun z => (tagByte z).toNat) hEq
    rw [hy_eq] at this
    dsimp only [x3] at this
    rw [tagByte_hardenInput, tagByte_hardenInput, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    unfold CAP_START at hh; omega
  have hne3 : x3 ≠ x := by
    intro hEq
    rcases hy_in with rfl | hy_old
    · exact ht3y hEq
    · have hy3_eq : y3 = answer := by
        change cacheGet (cache.cacheQuery x answer) x3 = some y3 at hc3
        rw [hEq, cacheGet_cacheQuery_self] at hc3
        exact (Option.some.inj hc3).symm
      exact hnoback y hy_old (by rw [hy_eq, low256Input_hardenInput, hy3_eq])
  have hc3' : cacheGet cache x3 = some y3 := by
    change cacheGet (cache.cacheQuery x answer) x3 = some y3 at hc3
    rwa [cacheGet_cacheQuery_of_ne _ _ hne3] at hc3
  have hne2 : x2 ≠ x := by
    intro hEq
    have hy2_eq : y2 = answer := by
      change cacheGet (cache.cacheQuery x answer) x2 = some y2 at hc2
      rw [hEq, cacheGet_cacheQuery_self] at hc2
      exact (Option.some.inj hc2).symm
    exact hnoback x3 (by simp [hc3']) (by simp [x3, low256Input_hardenInput, hy2_eq])
  have hc2' : cacheGet cache x2 = some y2 := by
    change cacheGet (cache.cacheQuery x answer) x2 = some y2 at hc2
    rwa [cacheGet_cacheQuery_of_ne _ _ hne2] at hc2
  have hne1 : x1 ≠ x := by
    intro hEq
    have hy1_eq : y1 = answer := by
      change cacheGet (cache.cacheQuery x answer) x1 = some y1 at hc1
      rw [hEq, cacheGet_cacheQuery_self] at hc1
      exact (Option.some.inj hc1).symm
    exact hnoback x2 (by simp [hc2']) (by simp [x2, low256Input_hardenInput, hy1_eq])
  have hc1' : cacheGet cache x1 = some y1 := by
    change cacheGet (cache.cacheQuery x answer) x1 = some y1 at hc1
    rwa [cacheGet_cacheQuery_of_ne _ _ hne1] at hc1
  have hne0 : x0 ≠ x := by
    intro hEq
    have hy0_eq : y0 = answer := by
      rw [hEq, cacheGet_cacheQuery_self] at hc0
      exact (Option.some.inj hc0).symm
    exact hnoback x1 (by simp [hc1']) (by simp [x1, low256Input_hardenInput, hy0_eq])
  have hc0' : cacheGet cache x0 = some y0 := by
    rwa [cacheGet_cacheQuery_of_ne _ _ hne0] at hc0
  exact ⟨hh, x0, y0, y1, y2, y3, hst0, hc0', hc1', hc2', hc3', hy_eq⟩

/-- When `¬ FreshFastBad cache x answer` and `cache x = none`, the cache stays free of
`CacheHasCollision` and `CacheHasCapCollision`; and if additionally either `¬ IsValidStage4Prefix cache x`
or `¬ FreshHardenedHit cache v4 answer`, it also stays free of `CacheHasHardenedCollision`. -/
theorem cache_bad_preserved {cache : CompressionCache} {x : CompressionInput} {answer : Digest}
    (hgood : ¬ CacheBad cache)
    (hsafe : ¬ FreshFastBad cache x answer)
    {v4 : Finset (CompressionInput)}
    (hv4_covers : ∀ y, IsValidStage4 cache y → y ∈ v4)
    (hnohit : IsValidStage4Prefix cache x → ¬ FreshHardenedHit cache v4 answer) :
    ¬ CacheBad (cache.cacheQuery x answer) := by
  intro hbad
  rcases hbad with hcoll | hcap | hhard
  · exact hsafe (Or.inl hcoll)
  · obtain ⟨a, b, ya, yb, hca, hcb, hne, hqa, hqb, hlow⟩ := hcap
    by_cases hax : a = x
    · subst hax
      rw [cacheGet_cacheQuery_self] at hqa
      have hya : ya = answer := (Option.some.inj hqa).symm
      rw [cacheGet_cacheQuery_of_ne _ _ hne.symm] at hqb
      exact hsafe (Or.inr (Or.inr ⟨hca, b, yb, hcb, hne.symm, hqb, hya ▸ hlow.symm⟩))
    · by_cases hbx : b = x
      · subst hbx
        rw [cacheGet_cacheQuery_self] at hqb
        have hyb : yb = answer := (Option.some.inj hqb).symm
        rw [cacheGet_cacheQuery_of_ne _ _ hax] at hqa
        exact hsafe (Or.inr (Or.inr ⟨hcb, a, ya, hca, hax, hqa, hyb ▸ hlow⟩))
      · rw [cacheGet_cacheQuery_of_ne _ _ hax] at hqa
        rw [cacheGet_cacheQuery_of_ne _ _ hbx] at hqb
        exact hgood (Or.inr (Or.inl ⟨a, b, ya, yb, hca, hcb, hne, hqa, hqb, hlow⟩))
  · obtain ⟨a, b, ya, yb, hva, hvb, hne, hqa, hqb, hkey⟩ := hhard
    have hpre_a : IsValidStage4Prefix cache a := by
      obtain ⟨h, hp⟩ := hva.2
      have hain : a = x ∨ cacheGet cache a ≠ none := by
        by_cases hax : a = x
        · exact Or.inl hax
        · rw [cacheGet_cacheQuery_of_ne _ _ hax] at hqa; exact Or.inr (by simp [hqa])
      exact ⟨h, valid4_prefix_update_of_not_fast_bad hsafe hain hp⟩
    have hpre_b : IsValidStage4Prefix cache b := by
      obtain ⟨h, hp⟩ := hvb.2
      have hbin : b = x ∨ cacheGet cache b ≠ none := by
        by_cases hbx : b = x
        · exact Or.inl hbx
        · rw [cacheGet_cacheQuery_of_ne _ _ hbx] at hqb; exact Or.inr (by simp [hqb])
      exact ⟨h, valid4_prefix_update_of_not_fast_bad hsafe hbin hp⟩
    by_cases hax : a = x
    · subst hax
      rw [cacheGet_cacheQuery_self] at hqa
      have hya : ya = answer := (Option.some.inj hqa).symm
      rw [cacheGet_cacheQuery_of_ne _ _ hne.symm] at hqb
      have hvb_old : IsValidStage4 cache b := ⟨by simp [hqb], hpre_b⟩
      exact hnohit hpre_a ⟨b, hv4_covers b hvb_old, yb, hqb, hya ▸ hkey.symm⟩
    · by_cases hbx : b = x
      · subst hbx
        rw [cacheGet_cacheQuery_self] at hqb
        have hyb : yb = answer := (Option.some.inj hqb).symm
        rw [cacheGet_cacheQuery_of_ne _ _ hax] at hqa
        have hva_old : IsValidStage4 cache a := ⟨by simp [hqa], hpre_a⟩
        exact hnohit hpre_b ⟨a, hv4_covers a hva_old, ya, hqa, hyb ▸ hkey⟩
      · rw [cacheGet_cacheQuery_of_ne _ _ hax] at hqa
        rw [cacheGet_cacheQuery_of_ne _ _ hbx] at hqb
        exact hgood (Or.inr (Or.inr ⟨a, b, ya, yb, ⟨by simp [hqa], hpre_a⟩,
          ⟨by simp [hqb], hpre_b⟩, hne, hqa, hqb, hkey⟩))

/-! ### Exact Adaptive Exponential Survival Product -/

noncomputable def pMaxReal : ℝ := (7895161 : ℝ) / (2 : ℝ) ^ 256

noncomputable def stepRate (j : Nat) : ℝ := min 1 ((j : ℝ) * pMaxReal)

noncomputable def survivalProd (k mMax : Nat) : ℝ :=
  ∏ j ∈ Finset.Ico k mMax, (1 - stepRate j)

noncomputable def survivalBound (k mMax : Nat) : ℝ :=
  1 - survivalProd k mMax

theorem pMaxReal_nonneg : 0 ≤ pMaxReal := by unfold pMaxReal; positivity

theorem stepRate_nonneg (j : Nat) : 0 ≤ stepRate j := by
  unfold stepRate; exact le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg j) pMaxReal_nonneg)

theorem stepRate_le_one (j : Nat) : stepRate j ≤ 1 := min_le_left _ _

theorem survivalProd_nonneg (k mMax : Nat) : 0 ≤ survivalProd k mMax := by
  unfold survivalProd
  apply Finset.prod_nonneg
  intro j _
  linarith [stepRate_le_one j]

private theorem real_prod_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self _ _)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self _ _)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private theorem real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := h0 a (Finset.mem_insert_self _ _)
    have hfg : f a ≤ g a := hle a (Finset.mem_insert_self _ _)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfg hgs hfs (hfa.trans hfg)

theorem survivalProd_le_one (k mMax : Nat) : survivalProd k mMax ≤ 1 := by
  unfold survivalProd
  exact real_prod_le_one _ _ (fun j _ => by linarith [stepRate_le_one j])
    (fun j _ => by linarith [stepRate_nonneg j])

theorem survivalBound_nonneg (k mMax : Nat) : 0 ≤ survivalBound k mMax := by
  unfold survivalBound; linarith [survivalProd_le_one k mMax]

theorem survivalBound_le_one (k mMax : Nat) : survivalBound k mMax ≤ 1 := by
  unfold survivalBound; linarith [survivalProd_nonneg k mMax]

/-- Exact one-step recurrence for `survivalBound`: for `k < mMax`,
`p + (1 - p) * F(k + 1) ≤ F(k)` whenever `0 ≤ p ≤ stepRate k`. -/
theorem survivalBound_step {k mMax : Nat} (hlt : k < mMax) {p : ℝ}
    (hple : p ≤ stepRate k) :
    p + (1 - p) * survivalBound (k + 1) mMax ≤ survivalBound k mMax := by
  have hprod : survivalProd k mMax = (1 - stepRate k) * survivalProd (k + 1) mMax := by
    unfold survivalProd
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)]
    congr 1
    apply Finset.prod_congr
    · ext j; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
    · intro _ _; rfl
  unfold survivalBound
  rw [hprod]
  have hnonneg : 0 ≤ survivalProd (k + 1) mMax := survivalProd_nonneg (k + 1) mMax
  nlinarith

/-- For `0 ≤ x ≤ 1 / 2000000`, `exp(-(1000001 / 1000000) * x) ≤ 1 - x`.
Uses only `Real.add_one_le_exp` (`1 + y ≤ exp(y)`), no calculus! -/
private theorem exp_neg_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2000000) :
    Real.exp (-((1000001 : ℝ) / 1000000 * x)) ≤ 1 - x := by
  set c : ℝ := (1000001 : ℝ) / 1000000
  have h1 : 1 + c * x ≤ Real.exp (c * x) := by linarith [Real.add_one_le_exp (c * x)]
  have hpos : 0 < 1 + c * x := by positivity
  have hinv : Real.exp (-(c * x)) ≤ (1 + c * x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos h1
  have hrat : (1 + c * x)⁻¹ ≤ 1 - x := by
    rw [inv_le_comm₀ hpos (by linarith)]
    have : 1 ≤ (1 - x) * (1 + c * x) := by
      have hc : c = 1 + 1 / 1000000 := by norm_num [c]
      rw [hc]
      nlinarith
    exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
  exact hinv.trans hrat

/-- Sum of `0 + 1 + ... + (m - 1)` as a real number equals `m * (m - 1) / 2`. -/
private theorem sum_range_nat_cast (m : Nat) :
    (∑ j ∈ Finset.range m, (j : ℝ)) = ((m * (m - 1) : Nat) : ℝ) / 2 := by
  have hnat : 2 * ∑ j ∈ Finset.range m, j = m * (m - 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      cases m with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
  have hreal : ((2 * ∑ j ∈ Finset.range m, j : Nat) : ℝ) = ((m * (m - 1) : Nat) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hreal
  linarith

/-- Exponential upper bound on `survivalBound 0 m` for all `m ≤ 2^125`. -/
theorem survivalBound_le_one_sub_exp {m : Nat} (hm : m ≤ 2 ^ 125) :
    survivalBound 0 m ≤
      1 - Real.exp (-((1000001 : ℝ) / 1000000 * (((m * (m - 1) : Nat) : ℝ) / 2 * pMaxReal))) := by
  unfold survivalBound survivalProd
  have hprod : Real.exp (-((1000001 : ℝ) / 1000000 * (((m * (m - 1) : Nat) : ℝ) / 2 * pMaxReal))) ≤
      ∏ j ∈ Finset.Ico 0 m, (1 - stepRate j) := by
    rw [Nat.Ico_zero_eq_range]
    have hsum : -((1000001 : ℝ) / 1000000 * (((m * (m - 1) : Nat) : ℝ) / 2 * pMaxReal)) =
        ∑ j ∈ Finset.range m, -((1000001 : ℝ) / 1000000 * ((j : ℝ) * pMaxReal)) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_range_nat_cast]
    rw [hsum, Real.exp_sum]
    apply real_prod_le_prod
    · intro j _; exact (Real.exp_pos _).le
    · intro j hj
      have hjlt : j < m := Finset.mem_range.mp hj
      have hx0 : 0 ≤ (j : ℝ) * pMaxReal := mul_nonneg (Nat.cast_nonneg j) pMaxReal_nonneg
      have hx1 : (j : ℝ) * pMaxReal ≤ 1 / 2000000 := by
        unfold pMaxReal
        have hjr : (j : ℝ) ≤ (2 : ℝ) ^ 125 := by exact_mod_cast (le_of_lt hjlt).trans hm
        have hmul : (j : ℝ) * 7895161 ≤ (2 : ℝ) ^ 125 * 7895161 :=
          mul_le_mul_of_nonneg_right hjr (by norm_num)
        have hconst : (2 : ℝ) ^ 125 * 7895161 / (2 : ℝ) ^ 256 ≤ 1 / 2000000 := by norm_num
        calc (j : ℝ) * (7895161 / (2 : ℝ) ^ 256)
            = (j : ℝ) * 7895161 / (2 : ℝ) ^ 256 := by ring
          _ ≤ (2 : ℝ) ^ 125 * 7895161 / (2 : ℝ) ^ 256 := div_le_div_of_nonneg_right hmul (by positivity)
          _ ≤ 1 / 2000000 := hconst
      have hsr : stepRate j = (j : ℝ) * pMaxReal := min_eq_right (by linarith)
      rw [hsr]
      exact exp_neg_le_one_sub hx0 hx1
  linarith

/-! ### Adaptive Compression ROM Induction for `CacheBad` -/

/-- Helper: split a uniform bind against two bad predicates `B1` (additive) and `B2` (multiplicative survival). -/
private theorem prEvent_uniform_split {α β : Type} [SampleableType α]
    (cont : α → ProbComp β) (B1 B2 : α → Prop) (P : β → Prop)
    (F1 E1 : ENNReal)
    (hcont : ∀ a, ¬ B1 a → ¬ B2 a → prEvent (P <$> cont a) ≤ F1 + E1) :
    prEvent (P <$> (($ᵗ α) >>= cont)) ≤
      prEvent (B1 <$> ($ᵗ α)) + prEvent (B2 <$> ($ᵗ α)) +
        (1 - prEvent (B2 <$> ($ᵗ α))) * F1 + E1 := by
  classical
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
    prEvent_eq_evalDist_of_discrete]
  have hpt : ∀ a : α, prEvent (P <$> cont a) ≤
      ({a | B1 a} : Set α).indicator (fun _ => (1 : ENNReal)) a +
      ({a | B2 a} : Set α).indicator (fun _ => (1 : ENNReal)) a +
      ({a | ¬ B2 a} : Set α).indicator (fun _ => F1) a + E1 := by
    intro a
    by_cases h1 : B1 a
    · rw [Set.indicator_of_mem (show a ∈ {a | B1 a} from h1)]
      exact (prEvent_le_one _).trans (le_add_right (le_add_right (le_add_right le_rfl)))
    · by_cases h2 : B2 a
      · rw [Set.indicator_of_notMem (show a ∉ {a | B1 a} from h1),
            Set.indicator_of_mem (show a ∈ {a | B2 a} from h2), zero_add]
        exact (prEvent_le_one _).trans (le_add_right (le_add_right le_rfl))
      · rw [Set.indicator_of_notMem (show a ∉ {a | B1 a} from h1),
            Set.indicator_of_notMem (show a ∉ {a | B2 a} from h2),
            Set.indicator_of_mem (show a ∈ {a | ¬ B2 a} from h2), zero_add, zero_add]
        exact hcont a h1 h2
  have hdisj : Disjoint ({a : α | B2 a} : Set α) {a : α | ¬ B2 a} :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2 h1
  have hunion : ({a : α | B2 a} : Set α) ∪ {a : α | ¬ B2 a} = Set.univ := by
    ext a; simp [em]
  have hsum : 𝒟[$ᵗ α] {a | B2 a} + 𝒟[$ᵗ α] {a | ¬ B2 a} ≤ 1 := by
    rw [← MeasureTheory.measure_union hdisj MeasurableSet.of_discrete, hunion,
      ← prEvent_true_eq_evalDist_apply_univ]
    exact prEvent_le_one _
  have hcomp : 𝒟[$ᵗ α] {a | ¬ B2 a} ≤ 1 - 𝒟[$ᵗ α] {a | B2 a} :=
    ENNReal.le_sub_of_add_le_left
      (ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add hsum))
      hsum
  have hE1 : E1 * 𝒟[$ᵗ α] Set.univ ≤ E1 := by
    rw [← prEvent_true_eq_evalDist_apply_univ]
    exact mul_le_of_le_one_right' (prEvent_le_one _)
  calc ∫⁻ a, prEvent (P <$> cont a) ∂𝒟[$ᵗ α]
      ≤ ∫⁻ a, (({a | B1 a} : Set α).indicator (fun _ => (1 : ENNReal)) a +
          ({a | B2 a} : Set α).indicator (fun _ => (1 : ENNReal)) a +
          ({a | ¬ B2 a} : Set α).indicator (fun _ => F1) a + E1) ∂𝒟[$ᵗ α] :=
        MeasureTheory.lintegral_mono hpt
    _ = 𝒟[$ᵗ α] {a | B1 a} + 𝒟[$ᵗ α] {a | B2 a} + F1 * 𝒟[$ᵗ α] {a | ¬ B2 a} +
        E1 * 𝒟[$ᵗ α] Set.univ := by
        rw [MeasureTheory.lintegral_add_right _ measurable_const,
          MeasureTheory.lintegral_add_left Measurable.of_discrete,
          MeasureTheory.lintegral_add_left Measurable.of_discrete,
          MeasureTheory.lintegral_indicator MeasurableSet.of_discrete,
          MeasureTheory.lintegral_indicator MeasurableSet.of_discrete,
          MeasureTheory.lintegral_indicator MeasurableSet.of_discrete]
        simp [MeasureTheory.lintegral_const]
    _ ≤ 𝒟[$ᵗ α] {a | B1 a} + 𝒟[$ᵗ α] {a | B2 a} + (1 - 𝒟[$ᵗ α] {a | B2 a}) * F1 + E1 := by
        rw [mul_comm F1]
        exact add_le_add (add_le_add le_rfl (by gcongr)) hE1

/-- Survival-step inequality lifted into `ENNReal`. -/
private theorem ennr_survival_step {k mMax : Nat} (hlt : k < mMax)
    {p : ENNReal} (hp1 : p ≤ 1) (hp_bound : p ≤ ((k * 7895161 : Nat) : ENNReal) / 2 ^ 256) :
    p + (1 - p) * ENNReal.ofReal (survivalBound (k + 1) mMax) ≤
      ENNReal.ofReal (survivalBound k mMax) := by
  have hp_fin : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hp_r0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hp_r1 : p.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp1
  have hp_rle : p.toReal ≤ stepRate k := by
    unfold stepRate
    apply le_min hp_r1
    have hfin_rhs : (((k * 7895161 : Nat) : ENNReal) / 2 ^ 256) ≠ ⊤ := by finiteness
    have hle := ENNReal.toReal_mono hfin_rhs hp_bound
    have hrhs : ((((k * 7895161 : Nat) : ENNReal) / 2 ^ 256)).toReal = (k : ℝ) * pMaxReal := by
      unfold pMaxReal
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
      push_cast; ring
    exact hle.trans_eq hrhs
  have hstep := survivalBound_step hlt hp_rle
  have h1mp : 1 - p = ENNReal.ofReal (1 - p.toReal) := by
    rw [ENNReal.ofReal_sub _ hp_r0, ENNReal.ofReal_one, ENNReal.ofReal_toReal hp_fin]
  have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hp_fin).symm
  have hrewrite : p + (1 - p) * ENNReal.ofReal (survivalBound (k + 1) mMax) =
      ENNReal.ofReal p.toReal + ENNReal.ofReal (1 - p.toReal) * ENNReal.ofReal (survivalBound (k + 1) mMax) := by
    congr 1
    rw [h1mp]
  rw [hrewrite, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add hp_r0
    (mul_nonneg (by linarith) (survivalBound_nonneg (k + 1) mMax))]
  exact ENNReal.ofReal_le_ofReal hstep

/-- Adding a fresh cache entry preserves every existing valid stage-4 prefix. -/
private theorem valid4_prefix_mono_cacheQuery {cache : CompressionCache} {x : CompressionInput}
    (d : Digest) (hmiss : cacheGet cache x = none) {z : CompressionInput}
    (hp : IsValidStage4Prefix cache z) :
    IsValidStage4Prefix (cache.cacheQuery x d) z := by
  obtain ⟨h, hh, x0, y0, y1, y2, y3, hst0, hc0, hc1, hc2, hc3, hzeq⟩ := hp
  have hne : ∀ w v, cacheGet cache w = some v → w ≠ x := fun w v hcw hEq => by
    subst hEq; rw [hmiss] at hcw; cases hcw
  exact ⟨h, hh, x0, y0, y1, y2, y3, hst0,
    by rw [cacheGet_cacheQuery_of_ne cache d (hne _ _ hc0)]; exact hc0,
    by rw [cacheGet_cacheQuery_of_ne cache d (hne _ _ hc1)]; exact hc1,
    by rw [cacheGet_cacheQuery_of_ne cache d (hne _ _ hc2)]; exact hc2,
    by rw [cacheGet_cacheQuery_of_ne cache d (hne _ _ hc3)]; exact hc3, hzeq⟩

/-- Main adaptive compression-ROM induction for `CacheBad`.
`known` bounds `|dom(cache)|`, `mMax = (known + budget) / 5` is invariant across the induction! -/
theorem hardened_cache_bad_bound_from_cache (permutation : Perm) {α : Type}
    (computation : OracleComp World α) (budget known k : Nat)
    (bounded : PublicQueryBound computation budget) (cache : CompressionCache)
    (hgood : ¬ CacheBad cache)
    (covered : ∃ keys : Finset (CompressionInput), keys.card ≤ known ∧
      ∀ key, cacheGet cache key ≠ none → key ∈ keys)
    (v4covered : ∃ v4 : Finset (CompressionInput), v4.card = k ∧
      (∀ key, IsValidStage4 cache key → key ∈ v4) ∧
      (∀ key ∈ v4, IsValidStage4 cache key)) :
    (prEvent ((fun result => CacheBad result.2) <$> (compressionRun permutation computation cache))) ≤
      ENNReal.ofReal (survivalBound k ((known + budget) / 5)) +
        ∑ step ∈ Finset.range budget, ((258 * (known + step) : Nat) : ENNReal) / 2 ^ 256 := by
  classical
  induction computation using OracleComp.inductionOn generalizing budget known k cache with
  | pure value =>
    rw [compression_run_pure]
    simp only [prEvent_pure, hgood, ite_false]
    exact zero_le
  | query_bind query next ih =>
    change Oracle.callCost query ≤ budget ∧
      (∀ answer, PublicQueryBound (next answer) (budget - Oracle.callCost query)) at bounded
    rcases query with coins | publicQuery
    · rw [compression_run_private]
      apply prEvent_bind_le_of_forall_le_of_support
      intro answer _
      exact ih answer budget known k
        (by simpa only [Oracle.callCost, Nat.sub_zero] using bounded.2 answer)
        cache hgood covered v4covered
    · have positive : 1 ≤ budget := bounded.1
      have tails : ∀ answer, PublicQueryBound (next answer) (budget - 1) := bounded.2
      have hm_mono : (known + (budget - 1)) / 5 ≤ (known + budget) / 5 :=
        Nat.div_le_div_right (by omega)
      have hsurv_mono : ENNReal.ofReal (survivalBound k ((known + (budget - 1)) / 5)) ≤
          ENNReal.ofReal (survivalBound k ((known + budget) / 5)) := by
        apply ENNReal.ofReal_le_ofReal
        unfold survivalBound survivalProd
        have hprod_le : ∏ j ∈ Finset.Ico k ((known + budget) / 5), (1 - stepRate j) ≤
            ∏ j ∈ Finset.Ico k ((known + (budget - 1)) / 5), (1 - stepRate j) := by
          have hsub : Finset.Ico k ((known + (budget - 1)) / 5) ⊆
              Finset.Ico k ((known + budget) / 5) :=
            Finset.Ico_subset_Ico_right hm_mono
          rw [← Finset.prod_sdiff hsub]
          have hle1 : ∏ j ∈ Finset.Ico k ((known + budget) / 5) \
                Finset.Ico k ((known + (budget - 1)) / 5), (1 - stepRate j) ≤ 1 :=
            real_prod_le_one _ _ (fun j _ => by linarith [stepRate_le_one j])
              (fun j _ => by linarith [stepRate_nonneg j])
          have hnn : 0 ≤ ∏ j ∈ Finset.Ico k ((known + (budget - 1)) / 5), (1 - stepRate j) :=
            Finset.prod_nonneg (fun j _ => by linarith [stepRate_le_one j])
          nlinarith
        linarith
      have hsum_mono : (∑ step ∈ Finset.range (budget - 1), ((258 * (known + step) : Nat) : ENNReal) / 2 ^ 256) ≤
          ∑ step ∈ Finset.range budget, ((258 * (known + step) : Nat) : ENNReal) / 2 ^ 256 :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le budget 1))
      rcases publicQuery with input | permQuery
      · rw [compression_run_compress]
        cases cached : cache input with
        | some answer =>
          exact (ih answer (budget - 1) known k (tails answer) cache hgood covered v4covered).trans
            (add_le_add hsurv_mono hsum_mono)
        | none =>
          have hcached : cacheGet cache input = none := cached
          obtain ⟨keys, hkeys_card, hkeys_cov⟩ := covered
          obtain ⟨v4, hv4_card, hv4_cov, hv4_sub⟩ := v4covered
          have hnoColl : ¬ CacheHasCollision cache := fun h => hgood (Or.inl h)
          have hsum_eq :
              ((258 * known : Nat) : ENNReal) / 2 ^ 256 +
              ∑ step ∈ Finset.range (budget - 1), ((258 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256 =
              ∑ step ∈ Finset.range budget, ((258 * (known + step) : Nat) : ENNReal) / 2 ^ 256 := by
            conv_rhs => rw [show budget = (budget - 1) + 1 from by omega]
            rw [Finset.sum_range_succ']
            simp only [Nat.add_zero]
            rw [add_comm]
            congr 1
            apply Finset.sum_congr rfl
            intro step _
            rw [show known + 1 + step = known + (step + 1) from by omega]
          have htot_eq : known + 1 + (budget - 1) = known + budget := by omega
          have hfast : (prEvent ((fun a => FreshFastBad cache input a) <$> ($ᵗ Digest))) ≤
              ((258 * known : Nat) : ENNReal) / 2 ^ 256 := by
            refine (fresh_fast_bad_bound cache input keys hnoColl hkeys_cov).trans ?_
            exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_left 258 hkeys_card)) _
          by_cases hst4 : IsValidStage4Prefix cache input
          · -- Case 3: fresh valid stage-4 query!
            let x : CompressionInput := input
            have hcached' : cacheGet cache x = none := hcached
            have hst4' : IsValidStage4Prefix cache x := hst4
            have hnot_mem : x ∉ v4 := fun hm => (hv4_sub x hm).1 hcached'
            let keys_pop := keys.filter (fun z => (cacheGet cache z).isSome)
            have hkp_le : keys_pop.card ≤ known := (Finset.card_filter_le _ _).trans hkeys_card
            have hkp_cov : ∀ key, cacheGet cache key ≠ none → key ∈ keys_pop := fun key hne =>
              Finset.mem_filter.mpr ⟨hkeys_cov key hne, Option.isSome_iff_ne_none.mpr hne⟩
            have hnot_kp : x ∉ keys_pop := fun hm => by
              have hsome := (Finset.mem_filter.mp hm).2
              rw [hcached'] at hsome
              cases hsome
            let d0 : Digest := 0
            have hv4'_sub0 : ∀ y ∈ insert x v4, IsValidStage4 (cache.cacheQuery x d0) y := by
              intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hyold
              · exact ⟨by rw [cacheGet_cacheQuery_self]; simp, valid4_prefix_mono_cacheQuery d0 hcached' hst4'⟩
              · have hne : y ≠ x := fun hEq => hnot_mem (hEq ▸ hyold)
                have hold := hv4_sub y hyold
                exact ⟨by rw [cacheGet_cacheQuery_of_ne cache d0 hne]; exact hold.1,
                  valid4_prefix_mono_cacheQuery d0 hcached' hold.2⟩
            have h5le := five_mul_valid4_le_card (insert x keys_pop)
              (fun key hne => by
                by_cases same : key = x
                · exact same ▸ Finset.mem_insert_self _ _
                · rw [cacheGet_cacheQuery_of_ne cache d0 same] at hne
                  exact Finset.mem_insert_of_mem (hkp_cov key hne))
              (insert x v4) hv4'_sub0
            rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_insert_of_notMem hnot_kp] at h5le
            have hklt : k < (known + budget) / 5 := by omega
            have hcont : ∀ answer : Digest,
                ¬ FreshFastBad cache x answer →
                ¬ FreshHardenedHit cache v4 answer →
                (prEvent ((fun result => CacheBad result.2) <$>
                  (compressionRun permutation (next answer) (cache.cacheQuery x answer)))) ≤
                ENNReal.ofReal (survivalBound (k + 1) ((known + budget) / 5)) +
                  ∑ step ∈ Finset.range (budget - 1), ((258 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256 := by
              intro answer hsafe hnohit
              have hgood' : ¬ CacheBad (cache.cacheQuery x answer) :=
                cache_bad_preserved hgood hsafe hv4_cov (fun _ => hnohit)
              have hcov' : ∃ keys' : Finset (CompressionInput), keys'.card ≤ known + 1 ∧
                  ∀ key, cacheGet (cache.cacheQuery x answer) key ≠ none → key ∈ keys' := by
                refine ⟨insert x keys, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
                intro key hne
                by_cases same : key = x
                · exact same ▸ Finset.mem_insert_self _ _
                · rw [cacheGet_cacheQuery_of_ne cache answer same] at hne
                  exact Finset.mem_insert_of_mem (hkeys_cov key hne)
              have hv4' : ∃ v4' : Finset (CompressionInput), v4'.card = k + 1 ∧
                  (∀ key, IsValidStage4 (cache.cacheQuery x answer) key → key ∈ v4') ∧
                  (∀ key ∈ v4', IsValidStage4 (cache.cacheQuery x answer) key) := by
                refine ⟨insert x v4, by rw [Finset.card_insert_of_notMem hnot_mem, hv4_card], ?_, ?_⟩
                · intro key hvk
                  by_cases same : key = x
                  · exact same ▸ Finset.mem_insert_self _ _
                  · obtain ⟨hne, h, hp⟩ := hvk
                    rw [cacheGet_cacheQuery_of_ne cache answer same] at hne
                    have hp_old := valid4_prefix_update_of_not_fast_bad hsafe (Or.inr hne) hp
                    exact Finset.mem_insert_of_mem (hv4_cov key ⟨hne, h, hp_old⟩)
                · intro key hmem
                  rcases Finset.mem_insert.mp hmem with rfl | hyold
                  · exact ⟨by rw [cacheGet_cacheQuery_self]; simp,
                      valid4_prefix_mono_cacheQuery answer hcached' hst4'⟩
                  · have hne : key ≠ x := fun hEq => hnot_mem (hEq ▸ hyold)
                    have hold := hv4_sub key hyold
                    exact ⟨by rw [cacheGet_cacheQuery_of_ne cache answer hne]; exact hold.1,
                      valid4_prefix_mono_cacheQuery answer hcached' hold.2⟩
              simpa only [htot_eq] using ih answer (budget - 1) (known + 1) (k + 1) (tails answer)
                (cache.cacheQuery x answer) hgood' hcov' hv4'
            have hsplit := prEvent_uniform_split
              (fun answer => compressionRun permutation (next answer) (cache.cacheQuery input answer))
              (FreshFastBad cache input) (FreshHardenedHit cache v4)
              (fun result => CacheBad result.2)
              (ENNReal.ofReal (survivalBound (k + 1) ((known + budget) / 5)))
              (∑ step ∈ Finset.range (budget - 1), ((258 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256)
              hcont
            have hhit_bound : prEvent ((FreshHardenedHit cache v4) <$> ($ᵗ Digest)) ≤
                ((k * 7895161 : Nat) : ENNReal) / 2 ^ 256 := by
              simpa only [hv4_card] using fresh_hardened_hit_bound cache v4
            have hsurv_step := ennr_survival_step hklt (prEvent_le_one _) hhit_bound
            calc (prEvent ((fun result => CacheBad result.2) <$>
                    (($ᵗ Digest) >>= fun answer => compressionRun permutation (next answer) (cache.cacheQuery input answer))))
                ≤ prEvent ((FreshFastBad cache input) <$> ($ᵗ Digest)) +
                  prEvent ((FreshHardenedHit cache v4) <$> ($ᵗ Digest)) +
                  (1 - prEvent ((FreshHardenedHit cache v4) <$> ($ᵗ Digest))) *
                    ENNReal.ofReal (survivalBound (k + 1) ((known + budget) / 5)) +
                  ∑ step ∈ Finset.range (budget - 1), ((258 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256 := hsplit
              _ = (prEvent ((FreshHardenedHit cache v4) <$> ($ᵗ Digest)) +
                    (1 - prEvent ((FreshHardenedHit cache v4) <$> ($ᵗ Digest))) *
                      ENNReal.ofReal (survivalBound (k + 1) ((known + budget) / 5))) +
                  (prEvent ((FreshFastBad cache input) <$> ($ᵗ Digest)) +
                    ∑ step ∈ Finset.range (budget - 1), ((258 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) := by
                  abel
              _ ≤ ENNReal.ofReal (survivalBound k ((known + budget) / 5)) +
                  (((258 * known : Nat) : ENNReal) / 2 ^ 256 +
                    ∑ step ∈ Finset.range (budget - 1), ((258 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) :=
                  add_le_add hsurv_step (add_le_add hfast le_rfl)
              _ = ENNReal.ofReal (survivalBound k ((known + budget) / 5)) +
                  ∑ step ∈ Finset.range budget, ((258 * (known + step) : Nat) : ENNReal) / 2 ^ 256 := by
                  rw [hsum_eq]
          · -- Case 2: fresh compression query that is NOT a valid stage-4 query!
            have hcont : ∀ answer ∈ support ($ᵗ Digest),
                ¬ FreshFastBad cache input answer →
                (prEvent ((fun result => CacheBad result.2) <$>
                  (compressionRun permutation (next answer) (cache.cacheQuery input answer)))) ≤
                ENNReal.ofReal (survivalBound k ((known + budget) / 5)) +
                  ∑ step ∈ Finset.range (budget - 1), ((258 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256 := by
              intro answer _ hsafe
              have hgood' : ¬ CacheBad (cache.cacheQuery input answer) :=
                cache_bad_preserved hgood hsafe hv4_cov (fun h => (hst4 h).elim)
              have hcov' : ∃ keys' : Finset (CompressionInput), keys'.card ≤ known + 1 ∧
                  ∀ key, cacheGet (cache.cacheQuery input answer) key ≠ none → key ∈ keys' := by
                refine ⟨insert input keys, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
                intro key hne
                by_cases same : key = input
                · exact same ▸ Finset.mem_insert_self _ _
                · rw [cacheGet_cacheQuery_of_ne _ _ same] at hne
                  exact Finset.mem_insert_of_mem (hkeys_cov key hne)
              have hv4' : ∃ v4' : Finset (CompressionInput), v4'.card = k ∧
                  (∀ key, IsValidStage4 (cache.cacheQuery input answer) key → key ∈ v4') ∧
                  (∀ key ∈ v4', IsValidStage4 (cache.cacheQuery input answer) key) := by
                refine ⟨v4, hv4_card, ?_, ?_⟩
                · intro key hvk
                  obtain ⟨hne, h, hp⟩ := hvk
                  have hkin : key = input ∨ cacheGet cache key ≠ none := by
                    by_cases same : key = input
                    · exact Or.inl same
                    · rw [cacheGet_cacheQuery_of_ne _ _ same] at hne; exact Or.inr hne
                  have hp_old := valid4_prefix_update_of_not_fast_bad hsafe hkin hp
                  by_cases same : key = input
                  · exact (hst4 ⟨h, same ▸ hp_old⟩).elim
                  · rw [cacheGet_cacheQuery_of_ne _ _ same] at hne
                    exact hv4_cov key ⟨hne, h, hp_old⟩
                · intro key hmem
                  have hold := hv4_sub key hmem
                  have hne_key : key ≠ input := fun hEq => hold.1 (hEq ▸ hcached)
                  exact ⟨by rw [cacheGet_cacheQuery_of_ne cache answer hne_key]; exact hold.1,
                    valid4_prefix_mono_cacheQuery answer hcached hold.2⟩
              simpa only [htot_eq] using ih answer (budget - 1) (known + 1) k (tails answer)
                (cache.cacheQuery input answer) hgood' hcov' hv4'
            have hcomb := (prEvent_bind_le_prEvent_add_of_support ($ᵗ Digest)
              (fun answer => compressionRun permutation (next answer) (cache.cacheQuery input answer))
              (fun answer => FreshFastBad cache input answer)
              (fun result => CacheBad result.2) hcont).trans (add_le_add hfast le_rfl)
            calc (prEvent ((fun result => CacheBad result.2) <$>
                    (($ᵗ Digest) >>= fun answer => compressionRun permutation (next answer) (cache.cacheQuery input answer))))
                ≤ ((258 * known : Nat) : ENNReal) / 2 ^ 256 +
                  (ENNReal.ofReal (survivalBound k ((known + budget) / 5)) +
                    ∑ step ∈ Finset.range (budget - 1), ((258 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) := hcomb
              _ = ENNReal.ofReal (survivalBound k ((known + budget) / 5)) +
                  (((258 * known : Nat) : ENNReal) / 2 ^ 256 +
                    ∑ step ∈ Finset.range (budget - 1), ((258 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) := by
                  rw [add_left_comm]
              _ = ENNReal.ofReal (survivalBound k ((known + budget) / 5)) +
                  ∑ step ∈ Finset.range budget, ((258 * (known + step) : Nat) : ENNReal) / 2 ^ 256 := by
                  rw [hsum_eq]
      · rcases permQuery with input | input
        · rw [compression_run_permute]
          exact (ih _ (budget - 1) known k (tails _) cache hgood covered v4covered).trans
            (add_le_add hsurv_mono hsum_mono)
        · rw [compression_run_inverse]
          exact (ih _ (budget - 1) known k (tails _) cache hgood covered v4covered).trans
            (add_le_add hsurv_mono hsum_mono)

/-- Starting from empty cache: exact adaptive `CacheBad` upper bound. -/
theorem hardened_cache_bad_bound (permutation : Perm) {α : Type}
    (computation : OracleComp World α) (budget : Nat)
    (bounded : PublicQueryBound computation budget) :
    (prEvent ((fun result => CacheBad result.2) <$> (compressionRun permutation computation ∅))) ≤
      ENNReal.ofReal (survivalBound 0 (budget / 5)) +
        ((129 * (budget * (budget - 1)) : Nat) : ENNReal) / 2 ^ 256 := by
  have hest := hardened_cache_bad_bound_from_cache permutation computation budget 0 0 bounded ∅
    (by
      rintro (⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩)
      · simp at h
      · rw [cacheGet_empty] at h; cases h
      · rw [cacheGet_empty] at h; cases h)
    ⟨∅, by simp, fun _ h => (h rfl).elim⟩
    ⟨∅, by simp, fun _ h => (h.1 rfl).elim, fun _ h => by simp at h⟩
  simp only [Nat.zero_add] at hest
  refine hest.trans_eq ?_
  congr 1
  have hsum : (∑ step ∈ Finset.range budget, ((258 * step : Nat) : ENNReal) / 2 ^ 256) =
      258 * ∑ step ∈ Finset.range budget, (step : ENNReal) / 2 ^ 256 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro step _
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
  rw [hsum]
  have hgauss : (∑ step ∈ Finset.range budget, (step : ENNReal) / 2 ^ 256) =
      ((budget * (budget - 1) : Nat) : ENNReal) / (2 * 2 ^ 256) := by
    simpa only [div_eq_mul_inv] using ENNReal.gauss_sum_inv_eq budget ((2 : ENNReal) ^ 256)
  rw [hgauss, ← mul_div_assoc]
  rw [show (258 : ENNReal) * ((budget * (budget - 1) : Nat) : ENNReal) =
        2 * (((129 * (budget * (budget - 1)) : Nat) : ENNReal)) by
      push_cast; ring]
  exact ENNReal.mul_div_mul_left _ _ (by norm_num) (by finiteness)

/-! ### 6-Interval Convex Tangent Proof of the Binding Target (`≤ q / 2^120` for all `q ≥ 1`) -/

/-- Upper bound `exp(1/4) < 128403 / 100000` derived purely from `Real.exp_one_lt_d9`. -/
private theorem exp_quarter_lt : Real.exp (1 / 4 : ℝ) < (128403 : ℝ) / 100000 := by
  by_contra h
  push Not at h
  have h4 : ((128403 : ℝ) / 100000) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h 4
  have hexp : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp] at h4
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  norm_num at h4
  linarith

/-- Lower bound `exp(-(k/4)) ≥ (100000 / 128403)^k` for every natural `k`. -/
private theorem exp_neg_quarter_ge (k : Nat) :
    ((100000 : ℝ) / 128403) ^ k ≤ Real.exp (-((k : ℝ) / 4)) := by
  have h1 : (Real.exp (1 / 4 : ℝ)) ^ k ≤ ((128403 : ℝ) / 100000) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_quarter_lt.le k
  have hexp : (Real.exp (1 / 4 : ℝ)) ^ k = Real.exp ((k : ℝ) / 4) := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hexp] at h1
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (Real.exp_pos _) h1
  have hrat : (((128403 : ℝ) / 100000) ^ k)⁻¹ = ((100000 : ℝ) / 128403) ^ k := by
    rw [← inv_pow, inv_div]
  exact hrat ▸ hinv

/-- Convex tangent bound on `1 - exp(-u)` at `u0 = k / 4`:
`1 - exp(-u) ≤ 1 - c * (1 + u0 - u)` where `c = (100000 / 128403)^k ≤ exp(-u0)`. -/
private theorem one_sub_exp_le_tangent (k : Nat) (u : ℝ) (hu : 1 + (k : ℝ) / 4 - u ≥ 0) :
    1 - Real.exp (-u) ≤ 1 - ((100000 : ℝ) / 128403) ^ k * (1 + (k : ℝ) / 4 - u) := by
  have htan : Real.exp (-((k : ℝ) / 4)) * (1 + (k : ℝ) / 4 - u) ≤ Real.exp (-u) := by
    have h1 := Real.add_one_le_exp ((k : ℝ) / 4 - u)
    have h2 : Real.exp (-((k : ℝ) / 4)) * Real.exp ((k : ℝ) / 4 - u) = Real.exp (-u) := by
      rw [← Real.exp_add]; ring_nf
    calc Real.exp (-((k : ℝ) / 4)) * (1 + (k : ℝ) / 4 - u)
        = Real.exp (-((k : ℝ) / 4)) * (((k : ℝ) / 4 - u) + 1) := by ring
      _ ≤ Real.exp (-((k : ℝ) / 4)) * Real.exp ((k : ℝ) / 4 - u) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-u) := h2
  have hc : ((100000 : ℝ) / 128403) ^ k * (1 + (k : ℝ) / 4 - u) ≤
      Real.exp (-((k : ℝ) / 4)) * (1 + (k : ℝ) / 4 - u) :=
    mul_le_mul_of_nonneg_right (exp_neg_quarter_ge k) hu
  linarith

/-- Core real-analytic inequality on `[0, 1]`:
`1 - exp(-2.41 * x^2) + (1 / 500) * x^2 ≤ x` for all `x ∈ [0, 1]`. -/
theorem core_exp_le_id {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - Real.exp (-(241 / 100 * x ^ 2)) + (1 / 500) * x ^ 2 ≤ x := by
  by_cases h1 : x ≤ 41 / 100
  · -- Linear bound `1 - exp(-u) ≤ u` suffices on [0, 0.41]
    have hlin : 1 - Real.exp (-(241 / 100 * x ^ 2)) ≤ 241 / 100 * x ^ 2 := by
      linarith [Real.add_one_le_exp (-(241 / 100 * x ^ 2))]
    nlinarith
  · push Not at h1
    by_cases h2 : x ≤ 56 / 100
    · -- Tangent at u0 = 2/4 = 0.5
      have ht := one_sub_exp_le_tangent 2 (241 / 100 * x ^ 2) (by nlinarith)
      have hquad : 0 ≤ (x - 41 / 100) * (56 / 100 - x) := mul_nonneg (by linarith) (by linarith)
      norm_num at ht; nlinarith
    · push Not at h2
      by_cases h3 : x ≤ 69 / 100
      · -- Tangent at u0 = 4/4 = 1.0
        have ht := one_sub_exp_le_tangent 4 (241 / 100 * x ^ 2) (by nlinarith)
        have hquad : 0 ≤ (x - 56 / 100) * (69 / 100 - x) := mul_nonneg (by linarith) (by linarith)
        norm_num at ht; nlinarith
      · push Not at h3
        by_cases h4 : x ≤ 80 / 100
        · -- Tangent at u0 = 5/4 = 1.25
          have ht := one_sub_exp_le_tangent 5 (241 / 100 * x ^ 2) (by nlinarith)
          have hquad : 0 ≤ (x - 69 / 100) * (80 / 100 - x) := mul_nonneg (by linarith) (by linarith)
          norm_num at ht; nlinarith
        · push Not at h4
          by_cases h5 : x ≤ 92 / 100
          · -- Tangent at u0 = 7/4 = 1.75
            have ht := one_sub_exp_le_tangent 7 (241 / 100 * x ^ 2) (by nlinarith)
            have hquad : 0 ≤ (x - 80 / 100) * (92 / 100 - x) := mul_nonneg (by linarith) (by linarith)
            norm_num at ht; nlinarith
          · push Not at h5
            -- Tangent at u0 = 9/4 = 2.25 on [0.92, 1.00]
            have ht := one_sub_exp_le_tangent 9 (241 / 100 * x ^ 2) (by nlinarith)
            have hquad : 0 ≤ (x - 92 / 100) * (1 - x) := mul_nonneg (by linarith) (by linarith)
            norm_num at ht; nlinarith

/-- Complete numeric binding inequality for EVERY `1 ≤ q ≤ 2^120` with replay overhead `R = 2^32`. -/
theorem binding_analytic_bound (q : Nat) (hq1 : 1 ≤ q) (hqmax : q ≤ 2 ^ BINDING_SECURITY_BITS) :
    ENNReal.ofReal (survivalBound 0 ((q + 2 ^ 32) / 5)) +
        ((129 * ((q + 2 ^ 32) * (q + 2 ^ 32 - 1)) : Nat) : ENNReal) / 2 ^ 256 ≤
      (q : ENNReal) / 2 ^ BINDING_SECURITY_BITS := by
  set Q : Nat := q + 2 ^ 32
  set m : Nat := Q / 5
  have hQ_le : Q ≤ 2 ^ 120 + 2 ^ 32 := by change q ≤ 2 ^ 120 at hqmax; omega
  have hm_le : m ≤ 2 ^ 125 := by omega
  have h5m : 5 * m ≤ Q := Nat.mul_div_le Q 5
  have hQ_real : (Q : ℝ) = (q : ℝ) + (2 : ℝ) ^ 32 := by exact_mod_cast rfl
  have hreal : survivalBound 0 m + ((129 * (Q * (Q - 1)) : Nat) : ℝ) / (2 : ℝ) ^ 256 ≤
      (q : ℝ) / (2 : ℝ) ^ 120 := by
    have hsurv := survivalBound_le_one_sub_exp hm_le
    have hqsq : ((Q * Q : Nat) : ℝ) = (Q : ℝ) ^ 2 := by rw [Nat.cast_mul]; ring
    have hprod_le : ((m * (m - 1) : Nat) : ℝ) ≤ (Q : ℝ) ^ 2 / 25 := by
      have h1 : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
      have h2 : 25 * (m * m) ≤ Q * Q := by
        have : (5 * m) * (5 * m) ≤ Q * Q := Nat.mul_le_mul h5m h5m
        linarith
      have h3 : (25 : ℝ) * ((m * (m - 1) : Nat) : ℝ) ≤ (Q : ℝ) ^ 2 := by
        have hnat : 25 * (m * (m - 1)) ≤ Q * Q := (Nat.mul_le_mul_left 25 h1).trans h2
        have hcast : ((25 * (m * (m - 1)) : Nat) : ℝ) ≤ ((Q * Q : Nat) : ℝ) := Nat.cast_le.mpr hnat
        have h25 : ((25 * (m * (m - 1)) : Nat) : ℝ) = (25 : ℝ) * ((m * (m - 1) : Nat) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
        rw [h25, hqsq] at hcast
        exact hcast
      linarith
    have hQQ : ((Q * (Q - 1) : Nat) : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have : Q * (Q - 1) ≤ Q * Q := Nat.mul_le_mul_left Q (Nat.sub_le Q 1)
      have hcast : ((Q * (Q - 1) : Nat) : ℝ) ≤ ((Q * Q : Nat) : ℝ) := Nat.cast_le.mpr this
      rw [hqsq] at hcast
      exact hcast
    have h129QQ : ((129 * (Q * (Q - 1)) : Nat) : ℝ) / (2 : ℝ) ^ 256 ≤
        129 * (Q : ℝ) ^ 2 / (2 : ℝ) ^ 256 := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      gcongr
    by_cases hsmall : q < 2 ^ 50
    · have hlin : 1 - Real.exp (-((1000001 : ℝ) / 1000000 * (((m * (m - 1) : Nat) : ℝ) / 2 * pMaxReal))) ≤
          (1000001 : ℝ) / 1000000 * (((m * (m - 1) : Nat) : ℝ) / 2 * pMaxReal) := by
        linarith [Real.add_one_le_exp (-((1000001 : ℝ) / 1000000 * (((m * (m - 1) : Nat) : ℝ) / 2 * pMaxReal)))]
      have hQr : (Q : ℝ) ≤ (2 : ℝ) ^ 51 := by
        have : Q ≤ 2 ^ 51 := by omega
        exact_mod_cast this
      have hQr2 : (Q : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 51) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQr 2
      have hqr1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      unfold pMaxReal at hlin
      have hterm1 : (1000001 : ℝ) / 1000000 * (((m * (m - 1) : Nat) : ℝ) / 2 * (7895161 / (2 : ℝ) ^ 256)) ≤
          (1000001 : ℝ) / 1000000 * ((((2 : ℝ) ^ 51) ^ 2 / 25) / 2 * (7895161 / (2 : ℝ) ^ 256)) := by
        have h1 : (1000001 : ℝ) / 1000000 * (((m * (m - 1) : Nat) : ℝ) / 2 * (7895161 / (2 : ℝ) ^ 256)) ≤
            (1000001 : ℝ) / 1000000 * (((Q : ℝ) ^ 2 / 25) / 2 * (7895161 / (2 : ℝ) ^ 256)) := by gcongr
        have h2 : (1000001 : ℝ) / 1000000 * (((Q : ℝ) ^ 2 / 25) / 2 * (7895161 / (2 : ℝ) ^ 256)) ≤
            (1000001 : ℝ) / 1000000 * ((((2 : ℝ) ^ 51) ^ 2 / 25) / 2 * (7895161 / (2 : ℝ) ^ 256)) := by gcongr
        exact h1.trans h2
      have hterm2 : 129 * (Q : ℝ) ^ 2 / (2 : ℝ) ^ 256 ≤ 129 * ((2 : ℝ) ^ 51) ^ 2 / (2 : ℝ) ^ 256 := by gcongr
      have hnum : (1000001 : ℝ) / 1000000 * ((((2 : ℝ) ^ 51) ^ 2 / 25) / 2 * (7895161 / (2 : ℝ) ^ 256)) +
          129 * ((2 : ℝ) ^ 51) ^ 2 / (2 : ℝ) ^ 256 ≤ 1 / (2 : ℝ) ^ 120 := by norm_num
      have hq_div : (1 : ℝ) / (2 : ℝ) ^ 120 ≤ (q : ℝ) / (2 : ℝ) ^ 120 := by gcongr
      have hsurv' : survivalBound 0 m ≤
          (1000001 : ℝ) / 1000000 * ((((2 : ℝ) ^ 51) ^ 2 / 25) / 2 * (7895161 / (2 : ℝ) ^ 256)) :=
        (hsurv.trans hlin).trans hterm1
      linarith
    · push Not at hsmall
      set x : ℝ := (q : ℝ) / (2 : ℝ) ^ 120
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := by
        have hqr : (q : ℝ) ≤ (2 : ℝ) ^ 120 := by exact_mod_cast (show q ≤ 2 ^ 120 from hqmax)
        exact (div_le_one (by positivity)).mpr hqr
      have hQ_ratio : (Q : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ 18) * (q : ℝ) := by
        have hq50 : (2 : ℝ) ^ 50 ≤ (q : ℝ) := by exact_mod_cast hsmall
        rw [hQ_real]
        have : (2 : ℝ) ^ 32 ≤ (1 / (2 : ℝ) ^ 18) * (q : ℝ) := by
          have : (2 : ℝ) ^ 32 = (1 / (2 : ℝ) ^ 18) * (2 : ℝ) ^ 50 := by norm_num
          rw [this]; gcongr
        linarith
      have hQ2_ratio : (Q : ℝ) ^ 2 ≤ ((1 + 1 / (2 : ℝ) ^ 18) ^ 2) * (q : ℝ) ^ 2 := by
        have hQnn : 0 ≤ (Q : ℝ) := Nat.cast_nonneg Q
        have h1 : (Q : ℝ) ^ 2 ≤ ((1 + 1 / (2 : ℝ) ^ 18) * (q : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hQnn hQ_ratio 2
        simpa [mul_pow] using h1
      have hq_eq : (q : ℝ) ^ 2 = x ^ 2 * ((2 : ℝ) ^ 120) ^ 2 := by
        unfold x; field_simp
      have hu_le : (1000001 : ℝ) / 1000000 * (((m * (m - 1) : Nat) : ℝ) / 2 * pMaxReal) ≤
          241 / 100 * x ^ 2 := by
        unfold pMaxReal
        have h1 : (1000001 : ℝ) / 1000000 * (((m * (m - 1) : Nat) : ℝ) / 2 * (7895161 / (2 : ℝ) ^ 256)) ≤
            (1000001 : ℝ) / 1000000 * (((Q : ℝ) ^ 2 / 25) / 2 * (7895161 / (2 : ℝ) ^ 256)) := by
          gcongr
        have h2 : (1000001 : ℝ) / 1000000 * (((Q : ℝ) ^ 2 / 25) / 2 * (7895161 / (2 : ℝ) ^ 256)) ≤
            (1000001 : ℝ) / 1000000 * ((((1 + 1 / (2 : ℝ) ^ 18) ^ 2 * (x ^ 2 * ((2 : ℝ) ^ 120) ^ 2)) / 25) / 2 *
              (7895161 / (2 : ℝ) ^ 256)) := by
          rw [← hq_eq]; gcongr
        have hc : (1000001 : ℝ) / 1000000 * ((((1 + 1 / (2 : ℝ) ^ 18) ^ 2 * ((2 : ℝ) ^ 120) ^ 2) / 25) / 2 *
            (7895161 / (2 : ℝ) ^ 256)) ≤ 241 / 100 := by norm_num
        have h3 : (1000001 : ℝ) / 1000000 * ((((1 + 1 / (2 : ℝ) ^ 18) ^ 2 * (x ^ 2 * ((2 : ℝ) ^ 120) ^ 2)) / 25) / 2 *
            (7895161 / (2 : ℝ) ^ 256)) =
            ((1000001 : ℝ) / 1000000 * ((((1 + 1 / (2 : ℝ) ^ 18) ^ 2 * ((2 : ℝ) ^ 120) ^ 2) / 25) / 2 *
              (7895161 / (2 : ℝ) ^ 256))) * x ^ 2 := by ring
        rw [h3] at h2
        have h4 : _ * x ^ 2 ≤ 241 / 100 * x ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg x)
        exact h1.trans (h2.trans h4)
      have hfast_le : ((129 * (Q * (Q - 1)) : Nat) : ℝ) / (2 : ℝ) ^ 256 ≤ (1 / 500) * x ^ 2 := by
        have h2 : 129 * (Q : ℝ) ^ 2 / (2 : ℝ) ^ 256 ≤
            (129 * (1 + 1 / (2 : ℝ) ^ 18) ^ 2 * ((2 : ℝ) ^ 120) ^ 2 / (2 : ℝ) ^ 256) * x ^ 2 := by
          have : 129 * ((1 + 1 / (2 : ℝ) ^ 18) ^ 2 * (x ^ 2 * ((2 : ℝ) ^ 120) ^ 2)) / (2 : ℝ) ^ 256 =
              (129 * (1 + 1 / (2 : ℝ) ^ 18) ^ 2 * ((2 : ℝ) ^ 120) ^ 2 / (2 : ℝ) ^ 256) * x ^ 2 := by ring
          rw [← this, ← hq_eq]; gcongr
        have hc : 129 * (1 + 1 / (2 : ℝ) ^ 18) ^ 2 * ((2 : ℝ) ^ 120) ^ 2 / (2 : ℝ) ^ 256 ≤ 1 / 500 := by norm_num
        exact h129QQ.trans (h2.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg x)))
      have hexp_mono : 1 - Real.exp (-((1000001 : ℝ) / 1000000 * (((m * (m - 1) : Nat) : ℝ) / 2 * pMaxReal))) ≤
          1 - Real.exp (-(241 / 100 * x ^ 2)) := by
        have : Real.exp (-(241 / 100 * x ^ 2)) ≤
            Real.exp (-((1000001 : ℝ) / 1000000 * (((m * (m - 1) : Nat) : ℝ) / 2 * pMaxReal))) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      exact (add_le_add (hsurv.trans hexp_mono) hfast_le).trans (core_exp_le_id hx0 hx1)
  -- Lift `hreal` into `ENNReal`!
  have hcast_lhs : ENNReal.ofReal (((129 * (Q * (Q - 1)) : Nat) : ℝ) / (2 : ℝ) ^ 256) =
      ((129 * (Q * (Q - 1)) : Nat) : ENNReal) / 2 ^ 256 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hcast_rhs : ENNReal.ofReal ((q : ℝ) / (2 : ℝ) ^ 120) = (q : ENNReal) / 2 ^ BINDING_SECURITY_BITS := by
    unfold BINDING_SECURITY_BITS
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [← hcast_lhs, ← hcast_rhs, ← ENNReal.ofReal_add (survivalBound_nonneg 0 m) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

end CommitGolfCandidate


