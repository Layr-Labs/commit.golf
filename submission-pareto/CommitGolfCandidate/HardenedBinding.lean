import CommitGolfCandidate.MixedRadixSpec
import CommitGolfCandidate.CompressionSampling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 3-class weighted adaptive exponential birthday bound for our hybrid hardened tree:
- Class 0 (`h = 0`, weight `d = 9`, tags `0x00, 0x20..0x27`): `M = 21 * 2^227`, fiber `≤ 25,565,282`
- Class 5 (`h = 1..11`, weight `d = 5`, tags `0x10..0x1A, 0x20+8h..+3`): `M = 67 * 2^227`, fiber `≤ 8,012,999`
- Class 6 (`h = 12..16`, weight `d = 6`, tags `0x1B..0x1F, 0x20+8h..+4`): `M = 47 * 2^227`, fiber `≤ 11,422,786`

All 94 compression tags are pairwise disjoint in `0x00..0xA4`, yielding the exact linear resource
invariant `9 * |v0| + 5 * |v5| + 6 * |v6| ≤ |dom(cache)|`. A single scalar exponential potential
`weightedBound w W` with `w = 9*|v0| + 5*|v5| + 6*|v6|` and `W = known + budget` handles adaptive
interleaving across all three classes with zero union-bound loss because `25 * F_c ≤ d_c^2 * 8012999`. -/

namespace CommitGolfCandidate
open CommitGolf OracleComp OracleSpec

/-! ### Monomorphic Cache Lookup & Valid Chain Predicates -/

def cacheGet (cache : CompressionCache) (x : BitVec 512) : Option Digest := cache x

private theorem cacheGet_empty (x : BitVec 512) : cacheGet ∅ x = none := rfl

private theorem cacheGet_cacheQuery_self (cache : CompressionCache) (x : BitVec 512) (y : Digest) :
    cacheGet (cache.cacheQuery x y) x = some y :=
  QueryCache.cacheQuery_self cache x y

private theorem cacheGet_cacheQuery_of_ne (cache : CompressionCache) {x k : BitVec 512}
    (y : Digest) (hne : k ≠ x) :
    cacheGet (cache.cacheQuery x y) k = cacheGet cache k :=
  QueryCache.cacheQuery_of_ne cache y hne

/-- `x8` is a valid final (`0x27`) leaf compression query whose 8 predecessors
(`0x00`, `0x20..0x26`) are populated in `cache`. -/
def HasValidH0Prefix (cache : CompressionCache) (x8 : BitVec 512) : Prop :=
  ∃ (x0 : BitVec 512) (y0 y1 y2 y3 y4 y5 y6 y7 : Digest),
    (tagByte x0).toNat = 0x00 ∧
    cacheGet cache x0 = some y0 ∧
    cacheGet cache (hardenInput y0 (BitVec.ofNat 8 0x20)) = some y1 ∧
    cacheGet cache (hardenInput y1 (BitVec.ofNat 8 0x21)) = some y2 ∧
    cacheGet cache (hardenInput y2 (BitVec.ofNat 8 0x22)) = some y3 ∧
    cacheGet cache (hardenInput y3 (BitVec.ofNat 8 0x23)) = some y4 ∧
    cacheGet cache (hardenInput y4 (BitVec.ofNat 8 0x24)) = some y5 ∧
    cacheGet cache (hardenInput y5 (BitVec.ofNat 8 0x25)) = some y6 ∧
    cacheGet cache (hardenInput y6 (BitVec.ofNat 8 0x26)) = some y7 ∧
    x8 = hardenInput y7 (BitVec.ofNat 8 0x27)

/-- `x4` is a valid final (`0x20 + 8*h + 3`) internal query for `1 ≤ h < 12` whose 4 predecessors
(`0x10 + h - 1`, `0x20 + 8*h .. + 2`) are populated in `cache`. -/
def HasValidH5Prefix (cache : CompressionCache) (h : Nat) (x4 : BitVec 512) : Prop :=
  1 ≤ h ∧ h < 12 ∧
  ∃ (x0 : BitVec 512) (y0 y1 y2 y3 : Digest),
    (tagByte x0).toNat = 0x10 + (h - 1) ∧
    cacheGet cache x0 = some y0 ∧
    cacheGet cache (hardenInput y0 (BitVec.ofNat 8 (0x20 + 8 * h))) = some y1 ∧
    cacheGet cache (hardenInput y1 (BitVec.ofNat 8 (0x20 + 8 * h + 1))) = some y2 ∧
    cacheGet cache (hardenInput y2 (BitVec.ofNat 8 (0x20 + 8 * h + 2))) = some y3 ∧
    x4 = hardenInput y3 (BitVec.ofNat 8 (0x20 + 8 * h + 3))

/-- `x5` is a valid final (`0x20 + 8*h + 4`) internal query for `12 ≤ h < 17` whose 5 predecessors
(`0x10 + h - 1`, `0x20 + 8*h .. + 3`) are populated in `cache`. -/
def HasValidH6Prefix (cache : CompressionCache) (h : Nat) (x5 : BitVec 512) : Prop :=
  12 ≤ h ∧ h < 17 ∧
  ∃ (x0 : BitVec 512) (y0 y1 y2 y3 y4 : Digest),
    (tagByte x0).toNat = 0x10 + (h - 1) ∧
    cacheGet cache x0 = some y0 ∧
    cacheGet cache (hardenInput y0 (BitVec.ofNat 8 (0x20 + 8 * h))) = some y1 ∧
    cacheGet cache (hardenInput y1 (BitVec.ofNat 8 (0x20 + 8 * h + 1))) = some y2 ∧
    cacheGet cache (hardenInput y2 (BitVec.ofNat 8 (0x20 + 8 * h + 2))) = some y3 ∧
    cacheGet cache (hardenInput y3 (BitVec.ofNat 8 (0x20 + 8 * h + 3))) = some y4 ∧
    x5 = hardenInput y4 (BitVec.ofNat 8 (0x20 + 8 * h + 4))

def IsValidH0Prefix (cache : CompressionCache) (x : BitVec 512) : Prop := HasValidH0Prefix cache x
def IsValidH5Prefix (cache : CompressionCache) (x : BitVec 512) : Prop := ∃ h, HasValidH5Prefix cache h x
def IsValidH6Prefix (cache : CompressionCache) (x : BitVec 512) : Prop := ∃ h, HasValidH6Prefix cache h x

def IsValidH0 (cache : CompressionCache) (x : BitVec 512) : Prop :=
  cacheGet cache x ≠ none ∧ IsValidH0Prefix cache x
def IsValidH5 (cache : CompressionCache) (x : BitVec 512) : Prop :=
  cacheGet cache x ≠ none ∧ IsValidH5Prefix cache x
def IsValidH6 (cache : CompressionCache) (x : BitVec 512) : Prop :=
  cacheGet cache x ≠ none ∧ IsValidH6Prefix cache x

def CacheHasH0Collision (cache : CompressionCache) : Prop :=
  ∃ (x₁ x₂ : BitVec 512) (y₁ y₂ : Digest),
    IsValidH0 cache x₁ ∧ IsValidH0 cache x₂ ∧ x₁ ≠ x₂ ∧
    cacheGet cache x₁ = some y₁ ∧ cacheGet cache x₂ = some y₂ ∧ reduce21Key y₁ = reduce21Key y₂

def CacheHasH5Collision (cache : CompressionCache) : Prop :=
  ∃ (x₁ x₂ : BitVec 512) (y₁ y₂ : Digest),
    IsValidH5 cache x₁ ∧ IsValidH5 cache x₂ ∧ x₁ ≠ x₂ ∧
    cacheGet cache x₁ = some y₁ ∧ cacheGet cache x₂ = some y₂ ∧ reduce17Key y₁ = reduce17Key y₂

def CacheHasH6Collision (cache : CompressionCache) : Prop :=
  ∃ (x₁ x₂ : BitVec 512) (y₁ y₂ : Digest),
    IsValidH6 cache x₁ ∧ IsValidH6 cache x₂ ∧ x₁ ≠ x₂ ∧
    cacheGet cache x₁ = some y₁ ∧ cacheGet cache x₂ = some y₂ ∧ reduce47Key y₁ = reduce47Key y₂

/-- Combined bad event on the final compression cache (cap collisions live in `PermBad`). -/
def CacheBad (cache : CompressionCache) : Prop :=
  CacheHasCollision cache ∨ CacheHasH0Collision cache ∨
    CacheHasH5Collision cache ∨ CacheHasH6Collision cache

/-! ### Mutual Exclusion of Final-Stage Tags -/

theorem tagByte_of_isValidH0Prefix {cache : CompressionCache} {x : BitVec 512}
    (h : IsValidH0Prefix cache x) : (tagByte x).toNat = 0x27 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hx⟩ := h
  rw [hx, tagByte_hardenInput]; decide

theorem tagByte_of_isValidH5Prefix {cache : CompressionCache} {x : BitVec 512}
    (h : IsValidH5Prefix cache x) :
    ∃ hh, 1 ≤ hh ∧ hh < 12 ∧ (tagByte x).toNat = 0x20 + 8 * hh + 3 := by
  obtain ⟨hh, h1, h2, _, _, _, _, _, _, _, _, _, _, hx⟩ := h
  refine ⟨hh, h1, h2, ?_⟩
  rw [hx, tagByte_hardenInput, BitVec.toNat_ofNat]; omega

theorem tagByte_of_isValidH6Prefix {cache : CompressionCache} {x : BitVec 512}
    (h : IsValidH6Prefix cache x) :
    ∃ hh, 12 ≤ hh ∧ hh < 17 ∧ (tagByte x).toNat = 0x20 + 8 * hh + 4 := by
  obtain ⟨hh, h1, h2, _, _, _, _, _, _, _, _, _, _, _, _, hx⟩ := h
  refine ⟨hh, h1, h2, ?_⟩
  rw [hx, tagByte_hardenInput, BitVec.toNat_ofNat]; omega

theorem not_h5_of_h0 {cache : CompressionCache} {x : BitVec 512}
    (h0 : IsValidH0Prefix cache x) (h5 : IsValidH5Prefix cache x) : False := by
  have t0 := tagByte_of_isValidH0Prefix h0
  obtain ⟨hh, h1, h2, t5⟩ := tagByte_of_isValidH5Prefix h5
  omega

theorem not_h6_of_h0 {cache : CompressionCache} {x : BitVec 512}
    (h0 : IsValidH0Prefix cache x) (h6 : IsValidH6Prefix cache x) : False := by
  have t0 := tagByte_of_isValidH0Prefix h0
  obtain ⟨hh, h1, h2, t6⟩ := tagByte_of_isValidH6Prefix h6
  omega

theorem not_h6_of_h5 {cache : CompressionCache} {x : BitVec 512}
    (h5 : IsValidH5Prefix cache x) (h6 : IsValidH6Prefix cache x) : False := by
  obtain ⟨ha, ha1, ha2, t5⟩ := tagByte_of_isValidH5Prefix h5
  obtain ⟨hb, hb1, hb2, t6⟩ := tagByte_of_isValidH6Prefix h6
  omega

/-! ### Static Weighted Disjointness: `9 * |v0| + 5 * |v5| + 6 * |v6| ≤ |keys|` -/

private structure H0Witness (cache : CompressionCache) (x8 : BitVec 512) where
  x0 : BitVec 512
  y0 : Digest
  y1 : Digest
  y2 : Digest
  y3 : Digest
  y4 : Digest
  y5 : Digest
  y6 : Digest
  y7 : Digest
  ht0 : (tagByte x0).toNat = 0x00
  hc0 : cacheGet cache x0 = some y0
  hc1 : cacheGet cache (hardenInput y0 (BitVec.ofNat 8 0x20)) = some y1
  hc2 : cacheGet cache (hardenInput y1 (BitVec.ofNat 8 0x21)) = some y2
  hc3 : cacheGet cache (hardenInput y2 (BitVec.ofNat 8 0x22)) = some y3
  hc4 : cacheGet cache (hardenInput y3 (BitVec.ofNat 8 0x23)) = some y4
  hc5 : cacheGet cache (hardenInput y4 (BitVec.ofNat 8 0x24)) = some y5
  hc6 : cacheGet cache (hardenInput y5 (BitVec.ofNat 8 0x25)) = some y6
  hc7 : cacheGet cache (hardenInput y6 (BitVec.ofNat 8 0x26)) = some y7
  hx8 : x8 = hardenInput y7 (BitVec.ofNat 8 0x27)

private structure H5Witness (cache : CompressionCache) (x4 : BitVec 512) where
  h : Nat
  h1 : 1 ≤ h
  h2 : h < 12
  x0 : BitVec 512
  y0 : Digest
  y1 : Digest
  y2 : Digest
  y3 : Digest
  ht0 : (tagByte x0).toNat = 0x10 + (h - 1)
  hc0 : cacheGet cache x0 = some y0
  hc1 : cacheGet cache (hardenInput y0 (BitVec.ofNat 8 (0x20 + 8 * h))) = some y1
  hc2 : cacheGet cache (hardenInput y1 (BitVec.ofNat 8 (0x20 + 8 * h + 1))) = some y2
  hc3 : cacheGet cache (hardenInput y2 (BitVec.ofNat 8 (0x20 + 8 * h + 2))) = some y3
  hx4 : x4 = hardenInput y3 (BitVec.ofNat 8 (0x20 + 8 * h + 3))

private structure H6Witness (cache : CompressionCache) (x5 : BitVec 512) where
  h : Nat
  h1 : 12 ≤ h
  h2 : h < 17
  x0 : BitVec 512
  y0 : Digest
  y1 : Digest
  y2 : Digest
  y3 : Digest
  y4 : Digest
  ht0 : (tagByte x0).toNat = 0x10 + (h - 1)
  hc0 : cacheGet cache x0 = some y0
  hc1 : cacheGet cache (hardenInput y0 (BitVec.ofNat 8 (0x20 + 8 * h))) = some y1
  hc2 : cacheGet cache (hardenInput y1 (BitVec.ofNat 8 (0x20 + 8 * h + 1))) = some y2
  hc3 : cacheGet cache (hardenInput y2 (BitVec.ofNat 8 (0x20 + 8 * h + 2))) = some y3
  hc4 : cacheGet cache (hardenInput y3 (BitVec.ofNat 8 (0x20 + 8 * h + 3))) = some y4
  hx5 : x5 = hardenInput y4 (BitVec.ofNat 8 (0x20 + 8 * h + 4))

private noncomputable def chooseH0 {cache : CompressionCache} {x : BitVec 512}
    (hp : IsValidH0Prefix cache x) : H0Witness cache x :=
  Classical.choice (by
    obtain ⟨x0, y0, y1, y2, y3, y4, y5, y6, y7, ht0, c0, c1, c2, c3, c4, c5, c6, c7, hx⟩ := hp
    exact ⟨⟨x0, y0, y1, y2, y3, y4, y5, y6, y7, ht0, c0, c1, c2, c3, c4, c5, c6, c7, hx⟩⟩)

private noncomputable def chooseH5 {cache : CompressionCache} {x : BitVec 512}
    (hp : IsValidH5Prefix cache x) : H5Witness cache x :=
  Classical.choice (by
    obtain ⟨h, h1, h2, x0, y0, y1, y2, y3, ht0, c0, c1, c2, c3, hx⟩ := hp
    exact ⟨⟨h, h1, h2, x0, y0, y1, y2, y3, ht0, c0, c1, c2, c3, hx⟩⟩)

private noncomputable def chooseH6 {cache : CompressionCache} {x : BitVec 512}
    (hp : IsValidH6Prefix cache x) : H6Witness cache x :=
  Classical.choice (by
    obtain ⟨h, h1, h2, x0, y0, y1, y2, y3, y4, ht0, c0, c1, c2, c3, c4, hx⟩ := hp
    exact ⟨⟨h, h1, h2, x0, y0, y1, y2, y3, y4, ht0, c0, c1, c2, c3, c4, hx⟩⟩)

/-- Every valid final-stage entry owns `d ∈ {9, 5, 6}` pairwise-disjoint populated cache keys,
purely by tag disjointness and determinism of `cache`. -/
theorem weighted_valid_le_card {cache : CompressionCache}
    (keys : Finset (BitVec 512)) (covers : ∀ x, cacheGet cache x ≠ none → x ∈ keys)
    (v0 v5 v6 : Finset (BitVec 512))
    (hv0 : ∀ x ∈ v0, IsValidH0 cache x)
    (hv5 : ∀ x ∈ v5, IsValidH5 cache x)
    (hv6 : ∀ x ∈ v6, IsValidH6 cache x) :
    9 * v0.card + 5 * v5.card + 6 * v6.card ≤ keys.card := by
  classical
  let w0 (x : {z // z ∈ v0}) : H0Witness cache x.1 := chooseH0 (hv0 x.1 x.2).2
  let w5 (x : {z // z ∈ v5}) : H5Witness cache x.1 := chooseH5 (hv5 x.1 x.2).2
  let w6 (x : {z // z ∈ v6}) : H6Witness cache x.1 := chooseH6 (hv6 x.1 x.2).2
  let f0 : {x // x ∈ v0} × Fin 9 → BitVec 512 := fun ⟨x, s⟩ =>
    match s.val with
    | 0 => (w0 x).x0
    | 1 => hardenInput (w0 x).y0 (BitVec.ofNat 8 0x20)
    | 2 => hardenInput (w0 x).y1 (BitVec.ofNat 8 0x21)
    | 3 => hardenInput (w0 x).y2 (BitVec.ofNat 8 0x22)
    | 4 => hardenInput (w0 x).y3 (BitVec.ofNat 8 0x23)
    | 5 => hardenInput (w0 x).y4 (BitVec.ofNat 8 0x24)
    | 6 => hardenInput (w0 x).y5 (BitVec.ofNat 8 0x25)
    | 7 => hardenInput (w0 x).y6 (BitVec.ofNat 8 0x26)
    | _ => x.1
  let f5 : {x // x ∈ v5} × Fin 5 → BitVec 512 := fun ⟨x, s⟩ =>
    match s.val with
    | 0 => (w5 x).x0
    | 1 => hardenInput (w5 x).y0 (BitVec.ofNat 8 (0x20 + 8 * (w5 x).h))
    | 2 => hardenInput (w5 x).y1 (BitVec.ofNat 8 (0x20 + 8 * (w5 x).h + 1))
    | 3 => hardenInput (w5 x).y2 (BitVec.ofNat 8 (0x20 + 8 * (w5 x).h + 2))
    | _ => x.1
  let f6 : {x // x ∈ v6} × Fin 6 → BitVec 512 := fun ⟨x, s⟩ =>
    match s.val with
    | 0 => (w6 x).x0
    | 1 => hardenInput (w6 x).y0 (BitVec.ofNat 8 (0x20 + 8 * (w6 x).h))
    | 2 => hardenInput (w6 x).y1 (BitVec.ofNat 8 (0x20 + 8 * (w6 x).h + 1))
    | 3 => hardenInput (w6 x).y2 (BitVec.ofNat 8 (0x20 + 8 * (w6 x).h + 2))
    | 4 => hardenInput (w6 x).y3 (BitVec.ofNat 8 (0x20 + 8 * (w6 x).h + 3))
    | _ => x.1
  let f : ({x // x ∈ v0} × Fin 9) ⊕ ({x // x ∈ v5} × Fin 5) ⊕ ({x // x ∈ v6} × Fin 6) → BitVec 512
    | .inl p => f0 p
    | .inr (.inl p) => f5 p
    | .inr (.inr p) => f6 p
  have hmem : ∀ p, f p ∈ keys := by
    rintro (⟨x, ⟨s, hs⟩⟩ | ⟨x, ⟨s, hs⟩⟩ | ⟨x, ⟨s, hs⟩⟩)
    · apply covers; dsimp only [f, f0]
      match s with
      | 0 => simp [(w0 x).hc0] | 1 => simp [(w0 x).hc1] | 2 => simp [(w0 x).hc2]
      | 3 => simp [(w0 x).hc3] | 4 => simp [(w0 x).hc4] | 5 => simp [(w0 x).hc5]
      | 6 => simp [(w0 x).hc6] | 7 => simp [(w0 x).hc7] | 8 => exact (hv0 x.1 x.2).1
    · apply covers; dsimp only [f, f5]
      match s with
      | 0 => simp [(w5 x).hc0] | 1 => simp [(w5 x).hc1] | 2 => simp [(w5 x).hc2]
      | 3 => simp [(w5 x).hc3] | 4 => exact (hv5 x.1 x.2).1
    · apply covers; dsimp only [f, f6]
      match s with
      | 0 => simp [(w6 x).hc0] | 1 => simp [(w6 x).hc1] | 2 => simp [(w6 x).hc2]
      | 3 => simp [(w6 x).hc3] | 4 => simp [(w6 x).hc4] | 5 => exact (hv6 x.1 x.2).1
  have ht0 : ∀ (x : {z // z ∈ v0}) (s : Fin 9),
      (tagByte (f0 (x, s))).toNat = if s.val = 0 then 0x00 else 0x20 + (s.val - 1) := by
    intro x ⟨s, hs⟩
    match s with
    | 0 => exact (w0 x).ht0
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [f0, tagByte_hardenInput, BitVec.toNat_ofNat, Nat.succ_ne_zero, ↓reduceIte]
    | 8 =>
      have h8 := congrArg (fun z => (tagByte z).toNat) (w0 x).hx8
      change (tagByte x.1).toNat = _
      rw [h8, tagByte_hardenInput, BitVec.toNat_ofNat]
      simp only [show (8 : Nat) ≠ 0 by decide, ↓reduceIte]
  have ht5 : ∀ (x : {z // z ∈ v5}) (s : Fin 5),
      (tagByte (f5 (x, s))).toNat = if s.val = 0 then 0x10 + ((w5 x).h - 1) else 0x20 + 8 * (w5 x).h + (s.val - 1) := by
    intro x ⟨s, hs⟩
    have h1 := (w5 x).h1; have h2 := (w5 x).h2
    match s with
    | 0 => exact (w5 x).ht0
    | 1 | 2 | 3 =>
      simp only [f5, tagByte_hardenInput, BitVec.toNat_ofNat, Nat.succ_ne_zero, ↓reduceIte]; omega
    | 4 =>
      have h4 := congrArg (fun z => (tagByte z).toNat) (w5 x).hx4
      change (tagByte x.1).toNat = _
      rw [h4, tagByte_hardenInput, BitVec.toNat_ofNat]
      simp only [show (4 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
  have ht6 : ∀ (x : {z // z ∈ v6}) (s : Fin 6),
      (tagByte (f6 (x, s))).toNat = if s.val = 0 then 0x10 + ((w6 x).h - 1) else 0x20 + 8 * (w6 x).h + (s.val - 1) := by
    intro x ⟨s, hs⟩
    have h1 := (w6 x).h1; have h2 := (w6 x).h2
    match s with
    | 0 => exact (w6 x).ht0
    | 1 | 2 | 3 | 4 =>
      simp only [f6, tagByte_hardenInput, BitVec.toNat_ofNat, Nat.succ_ne_zero, ↓reduceIte]; omega
    | 5 =>
      have h5 := congrArg (fun z => (tagByte z).toNat) (w6 x).hx5
      change (tagByte x.1).toNat = _
      rw [h5, tagByte_hardenInput, BitVec.toNat_ofNat]
      simp only [show (5 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
  have hce : ∀ u v y₁ y₂, u = v → cacheGet cache u = some y₁ → cacheGet cache v = some y₂ → y₁ = y₂ := by
    intro u v y₁ y₂ huv h1 h2; subst huv; rw [h1] at h2; exact Option.some.inj h2
  have hce_h : ∀ (t : BitVec 8) {d₁ d₂ y₁ y₂ : Digest}, d₁ = d₂ →
      cacheGet cache (hardenInput d₁ t) = some y₁ →
      cacheGet cache (hardenInput d₂ t) = some y₂ → y₁ = y₂ :=
    fun t _ _ _ _ hd h1 h2 => hce _ _ _ _ (congrArg (fun d => hardenInput d t) hd) h1 h2
  have hinj : Function.Injective f := by
    intro p q heq
    have hteq : (tagByte (f p)).toNat = (tagByte (f q)).toNat := congrArg (fun z => (tagByte z).toNat) heq
    rcases p with ⟨a, ⟨sa, hsa⟩⟩ | ⟨a, ⟨sa, hsa⟩⟩ | ⟨a, ⟨sa, hsa⟩⟩ <;>
    rcases q with ⟨b, ⟨sb, hsb⟩⟩ | ⟨b, ⟨sb, hsb⟩⟩ | ⟨b, ⟨sb, hsb⟩⟩
    · -- both class 0
      have ta := ht0 a ⟨sa, hsa⟩; have tb := ht0 b ⟨sb, hsb⟩
      dsimp only [f] at hteq heq; dsimp only at ta tb
      have hss : sa = sb := by rw [ta, tb] at hteq; split_ifs at hteq <;> omega
      subst hss
      have hab : a.1 = b.1 := by
        have c0a := (w0 a).hc0; have c1a := (w0 a).hc1; have c2a := (w0 a).hc2; have c3a := (w0 a).hc3
        have c4a := (w0 a).hc4; have c5a := (w0 a).hc5; have c6a := (w0 a).hc6; have c7a := (w0 a).hc7
        have c0b := (w0 b).hc0; have c1b := (w0 b).hc1; have c2b := (w0 b).hc2; have c3b := (w0 b).hc3
        have c4b := (w0 b).hc4; have c5b := (w0 b).hc5; have c6b := (w0 b).hc6; have c7b := (w0 b).hc7
        have hcases : sa = 0 ∨ sa = 1 ∨ sa = 2 ∨ sa = 3 ∨ sa = 4 ∨ sa = 5 ∨ sa = 6 ∨ sa = 7 ∨ sa = 8 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have y0 := hce _ _ _ _ heq c0a c0b
          have y1 := hce_h _ y0 c1a c1b
          have y2 := hce_h _ y1 c2a c2b
          have y3 := hce_h _ y2 c3a c3b
          have y4 := hce_h _ y3 c4a c4b
          have y5 := hce_h _ y4 c5a c5b
          have y6 := hce_h _ y5 c6a c6b
          have y7 := hce_h _ y6 c7a c7b
          exact ((w0 a).hx8).trans ((congrArg (fun d => hardenInput d _) y7).trans ((w0 b).hx8).symm)
        · have y1 := hce _ _ _ _ heq c1a c1b
          have y2 := hce_h _ y1 c2a c2b
          have y3 := hce_h _ y2 c3a c3b
          have y4 := hce_h _ y3 c4a c4b
          have y5 := hce_h _ y4 c5a c5b
          have y6 := hce_h _ y5 c6a c6b
          have y7 := hce_h _ y6 c7a c7b
          exact ((w0 a).hx8).trans ((congrArg (fun d => hardenInput d _) y7).trans ((w0 b).hx8).symm)
        · have y2 := hce _ _ _ _ heq c2a c2b
          have y3 := hce_h _ y2 c3a c3b
          have y4 := hce_h _ y3 c4a c4b
          have y5 := hce_h _ y4 c5a c5b
          have y6 := hce_h _ y5 c6a c6b
          have y7 := hce_h _ y6 c7a c7b
          exact ((w0 a).hx8).trans ((congrArg (fun d => hardenInput d _) y7).trans ((w0 b).hx8).symm)
        · have y3 := hce _ _ _ _ heq c3a c3b
          have y4 := hce_h _ y3 c4a c4b
          have y5 := hce_h _ y4 c5a c5b
          have y6 := hce_h _ y5 c6a c6b
          have y7 := hce_h _ y6 c7a c7b
          exact ((w0 a).hx8).trans ((congrArg (fun d => hardenInput d _) y7).trans ((w0 b).hx8).symm)
        · have y4 := hce _ _ _ _ heq c4a c4b
          have y5 := hce_h _ y4 c5a c5b
          have y6 := hce_h _ y5 c6a c6b
          have y7 := hce_h _ y6 c7a c7b
          exact ((w0 a).hx8).trans ((congrArg (fun d => hardenInput d _) y7).trans ((w0 b).hx8).symm)
        · have y5 := hce _ _ _ _ heq c5a c5b
          have y6 := hce_h _ y5 c6a c6b
          have y7 := hce_h _ y6 c7a c7b
          exact ((w0 a).hx8).trans ((congrArg (fun d => hardenInput d _) y7).trans ((w0 b).hx8).symm)
        · have y6 := hce _ _ _ _ heq c6a c6b
          have y7 := hce_h _ y6 c7a c7b
          exact ((w0 a).hx8).trans ((congrArg (fun d => hardenInput d _) y7).trans ((w0 b).hx8).symm)
        · have y7 := hce _ _ _ _ heq c7a c7b
          exact ((w0 a).hx8).trans ((congrArg (fun d => hardenInput d _) y7).trans ((w0 b).hx8).symm)
        · exact heq
      exact congrArg Sum.inl (Prod.ext (Subtype.ext hab) rfl)
    · -- 0 vs 5: tag disjoint
      have ta := ht0 a ⟨sa, hsa⟩; have tb := ht5 b ⟨sb, hsb⟩
      have hb1 := (w5 b).h1; have hb2 := (w5 b).h2
      dsimp only [f] at hteq; dsimp only at ta tb; rw [ta, tb] at hteq; split_ifs at hteq <;> omega
    · -- 0 vs 6: tag disjoint
      have ta := ht0 a ⟨sa, hsa⟩; have tb := ht6 b ⟨sb, hsb⟩
      have hb1 := (w6 b).h1; have hb2 := (w6 b).h2
      dsimp only [f] at hteq; dsimp only at ta tb; rw [ta, tb] at hteq; split_ifs at hteq <;> omega
    · -- 5 vs 0
      have ta := ht5 a ⟨sa, hsa⟩; have tb := ht0 b ⟨sb, hsb⟩
      have ha1 := (w5 a).h1; have ha2 := (w5 a).h2
      dsimp only [f] at hteq; dsimp only at ta tb; rw [ta, tb] at hteq; split_ifs at hteq <;> omega
    · -- both class 5
      have ta := ht5 a ⟨sa, hsa⟩; have tb := ht5 b ⟨sb, hsb⟩
      have ha1 := (w5 a).h1; have ha2 := (w5 a).h2; have hb1 := (w5 b).h1; have hb2 := (w5 b).h2
      dsimp only [f] at hteq heq; dsimp only at ta tb; rw [ta, tb] at hteq
      have hss : sa = sb := by split_ifs at hteq <;> omega
      subst hss
      have hhh : (w5 a).h = (w5 b).h := by split_ifs at hteq <;> omega
      have hab : a.1 = b.1 := by
        have c0a := (w5 a).hc0; have c1a := (w5 a).hc1; have c2a := (w5 a).hc2; have c3a := (w5 a).hc3
        have c0b := (w5 b).hc0; have c1b := (w5 b).hc1; have c2b := (w5 b).hc2; have c3b := (w5 b).hc3
        rw [← hhh] at c1b c2b c3b
        have hxb : b.1 = hardenInput (w5 b).y3 (BitVec.ofNat 8 (0x20 + 8 * (w5 a).h + 3)) :=
          ((w5 b).hx4).trans (congrArg (fun h => hardenInput (w5 b).y3 (BitVec.ofNat 8 (0x20 + 8 * h + 3))) hhh.symm)
        have hcases : sa = 0 ∨ sa = 1 ∨ sa = 2 ∨ sa = 3 ∨ sa = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · have y0 := hce _ _ _ _ heq c0a c0b
          have y1 := hce_h _ y0 c1a c1b
          have y2 := hce_h _ y1 c2a c2b
          have y3 := hce_h _ y2 c3a c3b
          exact ((w5 a).hx4).trans ((congrArg (fun d => hardenInput d _) y3).trans hxb.symm)
        · dsimp only [f5] at heq; rw [← hhh] at heq
          have y1 := hce _ _ _ _ heq c1a c1b
          have y2 := hce_h _ y1 c2a c2b
          have y3 := hce_h _ y2 c3a c3b
          exact ((w5 a).hx4).trans ((congrArg (fun d => hardenInput d _) y3).trans hxb.symm)
        · dsimp only [f5] at heq; rw [← hhh] at heq
          have y2 := hce _ _ _ _ heq c2a c2b
          have y3 := hce_h _ y2 c3a c3b
          exact ((w5 a).hx4).trans ((congrArg (fun d => hardenInput d _) y3).trans hxb.symm)
        · dsimp only [f5] at heq; rw [← hhh] at heq
          have y3 := hce _ _ _ _ heq c3a c3b
          exact ((w5 a).hx4).trans ((congrArg (fun d => hardenInput d _) y3).trans hxb.symm)
        · exact heq
      exact congrArg (fun z => Sum.inr (Sum.inl z)) (Prod.ext (Subtype.ext hab) rfl)
    · -- 5 vs 6
      have ta := ht5 a ⟨sa, hsa⟩; have tb := ht6 b ⟨sb, hsb⟩
      have ha1 := (w5 a).h1; have ha2 := (w5 a).h2; have hb1 := (w6 b).h1; have hb2 := (w6 b).h2
      dsimp only [f] at hteq; dsimp only at ta tb; rw [ta, tb] at hteq; split_ifs at hteq <;> omega
    · -- 6 vs 0
      have ta := ht6 a ⟨sa, hsa⟩; have tb := ht0 b ⟨sb, hsb⟩
      have ha1 := (w6 a).h1; have ha2 := (w6 a).h2
      dsimp only [f] at hteq; dsimp only at ta tb; rw [ta, tb] at hteq; split_ifs at hteq <;> omega
    · -- 6 vs 5
      have ta := ht6 a ⟨sa, hsa⟩; have tb := ht5 b ⟨sb, hsb⟩
      have ha1 := (w6 a).h1; have ha2 := (w6 a).h2; have hb1 := (w5 b).h1; have hb2 := (w5 b).h2
      dsimp only [f] at hteq; dsimp only at ta tb; rw [ta, tb] at hteq; split_ifs at hteq <;> omega
    · -- both class 6
      have ta := ht6 a ⟨sa, hsa⟩; have tb := ht6 b ⟨sb, hsb⟩
      have ha1 := (w6 a).h1; have ha2 := (w6 a).h2; have hb1 := (w6 b).h1; have hb2 := (w6 b).h2
      dsimp only [f] at hteq heq; dsimp only at ta tb; rw [ta, tb] at hteq
      have hss : sa = sb := by split_ifs at hteq <;> omega
      subst hss
      have hhh : (w6 a).h = (w6 b).h := by split_ifs at hteq <;> omega
      have hab : a.1 = b.1 := by
        have c0a := (w6 a).hc0; have c1a := (w6 a).hc1; have c2a := (w6 a).hc2
        have c3a := (w6 a).hc3; have c4a := (w6 a).hc4
        have c0b := (w6 b).hc0; have c1b := (w6 b).hc1; have c2b := (w6 b).hc2
        have c3b := (w6 b).hc3; have c4b := (w6 b).hc4
        rw [← hhh] at c1b c2b c3b c4b
        have hxb : b.1 = hardenInput (w6 b).y4 (BitVec.ofNat 8 (0x20 + 8 * (w6 a).h + 4)) :=
          ((w6 b).hx5).trans (congrArg (fun h => hardenInput (w6 b).y4 (BitVec.ofNat 8 (0x20 + 8 * h + 4))) hhh.symm)
        have hcases : sa = 0 ∨ sa = 1 ∨ sa = 2 ∨ sa = 3 ∨ sa = 4 ∨ sa = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
        · have y0 := hce _ _ _ _ heq c0a c0b
          have y1 := hce_h _ y0 c1a c1b
          have y2 := hce_h _ y1 c2a c2b
          have y3 := hce_h _ y2 c3a c3b
          have y4 := hce_h _ y3 c4a c4b
          exact ((w6 a).hx5).trans ((congrArg (fun d => hardenInput d _) y4).trans hxb.symm)
        · dsimp only [f6] at heq; rw [← hhh] at heq
          have y1 := hce _ _ _ _ heq c1a c1b
          have y2 := hce_h _ y1 c2a c2b
          have y3 := hce_h _ y2 c3a c3b
          have y4 := hce_h _ y3 c4a c4b
          exact ((w6 a).hx5).trans ((congrArg (fun d => hardenInput d _) y4).trans hxb.symm)
        · dsimp only [f6] at heq; rw [← hhh] at heq
          have y2 := hce _ _ _ _ heq c2a c2b
          have y3 := hce_h _ y2 c3a c3b
          have y4 := hce_h _ y3 c4a c4b
          exact ((w6 a).hx5).trans ((congrArg (fun d => hardenInput d _) y4).trans hxb.symm)
        · dsimp only [f6] at heq; rw [← hhh] at heq
          have y3 := hce _ _ _ _ heq c3a c3b
          have y4 := hce_h _ y3 c4a c4b
          exact ((w6 a).hx5).trans ((congrArg (fun d => hardenInput d _) y4).trans hxb.symm)
        · dsimp only [f6] at heq; rw [← hhh] at heq
          have y4 := hce _ _ _ _ heq c4a c4b
          exact ((w6 a).hx5).trans ((congrArg (fun d => hardenInput d _) y4).trans hxb.symm)
        · exact heq
      exact congrArg (fun z => Sum.inr (Sum.inr z)) (Prod.ext (Subtype.ext hab) rfl)
  have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) (t := keys) f
    (fun p _ => hmem p) (fun p _ q _ h => hinj h)
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hcard
  omega

/-! ### Single-Step Fresh-Query Bounds (`FreshFastBad` and `FreshKeyHit`) -/

def FreshFastBad (cache : CompressionCache) (x : BitVec 512) (answer : Digest) : Prop :=
  CacheHasCollision (cache.cacheQuery x answer) ∨
  (∃ y, cacheGet cache y ≠ none ∧ low256Input y = answer)

theorem fresh_fast_bad_bound (cache : CompressionCache) (x : BitVec 512)
    (keys : Finset (BitVec 512)) (noColl : ¬ CacheHasCollision cache)
    (covers : ∀ k, cacheGet cache k ≠ none → k ∈ keys) :
    (prEvent ((fun answer => FreshFastBad cache x answer) <$> ($ᵗ Digest))) ≤
      ((2 * keys.card : Nat) : ENNReal) / 2 ^ 256 := by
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
  have hor := prEvent_or_le ($ᵗ Digest)
    (fun a => CacheHasCollision (cache.cacheQuery x a))
    (fun a => ∃ y, cacheGet cache y ≠ none ∧ low256Input y = a)
  calc (prEvent ((fun answer => FreshFastBad cache x answer) <$> ($ᵗ Digest)))
      ≤ (keys.card : ENNReal) / 2 ^ 256 + (keys.card : ENNReal) / 2 ^ 256 :=
        hor.trans (add_le_add h1 h2)
    _ = ((2 * keys.card : Nat) : ENNReal) / 2 ^ 256 := by
        rw [← ENNReal.add_div]; congr 1; push_cast; ring

def FreshKeyHit {K : Type} (keyFn : Digest → K) (cache : CompressionCache)
    (vs : Finset (BitVec 512)) (answer : Digest) : Prop :=
  ∃ y ∈ vs, ∃ z, cacheGet cache y = some z ∧ keyFn z = keyFn answer

theorem fresh_key_hit_bound {K : Type} [DecidableEq K] (keyFn : Digest → K) (F : Nat)
    (hfib : ∀ k : K, (Finset.univ.filter (fun d : Digest => keyFn d = k)).card ≤ F)
    (cache : CompressionCache) (vs : Finset (BitVec 512)) :
    (prEvent ((FreshKeyHit keyFn cache vs) <$> ($ᵗ Digest))) ≤
      ((vs.card * F : Nat) : ENNReal) / 2 ^ 256 := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  let S := Finset.univ.filter (FreshKeyHit keyFn cache vs)
  let g : BitVec 512 → Finset Digest := fun y =>
    match cacheGet cache y with
    | some z => Finset.univ.filter (fun a : Digest => keyFn a = keyFn z)
    | none => ∅
  have hsub : S ⊆ vs.biUnion g := by
    intro a ha
    obtain ⟨y, hy, z, hcy, heq⟩ := (Finset.mem_filter.mp ha).2
    refine Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩
    simp [g, hcy, heq.symm]
  have hcard : S.card ≤ vs.card * F := by
    calc S.card ≤ (vs.biUnion g).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ vs, (g y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ vs, F := Finset.sum_le_sum fun y _ => by
            dsimp only [g]
            cases cacheGet cache y with
            | none => exact Nat.zero_le _
            | some z => exact hfib (keyFn z)
      _ = vs.card * F := by simp
  have hdom : Fintype.card Digest = 2 ^ 256 := by simp [Digest]
  rw [hdom, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _

/-! ### Preservation of Valid Prefixes Under Non-Bad Updates -/

private theorem harden_pred_old {cache : CompressionCache} {x : BitVec 512} {answer : Digest}
    (hnoback : ∀ z, cacheGet cache z ≠ none → low256Input z ≠ answer)
    {u : BitVec 512} {y : Digest} (t : BitVec 8)
    (hv : cacheGet cache (hardenInput y t) ≠ none)
    (hu : cacheGet (cache.cacheQuery x answer) u = some y) :
    cacheGet cache u = some y := by
  have hne : u ≠ x := by
    intro hEq
    subst hEq
    rw [cacheGet_cacheQuery_self] at hu
    have hy : y = answer := (Option.some.inj hu).symm
    exact hnoback (hardenInput y t) hv (by rw [low256Input_hardenInput, hy])
  rwa [cacheGet_cacheQuery_of_ne _ _ hne] at hu

theorem validH0_prefix_update {cache : CompressionCache} {x : BitVec 512} {answer : Digest}
    (hsafe : ¬ FreshFastBad cache x answer)
    {y : BitVec 512} (hy_in : y = x ∨ cacheGet cache y ≠ none)
    (hnew : HasValidH0Prefix (cache.cacheQuery x answer) y) :
    HasValidH0Prefix cache y := by
  have hnoback : ∀ z, cacheGet cache z ≠ none → low256Input z ≠ answer :=
    fun z hz heq => hsafe (Or.inr ⟨z, hz, heq⟩)
  obtain ⟨x0, y0, y1, y2, y3, y4, y5, y6, y7, ht0, c0, c1, c2, c3, c4, c5, c6, c7, hy⟩ := hnew
  have hc7 : cacheGet cache (hardenInput y6 (BitVec.ofNat 8 0x26)) = some y7 := by
    have hne : hardenInput y6 (BitVec.ofNat 8 0x26) ≠ x := by
      intro hEq
      rcases hy_in with rfl | hyo
      · have := congrArg (fun z => (tagByte z).toNat) (hEq.trans hy)
        rw [tagByte_hardenInput, tagByte_hardenInput] at this; revert this; decide
      · rw [hEq, cacheGet_cacheQuery_self] at c7
        exact hnoback y hyo (by rw [hy, low256Input_hardenInput, (Option.some.inj c7).symm])
    rwa [cacheGet_cacheQuery_of_ne _ _ hne] at c7
  have hc6 := harden_pred_old hnoback (BitVec.ofNat 8 0x26) (by simp [hc7]) c6
  have hc5 := harden_pred_old hnoback (BitVec.ofNat 8 0x25) (by simp [hc6]) c5
  have hc4 := harden_pred_old hnoback (BitVec.ofNat 8 0x24) (by simp [hc5]) c4
  have hc3 := harden_pred_old hnoback (BitVec.ofNat 8 0x23) (by simp [hc4]) c3
  have hc2 := harden_pred_old hnoback (BitVec.ofNat 8 0x22) (by simp [hc3]) c2
  have hc1 := harden_pred_old hnoback (BitVec.ofNat 8 0x21) (by simp [hc2]) c1
  have hc0 := harden_pred_old hnoback (BitVec.ofNat 8 0x20) (by simp [hc1]) c0
  exact ⟨x0, y0, y1, y2, y3, y4, y5, y6, y7, ht0, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hy⟩

theorem validH5_prefix_update {cache : CompressionCache} {x : BitVec 512} {answer : Digest}
    (hsafe : ¬ FreshFastBad cache x answer)
    {h : Nat} {y : BitVec 512} (hy_in : y = x ∨ cacheGet cache y ≠ none)
    (hnew : HasValidH5Prefix (cache.cacheQuery x answer) h y) :
    HasValidH5Prefix cache h y := by
  have hnoback : ∀ z, cacheGet cache z ≠ none → low256Input z ≠ answer :=
    fun z hz heq => hsafe (Or.inr ⟨z, hz, heq⟩)
  obtain ⟨h1, h2, x0, y0, y1, y2, y3, ht0, c0, c1, c2, c3, hy⟩ := hnew
  have hc3 : cacheGet cache (hardenInput y2 (BitVec.ofNat 8 (0x20 + 8 * h + 2))) = some y3 := by
    have hne : hardenInput y2 (BitVec.ofNat 8 (0x20 + 8 * h + 2)) ≠ x := by
      intro hEq
      rcases hy_in with rfl | hyo
      · have := congrArg (fun z => (tagByte z).toNat) (hEq.trans hy)
        rw [tagByte_hardenInput, tagByte_hardenInput, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega
      · rw [hEq, cacheGet_cacheQuery_self] at c3
        exact hnoback y hyo (by rw [hy, low256Input_hardenInput, (Option.some.inj c3).symm])
    rwa [cacheGet_cacheQuery_of_ne _ _ hne] at c3
  have hc2 := harden_pred_old hnoback (BitVec.ofNat 8 (0x20 + 8 * h + 2)) (by simp [hc3]) c2
  have hc1 := harden_pred_old hnoback (BitVec.ofNat 8 (0x20 + 8 * h + 1)) (by simp [hc2]) c1
  have hc0 := harden_pred_old hnoback (BitVec.ofNat 8 (0x20 + 8 * h)) (by simp [hc1]) c0
  exact ⟨h1, h2, x0, y0, y1, y2, y3, ht0, hc0, hc1, hc2, hc3, hy⟩

theorem validH6_prefix_update {cache : CompressionCache} {x : BitVec 512} {answer : Digest}
    (hsafe : ¬ FreshFastBad cache x answer)
    {h : Nat} {y : BitVec 512} (hy_in : y = x ∨ cacheGet cache y ≠ none)
    (hnew : HasValidH6Prefix (cache.cacheQuery x answer) h y) :
    HasValidH6Prefix cache h y := by
  have hnoback : ∀ z, cacheGet cache z ≠ none → low256Input z ≠ answer :=
    fun z hz heq => hsafe (Or.inr ⟨z, hz, heq⟩)
  obtain ⟨h1, h2, x0, y0, y1, y2, y3, y4, ht0, c0, c1, c2, c3, c4, hy⟩ := hnew
  have hc4 : cacheGet cache (hardenInput y3 (BitVec.ofNat 8 (0x20 + 8 * h + 3))) = some y4 := by
    have hne : hardenInput y3 (BitVec.ofNat 8 (0x20 + 8 * h + 3)) ≠ x := by
      intro hEq
      rcases hy_in with rfl | hyo
      · have := congrArg (fun z => (tagByte z).toNat) (hEq.trans hy)
        rw [tagByte_hardenInput, tagByte_hardenInput, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega
      · rw [hEq, cacheGet_cacheQuery_self] at c4
        exact hnoback y hyo (by rw [hy, low256Input_hardenInput, (Option.some.inj c4).symm])
    rwa [cacheGet_cacheQuery_of_ne _ _ hne] at c4
  have hc3 := harden_pred_old hnoback (BitVec.ofNat 8 (0x20 + 8 * h + 3)) (by simp [hc4]) c3
  have hc2 := harden_pred_old hnoback (BitVec.ofNat 8 (0x20 + 8 * h + 2)) (by simp [hc3]) c2
  have hc1 := harden_pred_old hnoback (BitVec.ofNat 8 (0x20 + 8 * h + 1)) (by simp [hc2]) c1
  have hc0 := harden_pred_old hnoback (BitVec.ofNat 8 (0x20 + 8 * h)) (by simp [hc1]) c0
  exact ⟨h1, h2, x0, y0, y1, y2, y3, y4, ht0, hc0, hc1, hc2, hc3, hc4, hy⟩

private theorem cacheGet_mono_miss {cache : CompressionCache} {x : BitVec 512}
    (d : Digest) (hmiss : cacheGet cache x = none) {w : BitVec 512} {v : Digest}
    (hcw : cacheGet cache w = some v) : cacheGet (cache.cacheQuery x d) w = some v := by
  have hne : w ≠ x := fun hEq => by subst hEq; rw [hmiss] at hcw; cases hcw
  rwa [cacheGet_cacheQuery_of_ne cache d hne]

private theorem validH0_mono_cacheQuery {cache : CompressionCache} {x : BitVec 512}
    (d : Digest) (hmiss : cacheGet cache x = none) {z : BitVec 512}
    (hp : IsValidH0Prefix cache z) : IsValidH0Prefix (cache.cacheQuery x d) z := by
  obtain ⟨x0, y0, y1, y2, y3, y4, y5, y6, y7, ht0, c0, c1, c2, c3, c4, c5, c6, c7, hz⟩ := hp
  exact ⟨x0, y0, y1, y2, y3, y4, y5, y6, y7, ht0,
    cacheGet_mono_miss d hmiss c0, cacheGet_mono_miss d hmiss c1,
    cacheGet_mono_miss d hmiss c2, cacheGet_mono_miss d hmiss c3,
    cacheGet_mono_miss d hmiss c4, cacheGet_mono_miss d hmiss c5,
    cacheGet_mono_miss d hmiss c6, cacheGet_mono_miss d hmiss c7, hz⟩

private theorem validH5_mono_cacheQuery {cache : CompressionCache} {x : BitVec 512}
    (d : Digest) (hmiss : cacheGet cache x = none) {z : BitVec 512}
    (hp : IsValidH5Prefix cache z) : IsValidH5Prefix (cache.cacheQuery x d) z := by
  obtain ⟨h, h1, h2, x0, y0, y1, y2, y3, ht0, c0, c1, c2, c3, hz⟩ := hp
  exact ⟨h, h1, h2, x0, y0, y1, y2, y3, ht0,
    cacheGet_mono_miss d hmiss c0, cacheGet_mono_miss d hmiss c1,
    cacheGet_mono_miss d hmiss c2, cacheGet_mono_miss d hmiss c3, hz⟩

private theorem validH6_mono_cacheQuery {cache : CompressionCache} {x : BitVec 512}
    (d : Digest) (hmiss : cacheGet cache x = none) {z : BitVec 512}
    (hp : IsValidH6Prefix cache z) : IsValidH6Prefix (cache.cacheQuery x d) z := by
  obtain ⟨h, h1, h2, x0, y0, y1, y2, y3, y4, ht0, c0, c1, c2, c3, c4, hz⟩ := hp
  exact ⟨h, h1, h2, x0, y0, y1, y2, y3, y4, ht0,
    cacheGet_mono_miss d hmiss c0, cacheGet_mono_miss d hmiss c1,
    cacheGet_mono_miss d hmiss c2, cacheGet_mono_miss d hmiss c3,
    cacheGet_mono_miss d hmiss c4, hz⟩

/-- Preservation of `¬ CacheBad` under a fresh update `x ↦ answer`. -/
theorem cache_bad_preserved {cache : CompressionCache} {x : BitVec 512} {answer : Digest}
    (hgood : ¬ CacheBad cache)
    (hsafe : ¬ FreshFastBad cache x answer)
    {v0 v5 v6 : Finset (BitVec 512)}
    (hv0_cov : ∀ y, IsValidH0 cache y → y ∈ v0)
    (hv5_cov : ∀ y, IsValidH5 cache y → y ∈ v5)
    (hv6_cov : ∀ y, IsValidH6 cache y → y ∈ v6)
    (hno0 : IsValidH0Prefix cache x → ¬ FreshKeyHit reduce21Key cache v0 answer)
    (hno5 : IsValidH5Prefix cache x → ¬ FreshKeyHit reduce17Key cache v5 answer)
    (hno6 : IsValidH6Prefix cache x → ¬ FreshKeyHit reduce47Key cache v6 answer) :
    ¬ CacheBad (cache.cacheQuery x answer) := by
  intro hbad
  rcases hbad with hcoll | hc0 | hc5 | hc6
  · exact hsafe (Or.inl hcoll)
  · obtain ⟨a, b, ya, yb, hva, hvb, hne, hqa, hqb, hkey⟩ := hc0
    have hpa : IsValidH0Prefix cache a := validH0_prefix_update hsafe
      (by by_cases h : a = x; exact Or.inl h; rw [cacheGet_cacheQuery_of_ne _ _ h] at hqa; exact Or.inr (by simp [hqa])) hva.2
    have hpb : IsValidH0Prefix cache b := validH0_prefix_update hsafe
      (by by_cases h : b = x; exact Or.inl h; rw [cacheGet_cacheQuery_of_ne _ _ h] at hqb; exact Or.inr (by simp [hqb])) hvb.2
    by_cases hax : a = x
    · subst hax; rw [cacheGet_cacheQuery_self] at hqa; rw [cacheGet_cacheQuery_of_ne _ _ hne.symm] at hqb
      exact hno0 hpa ⟨b, hv0_cov b ⟨by simp [hqb], hpb⟩, yb, hqb, (Option.some.inj hqa).symm ▸ hkey.symm⟩
    · by_cases hbx : b = x
      · subst hbx; rw [cacheGet_cacheQuery_self] at hqb; rw [cacheGet_cacheQuery_of_ne _ _ hax] at hqa
        exact hno0 hpb ⟨a, hv0_cov a ⟨by simp [hqa], hpa⟩, ya, hqa, (Option.some.inj hqb).symm ▸ hkey⟩
      · rw [cacheGet_cacheQuery_of_ne _ _ hax] at hqa; rw [cacheGet_cacheQuery_of_ne _ _ hbx] at hqb
        exact hgood (Or.inr (Or.inl ⟨a, b, ya, yb, ⟨by simp [hqa], hpa⟩, ⟨by simp [hqb], hpb⟩, hne, hqa, hqb, hkey⟩))
  · obtain ⟨a, b, ya, yb, hva, hvb, hne, hqa, hqb, hkey⟩ := hc5
    have hpa : IsValidH5Prefix cache a := by
      obtain ⟨h, hp⟩ := hva.2
      exact ⟨h, validH5_prefix_update hsafe
        (by by_cases he : a = x; exact Or.inl he; rw [cacheGet_cacheQuery_of_ne _ _ he] at hqa; exact Or.inr (by simp [hqa])) hp⟩
    have hpb : IsValidH5Prefix cache b := by
      obtain ⟨h, hp⟩ := hvb.2
      exact ⟨h, validH5_prefix_update hsafe
        (by by_cases he : b = x; exact Or.inl he; rw [cacheGet_cacheQuery_of_ne _ _ he] at hqb; exact Or.inr (by simp [hqb])) hp⟩
    by_cases hax : a = x
    · subst hax; rw [cacheGet_cacheQuery_self] at hqa; rw [cacheGet_cacheQuery_of_ne _ _ hne.symm] at hqb
      exact hno5 hpa ⟨b, hv5_cov b ⟨by simp [hqb], hpb⟩, yb, hqb, (Option.some.inj hqa).symm ▸ hkey.symm⟩
    · by_cases hbx : b = x
      · subst hbx; rw [cacheGet_cacheQuery_self] at hqb; rw [cacheGet_cacheQuery_of_ne _ _ hax] at hqa
        exact hno5 hpb ⟨a, hv5_cov a ⟨by simp [hqa], hpa⟩, ya, hqa, (Option.some.inj hqb).symm ▸ hkey⟩
      · rw [cacheGet_cacheQuery_of_ne _ _ hax] at hqa; rw [cacheGet_cacheQuery_of_ne _ _ hbx] at hqb
        exact hgood (Or.inr (Or.inr (Or.inl ⟨a, b, ya, yb, ⟨by simp [hqa], hpa⟩, ⟨by simp [hqb], hpb⟩, hne, hqa, hqb, hkey⟩)))
  · obtain ⟨a, b, ya, yb, hva, hvb, hne, hqa, hqb, hkey⟩ := hc6
    have hpa : IsValidH6Prefix cache a := by
      obtain ⟨h, hp⟩ := hva.2
      exact ⟨h, validH6_prefix_update hsafe
        (by by_cases he : a = x; exact Or.inl he; rw [cacheGet_cacheQuery_of_ne _ _ he] at hqa; exact Or.inr (by simp [hqa])) hp⟩
    have hpb : IsValidH6Prefix cache b := by
      obtain ⟨h, hp⟩ := hvb.2
      exact ⟨h, validH6_prefix_update hsafe
        (by by_cases he : b = x; exact Or.inl he; rw [cacheGet_cacheQuery_of_ne _ _ he] at hqb; exact Or.inr (by simp [hqb])) hp⟩
    by_cases hax : a = x
    · subst hax; rw [cacheGet_cacheQuery_self] at hqa; rw [cacheGet_cacheQuery_of_ne _ _ hne.symm] at hqb
      exact hno6 hpa ⟨b, hv6_cov b ⟨by simp [hqb], hpb⟩, yb, hqb, (Option.some.inj hqa).symm ▸ hkey.symm⟩
    · by_cases hbx : b = x
      · subst hbx; rw [cacheGet_cacheQuery_self] at hqb; rw [cacheGet_cacheQuery_of_ne _ _ hax] at hqa
        exact hno6 hpb ⟨a, hv6_cov a ⟨by simp [hqa], hpa⟩, ya, hqa, (Option.some.inj hqb).symm ▸ hkey⟩
      · rw [cacheGet_cacheQuery_of_ne _ _ hax] at hqa; rw [cacheGet_cacheQuery_of_ne _ _ hbx] at hqb
        exact hgood (Or.inr (Or.inr (Or.inr ⟨a, b, ya, yb, ⟨by simp [hqa], hpa⟩, ⟨by simp [hqb], hpb⟩, hne, hqa, hqb, hkey⟩)))

/-! ### Scalar Weighted Adaptive Exponential Potential -/

noncomputable def pMaxReal : ℝ := (8012999 : ℝ) / (2 : ℝ) ^ 256

theorem pMaxReal_nonneg : 0 ≤ pMaxReal := by unfold pMaxReal; positivity

/-- Scalar weighted survival potential: `1 - exp(-(1000001/1000000) * ((W^2 - w^2)/50) * pMaxReal)`. -/
noncomputable def weightedBound (w W : Nat) : ℝ :=
  if w ≤ W then
    1 - Real.exp (-((1000001 : ℝ) / 1000000 * (((W * W - w * w : Nat) : ℝ) / 50 * pMaxReal)))
  else 0

theorem weightedBound_nonneg (w W : Nat) : 0 ≤ weightedBound w W := by
  unfold weightedBound
  split_ifs with h
  · have harg : 0 ≤ (1000001 : ℝ) / 1000000 * (((W * W - w * w : Nat) : ℝ) / 50 * pMaxReal) := by
      have := pMaxReal_nonneg; positivity
    have hexp : Real.exp (-((1000001 : ℝ) / 1000000 * (((W * W - w * w : Nat) : ℝ) / 50 * pMaxReal))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · exact le_rfl

theorem weightedBound_mono_W {w W₁ W₂ : Nat} (hW : W₁ ≤ W₂) :
    weightedBound w W₁ ≤ weightedBound w W₂ := by
  unfold weightedBound
  by_cases h1 : w ≤ W₁
  · have h2 : w ≤ W₂ := h1.trans hW
    simp only [h1, h2, ↓reduceIte]
    have hsq : W₁ * W₁ - w * w ≤ W₂ * W₂ - w * w :=
      Nat.sub_le_sub_right (Nat.mul_le_mul hW hW) (w * w)
    have hrc : ((W₁ * W₁ - w * w : Nat) : ℝ) ≤ ((W₂ * W₂ - w * w : Nat) : ℝ) := Nat.cast_le.mpr hsq
    have harg : (1000001 : ℝ) / 1000000 * (((W₁ * W₁ - w * w : Nat) : ℝ) / 50 * pMaxReal) ≤
        (1000001 : ℝ) / 1000000 * (((W₂ * W₂ - w * w : Nat) : ℝ) / 50 * pMaxReal) := by
      have := pMaxReal_nonneg; gcongr
    have hexp := Real.exp_le_exp.mpr (neg_le_neg harg)
    linarith
  · simp only [h1, ↓reduceIte]
    split_ifs with h2
    · have harg : 0 ≤ (1000001 : ℝ) / 1000000 * (((W₂ * W₂ - w * w : Nat) : ℝ) / 50 * pMaxReal) := by
        have := pMaxReal_nonneg; positivity
      have hexp : Real.exp (-((1000001 : ℝ) / 1000000 * (((W₂ * W₂ - w * w : Nat) : ℝ) / 50 * pMaxReal))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · exact le_rfl

private theorem exp_neg_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2000000) :
    Real.exp (-((1000001 : ℝ) / 1000000 * x)) ≤ 1 - x := by
  set c : ℝ := (1000001 : ℝ) / 1000000
  have h1 : 1 + c * x ≤ Real.exp (c * x) := by linarith [Real.add_one_le_exp (c * x)]
  have hpos : 0 < 1 + c * x := by positivity
  have hinv : Real.exp (-(c * x)) ≤ (1 + c * x)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hpos h1
  have hrat : (1 + c * x)⁻¹ ≤ 1 - x := by
    rw [inv_le_comm₀ hpos (by linarith)]
    have : 1 ≤ (1 - x) * (1 + c * x) := by
      have hc : c = 1 + 1 / 1000000 := by norm_num [c]
      rw [hc]; nlinarith
    exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
  exact hinv.trans hrat

/-- Exact one-step recurrence for `weightedBound` across ANY class `d ∈ {5, 6, 9}`! -/
theorem weightedBound_step {w d W : Nat} (hd9 : d ≤ 9) (hwd : w + d ≤ W) (hW : W ≤ 2 ^ 122)
    {p : ℝ} (hp0 : 0 ≤ p) (hple : p ≤ ((d * w : Nat) : ℝ) / 25 * pMaxReal) :
    p + (1 - p) * weightedBound (w + d) W ≤ weightedBound w W := by
  have hwW : w ≤ W := by omega
  have hp_small : p ≤ 1 / 2000000 := by
    have hdw : ((d * w : Nat) : ℝ) ≤ 9 * (2 : ℝ) ^ 122 := by
      have h1 : d * w ≤ 9 * 2 ^ 122 := Nat.mul_le_mul hd9 (hwW.trans hW)
      exact_mod_cast h1
    have hconst : (9 * (2 : ℝ) ^ 122) / 25 * ((8012999 : ℝ) / (2 : ℝ) ^ 256) ≤ 1 / 2000000 := by norm_num
    unfold pMaxReal at hple
    calc p ≤ ((d * w : Nat) : ℝ) / 25 * (8012999 / (2 : ℝ) ^ 256) := hple
      _ ≤ (9 * (2 : ℝ) ^ 122) / 25 * (8012999 / (2 : ℝ) ^ 256) := by gcongr
      _ ≤ 1 / 2000000 := hconst
  have hexp_p : Real.exp (-((1000001 : ℝ) / 1000000 * p)) ≤ 1 - p :=
    exp_neg_le_one_sub hp0 hp_small
  unfold weightedBound
  simp only [hwd, hwW, ↓reduceIte]
  set E_next := Real.exp (-((1000001 : ℝ) / 1000000 * (((W * W - (w + d) * (w + d) : Nat) : ℝ) / 50 * pMaxReal)))
  set E_cur  := Real.exp (-((1000001 : ℝ) / 1000000 * (((W * W - w * w : Nat) : ℝ) / 50 * pMaxReal)))
  have hE_nn : 0 ≤ E_next := (Real.exp_pos _).le
  have hdiff_nat : (W * W - (w + d) * (w + d)) + 2 * (d * w) ≤ W * W - w * w := by
    have h1 : (w + d) * (w + d) ≤ W * W := Nat.mul_le_mul hwd hwd
    have h2 : w * w + 2 * (d * w) ≤ (w + d) * (w + d) := by nlinarith
    omega
  have hdiff_real : ((W * W - (w + d) * (w + d) : Nat) : ℝ) / 50 + ((d * w : Nat) : ℝ) / 25 ≤
      ((W * W - w * w : Nat) : ℝ) / 50 := by
    have hcast : ((W * W - (w + d) * (w + d) : Nat) : ℝ) + 2 * ((d * w : Nat) : ℝ) ≤
        ((W * W - w * w : Nat) : ℝ) := by exact_mod_cast hdiff_nat
    linarith
  have hsum_arg : (1000001 : ℝ) / 1000000 * p +
      (1000001 : ℝ) / 1000000 * (((W * W - (w + d) * (w + d) : Nat) : ℝ) / 50 * pMaxReal) ≤
      (1000001 : ℝ) / 1000000 * (((W * W - w * w : Nat) : ℝ) / 50 * pMaxReal) := by
    have hpmax := pMaxReal_nonneg
    have h1 : p + ((W * W - (w + d) * (w + d) : Nat) : ℝ) / 50 * pMaxReal ≤
        ((W * W - w * w : Nat) : ℝ) / 50 * pMaxReal := by
      have : ((d * w : Nat) : ℝ) / 25 * pMaxReal + ((W * W - (w + d) * (w + d) : Nat) : ℝ) / 50 * pMaxReal ≤
          ((W * W - w * w : Nat) : ℝ) / 50 * pMaxReal := by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hpmax
      linarith
    nlinarith
  have hprod_le : E_cur ≤ Real.exp (-((1000001 : ℝ) / 1000000 * p)) * E_next := by
    dsimp only [E_cur, E_next]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hstep : E_cur ≤ (1 - p) * E_next := hprod_le.trans (mul_le_mul_of_nonneg_right hexp_p hE_nn)
  linarith

/-! ### Adaptive Compression ROM Induction for `CacheBad` -/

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
      (ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add hsum)) hsum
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

private theorem ennr_weighted_step {w d W kc F : Nat}
    (_hd : 0 < d) (hd9 : d ≤ 9) (hwd : w + d ≤ W) (hW : W ≤ 2 ^ 122)
    (hdk : d * kc ≤ w) (hF : 25 * F ≤ d * d * 8012999)
    {p : ENNReal} (hp1 : p ≤ 1) (hp_bound : p ≤ ((kc * F : Nat) : ENNReal) / 2 ^ 256) :
    p + (1 - p) * ENNReal.ofReal (weightedBound (w + d) W) ≤
      ENNReal.ofReal (weightedBound w W) := by
  have hp_fin : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hp_r0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hp_rle : p.toReal ≤ ((d * w : Nat) : ℝ) / 25 * pMaxReal := by
    have hfin_rhs : (((kc * F : Nat) : ENNReal) / 2 ^ 256) ≠ ⊤ := by finiteness
    have hle := ENNReal.toReal_mono hfin_rhs hp_bound
    have hrhs : ((((kc * F : Nat) : ENNReal) / 2 ^ 256)).toReal = ((kc * F : Nat) : ℝ) / (2 : ℝ) ^ 256 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    have hnat : 25 * (kc * F) ≤ d * w * 8012999 := by
      have h1 : 25 * (kc * F) = kc * (25 * F) := by ring
      have h2 : kc * (25 * F) ≤ kc * (d * d * 8012999) := Nat.mul_le_mul_left kc hF
      have h3 : kc * (d * d * 8012999) = (d * kc) * (d * 8012999) := by ring
      have h4 : (d * kc) * (d * 8012999) ≤ w * (d * 8012999) := Nat.mul_le_mul_right _ hdk
      have h5 : w * (d * 8012999) = d * w * 8012999 := by ring
      omega
    have hreal : ((kc * F : Nat) : ℝ) / (2 : ℝ) ^ 256 ≤ ((d * w : Nat) : ℝ) / 25 * pMaxReal := by
      unfold pMaxReal
      have hcast : (25 : ℝ) * ((kc * F : Nat) : ℝ) ≤ ((d * w : Nat) : ℝ) * 8012999 := by
        exact_mod_cast hnat
      have hpos : (0 : ℝ) < (2 : ℝ) ^ 256 := by positivity
      calc ((kc * F : Nat) : ℝ) / (2 : ℝ) ^ 256
          = ((25 : ℝ) * ((kc * F : Nat) : ℝ)) / (25 * (2 : ℝ) ^ 256) := by ring
        _ ≤ (((d * w : Nat) : ℝ) * 8012999) / (25 * (2 : ℝ) ^ 256) := by gcongr
        _ = ((d * w : Nat) : ℝ) / 25 * (8012999 / (2 : ℝ) ^ 256) := by ring
    exact (hle.trans_eq hrhs).trans hreal
  have hstep := weightedBound_step hd9 hwd hW hp_r0 hp_rle
  have h1mp : 1 - p = ENNReal.ofReal (1 - p.toReal) := by
    rw [ENNReal.ofReal_sub _ hp_r0, ENNReal.ofReal_one, ENNReal.ofReal_toReal hp_fin]
  have hp_r1 : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp1
  have hrewrite : p + (1 - p) * ENNReal.ofReal (weightedBound (w + d) W) =
      ENNReal.ofReal p.toReal + ENNReal.ofReal (1 - p.toReal) * ENNReal.ofReal (weightedBound (w + d) W) := by
    rw [h1mp]
    conv_lhs => arg 1; rw [← ENNReal.ofReal_toReal hp_fin]
  rw [hrewrite, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add hp_r0 (mul_nonneg (by linarith) (weightedBound_nonneg (w + d) W))]
  exact ENNReal.ofReal_le_ofReal hstep

/-- Main 3-class weighted adaptive compression-ROM induction for `CacheBad`. -/
theorem hardened_cache_bad_bound_from_cache (permutation : Perm) {α : Type}
    (computation : OracleComp World α) (budget known k0 k5 k6 : Nat)
    (hW : known + budget ≤ 2 ^ 122)
    (bounded : PublicQueryBound computation budget) (cache : CompressionCache)
    (hgood : ¬ CacheBad cache)
    (covered : ∃ keys : Finset (BitVec 512), keys.card ≤ known ∧
      ∀ key, cacheGet cache key ≠ none → key ∈ keys)
    (v0cov : ∃ v0 : Finset (BitVec 512), v0.card = k0 ∧
      (∀ key, IsValidH0 cache key → key ∈ v0) ∧ (∀ key ∈ v0, IsValidH0 cache key))
    (v5cov : ∃ v5 : Finset (BitVec 512), v5.card = k5 ∧
      (∀ key, IsValidH5 cache key → key ∈ v5) ∧ (∀ key ∈ v5, IsValidH5 cache key))
    (v6cov : ∃ v6 : Finset (BitVec 512), v6.card = k6 ∧
      (∀ key, IsValidH6 cache key → key ∈ v6) ∧ (∀ key ∈ v6, IsValidH6 cache key)) :
    (prEvent ((fun result => CacheBad result.2) <$> (compressionRun permutation computation cache))) ≤
      ENNReal.ofReal (weightedBound (9 * k0 + 5 * k5 + 6 * k6) (known + budget)) +
        ∑ step ∈ Finset.range budget, ((2 * (known + step) : Nat) : ENNReal) / 2 ^ 256 := by
  classical
  induction computation using OracleComp.inductionOn generalizing budget known k0 k5 k6 cache with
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
      exact ih answer budget known k0 k5 k6 hW
        (by simpa only [Oracle.callCost, Nat.sub_zero] using bounded.2 answer)
        cache hgood covered v0cov v5cov v6cov
    · have positive : 1 ≤ budget := bounded.1
      have tails : ∀ answer, PublicQueryBound (next answer) (budget - 1) := bounded.2
      have hW_sub : known + (budget - 1) ≤ 2 ^ 122 := by omega
      have hsurv_mono : ENNReal.ofReal (weightedBound (9 * k0 + 5 * k5 + 6 * k6) (known + (budget - 1))) ≤
          ENNReal.ofReal (weightedBound (9 * k0 + 5 * k5 + 6 * k6) (known + budget)) :=
        ENNReal.ofReal_le_ofReal (weightedBound_mono_W (by omega))
      have hsum_mono : (∑ step ∈ Finset.range (budget - 1), ((2 * (known + step) : Nat) : ENNReal) / 2 ^ 256) ≤
          ∑ step ∈ Finset.range budget, ((2 * (known + step) : Nat) : ENNReal) / 2 ^ 256 :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le budget 1))
      rcases publicQuery with input | permQuery
      · rw [compression_run_compress]
        cases cached : cache input with
        | some answer =>
          exact (ih answer (budget - 1) known k0 k5 k6 hW_sub (tails answer) cache hgood covered v0cov v5cov v6cov).trans
            (add_le_add hsurv_mono hsum_mono)
        | none =>
          have hcached : cacheGet cache input = none := cached
          obtain ⟨keys, hkeys_card, hkeys_cov⟩ := covered
          obtain ⟨v0, hv0_card, hv0_cov, hv0_sub⟩ := v0cov
          obtain ⟨v5, hv5_card, hv5_cov, hv5_sub⟩ := v5cov
          obtain ⟨v6, hv6_card, hv6_cov, hv6_sub⟩ := v6cov
          have hnoColl : ¬ CacheHasCollision cache := fun h => hgood (Or.inl h)
          have htot_eq : known + 1 + (budget - 1) = known + budget := by omega
          have hW_next : known + 1 + (budget - 1) ≤ 2 ^ 122 := by omega
          have hsum_eq :
              ((2 * known : Nat) : ENNReal) / 2 ^ 256 +
              ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256 =
              ∑ step ∈ Finset.range budget, ((2 * (known + step) : Nat) : ENNReal) / 2 ^ 256 := by
            conv_rhs => rw [show budget = (budget - 1) + 1 from by omega]
            rw [Finset.sum_range_succ']; simp only [Nat.add_zero]; rw [add_comm]
            congr 1; apply Finset.sum_congr rfl; intro step _
            rw [show known + 1 + step = known + (step + 1) from by omega]
          have hfast : (prEvent ((fun a => FreshFastBad cache input a) <$> ($ᵗ Digest))) ≤
              ((2 * known : Nat) : ENNReal) / 2 ^ 256 := by
            refine (fresh_fast_bad_bound cache input keys hnoColl hkeys_cov).trans ?_
            exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hkeys_card)) _
          let keys_pop := keys.filter (fun z => (cacheGet cache z).isSome)
          have hkp_le : keys_pop.card ≤ known := (Finset.card_filter_le _ _).trans hkeys_card
          have hkp_cov : ∀ key, cacheGet cache key ≠ none → key ∈ keys_pop := fun key hne =>
            Finset.mem_filter.mpr ⟨hkeys_cov key hne, Option.isSome_iff_ne_none.mpr hne⟩
          have hnot_kp : input ∉ keys_pop := fun hm => by
            have hs := (Finset.mem_filter.mp hm).2; rw [hcached] at hs; cases hs
          have hcov_next : ∀ answer : Digest,
              ∃ keys' : Finset (BitVec 512), keys'.card ≤ known + 1 ∧
                ∀ key, cacheGet (cache.cacheQuery input answer) key ≠ none → key ∈ keys' := fun answer =>
            ⟨insert input keys, (Finset.card_insert_le _ _).trans (by omega), fun key hne => by
              by_cases same : key = input
              · exact same ▸ Finset.mem_insert_self _ _
              · rw [cacheGet_cacheQuery_of_ne cache answer same] at hne
                exact Finset.mem_insert_of_mem (hkeys_cov key hne)⟩
          -- Helpers for updating unchanged v_c sets when input is NOT in class c
          have keep_v0 : ∀ (answer : Digest), ¬ FreshFastBad cache input answer → ¬ IsValidH0Prefix cache input →
              ∃ v0' : Finset (BitVec 512), v0'.card = k0 ∧
                (∀ key, IsValidH0 (cache.cacheQuery input answer) key → key ∈ v0') ∧
                (∀ key ∈ v0', IsValidH0 (cache.cacheQuery input answer) key) := fun answer hsafe hnot =>
            ⟨v0, hv0_card, fun key ⟨hne, hp⟩ => by
              have hkin : key = input ∨ cacheGet cache key ≠ none := by
                by_cases s : key = input; exact Or.inl s; rw [cacheGet_cacheQuery_of_ne _ _ s] at hne; exact Or.inr hne
              have hp_old := validH0_prefix_update hsafe hkin hp
              by_cases s : key = input
              · exact (hnot (s ▸ hp_old)).elim
              · rw [cacheGet_cacheQuery_of_ne _ _ s] at hne; exact hv0_cov key ⟨hne, hp_old⟩,
             fun key hm => by
              have hold := hv0_sub key hm
              have hne : key ≠ input := fun hEq => hold.1 (hEq ▸ hcached)
              exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact hold.1,
                validH0_mono_cacheQuery answer hcached hold.2⟩⟩
          have keep_v5 : ∀ (answer : Digest), ¬ FreshFastBad cache input answer → ¬ IsValidH5Prefix cache input →
              ∃ v5' : Finset (BitVec 512), v5'.card = k5 ∧
                (∀ key, IsValidH5 (cache.cacheQuery input answer) key → key ∈ v5') ∧
                (∀ key ∈ v5', IsValidH5 (cache.cacheQuery input answer) key) := fun answer hsafe hnot =>
            ⟨v5, hv5_card, fun key ⟨hne, h, hp⟩ => by
              have hkin : key = input ∨ cacheGet cache key ≠ none := by
                by_cases s : key = input; exact Or.inl s; rw [cacheGet_cacheQuery_of_ne _ _ s] at hne; exact Or.inr hne
              have hp_old := validH5_prefix_update hsafe hkin hp
              by_cases s : key = input
              · exact (hnot ⟨h, s ▸ hp_old⟩).elim
              · rw [cacheGet_cacheQuery_of_ne _ _ s] at hne; exact hv5_cov key ⟨hne, h, hp_old⟩,
             fun key hm => by
              have hold := hv5_sub key hm
              have hne : key ≠ input := fun hEq => hold.1 (hEq ▸ hcached)
              exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact hold.1,
                validH5_mono_cacheQuery answer hcached hold.2⟩⟩
          have keep_v6 : ∀ (answer : Digest), ¬ FreshFastBad cache input answer → ¬ IsValidH6Prefix cache input →
              ∃ v6' : Finset (BitVec 512), v6'.card = k6 ∧
                (∀ key, IsValidH6 (cache.cacheQuery input answer) key → key ∈ v6') ∧
                (∀ key ∈ v6', IsValidH6 (cache.cacheQuery input answer) key) := fun answer hsafe hnot =>
            ⟨v6, hv6_card, fun key ⟨hne, h, hp⟩ => by
              have hkin : key = input ∨ cacheGet cache key ≠ none := by
                by_cases s : key = input; exact Or.inl s; rw [cacheGet_cacheQuery_of_ne _ _ s] at hne; exact Or.inr hne
              have hp_old := validH6_prefix_update hsafe hkin hp
              by_cases s : key = input
              · exact (hnot ⟨h, s ▸ hp_old⟩).elim
              · rw [cacheGet_cacheQuery_of_ne _ _ s] at hne; exact hv6_cov key ⟨hne, h, hp_old⟩,
             fun key hm => by
              have hold := hv6_sub key hm
              have hne : key ≠ input := fun hEq => hold.1 (hEq ▸ hcached)
              exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact hold.1,
                validH6_mono_cacheQuery answer hcached hold.2⟩⟩
          -- Case split on which of the 3 mutually-exclusive classes `input` belongs to!
          by_cases h0 : IsValidH0Prefix cache input
          · -- Class 0 (`d = 9`, `F = 25565282`)
            have hnot5 : ¬ IsValidH5Prefix cache input := fun h => not_h5_of_h0 h0 h
            have hnot6 : ¬ IsValidH6Prefix cache input := fun h => not_h6_of_h0 h0 h
            let x512 : BitVec 512 := input
            have hnot_mem : x512 ∉ v0 := fun hm => (hv0_sub x512 hm).1 hcached
            have hnot_kp' : x512 ∉ keys_pop := hnot_kp
            let d0 : Digest := 0
            have hle_wt := weighted_valid_le_card (insert x512 keys_pop)
              (fun key hne => by
                by_cases s : key = x512; exact s ▸ Finset.mem_insert_self _ _
                rw [cacheGet_cacheQuery_of_ne cache d0 s] at hne; exact Finset.mem_insert_of_mem (hkp_cov key hne))
              (insert x512 v0) v5 v6
              (fun y hy => by
                rcases Finset.mem_insert.mp hy with rfl | hyo
                · exact ⟨by rw [cacheGet_cacheQuery_self]; simp, validH0_mono_cacheQuery d0 hcached h0⟩
                · have hne : y ≠ x512 := fun hEq => hnot_mem (hEq ▸ hyo)
                  exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact (hv0_sub y hyo).1,
                    validH0_mono_cacheQuery d0 hcached (hv0_sub y hyo).2⟩)
              (fun y hy => by
                have hold := hv5_sub y hy; have hne : y ≠ x512 := fun hEq => hold.1 (hEq ▸ hcached)
                exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact hold.1, validH5_mono_cacheQuery d0 hcached hold.2⟩)
              (fun y hy => by
                have hold := hv6_sub y hy; have hne : y ≠ x512 := fun hEq => hold.1 (hEq ▸ hcached)
                exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact hold.1, validH6_mono_cacheQuery d0 hcached hold.2⟩)
            have hc_v0 : (insert x512 v0).card = k0 + 1 := by
              rw [Finset.card_insert_of_notMem hnot_mem, hv0_card]
            have hc_kp : (insert x512 keys_pop).card = keys_pop.card + 1 :=
              Finset.card_insert_of_notMem hnot_kp'
            rw [hc_v0, hc_kp, hv5_card, hv6_card] at hle_wt
            have hwd : (9 * k0 + 5 * k5 + 6 * k6) + 9 ≤ known + budget := by omega
            have hcont : ∀ answer : Digest, ¬ FreshFastBad cache input answer →
                ¬ FreshKeyHit reduce21Key cache v0 answer →
                (prEvent ((fun result => CacheBad result.2) <$>
                  (compressionRun permutation (next answer) (cache.cacheQuery input answer)))) ≤
                ENNReal.ofReal (weightedBound ((9 * k0 + 5 * k5 + 6 * k6) + 9) (known + budget)) +
                  ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256 := by
              intro answer hsafe hnohit
              have hgood' := cache_bad_preserved hgood hsafe hv0_cov hv5_cov hv6_cov
                (fun _ => hnohit) (fun h => (hnot5 h).elim) (fun h => (hnot6 h).elim)
              have hv0' : ∃ v0' : Finset (BitVec 512), v0'.card = k0 + 1 ∧
                  (∀ key, IsValidH0 (cache.cacheQuery input answer) key → key ∈ v0') ∧
                  (∀ key ∈ v0', IsValidH0 (cache.cacheQuery input answer) key) :=
                ⟨insert x512 v0, hc_v0,
                 fun key ⟨hne, hp⟩ => by
                  by_cases s : key = x512
                  · exact s ▸ Finset.mem_insert_self _ _
                  · rw [cacheGet_cacheQuery_of_ne _ _ s] at hne
                    exact Finset.mem_insert_of_mem (hv0_cov key ⟨hne, validH0_prefix_update hsafe (Or.inr hne) hp⟩),
                 fun key hm => by
                  rcases Finset.mem_insert.mp hm with rfl | hyo
                  · exact ⟨by rw [cacheGet_cacheQuery_self]; simp, validH0_mono_cacheQuery answer hcached h0⟩
                  · have hne : key ≠ x512 := fun hEq => hnot_mem (hEq ▸ hyo)
                    exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact (hv0_sub key hyo).1,
                      validH0_mono_cacheQuery answer hcached (hv0_sub key hyo).2⟩⟩
              have hrec := ih answer (budget - 1) (known + 1) (k0 + 1) k5 k6 hW_next (tails answer)
                (cache.cacheQuery input answer) hgood' (hcov_next answer) hv0'
                (keep_v5 answer hsafe hnot5) (keep_v6 answer hsafe hnot6)
              rw [htot_eq, show 9 * (k0 + 1) + 5 * k5 + 6 * k6 = (9 * k0 + 5 * k5 + 6 * k6) + 9 by omega] at hrec
              exact hrec
            have hsplit : (prEvent ((fun result => CacheBad result.2) <$>
                (do let answer ← $ᵗ Digest
                    compressionRun permutation (next answer) (cache.cacheQuery input answer)))) ≤
                prEvent ((FreshFastBad cache input) <$> ($ᵗ Digest)) +
                (prEvent ((FreshKeyHit reduce21Key cache v0) <$> ($ᵗ Digest)) +
                  (1 - prEvent ((FreshKeyHit reduce21Key cache v0) <$> ($ᵗ Digest))) *
                    ENNReal.ofReal (weightedBound ((9 * k0 + 5 * k5 + 6 * k6) + 9) (known + budget))) +
                ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256 := by
              have hs := prEvent_uniform_split
                (fun answer : Digest => compressionRun permutation (next answer) (cache.cacheQuery input answer))
                (FreshFastBad cache input) (FreshKeyHit reduce21Key cache v0)
                (fun result => CacheBad result.2)
                (ENNReal.ofReal (weightedBound ((9 * k0 + 5 * k5 + 6 * k6) + 9) (known + budget)))
                (∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) hcont
              exact hs.trans_eq (by abel)
            have hhit : prEvent ((FreshKeyHit reduce21Key cache v0) <$> ($ᵗ Digest)) ≤
                ((k0 * 25565282 : Nat) : ENNReal) / 2 ^ 256 := by
              simpa only [hv0_card] using fresh_key_hit_bound reduce21Key 25565282 reduce21Key_fiber_card cache v0
            have hstep := ennr_weighted_step (by decide : 0 < 9) (by decide) hwd hW
              (by omega) (by decide : 25 * 25565282 ≤ 9 * 9 * 8012999) (prEvent_le_one _) hhit
            calc _ ≤ _ := hsplit
              _ = (prEvent ((FreshKeyHit reduce21Key cache v0) <$> ($ᵗ Digest)) +
                    (1 - prEvent ((FreshKeyHit reduce21Key cache v0) <$> ($ᵗ Digest))) *
                      ENNReal.ofReal (weightedBound ((9 * k0 + 5 * k5 + 6 * k6) + 9) (known + budget))) +
                  (prEvent ((FreshFastBad cache input) <$> ($ᵗ Digest)) +
                    ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) := by abel
              _ ≤ ENNReal.ofReal (weightedBound (9 * k0 + 5 * k5 + 6 * k6) (known + budget)) +
                  (((2 * known : Nat) : ENNReal) / 2 ^ 256 +
                    ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) :=
                  add_le_add hstep (add_le_add hfast le_rfl)
              _ = _ := by rw [hsum_eq]
          · by_cases h5 : IsValidH5Prefix cache input
            · -- Class 5 (`d = 5`, `F = 8012999`)
              have hnot6 : ¬ IsValidH6Prefix cache input := fun h => not_h6_of_h5 h5 h
              let x512 : BitVec 512 := input
              have hnot_mem : x512 ∉ v5 := fun hm => (hv5_sub x512 hm).1 hcached
              have hnot_kp' : x512 ∉ keys_pop := hnot_kp
              let d0 : Digest := 0
              have hle_wt := weighted_valid_le_card (insert x512 keys_pop)
                (fun key hne => by
                  by_cases s : key = x512; exact s ▸ Finset.mem_insert_self _ _
                  rw [cacheGet_cacheQuery_of_ne cache d0 s] at hne; exact Finset.mem_insert_of_mem (hkp_cov key hne))
                v0 (insert x512 v5) v6
                (fun y hy => by
                  have hold := hv0_sub y hy; have hne : y ≠ x512 := fun hEq => hold.1 (hEq ▸ hcached)
                  exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact hold.1, validH0_mono_cacheQuery d0 hcached hold.2⟩)
                (fun y hy => by
                  rcases Finset.mem_insert.mp hy with rfl | hyo
                  · exact ⟨by rw [cacheGet_cacheQuery_self]; simp, validH5_mono_cacheQuery d0 hcached h5⟩
                  · have hne : y ≠ x512 := fun hEq => hnot_mem (hEq ▸ hyo)
                    exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact (hv5_sub y hyo).1,
                      validH5_mono_cacheQuery d0 hcached (hv5_sub y hyo).2⟩)
                (fun y hy => by
                  have hold := hv6_sub y hy; have hne : y ≠ x512 := fun hEq => hold.1 (hEq ▸ hcached)
                  exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact hold.1, validH6_mono_cacheQuery d0 hcached hold.2⟩)
              have hc_v5 : (insert x512 v5).card = k5 + 1 := by
                rw [Finset.card_insert_of_notMem hnot_mem, hv5_card]
              have hc_kp : (insert x512 keys_pop).card = keys_pop.card + 1 :=
                Finset.card_insert_of_notMem hnot_kp'
              rw [hc_v5, hc_kp, hv0_card, hv6_card] at hle_wt
              have hwd : (9 * k0 + 5 * k5 + 6 * k6) + 5 ≤ known + budget := by omega
              have hcont : ∀ answer : Digest, ¬ FreshFastBad cache input answer →
                  ¬ FreshKeyHit reduce17Key cache v5 answer →
                  (prEvent ((fun result => CacheBad result.2) <$>
                    (compressionRun permutation (next answer) (cache.cacheQuery input answer)))) ≤
                  ENNReal.ofReal (weightedBound ((9 * k0 + 5 * k5 + 6 * k6) + 5) (known + budget)) +
                    ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256 := by
                intro answer hsafe hnohit
                have hgood' := cache_bad_preserved hgood hsafe hv0_cov hv5_cov hv6_cov
                  (fun h => (h0 h).elim) (fun _ => hnohit) (fun h => (hnot6 h).elim)
                have hv5' : ∃ v5' : Finset (BitVec 512), v5'.card = k5 + 1 ∧
                    (∀ key, IsValidH5 (cache.cacheQuery input answer) key → key ∈ v5') ∧
                    (∀ key ∈ v5', IsValidH5 (cache.cacheQuery input answer) key) :=
                  ⟨insert x512 v5, hc_v5,
                   fun key ⟨hne, h, hp⟩ => by
                    by_cases s : key = x512
                    · exact s ▸ Finset.mem_insert_self _ _
                    · rw [cacheGet_cacheQuery_of_ne _ _ s] at hne
                      exact Finset.mem_insert_of_mem (hv5_cov key ⟨hne, h, validH5_prefix_update hsafe (Or.inr hne) hp⟩),
                   fun key hm => by
                    rcases Finset.mem_insert.mp hm with rfl | hyo
                    · exact ⟨by rw [cacheGet_cacheQuery_self]; simp, validH5_mono_cacheQuery answer hcached h5⟩
                    · have hne : key ≠ x512 := fun hEq => hnot_mem (hEq ▸ hyo)
                      exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact (hv5_sub key hyo).1,
                        validH5_mono_cacheQuery answer hcached (hv5_sub key hyo).2⟩⟩
                have hrec := ih answer (budget - 1) (known + 1) k0 (k5 + 1) k6 hW_next (tails answer)
                  (cache.cacheQuery input answer) hgood' (hcov_next answer)
                  (keep_v0 answer hsafe h0) hv5' (keep_v6 answer hsafe hnot6)
                rw [htot_eq, show 9 * k0 + 5 * (k5 + 1) + 6 * k6 = (9 * k0 + 5 * k5 + 6 * k6) + 5 by omega] at hrec
                exact hrec
              have hsplit : (prEvent ((fun result => CacheBad result.2) <$>
                  (do let answer ← $ᵗ Digest
                      compressionRun permutation (next answer) (cache.cacheQuery input answer)))) ≤
                  prEvent ((FreshFastBad cache input) <$> ($ᵗ Digest)) +
                  (prEvent ((FreshKeyHit reduce17Key cache v5) <$> ($ᵗ Digest)) +
                    (1 - prEvent ((FreshKeyHit reduce17Key cache v5) <$> ($ᵗ Digest))) *
                      ENNReal.ofReal (weightedBound ((9 * k0 + 5 * k5 + 6 * k6) + 5) (known + budget))) +
                  ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256 := by
                have hs := prEvent_uniform_split
                  (fun answer : Digest => compressionRun permutation (next answer) (cache.cacheQuery input answer))
                  (FreshFastBad cache input) (FreshKeyHit reduce17Key cache v5)
                  (fun result => CacheBad result.2)
                  (ENNReal.ofReal (weightedBound ((9 * k0 + 5 * k5 + 6 * k6) + 5) (known + budget)))
                  (∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) hcont
                exact hs.trans_eq (by abel)
              have hhit : prEvent ((FreshKeyHit reduce17Key cache v5) <$> ($ᵗ Digest)) ≤
                  ((k5 * 8012999 : Nat) : ENNReal) / 2 ^ 256 := by
                simpa only [hv5_card] using fresh_key_hit_bound reduce17Key 8012999 reduce17Key_fiber_card cache v5
              have hstep := ennr_weighted_step (by decide : 0 < 5) (by decide) hwd hW
                (by omega) (by decide : 25 * 8012999 ≤ 5 * 5 * 8012999) (prEvent_le_one _) hhit
              calc _ ≤ _ := hsplit
                _ = (prEvent ((FreshKeyHit reduce17Key cache v5) <$> ($ᵗ Digest)) +
                      (1 - prEvent ((FreshKeyHit reduce17Key cache v5) <$> ($ᵗ Digest))) *
                        ENNReal.ofReal (weightedBound ((9 * k0 + 5 * k5 + 6 * k6) + 5) (known + budget))) +
                    (prEvent ((FreshFastBad cache input) <$> ($ᵗ Digest)) +
                      ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) := by abel
                _ ≤ ENNReal.ofReal (weightedBound (9 * k0 + 5 * k5 + 6 * k6) (known + budget)) +
                    (((2 * known : Nat) : ENNReal) / 2 ^ 256 +
                      ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) :=
                    add_le_add hstep (add_le_add hfast le_rfl)
                _ = _ := by rw [hsum_eq]
            · by_cases h6 : IsValidH6Prefix cache input
              · -- Class 6 (`d = 6`, `F = 11422786`)
                let x512 : BitVec 512 := input
                have hnot_mem : x512 ∉ v6 := fun hm => (hv6_sub x512 hm).1 hcached
                have hnot_kp' : x512 ∉ keys_pop := hnot_kp
                let d0 : Digest := 0
                have hle_wt := weighted_valid_le_card (insert x512 keys_pop)
                  (fun key hne => by
                    by_cases s : key = x512; exact s ▸ Finset.mem_insert_self _ _
                    rw [cacheGet_cacheQuery_of_ne cache d0 s] at hne; exact Finset.mem_insert_of_mem (hkp_cov key hne))
                  v0 v5 (insert x512 v6)
                  (fun y hy => by
                    have hold := hv0_sub y hy; have hne : y ≠ x512 := fun hEq => hold.1 (hEq ▸ hcached)
                    exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact hold.1, validH0_mono_cacheQuery d0 hcached hold.2⟩)
                  (fun y hy => by
                    have hold := hv5_sub y hy; have hne : y ≠ x512 := fun hEq => hold.1 (hEq ▸ hcached)
                    exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact hold.1, validH5_mono_cacheQuery d0 hcached hold.2⟩)
                  (fun y hy => by
                    rcases Finset.mem_insert.mp hy with rfl | hyo
                    · exact ⟨by rw [cacheGet_cacheQuery_self]; simp, validH6_mono_cacheQuery d0 hcached h6⟩
                    · have hne : y ≠ x512 := fun hEq => hnot_mem (hEq ▸ hyo)
                      exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact (hv6_sub y hyo).1,
                        validH6_mono_cacheQuery d0 hcached (hv6_sub y hyo).2⟩)
                have hc_v6 : (insert x512 v6).card = k6 + 1 := by
                  rw [Finset.card_insert_of_notMem hnot_mem, hv6_card]
                have hc_kp : (insert x512 keys_pop).card = keys_pop.card + 1 :=
                  Finset.card_insert_of_notMem hnot_kp'
                rw [hc_v6, hc_kp, hv0_card, hv5_card] at hle_wt
                have hwd : (9 * k0 + 5 * k5 + 6 * k6) + 6 ≤ known + budget := by omega
                have hcont : ∀ answer : Digest, ¬ FreshFastBad cache input answer →
                    ¬ FreshKeyHit reduce47Key cache v6 answer →
                    (prEvent ((fun result => CacheBad result.2) <$>
                      (compressionRun permutation (next answer) (cache.cacheQuery input answer)))) ≤
                    ENNReal.ofReal (weightedBound ((9 * k0 + 5 * k5 + 6 * k6) + 6) (known + budget)) +
                      ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256 := by
                  intro answer hsafe hnohit
                  have hgood' := cache_bad_preserved hgood hsafe hv0_cov hv5_cov hv6_cov
                    (fun h => (h0 h).elim) (fun h => (h5 h).elim) (fun _ => hnohit)
                  have hv6' : ∃ v6' : Finset (BitVec 512), v6'.card = k6 + 1 ∧
                      (∀ key, IsValidH6 (cache.cacheQuery input answer) key → key ∈ v6') ∧
                      (∀ key ∈ v6', IsValidH6 (cache.cacheQuery input answer) key) :=
                    ⟨insert x512 v6, hc_v6,
                     fun key ⟨hne, h, hp⟩ => by
                      by_cases s : key = x512
                      · exact s ▸ Finset.mem_insert_self _ _
                      · rw [cacheGet_cacheQuery_of_ne _ _ s] at hne
                        exact Finset.mem_insert_of_mem (hv6_cov key ⟨hne, h, validH6_prefix_update hsafe (Or.inr hne) hp⟩),
                     fun key hm => by
                      rcases Finset.mem_insert.mp hm with rfl | hyo
                      · exact ⟨by rw [cacheGet_cacheQuery_self]; simp, validH6_mono_cacheQuery answer hcached h6⟩
                      · have hne : key ≠ x512 := fun hEq => hnot_mem (hEq ▸ hyo)
                        exact ⟨by rw [cacheGet_cacheQuery_of_ne _ _ hne]; exact (hv6_sub key hyo).1,
                          validH6_mono_cacheQuery answer hcached (hv6_sub key hyo).2⟩⟩
                  have hrec := ih answer (budget - 1) (known + 1) k0 k5 (k6 + 1) hW_next (tails answer)
                    (cache.cacheQuery input answer) hgood' (hcov_next answer)
                    (keep_v0 answer hsafe h0) (keep_v5 answer hsafe h5) hv6'
                  rw [htot_eq, show 9 * k0 + 5 * k5 + 6 * (k6 + 1) = (9 * k0 + 5 * k5 + 6 * k6) + 6 by omega] at hrec
                  exact hrec
                have hsplit : (prEvent ((fun result => CacheBad result.2) <$>
                    (do let answer ← $ᵗ Digest
                        compressionRun permutation (next answer) (cache.cacheQuery input answer)))) ≤
                    prEvent ((FreshFastBad cache input) <$> ($ᵗ Digest)) +
                    (prEvent ((FreshKeyHit reduce47Key cache v6) <$> ($ᵗ Digest)) +
                      (1 - prEvent ((FreshKeyHit reduce47Key cache v6) <$> ($ᵗ Digest))) *
                        ENNReal.ofReal (weightedBound ((9 * k0 + 5 * k5 + 6 * k6) + 6) (known + budget))) +
                    ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256 := by
                  have hs := prEvent_uniform_split
                    (fun answer : Digest => compressionRun permutation (next answer) (cache.cacheQuery input answer))
                    (FreshFastBad cache input) (FreshKeyHit reduce47Key cache v6)
                    (fun result => CacheBad result.2)
                    (ENNReal.ofReal (weightedBound ((9 * k0 + 5 * k5 + 6 * k6) + 6) (known + budget)))
                    (∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) hcont
                  exact hs.trans_eq (by abel)
                have hhit : prEvent ((FreshKeyHit reduce47Key cache v6) <$> ($ᵗ Digest)) ≤
                    ((k6 * 11422786 : Nat) : ENNReal) / 2 ^ 256 := by
                  simpa only [hv6_card] using fresh_key_hit_bound reduce47Key 11422786 reduce47Key_fiber_card cache v6
                have hstep := ennr_weighted_step (by decide : 0 < 6) (by decide) hwd hW
                  (by omega) (by decide : 25 * 11422786 ≤ 6 * 6 * 8012999) (prEvent_le_one _) hhit
                calc _ ≤ _ := hsplit
                  _ = (prEvent ((FreshKeyHit reduce47Key cache v6) <$> ($ᵗ Digest)) +
                        (1 - prEvent ((FreshKeyHit reduce47Key cache v6) <$> ($ᵗ Digest))) *
                          ENNReal.ofReal (weightedBound ((9 * k0 + 5 * k5 + 6 * k6) + 6) (known + budget))) +
                      (prEvent ((FreshFastBad cache input) <$> ($ᵗ Digest)) +
                        ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) := by abel
                  _ ≤ ENNReal.ofReal (weightedBound (9 * k0 + 5 * k5 + 6 * k6) (known + budget)) +
                      (((2 * known : Nat) : ENNReal) / 2 ^ 256 +
                        ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) :=
                      add_le_add hstep (add_le_add hfast le_rfl)
                  _ = _ := by rw [hsum_eq]
              · -- Non-final compression query
                have hcont : ∀ answer ∈ support ($ᵗ Digest), ¬ FreshFastBad cache input answer →
                    (prEvent ((fun result => CacheBad result.2) <$>
                      (compressionRun permutation (next answer) (cache.cacheQuery input answer)))) ≤
                    ENNReal.ofReal (weightedBound (9 * k0 + 5 * k5 + 6 * k6) (known + budget)) +
                      ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256 := by
                  intro answer _ hsafe
                  have hgood' := cache_bad_preserved hgood hsafe hv0_cov hv5_cov hv6_cov
                    (fun h => (h0 h).elim) (fun h => (h5 h).elim) (fun h => (h6 h).elim)
                  simpa only [htot_eq] using ih answer (budget - 1) (known + 1) k0 k5 k6 hW_next (tails answer)
                    (cache.cacheQuery input answer) hgood' (hcov_next answer)
                    (keep_v0 answer hsafe h0) (keep_v5 answer hsafe h5) (keep_v6 answer hsafe h6)
                have hcomb := (prEvent_bind_le_prEvent_add_of_support ($ᵗ Digest)
                  (fun answer => compressionRun permutation (next answer) (cache.cacheQuery input answer))
                  (fun answer => FreshFastBad cache input answer)
                  (fun result => CacheBad result.2) hcont).trans (add_le_add hfast le_rfl)
                calc _ ≤ ((2 * known : Nat) : ENNReal) / 2 ^ 256 +
                      (ENNReal.ofReal (weightedBound (9 * k0 + 5 * k5 + 6 * k6) (known + budget)) +
                        ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) := hcomb
                  _ = ENNReal.ofReal (weightedBound (9 * k0 + 5 * k5 + 6 * k6) (known + budget)) +
                      (((2 * known : Nat) : ENNReal) / 2 ^ 256 +
                        ∑ step ∈ Finset.range (budget - 1), ((2 * (known + 1 + step) : Nat) : ENNReal) / 2 ^ 256) := by
                      rw [add_left_comm]
                  _ = _ := by rw [hsum_eq]
      · rcases permQuery with input | input
        · rw [compression_run_permute]
          exact (ih _ (budget - 1) known k0 k5 k6 hW_sub (tails _) cache hgood covered v0cov v5cov v6cov).trans
            (add_le_add hsurv_mono hsum_mono)
        · rw [compression_run_inverse]
          exact (ih _ (budget - 1) known k0 k5 k6 hW_sub (tails _) cache hgood covered v0cov v5cov v6cov).trans
            (add_le_add hsurv_mono hsum_mono)

/-- Starting from empty cache: exact 3-class weighted adaptive `CacheBad` upper bound. -/
theorem hardened_cache_bad_bound (permutation : Perm) {α : Type}
    (computation : OracleComp World α) (budget : Nat)
    (hW : budget ≤ 2 ^ 122)
    (bounded : PublicQueryBound computation budget) :
    (prEvent ((fun result => CacheBad result.2) <$> (compressionRun permutation computation ∅))) ≤
      ENNReal.ofReal (weightedBound 0 budget) +
        ((budget * (budget - 1) : Nat) : ENNReal) / 2 ^ 256 := by
  have hest := hardened_cache_bad_bound_from_cache permutation computation budget 0 0 0 0
    (by simpa using hW) bounded ∅
    (by
      rintro (⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ |
        ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩)
      · simp at h
      · rw [cacheGet_empty] at h; cases h
      · rw [cacheGet_empty] at h; cases h
      · rw [cacheGet_empty] at h; cases h)
    ⟨∅, by simp, fun _ h => (h rfl).elim⟩
    ⟨∅, by simp, fun _ h => (h.1 rfl).elim, fun _ h => by simp at h⟩
    ⟨∅, by simp, fun _ h => (h.1 rfl).elim, fun _ h => by simp at h⟩
    ⟨∅, by simp, fun _ h => (h.1 rfl).elim, fun _ h => by simp at h⟩
  simp only [Nat.zero_add, Nat.mul_zero] at hest
  refine hest.trans_eq ?_
  congr 1
  have hsum : (∑ step ∈ Finset.range budget, ((2 * step : Nat) : ENNReal) / 2 ^ 256) =
      2 * ∑ step ∈ Finset.range budget, (step : ENNReal) / 2 ^ 256 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro step _
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
  rw [hsum]
  have hgauss : (∑ step ∈ Finset.range budget, (step : ENNReal) / 2 ^ 256) =
      ((budget * (budget - 1) : Nat) : ENNReal) / (2 * 2 ^ 256) := by
    simpa only [div_eq_mul_inv] using ENNReal.gauss_sum_inv_eq budget ((2 : ENNReal) ^ 256)
  rw [hgauss, ← mul_div_assoc]
  exact ENNReal.mul_div_mul_left _ _ (by norm_num) (by finiteness)

/-! ### 5-Interval Convex Tangent Proof of the Combined Binding Target (`≤ q / 2^120`) -/

private theorem exp_64th_lt : Real.exp (1 / 64 : ℝ) < (10157477086 : ℝ) / 10000000000 := by
  by_contra h
  push Not at h
  have h4 : ((10157477086 : ℝ) / 10000000000) ^ 64 ≤ (Real.exp (1 / 64 : ℝ)) ^ 64 :=
    pow_le_pow_left₀ (by norm_num) h 64
  have hexp : (Real.exp (1 / 64 : ℝ)) ^ 64 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp] at h4
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hc : (2.7182818286 : ℝ) < ((10157477086 : ℝ) / 10000000000) ^ 64 := by norm_num
  linarith

private theorem exp_neg_64th_ge (k : Nat) :
    ((10000000000 : ℝ) / 10157477086) ^ k ≤ Real.exp (-((k : ℝ) / 64)) := by
  have h1 : (Real.exp (1 / 64 : ℝ)) ^ k ≤ ((10157477086 : ℝ) / 10000000000) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_64th_lt.le k
  have hexp : (Real.exp (1 / 64 : ℝ)) ^ k = Real.exp ((k : ℝ) / 64) := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hexp] at h1
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (Real.exp_pos _) h1
  have hrat : (((10157477086 : ℝ) / 10000000000) ^ k)⁻¹ = ((10000000000 : ℝ) / 10157477086) ^ k := by
    rw [← inv_pow, inv_div]
  exact hrat ▸ hinv

private theorem one_sub_exp_le_tangent (k : Nat) (e u : ℝ)
    (he : e ≤ ((10000000000 : ℝ) / 10157477086) ^ k) (hu : 1 + (k : ℝ) / 64 - u ≥ 0) :
    1 - Real.exp (-u) ≤ 1 - e * (1 + (k : ℝ) / 64 - u) := by
  have htan : Real.exp (-((k : ℝ) / 64)) * (1 + (k : ℝ) / 64 - u) ≤ Real.exp (-u) := by
    have h1 := Real.add_one_le_exp ((k : ℝ) / 64 - u)
    have h2 : Real.exp (-((k : ℝ) / 64)) * Real.exp ((k : ℝ) / 64 - u) = Real.exp (-u) := by
      rw [← Real.exp_add]; ring_nf
    calc Real.exp (-((k : ℝ) / 64)) * (1 + (k : ℝ) / 64 - u)
        = Real.exp (-((k : ℝ) / 64)) * (((k : ℝ) / 64 - u) + 1) := by ring
      _ ≤ Real.exp (-((k : ℝ) / 64)) * Real.exp ((k : ℝ) / 64 - u) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-u) := h2
  have hc : e * (1 + (k : ℝ) / 64 - u) ≤
      Real.exp (-((k : ℝ) / 64)) * (1 + (k : ℝ) / 64 - u) :=
    mul_le_mul_of_nonneg_right (he.trans (exp_neg_64th_ge k)) hu
  linarith

theorem core_exp_le_id {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - Real.exp (-(1223 / 500 * x ^ 2)) + (1 / 500) * x ^ 2 ≤ x := by
  by_cases h1 : x ≤ 51 / 125
  · have hlin : 1 - Real.exp (-(1223 / 500 * x ^ 2)) ≤ 1223 / 500 * x ^ 2 := by
      linarith [Real.add_one_le_exp (-(1223 / 500 * x ^ 2))]
    nlinarith
  · push Not at h1
    by_cases h2 : x ≤ 167 / 250
    · have ht := one_sub_exp_le_tangent 62 (1897785939 / 5000000000) (1223 / 500 * x ^ 2)
        (by norm_num) (by norm_num; nlinarith)
      have hquad : 0 ≤ (x - 51 / 125) * (167 / 250 - x) := mul_nonneg (by linarith) (by linarith)
      norm_num at ht; nlinarith
    · push Not at h2
      by_cases h3 : x ≤ 18 / 25
      · have ht := one_sub_exp_le_tangent 78 (59119887 / 200000000) (1223 / 500 * x ^ 2)
          (by norm_num) (by norm_num; nlinarith)
        have hquad : 0 ≤ (x - 167 / 250) * (18 / 25 - x) := mul_nonneg (by linarith) (by linarith)
        norm_num at ht; nlinarith
      · push Not at h3
        by_cases h4 : x ≤ 199 / 250
        · have ht := one_sub_exp_le_tangent 84 (672865871 / 2500000000) (1223 / 500 * x ^ 2)
            (by norm_num) (by norm_num; nlinarith)
          have hquad : 0 ≤ (x - 18 / 25) * (199 / 250 - x) := mul_nonneg (by linarith) (by linarith)
          norm_num at ht; nlinarith
        · push Not at h4
          have ht := one_sub_exp_le_tangent 99 (1064561429 / 5000000000) (1223 / 500 * x ^ 2)
            (by norm_num) (by norm_num; nlinarith)
          have hquad : 0 ≤ (x - 199 / 250) * (1 - x) := mul_nonneg (by linarith) (by linarith)
          norm_num at ht; nlinarith

/-- Complete numeric binding inequality combining `CacheBad` (3-class weighted hardened + 256-bit)
and `PermBad` (`≤ 4 * Q^2 / 2^256`) for EVERY `1 ≤ q ≤ 2^120` with replay overhead `R = 2^32`. -/
theorem binding_analytic_bound (q : Nat) (hq1 : 1 ≤ q) (hqmax : q ≤ 2 ^ BINDING_SECURITY_BITS) :
    ENNReal.ofReal (weightedBound 0 (q + 2 ^ 32)) +
        (((q + 2 ^ 32) * (q + 2 ^ 32 - 1) : Nat) : ENNReal) / 2 ^ 256 +
        ((4 * ((q + 2 ^ 32) * (q + 2 ^ 32)) : Nat) : ENNReal) / 2 ^ 256 ≤
      (q : ENNReal) / 2 ^ BINDING_SECURITY_BITS := by
  set Q : Nat := q + 2 ^ 32
  have hQ_le : Q ≤ 2 ^ 120 + 2 ^ 32 := by change q ≤ 2 ^ 120 at hqmax; omega
  have hQ_real : (Q : ℝ) = (q : ℝ) + (2 : ℝ) ^ 32 := by exact_mod_cast rfl
  have hwb_eq : weightedBound 0 Q =
      1 - Real.exp (-((1000001 : ℝ) / 1000000 * ((Q : ℝ) ^ 2 / 50 * pMaxReal))) := by
    unfold weightedBound
    simp only [Nat.zero_le, ↓reduceIte, Nat.mul_zero, Nat.sub_zero, Nat.cast_mul, sq]
  have hreal : weightedBound 0 Q +
      ((Q * (Q - 1) : Nat) : ℝ) / (2 : ℝ) ^ 256 +
      ((4 * (Q * Q) : Nat) : ℝ) / (2 : ℝ) ^ 256 ≤ (q : ℝ) / (2 : ℝ) ^ 120 := by
    have hqsq : ((Q * Q : Nat) : ℝ) = (Q : ℝ) ^ 2 := by rw [Nat.cast_mul]; ring
    have hQQ : ((Q * (Q - 1) : Nat) : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have : Q * (Q - 1) ≤ Q * Q := Nat.mul_le_mul_left Q (Nat.sub_le Q 1)
      have hcast : ((Q * (Q - 1) : Nat) : ℝ) ≤ ((Q * Q : Nat) : ℝ) := Nat.cast_le.mpr this
      rwa [hqsq] at hcast
    have hquad_sum : ((Q * (Q - 1) : Nat) : ℝ) / (2 : ℝ) ^ 256 +
        ((4 * (Q * Q) : Nat) : ℝ) / (2 : ℝ) ^ 256 ≤ 5 * (Q : ℝ) ^ 2 / (2 : ℝ) ^ 256 := by
      have h4 : ((4 * (Q * Q) : Nat) : ℝ) = 4 * (Q : ℝ) ^ 2 := by rw [Nat.cast_mul, Nat.cast_ofNat, hqsq]
      rw [h4, ← add_div]
      gcongr; linarith
    by_cases hsmall : q < 2 ^ 50
    · have hlin : weightedBound 0 Q ≤ (1000001 : ℝ) / 1000000 * ((Q : ℝ) ^ 2 / 50 * pMaxReal) := by
        rw [hwb_eq]; linarith [Real.add_one_le_exp (-((1000001 : ℝ) / 1000000 * ((Q : ℝ) ^ 2 / 50 * pMaxReal)))]
      have hQ51 : Q ≤ 2 ^ 51 := by omega
      have hQr : (Q : ℝ) ≤ (2 : ℝ) ^ 51 := by exact_mod_cast hQ51
      have hQr2 : (Q : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 51) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQr 2
      have hqr1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      unfold pMaxReal at hlin
      have hterm1 : (1000001 : ℝ) / 1000000 * ((Q : ℝ) ^ 2 / 50 * (8012999 / (2 : ℝ) ^ 256)) ≤
          (1000001 : ℝ) / 1000000 * (((2 : ℝ) ^ 51) ^ 2 / 50 * (8012999 / (2 : ℝ) ^ 256)) := by gcongr
      have hterm2 : 5 * (Q : ℝ) ^ 2 / (2 : ℝ) ^ 256 ≤ 5 * ((2 : ℝ) ^ 51) ^ 2 / (2 : ℝ) ^ 256 := by gcongr
      have hnum : (1000001 : ℝ) / 1000000 * (((2 : ℝ) ^ 51) ^ 2 / 50 * (8012999 / (2 : ℝ) ^ 256)) +
          5 * ((2 : ℝ) ^ 51) ^ 2 / (2 : ℝ) ^ 256 ≤ 1 / (2 : ℝ) ^ 120 := by norm_num
      have hq_div : (1 : ℝ) / (2 : ℝ) ^ 120 ≤ (q : ℝ) / (2 : ℝ) ^ 120 := by gcongr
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
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_ratio 2
        simpa [mul_pow] using h1
      have hq_eq : (q : ℝ) ^ 2 = x ^ 2 * ((2 : ℝ) ^ 120) ^ 2 := by unfold x; field_simp
      have hu_le : (1000001 : ℝ) / 1000000 * ((Q : ℝ) ^ 2 / 50 * pMaxReal) ≤ 1223 / 500 * x ^ 2 := by
        unfold pMaxReal
        have h1 : (1000001 : ℝ) / 1000000 * ((Q : ℝ) ^ 2 / 50 * (8012999 / (2 : ℝ) ^ 256)) ≤
            ((1000001 : ℝ) / 1000000 * (((1 + 1 / (2 : ℝ) ^ 18) ^ 2 * ((2 : ℝ) ^ 120) ^ 2) / 50 *
              (8012999 / (2 : ℝ) ^ 256))) * x ^ 2 := by
          have hr : (1000001 : ℝ) / 1000000 * ((((1 + 1 / (2 : ℝ) ^ 18) ^ 2 * (x ^ 2 * ((2 : ℝ) ^ 120) ^ 2)) / 50) *
              (8012999 / (2 : ℝ) ^ 256)) =
              ((1000001 : ℝ) / 1000000 * (((1 + 1 / (2 : ℝ) ^ 18) ^ 2 * ((2 : ℝ) ^ 120) ^ 2) / 50 *
                (8012999 / (2 : ℝ) ^ 256))) * x ^ 2 := by ring
          rw [← hr, ← hq_eq]; gcongr
        have hc : (1000001 : ℝ) / 1000000 * (((1 + 1 / (2 : ℝ) ^ 18) ^ 2 * ((2 : ℝ) ^ 120) ^ 2) / 50 *
            (8012999 / (2 : ℝ) ^ 256)) ≤ 1223 / 500 := by norm_num
        exact h1.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg x))
      have hfast_le : 5 * (Q : ℝ) ^ 2 / (2 : ℝ) ^ 256 ≤ (1 / 500) * x ^ 2 := by
        have h1 : 5 * (Q : ℝ) ^ 2 / (2 : ℝ) ^ 256 ≤
            (5 * (1 + 1 / (2 : ℝ) ^ 18) ^ 2 * ((2 : ℝ) ^ 120) ^ 2 / (2 : ℝ) ^ 256) * x ^ 2 := by
          have hr : 5 * ((1 + 1 / (2 : ℝ) ^ 18) ^ 2 * (x ^ 2 * ((2 : ℝ) ^ 120) ^ 2)) / (2 : ℝ) ^ 256 =
              (5 * (1 + 1 / (2 : ℝ) ^ 18) ^ 2 * ((2 : ℝ) ^ 120) ^ 2 / (2 : ℝ) ^ 256) * x ^ 2 := by ring
          rw [← hr, ← hq_eq]; gcongr
        have hc : 5 * (1 + 1 / (2 : ℝ) ^ 18) ^ 2 * ((2 : ℝ) ^ 120) ^ 2 / (2 : ℝ) ^ 256 ≤ 1 / 500 := by norm_num
        exact h1.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg x))
      have hexp_mono : weightedBound 0 Q ≤ 1 - Real.exp (-(1223 / 500 * x ^ 2)) := by
        rw [hwb_eq]
        have := Real.exp_le_exp.mpr (neg_le_neg hu_le)
        linarith
      linarith [core_exp_le_id hx0 hx1]
  have hcast1 : ENNReal.ofReal (((Q * (Q - 1) : Nat) : ℝ) / (2 : ℝ) ^ 256) =
      ((Q * (Q - 1) : Nat) : ENNReal) / 2 ^ 256 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hcast2 : ENNReal.ofReal (((4 * (Q * Q) : Nat) : ℝ) / (2 : ℝ) ^ 256) =
      ((4 * (Q * Q) : Nat) : ENNReal) / 2 ^ 256 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hcast_rhs : ENNReal.ofReal ((q : ℝ) / (2 : ℝ) ^ 120) = (q : ENNReal) / 2 ^ BINDING_SECURITY_BITS := by
    unfold BINDING_SECURITY_BITS
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [← hcast1, ← hcast2, ← hcast_rhs,
      ← ENNReal.ofReal_add (weightedBound_nonneg 0 Q) (by positivity),
      ← ENNReal.ofReal_add (add_nonneg (weightedBound_nonneg 0 Q) (by positivity)) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

end CommitGolfCandidate
