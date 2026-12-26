import CommitGolfCandidate.YGateFields
import CommitGolfCandidate.ReconstructedBindingOracle
import CommitGolfCandidate.JointOracle241Recorded

/-! Y-gate: joint leaf predicates on 0xplemonade's joint lazy state
(`JointOracle241.State`: compression cache + permutation trace).

* `G2`: no two cached compression answers (distinct keys) agree on their low 248 bits.
* `G3`: no inverse-created trace entry has its window g-field in `low248 (answers)`.
* `G5`: no two distinct forward-created entries give equal masked digests for f-matching
  answers, and none with equal f-field and equal 240-bit output.
* `Esc1`: three cached keys whose answers share the 184-bit f-field.
* `Esc2 B`: more than `B` ordered u-pairs (forward entries whose outputs agree on bits
  [64,240)). -/

namespace CommitGolfCandidate.YGate
open CommitGolf OracleComp OracleSpec CommitGolfCandidate.JointOracle241
open CommitGolfCandidate.Permutation CommitGolfCandidate.Reconstruction.Binding

noncomputable section

/-- Compression answers stored in the cache. -/
def ans (s : State) : Finset (BitVec 256) := s.keys.biUnion fun x => (s.cache x).toFinset

theorem mem_ans {s : State} {y : BitVec 256} : y ∈ ans s ↔ ∃ x, s.cache x = some y := by
  unfold ans
  constructor
  · intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.1 h
    exact ⟨x, Option.mem_toFinset.1 hx⟩
  · rintro ⟨x, hx⟩
    refine Finset.mem_biUnion.2 ⟨x, s.covers x (by intro h; rw [hx] at h; cases h), Option.mem_toFinset.2 hx⟩

theorem ans_card (s : State) : (ans s).card ≤ s.keys.card := by
  unfold ans
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ x ∈ s.keys, ((s.cache x).toFinset).card ≤ ∑ _x ∈ s.keys, 1 :=
        Finset.sum_le_sum fun x _ => by cases s.cache x <;> simp
    _ = s.keys.card := by simp

/-- The f-matching answers of a window. -/
def M (s : State) (w : BitVec 1600) : Finset (BitVec 256) := (ans s).filter fun y => fOf y = wF w

theorem mem_M {s : State} {w : BitVec 1600} {y : BitVec 256} :
    y ∈ M s w ↔ y ∈ ans s ∧ fOf y = wF w := Finset.mem_filter

/-- Number of cached keys whose answer has f-field `v`. -/
def nv (s : State) (v : BitVec 184) : Nat :=
  (s.keys.filter fun x => (s.cache x).map fOf = some v).card

theorem M_card (s : State) (w : BitVec 1600) : (M s w).card ≤ nv s (wF w) := by
  have sub : M s w ⊆ (s.keys.filter fun x => (s.cache x).map fOf = some (wF w)).image
      (fun x => (s.cache x).getD 0) := by
    intro y hy
    obtain ⟨hy, hf⟩ := mem_M.1 hy
    obtain ⟨x, hx⟩ := mem_ans.1 hy
    refine Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨s.covers x (by intro h; rw [hx] at h; cases h), ?_⟩, ?_⟩
    · rw [hx]; simp [hf]
    · rw [hx]; rfl
  exact (Finset.card_le_card sub).trans Finset.card_image_le

def Esc1 (s : State) : Prop := ∃ v, 3 ≤ nv s v

theorem M_le_two {s : State} (no : ¬ Esc1 s) (w : BitVec 1600) : (M s w).card ≤ 2 := by
  have := M_card s w
  have : ¬ 3 ≤ nv s (wF w) := fun h => no ⟨_, h⟩
  omega

/-- Ordered pairs of distinct forward-created entries whose outputs agree on bits [64,240). -/
def UPairs (s : State) : Finset (Entry PermState × Entry PermState) :=
  (s.trace.toFinset ×ˢ s.trace.toFinset).filter fun p =>
    p.1.dir = Dir.fwd ∧ p.2.dir = Dir.fwd ∧ p.1 ≠ p.2 ∧ mid176 p.1.out = mid176 p.2.out

def U (s : State) : Nat := (UPairs s).card

def Esc2 (B : Nat) (s : State) : Prop := B < U s

def Esc (B : Nat) (s : State) : Prop := Esc1 s ∨ Esc2 B s

def G2 (s : State) : Prop :=
  ∀ x x' (y y' : BitVec 256), s.cache x = some y → s.cache x' = some y' → x ≠ x' →
    low248 y ≠ low248 y'

def G3 (s : State) : Prop :=
  ∀ e ∈ s.trace, e.dir = Dir.inv → ∀ y ∈ ans s, low248 y ≠ wG e.inp

def G5 (s : State) : Prop :=
  ∀ e ∈ s.trace, ∀ e' ∈ s.trace, e.dir = Dir.fwd → e'.dir = Dir.fwd → e ≠ e' →
    (∀ y ∈ M s e.inp, ∀ y' ∈ M s e'.inp, masked e.out y ≠ masked e'.out y') ∧
    (wF e.inp = wF e'.inp → out240 e.out ≠ out240 e'.out)

/-- The Y invariant: the tree part of the base certificate (`DistinctAnswers`, no paid
endpoint collision) plus the three joint leaf predicates. -/
def GoodY (s : State) : Prop :=
  DistinctAnswers (table s) ∧ ¬ EndpointCollision (table s) ∧ G2 s ∧ G3 s ∧ G5 s

/-! ### Effect of the state operations -/

theorem store_cache_self (s : State) (k : BitVec 512) (y : BitVec 256) :
    (s.store k y).cache k = some y := QueryCache.cacheQuery_self _ _ _

theorem store_cache_ne (s : State) {k x : BitVec 512} (y : BitVec 256) (h : x ≠ k) :
    (s.store k y).cache x = s.cache x := QueryCache.cacheQuery_of_ne _ _ h

theorem store_trace (s : State) (k : BitVec 512) (y : BitVec 256) :
    (s.store k y).trace = s.trace := rfl

theorem store_count (s : State) (k : BitVec 512) (y : BitVec 256) :
    (s.store k y).count = s.count + 1 := rfl

theorem mem_ans_store {s : State} {k : BitVec 512} {y y₁ : BitVec 256}
    (fresh : s.cache k = none) : y₁ ∈ ans (s.store k y) ↔ y₁ = y ∨ y₁ ∈ ans s := by
  rw [mem_ans, mem_ans]
  constructor
  · rintro ⟨x, hx⟩
    by_cases e : x = k
    · subst e
      rw [store_cache_self s x y] at hx
      exact Or.inl (Option.some.inj hx).symm
    · rw [store_cache_ne s y e] at hx
      exact Or.inr ⟨x, hx⟩
  · rintro (rfl | ⟨x, hx⟩)
    · exact ⟨k, store_cache_self s k _⟩
    · have e : x ≠ k := by rintro rfl; rw [fresh] at hx; cases hx
      exact ⟨x, by rw [store_cache_ne s y e]; exact hx⟩

theorem mem_M_store {s : State} {k : BitVec 512} {y y₁ : BitVec 256} {w : BitVec 1600}
    (fresh : s.cache k = none) :
    y₁ ∈ M (s.store k y) w ↔ (y₁ = y ∧ fOf y = wF w) ∨ y₁ ∈ M s w := by
  rw [mem_M, mem_M, mem_ans_store fresh]
  constructor
  · rintro ⟨rfl | h, f⟩
    · exact Or.inl ⟨rfl, f⟩
    · exact Or.inr ⟨h, f⟩
  · rintro (⟨rfl, f⟩ | ⟨h, f⟩)
    · exact ⟨Or.inl rfl, f⟩
    · exact ⟨Or.inr h, f⟩

theorem forward_cache (s : State) (x y : PermState) (h : y ∈ s.trace.fwdAns x) :
    (s.forward x y h).cache = s.cache := rfl

theorem inverse_cache (s : State) (x y : PermState) (h : x ∈ s.trace.invAns y) :
    (s.inverse x y h).cache = s.cache := rfl

theorem ans_forward (s : State) (x y : PermState) (h : y ∈ s.trace.fwdAns x) :
    ans (s.forward x y h) = ans s := rfl

theorem ans_inverse (s : State) (x y : PermState) (h : x ∈ s.trace.invAns y) :
    ans (s.inverse x y h) = ans s := rfl

theorem M_forward (s : State) (x y : PermState) (h : y ∈ s.trace.fwdAns x) :
    M (s.forward x y h) = M s := rfl

theorem M_inverse (s : State) (x y : PermState) (h : x ∈ s.trace.invAns y) :
    M (s.inverse x y h) = M s := rfl

/-! ### Monotonicity of the escape events along any reachable step -/

theorem nv_mono {s t : State} (grow : Extends s t) (v : BitVec 184) : nv s v ≤ nv t v := by
  unfold nv
  apply Finset.card_le_card
  intro x hx
  obtain ⟨_, hv⟩ := Finset.mem_filter.1 hx
  cases hc : s.cache x with
  | none => rw [hc] at hv; cases hv
  | some y =>
    have ht := grow.1 x y hc
    refine Finset.mem_filter.2 ⟨t.covers x (by intro h; rw [ht] at h; cases h), ?_⟩
    rw [ht]; rw [hc] at hv; exact hv

theorem U_mono {s t : State} (grow : Extends s t) : U s ≤ U t := by
  unfold U UPairs
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm, hc⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hm
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hc⟩
  · exact List.mem_toFinset.2 (grow.2.subset (List.mem_toFinset.1 h1))
  · exact List.mem_toFinset.2 (grow.2.subset (List.mem_toFinset.1 h2))

theorem esc_mono {B : Nat} {s t : State} (grow : Extends s t) (h : Esc B s) : Esc B t := by
  rcases h with ⟨v, hv⟩ | h
  · exact Or.inl ⟨v, hv.trans (nv_mono grow v)⟩
  · exact Or.inr (lt_of_lt_of_le h (U_mono grow))

end

end CommitGolfCandidate.YGate
