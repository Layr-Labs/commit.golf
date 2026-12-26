import Mathlib.Tactic
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.BigOperators

/-! Y-gate: bit fields of the Y leaf and their fiber sizes.

Byte `i` of an oracle word is bits `[8i, 8i+8)` (the contract's little-endian buffers).

* compression output `y` (32 bytes): `ffOf y` = bytes [0,8) (feed-forward word),
  `fOf y` = bytes [8,31) (184 bits written into the window), `low248 y` = bytes [0,31).
  The r-side word enters the window as `low248 r` (its g-field).
* window `w` (200 bytes, the permutation input): `wF w` = bytes [0,23) (f-field),
  `wG w` = bytes [24,55) (g-field), `wMid w` = bytes [72,200) (raw middle of the value).
* permutation output `z`: `out240 z` = bytes [0,30); `mid176 z` = bytes [8,30).
* digest: `masked z y = out240 z xor (ffOf y ‖ 0)`. -/

namespace CommitGolfCandidate.YGate
set_option exponentiation.threshold 2100

def low248 (y : BitVec 256) : BitVec 248 := y.extractLsb' 0 248
def ffOf (y : BitVec 256) : BitVec 64 := y.extractLsb' 0 64
def fOf (y : BitVec 256) : BitVec 184 := y.extractLsb' 64 184
def wF (w : BitVec 1600) : BitVec 184 := w.extractLsb' 0 184
def wG (w : BitVec 1600) : BitVec 248 := w.extractLsb' 192 248
def wMid (w : BitVec 1600) : BitVec 1024 := w.extractLsb' 576 1024
def out240 (z : BitVec 1600) : BitVec 240 := z.extractLsb' 0 240
def mid176 (z : BitVec 1600) : BitVec 176 := z.extractLsb' 64 176
def masked (z : BitVec 1600) (y : BitVec 256) : BitVec 240 := out240 z ^^^ (ffOf y).setWidth 240

theorem card_bitvec (n : Nat) : Fintype.card (BitVec n) = 2^n := by
  rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]

/-- A contiguous field of `len` bits leaves `n - len` free bits. -/
theorem fiber_card {n : Nat} (start len : Nat) (h : start + len ≤ n) (v : BitVec len) :
    (Finset.univ.filter fun x : BitVec n => x.extractLsb' start len = v).card ≤ 2^(n-len) := by
  classical
  let g : BitVec n → BitVec ((n-start-len) + start) :=
    fun x => (x.extractLsb' (start+len) (n-start-len)) ++ (x.extractLsb' 0 start)
  have inj : Set.InjOn g (Finset.univ.filter fun x : BitVec n => x.extractLsb' start len = v) := by
    intro x hx y hy hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h1 : i < start
    · have e := congrArg (fun t => t.getLsbD i) hg
      simp only [g, BitVec.getLsbD_append, h1, ite_true, BitVec.getLsbD_extractLsb',
        decide_true, Bool.true_and, Nat.zero_add] at e
      exact e
    · by_cases h2 : i < start + len
      · have e := congrArg (fun t => t.getLsbD (i - start)) (hx.trans hy.symm)
        have l : i - start < len := by omega
        have s : start + (i - start) = i := by omega
        simp only [BitVec.getLsbD_extractLsb', l, decide_true, Bool.true_and, s] at e
        exact e
      · have e := congrArg (fun t => t.getLsbD (start + (i - start - len))) hg
        have l1 : ¬ start + (i - start - len) < start := by omega
        have l2 : start + (i - start - len) - start < n - start - len := by omega
        have s1 : start + (i - start - len) - start = i - start - len := by omega
        have s2 : start + len + (i - start - len) = i := by omega
        simp only [g, BitVec.getLsbD_append, l1, ite_false, BitVec.getLsbD_extractLsb', s1] at e
        have l3 : i - start - len < n - start - len := by omega
        simp only [l3, decide_true, Bool.true_and, s2] at e
        exact e
  have card := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) inj
  rw [Finset.card_univ, card_bitvec] at card
  have e : n - start - len + start = n - len := by omega
  rw [e] at card
  exact card

/-- Union of fibers over a finite set of field values. -/
theorem fibers_card {n len : Nat} (field : BitVec n → BitVec len) (k : Nat)
    (fiber : ∀ v, (Finset.univ.filter fun x => field x = v).card ≤ k)
    {ι : Type} (I : Finset ι) (target : ι → BitVec len) :
    (Finset.univ.filter fun x => ∃ i ∈ I, field x = target i).card ≤ I.card * k := by
  classical
  have sub : (Finset.univ.filter fun x => ∃ i ∈ I, field x = target i) ⊆
      I.biUnion (fun i => Finset.univ.filter fun x => field x = target i) := by
    intro x hx
    obtain ⟨i, hi, e⟩ := (Finset.mem_filter.1 hx).2
    exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ i ∈ I, (Finset.univ.filter fun x => field x = target i).card
      ≤ ∑ _i ∈ I, k := Finset.sum_le_sum fun i _ => fiber _
    _ = I.card * k := by rw [Finset.sum_const, smul_eq_mul]

theorem low248_fiber (v : BitVec 248) :
    (Finset.univ.filter fun y : BitVec 256 => low248 y = v).card ≤ 2^8 :=
  fiber_card 0 248 (by norm_num) v

theorem fOf_fiber (v : BitVec 184) :
    (Finset.univ.filter fun y : BitVec 256 => fOf y = v).card ≤ 2^72 :=
  fiber_card 64 184 (by norm_num) v

theorem wG_fiber (v : BitVec 248) :
    (Finset.univ.filter fun w : BitVec 1600 => wG w = v).card ≤ 2^1352 :=
  fiber_card 192 248 (by norm_num) v

theorem out240_fiber (v : BitVec 240) :
    (Finset.univ.filter fun z : BitVec 1600 => out240 z = v).card ≤ 2^1360 :=
  fiber_card 0 240 (by norm_num) v

theorem mid176_fiber (v : BitVec 176) :
    (Finset.univ.filter fun z : BitVec 1600 => mid176 z = v).card ≤ 2^1424 :=
  fiber_card 64 176 (by norm_num) v

/-- `fOf` and `ffOf` together determine `low248`. -/
theorem low248_of_fields {y y' : BitVec 256} (hf : fOf y = fOf y') (hff : ffOf y = ffOf y') :
    low248 y = low248 y' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [low248, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h : i < 64
  · have e := congrArg (fun t => t.getLsbD i) hff
    simpa [ffOf, h] using e
  · have e := congrArg (fun t => t.getLsbD (i - 64)) hf
    have l : i - 64 < 184 := by omega
    have s : 64 + (i - 64) = i := by omega
    simpa [fOf, l, s] using e

/-- Equal low 248 bits give equal f-fields. -/
theorem fOf_of_low248 {y y' : BitVec 256} (h : low248 y = low248 y') : fOf y = fOf y' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrArg (fun t => t.getLsbD (64 + i)) h
  have l : 64 + i < 248 := by omega
  simpa [low248, fOf, l, hi] using e

/-- Equal low 248 bits give equal feed-forward words. -/
theorem ffOf_of_low248 {y y' : BitVec 256} (h : low248 y = low248 y') : ffOf y = ffOf y' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrArg (fun t => t.getLsbD i) h
  have l : i < 248 := by omega
  simpa [low248, ffOf, l, hi] using e

/-- The masks only touch bits [0,64): a masked equality fixes bits [64,240). -/
theorem masked_mid {z z' : BitVec 1600} {y y' : BitVec 256}
    (h : masked z y = masked z' y') : mid176 z = mid176 z' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrArg (fun t => t.getLsbD (64 + i)) h
  have l : 64 + i < 240 := by omega
  have l2 : ¬ 64 + i < 64 := by omega
  simpa [masked, out240, ffOf, mid176, l, l2, hi] using e

/-- With one common mask the outputs agree on all 240 bits. -/
theorem masked_same {z z' : BitVec 1600} {y : BitVec 256}
    (h : masked z y = masked z' y) : out240 z = out240 z' := by
  have e := congrArg (fun t => t ^^^ (ffOf y).setWidth 240) h
  simpa [masked, BitVec.xor_assoc] using e

/-- A masked equality fixes the feed-forward word of one side from the other side. -/
theorem masked_ff {z z' : BitVec 1600} {y y' : BitVec 256}
    (h : masked z y = masked z' y') :
    ffOf y = (out240 z).extractLsb' 0 64 ^^^ (out240 z').extractLsb' 0 64 ^^^ ffOf y' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrArg (fun t => t.getLsbD i) h
  have l : i < 240 := by omega
  simp only [masked, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, l, hi, decide_true,
    Bool.true_and, out240, ffOf, BitVec.getLsbD_extractLsb', Nat.zero_add] at e ⊢
  revert e
  cases z.getLsbD i <;> cases z'.getLsbD i <;> cases y.getLsbD i <;> cases y'.getLsbD i <;> decide

/-- Solving a masked equality for the new compression answer: with its f-field fixed,
its low 248 bits are fixed. -/
theorem masked_low248 {z z' : BitVec 1600} {y₁ y₂ y' : BitVec 256}
    (h₁ : masked z y₁ = masked z' y') (h₂ : masked z y₂ = masked z' y')
    (hf : fOf y₁ = fOf y₂) : low248 y₁ = low248 y₂ :=
  low248_of_fields hf ((masked_ff h₁).trans (masked_ff h₂).symm)

/-- The set of answers solving one masked equation with a fixed f-field has at most 2^8
elements. -/
theorem masked_solutions_card (z z' : BitVec 1600) (y' : BitVec 256) (v : BitVec 184) :
    (Finset.univ.filter fun y : BitVec 256 => fOf y = v ∧ masked z y = masked z' y').card ≤ 2^8 := by
  classical
  by_cases ne : (Finset.univ.filter fun y : BitVec 256 => fOf y = v ∧ masked z y = masked z' y').Nonempty
  · obtain ⟨y₀, h₀⟩ := ne
    have h₀' := (Finset.mem_filter.1 h₀).2
    refine (Finset.card_le_card ?_).trans (low248_fiber (low248 y₀))
    intro y hy
    have hy' := (Finset.mem_filter.1 hy).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      masked_low248 hy'.2 h₀'.2 (hy'.1.trans h₀'.1.symm)⟩
  · rw [Finset.not_nonempty_iff_eq_empty.1 ne]
    simp

end CommitGolfCandidate.YGate
