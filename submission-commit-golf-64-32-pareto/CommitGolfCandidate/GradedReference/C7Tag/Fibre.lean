import CommitGolfCandidate.GradedReference.C7Tag.Formats
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Data.FinEnum
/-! C7 retagged copy of `GradedParent.C2LCore.Fibre` (C3, verbatim except: module and namespace
renamed under `C2.T.T`/`C3G.T.T`, and in `Formats` the tag constants set to the ones the frozen C4
images write: first tag `h.val + 10`, continuation tag `h.val + 266` for parent height `h.val + 9`). -/

/-! C2-L standalone `Fibre`: uniform 256-bit replies and projected-target counting.
C3 (O0): the C2-L local `bitvecFintype` instance is removed; the pinned Mathlib instance
(`FinEnum (BitVec n)` with the priority-100 `FinEnum → Fintype` instance), which is also the one
VCVio's `SampleableType (BitVec n)` uses, is used instead. `card_bitvec` is unchanged and holds for
every `Fintype (BitVec n)` instance (`Fintype.card` depends only on the type, by `Subsingleton`). -/
namespace GradedParent.C2.T
open Finset

theorem card_bitvec (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  rw [Fintype.card_congr
    ({ toFun := BitVec.toFin, invFun := BitVec.ofFin, left_inv := fun _ => rfl,
       right_inv := fun _ => rfl } : BitVec n ≃ Fin (2 ^ n)), Fintype.card_fin]

instance : Nonempty State := ⟨0⟩

/-- A single residue class of the low `n` bits contains at most `2^(256-n)` replies. -/
theorem fibre_card (n : ℕ) (hn : n ≤ 256) (t : ℕ) :
    (univ.filter fun y : State => low n y = t).card ≤ 2 ^ (256 - n) := by
  have bound := Finset.card_le_card_of_injOn (s := univ.filter fun y : State => low n y = t)
    (t := range (2 ^ (256 - n)))
    (fun y : State => y.toNat / 2 ^ n)
    (by
      intro y _
      simp only [coe_range, Set.mem_Iio]
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hn]
      exact y.isLt)
    (by
      intro y hy z hz e
      have hy' := (mem_filter.mp hy).2
      have hz' := (mem_filter.mp hz).2
      unfold low at hy' hz'
      apply BitVec.eq_of_toNat_eq
      rw [← Nat.div_add_mod y.toNat (2 ^ n), ← Nat.div_add_mod z.toNat (2 ^ n)]
      simp only at e
      rw [e, hy', hz'])
  exact bound.trans (card_range _).le

/-- Replies whose low `n` bits hit a target set `T`: at most `|T| * 2^(256-n)`. -/
theorem fibre_card_set (n : ℕ) (hn : n ≤ 256) (T : Finset ℕ) :
    (univ.filter fun y : State => low n y ∈ T).card ≤ T.card * 2 ^ (256 - n) := by
  classical
  calc (univ.filter fun y : State => low n y ∈ T).card
      ≤ (T.biUnion fun t => univ.filter fun y : State => low n y = t).card := by
        apply card_le_card
        intro y hy
        simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hy ⊢
        exact ⟨_, hy, rfl⟩
    _ ≤ ∑ t ∈ T, (univ.filter fun y : State => low n y = t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ T, 2 ^ (256 - n) := sum_le_sum fun t _ => fibre_card n hn t
    _ = T.card * 2 ^ (256 - n) := by rw [sum_const]; rfl

/-- A single residue class of `mid240` (dropping bits `[48..64)`) contains at most `2^16` replies. -/
theorem mid_fibre_card (t : BitVec 240) :
    (univ.filter fun y : State => mid240 y = t).card ≤ 2 ^ 16 := by
  have bound := Finset.card_le_card_of_injOn (s := univ.filter fun y : State => mid240 y = t)
    (t := univ) (fun y : State => y.extractLsb' 48 16) (fun _ _ => mem_univ _) (by
      intro y hy z hz e
      have hy' := (mem_filter.mp hy).2
      have hz' := (mem_filter.mp hz).2
      have hm := hy'.trans hz'.symm
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      by_cases h1 : j < 48
      · have := congrArg (fun v : BitVec 240 => v.getLsbD j) hm
        simp only [mid240, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h1, ↓reduceIte,
          decide_true, Bool.true_and, Nat.zero_add] at this
        exact this
      · by_cases h2 : j < 64
        · have := congrArg (fun v : BitVec 16 => v.getLsbD (j - 48)) e
          simp only [BitVec.getLsbD_extractLsb', show j - 48 < 16 by omega, decide_true, Bool.true_and,
            show 48 + (j - 48) = j by omega] at this
          exact this
        · have := congrArg (fun v : BitVec 240 => v.getLsbD (j - 16)) hm
          simp only [mid240, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
            show ¬ (j - 16 < 48) by omega, ↓reduceIte,
            show j - 16 - 48 < 192 by omega, decide_true, Bool.true_and,
            show 64 + (j - 16 - 48) = j by omega] at this
          exact this)
  rwa [card_univ, card_bitvec] at bound

/-- Replies whose `mid240` hits a target set `T`: at most `|T| * 2^16`. -/
theorem mid_fibre_card_set (T : Finset (BitVec 240)) :
    (univ.filter fun y : State => mid240 y ∈ T).card ≤ T.card * 2 ^ 16 := by
  classical
  calc (univ.filter fun y : State => mid240 y ∈ T).card
      ≤ (T.biUnion fun t => univ.filter fun y : State => mid240 y = t).card := by
        apply card_le_card
        intro y hy
        simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hy ⊢
        exact ⟨_, hy, rfl⟩
    _ ≤ ∑ t ∈ T, (univ.filter fun y : State => mid240 y = t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ T, 2 ^ 16 := sum_le_sum fun t _ => mid_fibre_card t
    _ = T.card * 2 ^ 16 := by rw [sum_const]; rfl

/-- Replies equal to a member of a finite target set. -/
theorem exact_card_set (T : Finset State) : (univ.filter fun y : State => y ∈ T).card ≤ T.card := by
  apply card_le_card
  intro y hy
  exact (mem_filter.mp hy).2

#print axioms fibre_card_set
#print axioms mid_fibre_card_set
#print axioms card_bitvec
end GradedParent.C2.T
