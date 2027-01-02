import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
/-! C7 retagged `Formats` for the unified `drop22_23` (`swapW23`) projection:
every 240-bit and `< 256`-bit truncation drops high bits of 64-bit word 2 (`W2[48..64)`,
bytes `[22..24)` of a 32-byte digest), matching both `even` and `odd` leaf `PERM` windows
and eliminating `mid240`. Hardened schedule: `(k, b) = (3,235), (3,235), (6,233), (6,233),
(12,231), (17,230) × 3`, `sum k = 81`, `A = 16/9`, `c = 41/18`. -/
namespace GradedParent.C2.T

abbrev Key := BitVec 512
abbrev State := BitVec 256
abbrev H := Fin 8

def k (h : H) : Nat := match h.val with
  | 0 => 3 | 1 => 6 | 2 => 6 | 3 => 12 | 4 => 12 | 5 => 12 | _ => 17

def b (h : H) : Nat := match h.val with
  | 0 => 235 | 1 => 233 | 2 => 233 | 3 => 231 | 4 => 231 | 5 => 231 | _ => 230

/-- Involution swapping 64-bit words 2 (`[128..192)`) and 3 (`[192..256)`) of a 256-bit state. -/
def swapW23 (v : State) : State :=
  v.extractLsb' 128 64 ++ (v.extractLsb' 192 64 ++ v.extractLsb' 0 128)

theorem swapW23_getLsbD (v : State) (j : Nat) (hj : j < 256) :
    (swapW23 v).getLsbD j =
      if j < 128 then v.getLsbD j
      else if j < 192 then v.getLsbD (j + 64)
      else v.getLsbD (j - 64) := by
  unfold swapW23
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : j < 128
  · simp only [show j < 192 by omega, h1, ↓reduceIte, decide_true, Bool.true_and, Nat.zero_add]
  · by_cases h2 : j < 192
    · simp only [h2, h1, ↓reduceIte, show j - 128 < 64 by omega, decide_true, Bool.true_and,
        show 192 + (j - 128) = j + 64 by omega]
    · simp only [h2, h1, ↓reduceIte, show j - 192 < 64 by omega, decide_true, Bool.true_and,
        show 128 + (j - 192) = j - 64 by omega]

theorem swapW23_involutive (v : State) : swapW23 (swapW23 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [swapW23_getLsbD _ j hj]
  by_cases h1 : j < 128
  · simp only [h1, ↓reduceIte]; rw [swapW23_getLsbD _ j hj]; simp [h1]
  · by_cases h2 : j < 192
    · simp only [h1, h2, ↓reduceIte]
      rw [swapW23_getLsbD _ (j + 64) (by omega)]
      simp only [show ¬(j + 64 < 128) by omega, show ¬(j + 64 < 192) by omega, ↓reduceIte,
        show j + 64 - 64 = j by omega]
    · simp only [h1, h2, ↓reduceIte]
      rw [swapW23_getLsbD _ (j - 64) (by omega)]
      simp only [show ¬(j - 64 < 128) by omega, show j - 64 < 192 by omega, ↓reduceIte,
        show j - 64 + 64 = j by omega]

theorem swapW23_injective : Function.Injective swapW23 := fun a c h => by
  have := congrArg swapW23 h
  rwa [swapW23_involutive, swapW23_involutive] at this

theorem swapW23_extract_hi16 (v : State) :
    (swapW23 v).extractLsb' 240 16 = v.extractLsb' 176 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', swapW23_getLsbD _ (240 + j) (by omega)]
  simp only [hj, decide_true, Bool.true_and, show ¬(240 + j < 128) by omega,
    show ¬(240 + j < 192) by omega, ↓reduceIte, show 240 + j - 64 = 176 + j by omega]

def firstTag (h : H) : BitVec 16 := BitVec.ofNat 16 (h.val + 10)
def contTag (h : H) : BitVec 16 := BitVec.ofNat 16 (h.val + 266)
def leftHalf (x : Key) : State := x.extractLsb' 0 256
def rightHalf (x : Key) : State := x.extractLsb' 256 256
def tag (x : Key) : BitVec 16 := (swapW23 (rightHalf x)).extractLsb' 240 16

def pad (h : H) : State := swapW23 (contTag h ++ (0 : BitVec 240))
def first (h : H) (l r : BitVec 238) : Key :=
  swapW23 (firstTag h ++ ((0 : BitVec 2) ++ r)) ++ swapW23 ((0 : BitVec 18) ++ l)
def cont (h : H) (y : State) : Key := pad h ++ y

def U (x : Key) : Prop := tag x = 0
def First (h : H) (x : Key) : Prop := tag x = firstTag h
def Continue (h : H) (x : Key) : Prop := rightHalf x = pad h
def InHeight (h : H) (x : Key) : Prop := First h x ∨ Continue h x
def Other (x : Key) : Prop := ¬ U x ∧ ∀ h : H, ¬ InHeight h x

-- The following finite-tag identities involve only 8 public height labels.
theorem firstTag_inj {h g : H} (e : firstTag h = firstTag g) : h = g := by
  apply Fin.ext
  have hh := h.isLt
  have hg := g.isLt
  have e' := congrArg BitVec.toNat e
  simp [firstTag, BitVec.toNat_ofNat] at e'
  omega

theorem contTag_inj {h g : H} (e : contTag h = contTag g) : h = g := by
  apply Fin.ext
  have hh := h.isLt
  have hg := g.isLt
  have e' := congrArg BitVec.toNat e
  simp [contTag, BitVec.toNat_ofNat] at e'
  omega

theorem firstTag_ne_zero (h : H) : firstTag h ≠ 0 := by
  intro e
  have hh := h.isLt
  have e' := congrArg BitVec.toNat e
  simp [firstTag, BitVec.toNat_ofNat] at e'
  omega

theorem contTag_ne_zero (h : H) : contTag h ≠ 0 := by
  intro e
  have hh := h.isLt
  have e' := congrArg BitVec.toNat e
  simp [contTag, BitVec.toNat_ofNat] at e'
  omega

theorem firstTag_ne_contTag (h g : H) : firstTag h ≠ contTag g := by
  intro e
  have hh := h.isLt
  have hg := g.isLt
  have e' := congrArg BitVec.toNat e
  simp [firstTag, contTag, BitVec.toNat_ofNat] at e'
  omega

theorem cont_left (h : H) (y : State) : leftHalf (cont h y) = y := by
  exact BitVec.extractLsb'_append_eq_right

theorem cont_right (h : H) (y : State) : rightHalf (cont h y) = pad h := by
  exact BitVec.extractLsb'_append_eq_left

theorem cont_class (h : H) (y : State) : Continue h (cont h y) := cont_right h y

theorem cont_injective (h : H) : Function.Injective (cont h) := by
  intro a c eq
  exact (cont_left h a).symm.trans ((congrArg leftHalf eq).trans (cont_left h c))

theorem continue_tag {h : H} {x : Key} (hx : Continue h x) : tag x = contTag h := by
  unfold tag
  rw [show rightHalf x = pad h from hx, pad, swapW23_involutive]
  exact BitVec.extractLsb'_append_eq_left

theorem first_continue_disjoint {h g : H} {x : Key} (hf : First h x) (hc : Continue g x) : False :=
  firstTag_ne_contTag h g ((show tag x = firstTag h from hf).symm.trans (continue_tag hc))

theorem U_first_disjoint {h : H} {x : Key} (hu : U x) (hf : First h x) : False :=
  firstTag_ne_zero h ((show tag x = firstTag h from hf).symm.trans hu)

theorem U_continue_disjoint {h : H} {x : Key} (hu : U x) (hc : Continue h x) : False :=
  contTag_ne_zero h ((continue_tag hc).symm.trans hu)

theorem first_class_unique {h g : H} {x : Key} (a : First h x) (c : First g x) : h = g :=
  firstTag_inj ((show tag x = firstTag h from a).symm.trans c)

theorem cont_class_unique {h g : H} {x : Key} (a : Continue h x) (c : Continue g x) : h = g :=
  contTag_inj ((continue_tag a).symm.trans (continue_tag c))

theorem class_coverage (x : Key) : U x ∨ (∃ h : H, InHeight h x) ∨ Other x := by
  classical
  by_cases hu : U x
  · exact Or.inl hu
  by_cases hh : ∃ h : H, InHeight h x
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr ⟨hu, fun h hc => hh ⟨h, hc⟩⟩)

theorem first_class (h : H) (l r : BitVec 238) : First h (first h l r) := by
  unfold First tag rightHalf first
  rw [BitVec.extractLsb'_append_eq_left, swapW23_involutive, BitVec.extractLsb'_append_eq_left]

theorem first_left (h : H) (l r : BitVec 238) :
    leftHalf (first h l r) = swapW23 ((0 : BitVec 18) ++ l) := by
  exact BitVec.extractLsb'_append_eq_right

theorem first_right (h : H) (l r : BitVec 238) :
    rightHalf (first h l r) = swapW23 (firstTag h ++ ((0 : BitVec 2) ++ r)) := by
  exact BitVec.extractLsb'_append_eq_left

theorem first_pair_inj {h : H} {l r l' r' : BitVec 238}
    (e : first h l r = first h l' r') : l = l' ∧ r = r' := by
  have le := swapW23_injective (by simpa only [first_left] using congrArg leftHalf e)
  have re := swapW23_injective (by simpa only [first_right] using congrArg rightHalf e)
  constructor
  · have hit := congrArg (fun x : State => x.extractLsb' 0 238) le
    simpa only [BitVec.extractLsb'_append_eq_right] using hit
  · have hit := congrArg (fun x : State => x.extractLsb' 0 240) re
    simp only [BitVec.extractLsb'_append_eq_right] at hit
    have hit' := congrArg (fun x : BitVec 240 => x.extractLsb' 0 238) hit
    simpa only [BitVec.extractLsb'_append_eq_right] using hit'

theorem ordinary_U (l : State) (r : BitVec 240) : U (swapW23 ((0 : BitVec 16) ++ r) ++ l) := by
  unfold U tag rightHalf
  rw [BitVec.extractLsb'_append_eq_left, swapW23_involutive, BitVec.extractLsb'_append_eq_left]

/-! ### C2-L additions -/

instance (x : Key) : Decidable (U x) := inferInstanceAs (Decidable (tag x = 0))
instance (h : H) (x : Key) : Decidable (First h x) := inferInstanceAs (Decidable (tag x = firstTag h))
instance (h : H) (x : Key) : Decidable (Continue h x) := inferInstanceAs (Decidable (rightHalf x = pad h))
instance (h : H) (x : Key) : Decidable (InHeight h x) := inferInstanceAs (Decidable (First h x ∨ Continue h x))

theorem halves (x : Key) : x = rightHalf x ++ leftHalf x := by
  unfold rightHalf leftHalf
  exact (BitVec.extractLsb'_append_extractLsb' (w := 256) (len := 256)).symm

theorem continue_iff_cont (h : H) (x : Key) : Continue h x ↔ x = cont h (leftHalf x) := by
  constructor
  · intro hc
    conv_lhs => rw [halves x]
    unfold cont
    rw [show rightHalf x = pad h from hc]
  · intro e
    rw [e]
    exact cont_class h _

theorem inHeight_unique {h g : H} {x : Key} (a : InHeight h x) (c : InHeight g x) : h = g := by
  rcases a with a | a <;> rcases c with c | c
  · exact first_class_unique a c
  · exact (first_continue_disjoint a c).elim
  · exact (first_continue_disjoint c a).elim
  · exact cont_class_unique a c

theorem U_inHeight_disjoint {h : H} {x : Key} (hu : U x) (hh : InHeight h x) : False := by
  rcases hh with a | a
  · exact U_first_disjoint hu a
  · exact U_continue_disjoint hu a

theorem k_pos (h : H) : 0 < k h := by fin_cases h <;> decide
theorem k_ge_three (h : H) : 3 ≤ k h := by fin_cases h <;> decide
theorem b_ge (h : H) : 230 ≤ b h := by fin_cases h <;> decide
theorem b_le (h : H) : b h ≤ 235 := by fin_cases h <;> decide

theorem hardened_calls : (∑ h : H, k h) = 85 := by decide

/-- Unified `drop22_23` projection: low `n` bits after swapping words 2 and 3. -/
def low (n : Nat) (v : State) : Nat := (swapW23 v).toNat % 2^n

/-- 240-bit `drop22_23` projection (drops bytes `[22..24)` = `W2[48..64)`). -/
def drop240 (v : State) : BitVec 240 := (swapW23 v).extractLsb' 0 240

/-- Wide (240-bit) storage under `drop22_23`: zeroes bytes `[22..24)` (`W2[48..64)`). -/
def wideStore (v : State) : State := swapW23 ((0 : BitVec 16) ++ drop240 v : BitVec 256)

theorem drop240_wideStore (v : State) : drop240 (wideStore v) = drop240 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [drop240, wideStore, swapW23_involutive, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append, hj, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]

theorem ordinary_U_wide (l r : State) : U (wideStore r ++ l) :=
  ordinary_U l (drop240 r)

theorem low_eq_extract (n : Nat) (v : State) : low n v = ((swapW23 v).extractLsb' 0 n).toNat := by
  unfold low
  rw [BitVec.extractLsb'_toNat]
  simp

theorem extract_eq_iff_low (n : Nat) (v w : State) :
    (swapW23 v).extractLsb' 0 n = (swapW23 w).extractLsb' 0 n ↔ low n v = low n w := by
  rw [low_eq_extract, low_eq_extract]
  exact ⟨fun e => by rw [e], fun e => BitVec.eq_of_toNat_eq e⟩

theorem drop240_eq_iff_low (v w : State) : drop240 v = drop240 w ↔ low 240 v = low 240 w :=
  extract_eq_iff_low 240 v w

theorem low_mono {m n : Nat} (le : m ≤ n) {v w : State} (e : low n v = low n w) : low m v = low m w := by
  unfold low at *
  have hm : 2 ^ m ∣ 2 ^ n := Nat.pow_dvd_pow 2 le
  rw [← Nat.mod_mod_of_dvd (swapW23 v).toNat hm, ← Nat.mod_mod_of_dvd (swapW23 w).toNat hm, e]

theorem low_full (v w : State) (e : low 256 v = low 256 w) : v = w := by
  unfold low at e
  apply swapW23_injective
  apply BitVec.eq_of_toNat_eq
  rwa [Nat.mod_eq_of_lt (swapW23 v).isLt, Nat.mod_eq_of_lt (swapW23 w).isLt] at e

#print axioms first_pair_inj
#print axioms cont_injective
#print axioms class_coverage
#print axioms ordinary_U
#print axioms continue_iff_cont
#print axioms inHeight_unique
#print axioms extract_eq_iff_low
end GradedParent.C2.T
