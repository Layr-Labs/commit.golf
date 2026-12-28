import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
/-! C7 retagged copy of `GradedParent.C2LCore.Formats` (C3, verbatim except: module and namespace
renamed under `C2.T.T`/`C3G.T.T`, and in `Formats` the tag constants set to the ones the frozen C4
images write: first tag `h.val + 10`, continuation tag `h.val + 266` for parent height `h.val + 9`). -/
/-! C2-L standalone `Formats`. Every declaration from `GradedParent.C2Formats` (C2 draft)
is kept with its original statement and proof text; only `import Mathlib` was narrowed to built
modules. Additions below the marker are new C2-L declarations. -/

/-! UNCOMPILED C2 proof draft. No claim of kernel acceptance.
The high bits of a BitVec append are on the left; LE64 serializes the low half first.
A height index i : Fin 8 denotes actual parent output height i.val + 9. -/
namespace GradedParent.C2.T

abbrev Key := BitVec 512
abbrev State := BitVec 256
abbrev H := Fin 8

def k (h : H) : Nat := match h.val with | 0 => 3 | 1 => 5 | 2 => 7 | 3 => 10 | _ => 14
def b (h : H) : Nat := match h.val with | 0 => 236 | 1 => 234 | 2 => 233 | 3 => 232 | _ => 231

def firstTag (h : H) : BitVec 16 := BitVec.ofNat 16 (h.val + 10)
def contTag (h : H) : BitVec 16 := BitVec.ofNat 16 (h.val + 266)
def leftHalf (x : Key) : State := x.extractLsb' 0 256
def rightHalf (x : Key) : State := x.extractLsb' 256 256
def tag (x : Key) : BitVec 16 := (rightHalf x).extractLsb' 240 16

def pad (h : H) : State := contTag h ++ (0 : BitVec 240)
def first (h : H) (l r : BitVec 239) : Key :=
  (firstTag h ++ ((0 : BitVec 1) ++ r)) ++ ((0 : BitVec 17) ++ l)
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
  rw [show rightHalf x = pad h from hx]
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

theorem first_class (h : H) (l r : BitVec 239) : First h (first h l r) := by
  unfold First tag rightHalf first
  rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_left]

theorem first_left (h : H) (l r : BitVec 239) :
    leftHalf (first h l r) = (0 : BitVec 17) ++ l := by
  exact BitVec.extractLsb'_append_eq_right

theorem first_right (h : H) (l r : BitVec 239) :
    rightHalf (first h l r) = firstTag h ++ ((0 : BitVec 1) ++ r) := by
  exact BitVec.extractLsb'_append_eq_left

-- Canonical child round-trip; use the actual low-239 fields rather than overwrite arbitrary bits.
theorem first_pair_inj {h : H} {l r l' r' : BitVec 239}
    (e : first h l r = first h l' r') : l = l' ∧ r = r' := by
  have le := congrArg leftHalf e
  have re := congrArg rightHalf e
  simp only [first_left] at le
  simp only [first_right] at re
  constructor
  · have hit := congrArg (fun x : State => x.extractLsb' 0 239) le
    simpa only [BitVec.extractLsb'_append_eq_right] using hit
  · have hit := congrArg (fun x : State => x.extractLsb' 0 240) re
    simp only [BitVec.extractLsb'_append_eq_right] at hit
    have hit' := congrArg (fun x : BitVec 240 => x.extractLsb' 0 239) hit
    simpa only [BitVec.extractLsb'_append_eq_right] using hit'

-- Top 16 zero, NOT top 18 zero, for any right child of width 240 or less.
theorem ordinary_U (l : State) (r : BitVec 240) : U (((0 : BitVec 16) ++ r) ++ l) := by
  unfold U tag rightHalf
  rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_left]


/-! ### C2-L additions (new) -/

instance (x : Key) : Decidable (U x) := inferInstanceAs (Decidable (tag x = 0))
instance (h : H) (x : Key) : Decidable (First h x) := inferInstanceAs (Decidable (tag x = firstTag h))
instance (h : H) (x : Key) : Decidable (Continue h x) := inferInstanceAs (Decidable (rightHalf x = pad h))
instance (h : H) (x : Key) : Decidable (InHeight h x) := inferInstanceAs (Decidable (First h x ∨ Continue h x))

/-- Every key is the concatenation of its halves (high half on the left). -/
theorem halves (x : Key) : x = rightHalf x ++ leftHalf x := by
  unfold rightHalf leftHalf
  exact (BitVec.extractLsb'_append_extractLsb' (w := 256) (len := 256)).symm

/-- `Continue h` is exactly the image of `cont h` (open item A of C2). -/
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
theorem b_ge (h : H) : 231 ≤ b h := by fin_cases h <;> decide
theorem b_le (h : H) : b h ≤ 236 := by fin_cases h <;> decide

/-- Hardened heights 9..16 of the Win #2 schedule use
(k,b) = (3,236),(5,234),(7,233),(10,232),(14,231)x4: sum k = 81 (CHECK_BUDGET 100 exact). -/
theorem hardened_calls : (∑ h : H, k h) = 81 := by decide

/-- Bit-level projection used by the official sources (`low240`, `low239`), and its Nat form. -/
def low (n : Nat) (v : State) : Nat := v.toNat % 2^n

/-- Odd-leaf `q` projection dropping bits `[48..64)` (overwritten by `offset_odd`). -/
def mid240 (v : State) : BitVec 240 := v.extractLsb' 64 192 ++ v.extractLsb' 0 48

theorem low_eq_extract (n : Nat) (v : State) : low n v = (v.extractLsb' 0 n).toNat := by
  unfold low
  rw [BitVec.extractLsb'_toNat]
  simp

theorem extract_eq_iff_low (n : Nat) (v w : State) :
    v.extractLsb' 0 n = w.extractLsb' 0 n ↔ low n v = low n w := by
  rw [low_eq_extract, low_eq_extract]
  exact ⟨fun e => by rw [e], fun e => BitVec.eq_of_toNat_eq e⟩

/-- A low-240 agreement implies a low-238 agreement. -/
theorem low_mono {m n : Nat} (le : m ≤ n) {v w : State} (e : low n v = low n w) : low m v = low m w := by
  unfold low at *
  have hm : 2 ^ m ∣ 2 ^ n := Nat.pow_dvd_pow 2 le
  rw [← Nat.mod_mod_of_dvd v.toNat hm, ← Nat.mod_mod_of_dvd w.toNat hm, e]

theorem low_full (v w : State) (e : low 256 v = low 256 w) : v = w := by
  unfold low at e
  apply BitVec.eq_of_toNat_eq
  rwa [Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt w.isLt] at e

#print axioms first_pair_inj
#print axioms cont_injective
#print axioms class_coverage
#print axioms ordinary_U
#print axioms continue_iff_cont
#print axioms inHeight_unique
#print axioms extract_eq_iff_low
end GradedParent.C2.T
