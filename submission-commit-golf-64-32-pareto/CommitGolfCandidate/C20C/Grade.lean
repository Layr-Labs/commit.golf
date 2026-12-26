import CommitGolfCandidate.C20C.Hard
import CommitGolfCandidate.C18.Conflict
set_option linter.deprecated false

/-! # C20-C. Arithmetic form of the graded step relation

Each lemma turns natural-number facts about a recorded compression key and reply (as the
checker computes them in little-endian words) into the trusted `StepAt` relation. -/
namespace C20C
open CommitGolf GradedTwoPermutation.Sampling
open GradedParent.C2
set_option autoImplicit false
set_option exponentiation.threshold 1024

theorem app_toNat {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = y.toNat + 2 ^ n * x.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]; ring

theorem ofNat_toNat_lt {n X : Nat} (h : X < 2 ^ n) : (BitVec.ofNat n X).toNat = X := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem pathPair_toNat (node : Nat) (c s : BitVec 256) :
    (pathPair node c s).toNat =
      if node % 2 = 0 then c.toNat + 2 ^ 256 * s.toNat else s.toNat + 2 ^ 256 * c.toNat := by
  unfold pathPair; split <;> rw [app_toNat]

theorem swapW23_toNat (x : BitVec 256) :
    (T.swapW23 x).toNat =
      x.toNat % 2 ^ 128 + 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64) +
        2 ^ 192 * (x.toNat / 2 ^ 128 % 2 ^ 64) := by
  unfold T.swapW23
  rw [app_toNat, app_toNat, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    BitVec.extractLsb'_toNat]
  simp only [Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]

theorem w2Bound_iff_swap (v : BitVec 256) (r : Nat) (hr : r ≤ 64) :
    (T.swapW23 v).toNat < 2 ^ (192 + r) ↔ w2Bound v.toNat r := by
  rw [swapW23_toNat, w2Bound]
  have a0 : v.toNat % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by positivity)
  have a3 : v.toNat / 2 ^ 192 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have L : v.toNat % 2 ^ 128 + 2 ^ 128 * (v.toNat / 2 ^ 192 % 2 ^ 64) < 2 ^ 192 := by
    have : 2 ^ 128 * (v.toNat / 2 ^ 192 % 2 ^ 64) ≤ 2 ^ 128 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    norm_num at *; omega
  rw [Nat.pow_add]
  constructor
  · intro h
    refine ⟨v.isLt, ?_⟩
    have : 2 ^ 192 * (v.toNat / 2 ^ 128 % 2 ^ 64) < 2 ^ 192 * 2 ^ r := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  · intro ⟨_, h2⟩
    have : 2 ^ 192 * (v.toNat / 2 ^ 128 % 2 ^ 64 + 1) ≤ 2 ^ 192 * 2 ^ r :=
      Nat.mul_le_mul_left _ h2
    omega

theorem swapW23_mask_toNat (x : BitVec 256) (r : Nat) (hr : r ≤ 64) :
    (T.swapW23 (BitVec.ofNat 256 ((T.swapW23 x).toNat % 2 ^ (192 + r)))).toNat =
      maskW2 x.toNat r := by
  have hlt : (T.swapW23 x).toNat % 2 ^ (192 + r) < 2 ^ 256 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [swapW23_toNat, ofNat_toNat_lt hlt, swapW23_toNat]
  have a0 : x.toNat % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by positivity)
  have a2 : x.toNat / 2 ^ 128 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have a3 : x.toNat / 2 ^ 192 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have L : x.toNat % 2 ^ 128 + 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64) < 2 ^ 192 := by
    have : 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64) ≤ 2 ^ 128 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
    norm_num at *; omega
  have hmod : (x.toNat % 2 ^ 128 + 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64) +
      2 ^ 192 * (x.toNat / 2 ^ 128 % 2 ^ 64)) % 2 ^ (192 + r) =
      x.toNat % 2 ^ 128 + 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64) +
        2 ^ 192 * (x.toNat / 2 ^ 128 % 2 ^ r) := by
    rw [Nat.pow_add, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt L]
    congr 2
    rw [show x.toNat % 2 ^ 128 + 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64) +
        2 ^ 192 * (x.toNat / 2 ^ 128 % 2 ^ 64) =
      2 ^ 192 * (x.toNat / 2 ^ 128 % 2 ^ 64) +
        (x.toNat % 2 ^ 128 + 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64)) by ring,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt L, Nat.add_zero,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hr)]
  rw [hmod]
  have e1 : (x.toNat % 2 ^ 128 + 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64) +
      2 ^ 192 * (x.toNat / 2 ^ 128 % 2 ^ r)) % 2 ^ 128 = x.toNat % 2 ^ 128 := by
    rw [show x.toNat % 2 ^ 128 + 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64) +
        2 ^ 192 * (x.toNat / 2 ^ 128 % 2 ^ r) =
      x.toNat % 2 ^ 128 + 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64 + 2 ^ 64 * (x.toNat / 2 ^ 128 % 2 ^ r)) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a0]
  have e2 : (x.toNat % 2 ^ 128 + 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64) +
      2 ^ 192 * (x.toNat / 2 ^ 128 % 2 ^ r)) / 2 ^ 192 % 2 ^ 64 = x.toNat / 2 ^ 128 % 2 ^ r := by
    have hr2 : x.toNat / 2 ^ 128 % 2 ^ r < 2 ^ 64 :=
      lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hr)
    rw [show x.toNat % 2 ^ 128 + 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64) +
        2 ^ 192 * (x.toNat / 2 ^ 128 % 2 ^ r) =
      2 ^ 192 * (x.toNat / 2 ^ 128 % 2 ^ r) +
        (x.toNat % 2 ^ 128 + 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64)) by ring,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt L, Nat.add_zero, Nat.mod_eq_of_lt hr2]
  have e3 : (x.toNat % 2 ^ 128 + 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64) +
      2 ^ 192 * (x.toNat / 2 ^ 128 % 2 ^ r)) / 2 ^ 128 % 2 ^ 64 = x.toNat / 2 ^ 192 % 2 ^ 64 := by
    rw [show x.toNat % 2 ^ 128 + 2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64) +
        2 ^ 192 * (x.toNat / 2 ^ 128 % 2 ^ r) =
      2 ^ 128 * (x.toNat / 2 ^ 192 % 2 ^ 64 + 2 ^ 64 * (x.toNat / 2 ^ 128 % 2 ^ r)) +
        x.toNat % 2 ^ 128 by ring,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt a0, Nat.add_zero,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a3]
  unfold maskW2
  rw [e1, e2, e3]

theorem wideStore_toNat (x : BitVec 256) : (T.wideStore x).toNat = maskW2 x.toNat 48 := by
  have eq : T.wideStore x = T.swapW23 (BitVec.ofNat 256 ((T.swapW23 x).toNat % 2 ^ (192 + 48))) := by
    unfold T.wideStore T.drop240
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [app_toNat, BitVec.extractLsb'_toNat, ofNat_toNat_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num))]
    simp
  rw [eq]; exact swapW23_mask_toNat x 48 (by decide)

theorem narrowStore_toNat (x : BitVec 256) : (T.Rows.narrowStore x).toNat = maskW2 x.toNat 46 := by
  have eq : T.Rows.narrowStore x = T.swapW23 (BitVec.ofNat 256 ((T.swapW23 x).toNat % 2 ^ (192 + 46))) := by
    unfold T.Rows.narrowStore
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [app_toNat, BitVec.extractLsb'_toNat, ofNat_toNat_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num))]
    simp
  rw [eq]; exact swapW23_mask_toNat x 46 (by decide)

theorem hardStore_toNat' (h : T.H) (x : BitVec 256) :
    (T.Rows.hardStore h x).toNat = maskW2 x.toNat (T.b h - 192) := by
  unfold T.Rows.hardStore T.low
  have hb1 : 230 ≤ T.b h := T.b_ge h
  have hb2 : T.b h ≤ 235 := T.b_le h
  have heq : T.b h = 192 + (T.b h - 192) := by omega
  calc (T.swapW23 (BitVec.ofNat 256 ((T.swapW23 x).toNat % 2 ^ T.b h))).toNat
      = (T.swapW23 (BitVec.ofNat 256 ((T.swapW23 x).toNat % 2 ^ (192 + (T.b h - 192))))).toNat := by rw [← heq]
    _ = maskW2 x.toNat (T.b h - 192) := swapW23_mask_toNat x (T.b h - 192) (by omega)

theorem U_of_w2Bound {x : T.Key} (h : (T.rightHalf x).toNat / 2 ^ 128 % 2 ^ 64 < 2 ^ 48) : T.U x := by
  unfold T.U T.tag
  rw [T.swapW23_extract_hi16]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat]
  have hd : (T.rightHalf x).toNat / 2 ^ 176 = (T.rightHalf x).toNat / 2 ^ 128 / 2 ^ 48 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hm : (T.rightHalf x).toNat / 2 ^ 128 / 2 ^ 48 % 2 ^ 16 =
      (T.rightHalf x).toNat / 2 ^ 128 % 2 ^ 64 / 2 ^ 48 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 48 * 2 ^ 16 by norm_num, Nat.mod_mul_right_div_self]
  simp only [Nat.shiftRight_eq_div_pow]
  rw [hd, hm, Nat.div_eq_of_lt h]
  rfl

theorem first_toNat (h : T.H) (l r : BitVec 238) :
    (T.first h l r).toNat =
      (T.swapW23 ((0 : BitVec 18) ++ l)).toNat +
        2 ^ 256 * ((T.swapW23 ((0 : BitVec 18) ++ r)).toNat + 2 ^ 176 * (h.val + 10)) := by
  unfold T.first T.firstTag
  rw [app_toNat, swapW23_toNat, swapW23_toNat, swapW23_toNat]
  have hr : r.toNat < 2 ^ 238 := r.isLt
  have h1 : (BitVec.ofNat 16 (h.val + 10) ++ ((0 : BitVec 2) ++ r) : BitVec 256).toNat =
      r.toNat + 2 ^ 240 * (h.val + 10) := by
    rw [app_toNat, app_toNat, ofNat_toNat_lt (by omega)]; simp
  have h2 : ((0 : BitVec 18) ++ r : BitVec 256).toNat = r.toNat := by
    rw [app_toNat]; simp
  rw [h1, h2]
  have a0 : (r.toNat + 2 ^ 240 * (h.val + 10)) % 2 ^ 128 = r.toNat % 2 ^ 128 := by
    rw [show 2 ^ 240 * (h.val + 10) = 2 ^ 128 * (2 ^ 112 * (h.val + 10)) by ring, Nat.add_mul_mod_self_left]
  have a2 : (r.toNat + 2 ^ 240 * (h.val + 10)) / 2 ^ 128 % 2 ^ 64 = r.toNat / 2 ^ 128 % 2 ^ 64 := by
    rw [show 2 ^ 240 * (h.val + 10) = 2 ^ 128 * (2 ^ 112 * (h.val + 10)) by ring,
      Nat.add_mul_div_left _ _ (by positivity),
      show 2 ^ 112 * (h.val + 10) = 2 ^ 64 * (2 ^ 48 * (h.val + 10)) by ring, Nat.add_mul_mod_self_left]
  have a3 : (r.toNat + 2 ^ 240 * (h.val + 10)) / 2 ^ 192 % 2 ^ 64 =
      r.toNat / 2 ^ 192 % 2 ^ 64 + 2 ^ 48 * (h.val + 10) := by
    have hq : r.toNat / 2 ^ 192 < 2 ^ 46 := Nat.div_lt_of_lt_mul (by omega)
    rw [show 2 ^ 240 * (h.val + 10) = 2 ^ 192 * (2 ^ 48 * (h.val + 10)) by ring,
      Nat.add_mul_div_left _ _ (by positivity),
      Nat.mod_eq_of_lt (by have := h.isLt; omega), Nat.mod_eq_of_lt (by omega)]
  rw [a0, a2, a3]; ring

/-- The continuation pad as a natural number. -/
def padN (h : T.H) : Nat := (h.val + 266) * 2 ^ 176

theorem padN_lt (h : T.H) : padN h < 2 ^ 256 := by
  unfold padN; have := h.isLt; omega

theorem cont_toNat (h : T.H) (y : T.State) :
    (T.cont h y).toNat = y.toNat + 2 ^ 256 * padN h := by
  unfold T.cont T.pad T.contTag padN
  rw [app_toNat, swapW23_toNat, app_toNat, ofNat_toNat_lt (by omega)]
  have e : (0 : BitVec 240).toNat = 0 := rfl
  rw [e, Nat.zero_add]
  have hh := h.isLt
  have c1 : (2 ^ 240 * (h.val + 266)) % 2 ^ 128 = 0 := by
    rw [show 2 ^ 240 * (h.val + 266) = 2 ^ 128 * (2 ^ 112 * (h.val + 266)) by ring, Nat.mul_mod_right]
  have c2 : (2 ^ 240 * (h.val + 266)) / 2 ^ 128 % 2 ^ 64 = 0 := by
    rw [show 2 ^ 240 * (h.val + 266) = 2 ^ 128 * (2 ^ 64 * (2 ^ 48 * (h.val + 266))) by ring,
      Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right]
  have c3 : (2 ^ 240 * (h.val + 266)) / 2 ^ 192 % 2 ^ 64 = 2 ^ 48 * (h.val + 266) := by
    rw [show 2 ^ 240 * (h.val + 266) = 2 ^ 192 * (2 ^ 48 * (h.val + 266)) by ring,
      Nat.mul_div_cancel_left _ (by positivity), Nat.mod_eq_of_lt (by omega)]
  rw [c1, c2, c3]; ring

theorem keyAt_ck (f : T.Key → T.State) (h : T.H) (r : T.Key) (n : Nat) :
    T.keyAt f h r n = ck f (padN h) r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [T.keyAt, ck]
    apply BitVec.eq_of_toNat_eq
    rw [cont_toNat, BitVec.toNat_ofNat, ih]
    have y := (f (ck f (padN h) r n)).isLt
    have p := padN_lt h
    rw [Nat.mod_eq_of_lt]
    calc _ < 2 ^ 256 + 2 ^ 256 * padN h := Nat.add_lt_add_right y _
      _ = 2 ^ 256 * (padN h + 1) := by ring
      _ ≤ 2 ^ 256 * 2 ^ 256 := Nat.mul_le_mul_left _ p
      _ = 2 ^ 512 := by rw [← Nat.pow_add]

/-- The checker's oriented key value: child in the low half at even nodes. -/
def oriented (node X S : Nat) : Nat := if node % 2 = 0 then X + 2 ^ 256 * S else S + 2 ^ 256 * X

theorem pathPair_oriented (node X S : Nat) (hX : X < 2 ^ 256) (hS : S < 2 ^ 256) :
    (pathPair node (BitVec.ofNat 256 X) (BitVec.ofNat 256 S)).toNat = oriented node X S := by
  rw [pathPair_toNat, ofNat_toNat_lt hX, ofNat_toNat_lt hS]; rfl

theorem key_eq {K : T.Key} {node X S : Nat} (hX : X < 2 ^ 256) (hS : S < 2 ^ 256)
    (hK : K.toNat = oriented node X S) :
    K = pathPair node (BitVec.ofNat 256 X) (BitVec.ofNat 256 S) := by
  apply BitVec.eq_of_toNat_eq; rw [hK, pathPair_oriented _ _ _ hX hS]

theorem step_full {rows : List PublicRow} {node X S : Nat} {K : T.Key} {Y : T.State}
    (hX : X < 2 ^ 256) (hS : S < 2 ^ 256) (hK : K.toNat = oriented node X S)
    (mem : PublicRow.compression K Y ∈ rows) :
    T.Rows.StepAt rows .full node (BitVec.ofNat 256 X) Y := by
  refine ⟨BitVec.ofNat 256 S, Y, ?_, rfl⟩
  unfold T.Rows.row; rw [← key_eq hX hS hK]; exact mem

theorem step_wide {rows : List PublicRow} {node X S : Nat} {K : T.Key} {Y : T.State}
    (hX : X < 2 ^ 256) (hS : S < 2 ^ 256) (hK : K.toNat = oriented node X S)
    (mem : PublicRow.compression K Y ∈ rows) :
    T.Rows.StepAt rows .wide node (BitVec.ofNat 256 X) (BitVec.ofNat 256 (maskW2 Y.toNat 48)) := by
  refine ⟨BitVec.ofNat 256 S, Y, ?_, ?_⟩
  · unfold T.Rows.row; rw [← key_eq hX hS hK]; exact mem
  · apply BitVec.eq_of_toNat_eq
    rw [wideStore_toNat, ofNat_toNat_lt (w2Bound_maskW2 Y.toNat 48 (by decide)).1]

theorem step_narrow {rows : List PublicRow} {node X S : Nat} {K : T.Key} {Y : T.State}
    (hX : w2Bound X 48) (hS : w2Bound S 48) (hK : K.toNat = oriented node X S)
    (mem : PublicRow.compression K Y ∈ rows) :
    T.Rows.StepAt rows .narrow node (BitVec.ofNat 256 X) (BitVec.ofNat 256 (maskW2 Y.toNat 46)) := by
  have hke := key_eq hX.1 hS.1 hK
  refine ⟨BitVec.ofNat 256 S, Y, ?_, ?_, ?_⟩
  · unfold T.Rows.row; rw [← hke]; exact mem
  · apply U_of_w2Bound
    unfold T.rightHalf pathPair
    split
    · rw [BitVec.extractLsb'_append_eq_left, ofNat_toNat_lt hS.1]; exact hS.2
    · rw [BitVec.extractLsb'_append_eq_left, ofNat_toNat_lt hX.1]; exact hX.2
  · apply BitVec.eq_of_toNat_eq
    rw [narrowStore_toNat, ofNat_toNat_lt (w2Bound_maskW2 Y.toNat 46 (by decide)).1]

theorem hardKey_toNat (h : T.H) (node X S : Nat) (hX : w2Bound X 46) (hS : w2Bound S 46) :
    (T.Rows.hardKey h node (T.Rows.c238 (BitVec.ofNat 256 X)) (T.Rows.c238 (BitVec.ofNat 256 S))).toNat =
      oriented node X S + 2 ^ 432 * (h.val + 10) := by
  have cX : T.Rows.Canonical (BitVec.ofNat 256 X) :=
    T.Rows.canonical_of_lt ((w2Bound_iff_swap _ 46 (by decide)).mpr (by rwa [ofNat_toNat_lt hX.1]))
  have cS : T.Rows.Canonical (BitVec.ofNat 256 S) :=
    T.Rows.canonical_of_lt ((w2Bound_iff_swap _ 46 (by decide)).mpr (by rwa [ofNat_toNat_lt hS.1]))
  unfold T.Rows.Canonical at cX cS
  unfold T.Rows.hardKey oriented
  split
  · rw [first_toNat, cX, cS, ofNat_toNat_lt hX.1, ofNat_toNat_lt hS.1]; ring
  · rw [first_toNat, cX, cS, ofNat_toNat_lt hX.1, ofNat_toNat_lt hS.1]; ring

theorem step_hard (h : T.H) {rows : List PublicRow} {node X S : Nat} {K : T.Key} (f : T.Key → T.State)
    (hX : w2Bound X 46) (hS : w2Bound S 46) (hK : K.toNat = oriented node X S + 2 ^ 432 * (h.val + 10))
    (mem : ∀ j < T.k h, PublicRow.compression (ck f (padN h) K j) (f (ck f (padN h) K j)) ∈ rows) :
    T.Rows.StepAt rows (.hard h) node (BitVec.ofNat 256 X)
      (BitVec.ofNat 256 (maskW2 (f (ck f (padN h) K (T.k h - 1))).toNat (T.b h - 192))) := by
  have eK : K = T.Rows.hardKey h node (T.Rows.c238 (BitVec.ofNat 256 X)) (T.Rows.c238 (BitVec.ofNat 256 S)) := by
    apply BitVec.eq_of_toNat_eq; rw [hK, hardKey_toNat h node X S hX hS]
  have cX : T.Rows.Canonical (BitVec.ofNat 256 X) :=
    T.Rows.canonical_of_lt ((w2Bound_iff_swap _ 46 (by decide)).mpr (by rwa [ofNat_toNat_lt hX.1]))
  refine ⟨cX, T.Rows.c238 (BitVec.ofNat 256 S), f (ck f (padN h) K (T.k h - 1)), ⟨?_, f, ?_, ?_⟩, ?_⟩
  · rw [← eK]; exact (eK ▸ T.Rows.hardKey_first h node _ _)
  · intro j hj
    unfold T.Rows.row; rw [← eK, keyAt_ck]; exact mem j hj
  · rw [← eK, keyAt_ck]
  · apply BitVec.eq_of_toNat_eq
    rw [hardStore_toNat', ofNat_toNat_lt (w2Bound_maskW2 _ _ (by have := T.b_le h; omega)).1]

end C20C
