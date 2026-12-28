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

theorem padLow_toNat (x : BitVec 256) : (GradedParent.ShortTree.padLow x).toNat = x.toNat % 2 ^ 240 := by
  unfold GradedParent.ShortTree.padLow GradedParent.low240
  rw [app_toNat, BitVec.extractLsb'_toNat]
  simp

theorem narrowStore_toNat (x : BitVec 256) : (T.Rows.narrowStore x).toNat = x.toNat % 2 ^ 238 := by
  unfold T.Rows.narrowStore GradedParent.low238
  rw [app_toNat, BitVec.extractLsb'_toNat]
  simp

theorem U_of_lt {x : T.Key} (hx : x.toNat < 2 ^ 496) : T.U x := by
  unfold T.U T.tag T.rightHalf
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat]
  have h1 : x.toNat / 2 ^ 256 < 2 ^ 240 :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hx)
  simp only [Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (h1.trans (by norm_num)), Nat.div_eq_of_lt h1]
  rfl

theorem first_toNat (h : T.H) (l r : BitVec 238) :
    (T.first h l r).toNat = l.toNat + 2 ^ 256 * (r.toNat + 2 ^ 240 * (h.val + 10)) := by
  unfold T.first T.firstTag
  rw [app_toNat, app_toNat, app_toNat, app_toNat, ofNat_toNat_lt (by omega)]
  simp

/-- The continuation pad as a natural number. -/
def padN (h : T.H) : Nat := (h.val + 266) * 2 ^ 240

theorem padN_lt (h : T.H) : padN h < 2 ^ 256 := by
  unfold padN; have := h.isLt; omega

theorem cont_toNat (h : T.H) (y : T.State) :
    (T.cont h y).toNat = y.toNat + 2 ^ 256 * padN h := by
  unfold T.cont T.pad T.contTag padN
  rw [app_toNat, app_toNat, ofNat_toNat_lt (by omega)]
  simp; ring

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

theorem oriented_lt (node X S : Nat) (hX : X < 2 ^ 240) (hS : S < 2 ^ 240) :
    oriented node X S < 2 ^ 496 := by
  unfold oriented
  split <;> omega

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
    T.Rows.StepAt rows .wide node (BitVec.ofNat 256 X) (BitVec.ofNat 256 (Y.toNat % 2 ^ 240)) := by
  refine ⟨BitVec.ofNat 256 S, Y, ?_, ?_⟩
  · unfold T.Rows.row; rw [← key_eq hX hS hK]; exact mem
  · apply BitVec.eq_of_toNat_eq
    rw [padLow_toNat, ofNat_toNat_lt (by omega)]

theorem step_narrow {rows : List PublicRow} {node X S : Nat} {K : T.Key} {Y : T.State}
    (hX : X < 2 ^ 240) (hS : S < 2 ^ 240) (hK : K.toNat = oriented node X S)
    (mem : PublicRow.compression K Y ∈ rows) :
    T.Rows.StepAt rows .narrow node (BitVec.ofNat 256 X) (BitVec.ofNat 256 (Y.toNat % 2 ^ 238)) := by
  refine ⟨BitVec.ofNat 256 S, Y, ?_, ?_, ?_⟩
  · unfold T.Rows.row; rw [← key_eq (by omega) (by omega) hK]; exact mem
  · rw [← key_eq (by omega) (by omega) hK]; exact U_of_lt (by rw [hK]; exact oriented_lt _ _ _ hX hS)
  · apply BitVec.eq_of_toNat_eq
    rw [narrowStore_toNat, ofNat_toNat_lt (by omega)]

theorem hardKey_toNat (h : T.H) (node X S : Nat) (hX : X < 2 ^ 238) (hS : S < 2 ^ 238) :
    (T.Rows.hardKey h node (T.Rows.c238 (BitVec.ofNat 256 X)) (BitVec.ofNat 238 S)).toNat =
      oriented node X S + 2 ^ 496 * (h.val + 10) := by
  have c : (T.Rows.c238 (BitVec.ofNat 256 X)).toNat = X := by
    unfold T.Rows.c238; rw [BitVec.extractLsb'_toNat, ofNat_toNat_lt (by omega)]
    simp only [Nat.shiftRight_zero]; exact Nat.mod_eq_of_lt hX
  unfold T.Rows.hardKey oriented
  split
  · rw [first_toNat, c, ofNat_toNat_lt hS]; ring
  · rw [first_toNat, c, ofNat_toNat_lt hS]; ring

theorem step_hard (h : T.H) {rows : List PublicRow} {node X S : Nat} {K : T.Key} (f : T.Key → T.State)
    (hX : X < 2 ^ 238) (hS : S < 2 ^ 238) (hK : K.toNat = oriented node X S + 2 ^ 496 * (h.val + 10))
    (mem : ∀ j < T.k h, PublicRow.compression (ck f (padN h) K j) (f (ck f (padN h) K j)) ∈ rows) :
    T.Rows.StepAt rows (.hard h) node (BitVec.ofNat 256 X)
      (BitVec.ofNat 256 ((f (ck f (padN h) K (T.k h - 1))).toNat % 2 ^ T.b h)) := by
  have eK : K = T.Rows.hardKey h node (T.Rows.c238 (BitVec.ofNat 256 X)) (BitVec.ofNat 238 S) := by
    apply BitVec.eq_of_toNat_eq; rw [hK, hardKey_toNat h node X S hX hS]
  refine ⟨T.Rows.canonical_of_lt (by rw [ofNat_toNat_lt (by omega)]; exact hX), BitVec.ofNat 238 S,
    f (ck f (padN h) K (T.k h - 1)), ⟨?_, f, ?_, ?_⟩, ?_⟩
  · rw [← eK]; exact (eK ▸ T.Rows.hardKey_first h node _ _)
  · intro j hj
    unfold T.Rows.row; rw [← eK, keyAt_ck]; exact mem j hj
  · rw [← eK, keyAt_ck]
  · rfl

end C20C
