import CommitGolfCandidate.C20C.Sym
set_option linter.deprecated false

/-! # C20-C. Word arithmetic of the bit-stream reader -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem shl_shr_toNat (x : Word) (k : Nat) (hk : k < 64) :
    ((x <<< k) >>> k).toNat = x.toNat % 2 ^ (64 - k) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h64 : (2:Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  rw [h64, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by positivity)]

theorem shr_or_shl_disjoint (a b : Word) (u : Nat) (hu : u ≤ 64) :
    (a >>> u) &&& (b <<< (64 - u)) = 0 := by
  ext j hj
  simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
    BitVec.getElem_zero]
  by_cases h : j < 64 - u
  · simp [h]
  · have : 64 ≤ u + j := by omega
    simp [h, BitVec.getLsbD_of_ge a (u + j) this]

theorem shr_or_shl_toNat (a b : Word) (u : Nat) (hu : u ≤ 64) :
    ((a >>> u) ||| (b <<< (64 - u))).toNat = a.toNat / 2 ^ u + (b.toNat * 2 ^ (64 - u)) % 2 ^ 64 := by
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ (shr_or_shl_disjoint a b u hu), BitVec.toNat_add,
    BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  have ha := a.isLt
  have hb : b.toNat * 2 ^ (64 - u) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  -- the two parts occupy disjoint bit ranges
  have small : a.toNat / 2 ^ u < 2 ^ (64 - u) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show 64 - u + u = 64 by omega]
    exact ha
  have mult : 2 ^ (64 - u) ∣ b.toNat * 2 ^ (64 - u) % 2 ^ 64 := by
    apply (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (by omega))).mpr
    exact Dvd.intro_left _ rfl
  obtain ⟨c, hc⟩ := mult
  rw [hc] at hb ⊢
  have e : (2:Nat) ^ 64 = 2 ^ (64 - u) * 2 ^ u := by rw [← Nat.pow_add]; congr 1; omega
  rw [e] at hb ⊢
  have hc' : c < 2 ^ u := by
    by_contra big
    have : 2 ^ (64 - u) * 2 ^ u ≤ 2 ^ (64 - u) * c := Nat.mul_le_mul_left _ (by omega)
    omega
  calc a.toNat / 2 ^ u + 2 ^ (64 - u) * c < 2 ^ (64 - u) + 2 ^ (64 - u) * c := by omega
    _ = 2 ^ (64 - u) * (c + 1) := by ring
    _ ≤ 2 ^ (64 - u) * 2 ^ u := Nat.mul_le_mul_left _ (by omega)

/-- The `r`-bit window at bit `u` of the 128-bit little-endian pair `(a, b)`. -/
def window2 (a b : Word) (u r : Nat) : Nat := (a.toNat + 2 ^ 64 * b.toNat) / 2 ^ u % 2 ^ r

theorem div_pair (a b : Word) (u : Nat) (hu : u ≤ 64) :
    (a.toNat + 2 ^ 64 * b.toNat) / 2 ^ u = a.toNat / 2 ^ u + b.toNat * 2 ^ (64 - u) := by
  have e64 : (2:Nat) ^ 64 = 2 ^ (64 - u) * 2 ^ u := by
    rw [← Nat.pow_add]; congr 1; omega
  have : 2 ^ 64 * b.toNat = (b.toNat * 2 ^ (64 - u)) * 2 ^ u := by
    rw [e64]; ring
  rw [this, Nat.add_mul_div_right _ _ (by positivity)]

theorem window_cross (a b : Word) (u r : Nat) (hu : u < 64) (hr : r < 64) (hu1 : 1 ≤ u) (hr1 : 1 ≤ r) :
    ((((a >>> u) ||| (b <<< (64 - u))) <<< (64 - r)) >>> (64 - r)).toNat = window2 a b u r := by
  rw [shl_shr_toNat _ (64 - r) (by omega), shr_or_shl_toNat _ _ u (by omega),
    show 64 - (64 - r) = r by omega, window2, div_pair a b u (by omega)]
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : r ≤ 64)), ← Nat.add_mod]

theorem window_small (a b : Word) (u r : Nat) (hur : u + r < 64) (hr1 : 1 ≤ r) :
    (((a >>> u) <<< (64 - r)) >>> (64 - r)).toNat = window2 a b u r := by
  rw [shl_shr_toNat _ (64 - r) (by omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show 64 - (64 - r) = r by omega, window2, div_pair a b u (by omega)]
  have : b.toNat * 2 ^ (64 - u) = 2 ^ r * (b.toNat * 2 ^ (64 - u - r)) := by
    rw [show 64 - u = r + (64 - u - r) by omega, Nat.pow_add,
      show r + (64 - u - r) - r = 64 - u - r by omega]
    ring
  rw [this, Nat.add_mul_mod_self_left]

theorem lo56_or_hi8_toNat (x y : Word) :
    (((x <<< 8) >>> 8) ||| ((y >>> 56) <<< 56)).toNat =
      ((x <<< 8) >>> 8).toNat + 2 ^ 56 * (y.toNat / 2 ^ 56) := by
  have disj : ((x <<< 8) >>> 8) &&& ((y >>> 56) <<< 56) = 0 := by
    ext j hj
    simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
      BitVec.getElem_zero]
    by_cases h : j < 56
    · simp [h]
    · have : 64 ≤ 8 + j := by omega
      simp [h, BitVec.getLsbD_of_ge _ _ this]
  have hy' : ((y >>> 56) <<< 56).toNat = 2 ^ 56 * (y.toNat / 2 ^ 56) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have hy := y.isLt
    rw [Nat.mod_eq_of_lt (by omega : y.toNat / 2 ^ 56 * 2 ^ 56 < 2 ^ 64)]; ring
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ disj, BitVec.toNat_add, hy']
  have hx := shl_shr_toNat x 8 (by decide)
  have hy := y.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

end C20C
