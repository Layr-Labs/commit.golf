import CommitGolfCandidate.G93.CapPaths

/-! # P93 cap window: the 200 bytes at address 0 as SPEC's `capWindow`. -/
namespace G93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open GradedParent.P93 (capWindow capChild capConst w64)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem nw4_add (s : MachineState) (a n : Nat) :
    nw s a (4 + n) = nw s a 4 + 2 ^ 256 * nw s (a + 32) n := by
  rw [nw_add]

theorem w64_toNat (d : BitVec 256) (n : Nat) : (w64 d n).toNat = d.toNat / 2 ^ (64 * n) % 2 ^ 64 := by
  unfold w64; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem app_toNat {m n : Nat} (x : BitVec m) (y : BitVec n) : (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem capWindow_toNat (level : Nat) (cs : List (BitVec 256)) :
    (capWindow level cs).toNat =
      (capChild cs 0).toNat + 2 ^ 256 * (capChild cs 1).toNat + 2 ^ 512 * (capChild cs 2).toNat +
      2 ^ 768 * (capChild cs 3).toNat + 2 ^ 1024 * (capChild cs 4).toNat +
      2 ^ 1280 * (w64 (capChild cs 5) 0).toNat + 2 ^ 1344 * (capConst level).toNat +
      2 ^ 1408 * (w64 (capChild cs 5) 1).toNat + 2 ^ 1472 * (w64 (capChild cs 5) 3).toNat +
      2 ^ 1536 * (w64 (capChild cs 5) 2).toNat := by
  unfold capWindow
  simp only [BitVec.toNat_cast, app_toNat]
  ring

theorem nw25 (t : MachineState) : nw t 0 25 =
    nw t 0 4 + 2 ^ 256 * nw t 32 4 + 2 ^ 512 * nw t 64 4 + 2 ^ 768 * nw t 96 4 + 2 ^ 1024 * nw t 128 4 +
    2 ^ 1280 * (t.getMem (bv 160)).toNat + 2 ^ 1344 * (t.getMem (bv 168)).toNat +
    2 ^ 1408 * (t.getMem (bv 176)).toNat + 2 ^ 1472 * (t.getMem (bv 184)).toNat +
    2 ^ 1536 * (t.getMem (bv 192)).toNat := by
  rw [show (25:Nat) = 4 + 21 from rfl, nw4_add, show (21:Nat) = 4 + 17 from rfl, nw4_add,
    show (17:Nat) = 4 + 13 from rfl, nw4_add, show (13:Nat) = 4 + 9 from rfl, nw4_add,
    show (9:Nat) = 4 + 5 from rfl, nw4_add]
  simp only [nw_succ, nw_zero]
  norm_num
  ring

/-- The 25 window words at address 0 in SPEC's layout give exactly `capWindow`. -/
theorem window_pin {t : MachineState} {level : Nat} {cs : List (BitVec 256)}
    (c0 : nw t 0 4 = (capChild cs 0).toNat) (c1 : nw t 32 4 = (capChild cs 1).toNat)
    (c2 : nw t 64 4 = (capChild cs 2).toNat) (c3 : nw t 96 4 = (capChild cs 3).toNat)
    (c4 : nw t 128 4 = (capChild cs 4).toNat)
    (w20 : (t.getMem (bv 160)).toNat = (w64 (capChild cs 5) 0).toNat)
    (w21 : (t.getMem (bv 168)).toNat = (capConst level).toNat)
    (w22 : (t.getMem (bv 176)).toNat = (w64 (capChild cs 5) 1).toNat)
    (w23 : (t.getMem (bv 184)).toNat = (w64 (capChild cs 5) 3).toNat)
    (w24 : (t.getMem (bv 192)).toNat = (w64 (capChild cs 5) 2).toNat) :
    pin t 0 = capWindow level cs := by
  apply BitVec.eq_of_toNat_eq
  unfold pin
  rw [BitVec.toNat_ofNat, toNat_readBuffer_cast t 0 (show 200 = 8 * 25 from rfl),
    readBuffer_nw t 0 25 (by decide) (by norm_num),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (nw_lt t 0 25) (by norm_num [PERMUTATION_WIDTH])),
    nw25, capWindow_toNat, c0, c1, c2, c3, c4, w20, w21, w22, w23, w24]

end G93
