import CommitGolfCandidate.C7Run

/-! # C7: rewriting lemmas for symbolic execution on the abstract machine

Register values are kept in the normal form `BitVec.ofNat 64 n` with `n` a natural-number
expression; addresses are normalised to word indices. Every lemma here is an ordinary checked
equation; the simplifier only chains them. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open TwoPermutationPrototype TwoPermutationPrototype.RV64

set_option autoImplicit false

theorem AS.get_set_self (a : AS) {rd : Reg} (v : Word) (h : rd ≠ .x0) : (a.set rd v).get rd = v := by
  rw [AS.get_set, ite_eq_left ⟨rfl, h⟩]

theorem AS.get_set_ne (a : AS) {rd r : Reg} (v : Word) (h : r ≠ rd) : (a.set rd v).get r = a.get r := by
  rw [AS.get_set, ite_eq_right (fun e => h e.1)]

theorem AS.set_x0 (a : AS) (v : Word) : a.set .x0 v = a := rfl

theorem ww_same (m : Memory) (A : Nat) (v : Word) : writeWord m A v A = v := by
  simp [writeWord]

theorem ww_ne (m : Memory) {A X : Nat} (v : Word) (h : X ≠ A) : writeWord m A v X = m X := by
  simp [writeWord, h]

theorem ofNat_toNat_lt (n : Nat) (h : n < 18446744073709551616) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem shl_ofNat {w : Nat} (n k : Nat) : BitVec.ofNat w n <<< k = BitVec.ofNat w (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem shr_ofNat (n k : Nat) (h : n < 18446744073709551616) :
    BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) h)]

theorem and1_ofNat (n : Nat) (h : n < 18446744073709551616) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 1 = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.and_one_is_mod]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem sub_ofNat (a b : Nat) (h : b ≤ a) (ha : a < 18446744073709551616) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : b < 18446744073709551616)]
  show (18446744073709551616 - b + a) % 18446744073709551616 = (a - b) % 18446744073709551616
  omega

/-- Symbolic evaluation of straight runs: `c7sym [extra facts]`. -/
syntax "c7sym" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| c7sym [$ls,*]) =>
    `(tactic| simp (disch := first | decide | omega) only [arun_cons, arun_nil, astep, ea, AS.get_set_self,
      AS.get_set_ne, AS.set_x0, AS.get_x0, AS.m_set, AS.m_st8, AS.get_st8, ww_same, ww_ne, signExtend12,
      BitVec.reduceSignExtend, BitVec.reduceZeroExtend, BitVec.reduceShiftLeft, BitVec.reduceSetWidth,
      BitVec.ofNat_add_ofNat, ofNat_toNat_lt, Nat.mul_add_div, shl_ofNat, BitVec.reduceToNat, Nat.reducePow,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod, Nat.add_zero, Nat.mul_div_cancel_left, and_true, true_and, and_self, $ls,*])

end CommitGolfCandidate.C7
