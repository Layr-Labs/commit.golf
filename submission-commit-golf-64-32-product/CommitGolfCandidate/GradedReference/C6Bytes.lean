import CommitGolfCandidate.GradedReference.C6Absint
import RiscvZkvm.Rv64.Logic.ByteOps

/-! # C6: byte-granular memory facts for the official machine -/

namespace GradedParent.C6
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option autoImplicit false

theorem extractByte_replaceByte_ne (w : Word) (b : BitVec 8) {j k : Nat} (hj : j < 8) (_hk : k < 8)
    (hne : j ≠ k) : extractByte (replaceByte w k b) j = extractByte w j := by
  unfold extractByte replaceByte
  ext i hi
  simp
  have h64 : j * 8 + i < 64 := by omega
  by_cases hlt : j * 8 + i < k * 8
  · simp [h64, hlt]
  · have hge : 8 ≤ j * 8 + i - k * 8 := by omega
    have e1 : (255#64).getLsbD (j * 8 + i - k * 8) = false := by
      rw [BitVec.getLsbD_ofNat]
      simp only [Bool.and_eq_false_iff]
      right
      apply Nat.testBit_lt_two_pow
      calc 255 < 2 ^ 8 := by norm_num
        _ ≤ 2 ^ (j * 8 + i - k * 8) := Nat.pow_le_pow_right (by norm_num) hge
    have e2 : b.getLsbD (j * 8 + i - k * 8) = false := BitVec.getLsbD_of_ge b _ hge
    simp [h64, hlt, e1, e2]

/-- The byte at `m`. -/
def mb (st : MachineState) (m : Nat) : BitVec 8 := st.getByte (BitVec.ofNat 64 m)

theorem byteOffset_ofNat {m : Nat} (h : m < 18446744073709551616) : byteOffset (BitVec.ofNat 64 m) = m % 8 := by
  rw [byteOffset_mod, BitVec.toNat_ofNat, two_pow_64, Nat.mod_eq_of_lt h]

theorem align_ofNat {m : Nat} (h : m < 18446744073709551616) :
    alignToDword (BitVec.ofNat 64 m) = BitVec.ofNat 64 (m - m % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [align_toNat]
  simp only [BitVec.toNat_ofNat, two_pow_64]
  omega

/-- Read-after-write for single bytes at small addresses. -/
theorem getByte_setByte (st : MachineState) {a m : Nat} (ha : a < 18446744073709551616)
    (hm : m < 18446744073709551616) (b : BitVec 8) :
    (st.setByte (BitVec.ofNat 64 a) b).getByte (BitVec.ofNat 64 m) =
      if a = m then b else st.getByte (BitVec.ofNat 64 m) := by
  unfold MachineState.getByte MachineState.setByte
  simp only [MachineState.getMem, MachineState.setMem, align_ofNat ha, align_ofNat hm,
    byteOffset_ofNat ha, byteOffset_ofNat hm]
  by_cases hblk : a - a % 8 = m - m % 8
  · rw [hblk]
    simp only [beq_self_eq_true, ite_true]
    by_cases hmod : a % 8 = m % 8
    · have : a = m := by omega
      subst this
      simp only [ite_true]
      exact extractByte_replaceByte_same _ ⟨a % 8, Nat.mod_lt _ (by norm_num)⟩ b
    · have : a ≠ m := fun e => hmod (by rw [e])
      simp only [this, ite_false]
      rw [← hblk]
      exact extractByte_replaceByte_ne _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
        (Ne.symm hmod)
  · have hne : BitVec.ofNat 64 (m - m % 8) ≠ BitVec.ofNat 64 (a - a % 8) := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, two_pow_64] at this
      omega
    have : a ≠ m := fun e => hblk (by rw [e])
    simp only [beq_iff_eq, hne, ite_false, this]

/-- A byte read is unaffected by a doubleword store into a different doubleword. -/
theorem getByte_setMem_far (st : MachineState) {m : Nat} (hm : m < 18446744073709551616) (x v : Word)
    (hx : x ≠ BitVec.ofNat 64 (m - m % 8)) :
    (st.setMem x v).getByte (BitVec.ofNat 64 m) = st.getByte (BitVec.ofNat 64 m) := by
  unfold MachineState.getByte
  simp only [MachineState.getMem, MachineState.setMem, align_ofNat hm]
  have : (BitVec.ofNat 64 (m - m % 8) == x) = false := by
    simp only [beq_eq_false_iff_ne]; exact fun e => hx e.symm
  simp only [this, Bool.false_eq_true, ite_false]

end GradedParent.C6
