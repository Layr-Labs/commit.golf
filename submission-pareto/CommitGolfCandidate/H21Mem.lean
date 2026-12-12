import CommitGolfCandidate.Layout2Memory
import CommitGolfCandidate.Layout2Helpers

/-! # H21: byte reads after byte and halfword stores, by natural addresses -/
namespace CommitGolfCandidate.H21
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate.Layout2 (byte addr)
open CommitGolfCandidate.Layout2Helpers (offset_nat align_eq)

theorem extract_replace_zero (w : Word) (pos j : Nat) (hpos : pos < 4) (hj : j < 8) :
    extractByte (replaceHalfword w pos 0) j = if j = 2*pos ∨ j = 2*pos+1 then 0 else extractByte w j := by
  interval_cases pos <;> interval_cases j <;> simp only [extractByte, replaceHalfword] <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp)

theorem byte_setByte (s : MachineState) (a q : Nat) (v : Byte) (ha : a < 2^64) (hq : q < 2^64) :
    byte (s.setByte (addr a) v) q = if q = a then v else byte s q := by
  unfold byte
  rw [Layout2.byte_store]
  by_cases e : q = a
  · subst e; simp
  · have : addr q ≠ addr a := by
      intro h; apply e
      have := congrArg BitVec.toNat h
      simp only [addr, BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt ha] at this
    simp [this, e]

theorem byte_setHalfword_zero (s : MachineState) (a q : Nat) (even : a % 2 = 0) (ha : a+2 ≤ 2^64) (hq : q < 2^64) :
    byte (s.setHalfword (addr a) 0) q = if q = a ∨ q = a+1 then 0 else byte s q := by
  unfold byte MachineState.setHalfword MachineState.getByte
  rw [align_eq a (by omega), offset_nat a (by omega), align_eq q hq, offset_nat q hq]
  by_cases same : q - q%8 = a - a%8
  · rw [same, MachineState.getMem_setMem_eq, extract_replace_zero _ _ _ (by omega) (by omega)]
    by_cases e : q = a ∨ q = a+1
    · rw [if_pos (by omega), if_pos e]
    · rw [if_neg (by omega), if_neg e]
  · rw [MachineState.getMem_setMem_ne]
    · rw [if_neg (by omega)]
    · intro h
      apply same
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (show q - q%8 < 2^64 by omega), Nat.mod_eq_of_lt (show a - a%8 < 2^64 by omega)] at this
      exact this

end CommitGolfCandidate.H21
