import Mathlib.Data.Nat.Bitwise
import CommitGolfCandidate.S16OpenExpressions
import CommitGolfCandidate.S16Layout
import CommitGolfCandidate.LateTrapdoor
namespace CommitGolfCandidate.S16.Machine.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Late (gapOffset)
abbrev W (n : Nat) := BitVec.ofNat 64 n
def wordAt (s : MachineState) (a : Nat) := s.getMem (W a)
def access_ok (base k : Nat) (bound : base+k≤MEMORY_BYTES) (small : base<2^64) (aligned : base%k=0) :
    accessValid (W base) k=true := by
  simp only [accessValid,rangeValid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,bound,aligned,decide_true,Bool.true_and]
theorem shifted (n k : Nat) : (BitVec.ofNat 64 n <<< k) = BitVec.ofNat 64 (n*2^k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mul_mod]

theorem shr (n k : Nat) (small : n<2^64) : (BitVec.ofNat 64 n >>> k) = BitVec.ofNat 64 (n/2^k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self ..) small)]

theorem table_sibling_address (base j : Nat) (bound : j<2^64) :
    W base + ((((W j >>> 1) <<< 1) + (W j >>> 1)) <<< 5) + (((W j &&& 1) ^^^ 1) <<< 5)=
      W (base+gapOffset (j ^^^ 1)) := by
  have low : (W j &&& 1)=W (j%2) := by
    change (BitVec.ofNat 64 j &&& BitVec.ofNat 64 (2^1-1))=_
    rw [←BitVec.ofNat_and,Nat.and_two_pow_sub_one_eq_mod]
  rw [low]
  unfold W
  rw [shr j 1 bound,shifted,←BitVec.ofNat_add,shifted,←BitVec.ofNat_add]
  change _ + ((BitVec.ofNat 64 (j%2) ^^^ BitVec.ofNat 64 1) <<< 5)=_
  rw [←BitVec.ofNat_xor,shifted,←BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  unfold gapOffset
  by_cases even : j%2=0
  · rw [even,Nat.xor_one_of_even (Nat.even_iff.mpr even)];simp;omega
  · rw [show j%2=1 by omega,Nat.xor_one_of_odd (n:=j) (Nat.odd_iff.mpr (by omega))];simp;omega

end CommitGolfCandidate.S16.Machine.Open
