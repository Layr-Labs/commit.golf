import CommitGolf.Riscv
import Mathlib.Tactic
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

def mergeWord (r : Nat) (v p : Word) := if r=0 then v else (v <<< r) ||| p
def restWord (r n : Nat) (v merged : Word) :=
  if r+n<64 then (merged <<< (64-(r+n))) >>> (64-(r+n))
  else (v <<< (64-n)) >>> (128-r-n)

theorem bitMerge (v p : Word) {r j : Nat} (j64 : j<64)
    (zero : r≤j → r≠0 → p.getLsbD j=false) :
    (mergeWord r v p).getLsbD j=if j<r then p.getLsbD j else v.getLsbD (j-r) := by
  by_cases z:r=0
  · subst r;simp [mergeWord]
  simp only [mergeWord,if_neg z,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,j64,decide_true,Bool.true_and]
  by_cases lo:j<r
  · simp [lo]
  · simp [lo,zero (by omega) z]
theorem bitRest (r n j : Nat) (v merge : Word) (hr : r<64) (hn : 0<n ∧ n≤64) (hj : j<64)
    (nonzero : (r+n)%64≠0) :
    (restWord r n v merge).getLsbD j =
      if j<(r+n)%64 then (if r+n<64 then merge.getLsbD j else v.getLsbD (64-r+j)) else false := by
  by_cases low:r+n<64
  · simp only [restWord,if_pos low,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,Nat.mod_eq_of_lt low]
    by_cases yes:j<r+n <;> simp [yes,show (64-(r+n)+j<64)↔j<r+n by omega]
  · simp only [restWord,if_neg low,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]
    by_cases yes:j<(r+n)%64
    · simp only [if_pos yes,show 128-r-n+j<64 by omega,show ¬128-r-n+j<64-n by omega,decide_true,decide_false,Bool.not_false,Bool.true_and]
      congr 1;omega
    · simp [yes,show ¬128-r-n+j<64 by omega]
theorem bitOfByte (v : Word) (k b : Nat) (hb : b<8) :
    (extractByte v k).getLsbD b=v.getLsbD (8*k+b) := by
  simp [extractByte,hb,Nat.mul_comm,Nat.add_comm]
end CommitGolfCandidate.S10
