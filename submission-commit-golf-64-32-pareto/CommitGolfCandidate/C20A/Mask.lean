import CommitGolfCandidate.C20A.Wires

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

attribute [local irreducible] rd put

/-! All three normalization idioms of the commit program. -/
theorem cut240 {m : Mem} {a : Nat} {v : Dg} (e : rd m a 256 = v) :
    rd (put m (a+30) (0 : BitVec 16)) a 256 = keepLow 240 v := by
  subst v
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_keepLow _ _ _ hj,bit_rd _ _ hj,bit_rd _ _ hj,put]
  split
  · simp [show ¬j<240 by omega]
  · simp [show j<240 by omega]

def trunc238 (m : Mem) (a : Nat) :=
  put m (a+28) ((((rd m (a+28) 16).zeroExtend 64) &&& (32767 : Word)).truncate 32)

theorem cut238 {m : Mem} {a : Nat} {v : Dg} (e : rd m a 256 = v) :
    rd (trunc238 m a) a 256 = keepLow 239 v := by
  subst v
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_keepLow _ _ _ hj,bit_rd _ _ hj,bit_rd _ _ hj,trunc238,put]
  split
  · rename_i hit
    rw [BitVec.truncate,BitVec.getLsbD_setWidth,decide_eq_true (show 8*a+j-8*(a+28)<32 by omega),
      Bool.true_and,BitVec.getLsbD_and,BitVec.zeroExtend,BitVec.getLsbD_setWidth,
      show (32767 : Word)=BitVec.ofNat 64 (2^15-1) by decide,BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one,decide_eq_true (show 8*a+j-8*(a+28)<64 by omega),
      Bool.true_and,Bool.true_and]
    by_cases lo : j<239
    · rw [bit_rd _ _ (by omega),show 8*(a+28)+(8*a+j-8*(a+28))=8*a+j by omega]
      simp [lo,show 8*a+j-8*(a+28)<15 by omega]
    · simp [lo,show ¬8*a+j-8*(a+28)<15 by omega]
  · simp [show j<239 by omega]

def truncTop (m : Mem) (a w : Nat) :=
  put m (a+24) (rd m (a+24) 64 &&& BitVec.ofNat 64 (2^(w-192)-1))

theorem cutTop {m : Mem} {a w : Nat} {v : Dg} (lo : 192 ≤ w) (e : rd m a 256 = v) :
    rd (truncTop m a w) a 256 = keepLow w v := by
  subst v
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_keepLow _ _ _ hj,bit_rd _ _ hj,bit_rd _ _ hj,truncTop,put]
  split
  · rename_i hit
    rw [BitVec.getLsbD_and,bit_rd _ _ (by omega),BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one,decide_eq_true (show 8*a+j-8*(a+24)<64 by omega),
      Bool.true_and,show 8*(a+24)+(8*a+j-8*(a+24))=8*a+j by omega,
      Bool.and_comm]
    by_cases h : j < w
    · simp [h,show 8*a+j-8*(a+24)<w-192 by omega]
    · simp [h,show ¬8*a+j-8*(a+24)<w-192 by omega]
  · simp [show j<w by omega]

def hashAt (b : Ctx) (m : Mem) (a y : Nat) :=
  put m y (show Dg from b.o.compression (rd m a 512))

theorem hashFrame (b : Ctx) (m : Mem) (a y : Nat) : Frame m (hashAt b m a y) y (y+32) :=
  Frame.write (w := 256) le_rfl (by omega)
theorem hashRead (b : Ctx) (m : Mem) (a y : Nat) :
    rd (hashAt b m a y) y 256 = b.o.compression (rd m a 512) := selfRead _ _ _

theorem highCutFrame (m : Mem) (y w : Nat) : Frame m (truncTop m y w) y (y+32) :=
  Frame.write (by omega) (by omega)

theorem softHash (b : Ctx) (tree : Tree) (m : Mem) (n : Nat) (a : Nat)
    (left : rd m a 256 = tree (2*n)) (right : rd m (a+32) 256 = tree (2*n+1)) :
    b.o.compression (rd m a 512) = pairHash b tree n := by
  have in' := splitAt _ _ _ _ _ (by omega) right left
  unfold pairHash
  exact congrArg b.o.compression in'

def Clean (v : Dg) : Prop := v.extractLsb' 240 16 = 0

theorem cleanKeep {w : Nat} (v : Dg) (hw : w ≤ 240) : Clean (keepLow w v) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb',bit_keepLow _ _ _ (by omega)]
  simp [show ¬240+j<w by omega]

end C20A
