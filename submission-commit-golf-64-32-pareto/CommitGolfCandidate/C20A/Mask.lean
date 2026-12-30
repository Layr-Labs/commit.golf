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
    rd (put m (a+22) (0 : BitVec 16)) a 256 = keepLow 240 v := by
  subst v
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_keepLow _ _ _ hj,bit_rd _ _ hj,bit_rd _ _ hj,put]
  split
  · rename_i hit
    simp only [show ¬(j < 128) by omega, show j < 192 by omega, show ¬(j + 64 < 240) by omega,
      ↓reduceIte, decide_false, Bool.false_and]
    exact BitVec.getLsbD_zero
  · rename_i miss
    by_cases h1 : j < 128
    · simp [h1, show j < 240 by omega]
    · by_cases h2 : j < 192
      · simp [h1, h2, show j + 64 < 240 by omega]
      · simp [h1, h2, show j - 64 < 240 by omega]

def trunc238 (m : Mem) (a : Nat) :=
  put m (a+20) ((((rd m (a+20) 16).zeroExtend 64) &&& (16383 : Word)).truncate 32)

theorem cut238 {m : Mem} {a : Nat} {v : Dg} (e : rd m a 256 = v) :
    rd (trunc238 m a) a 256 = keepLow 238 v := by
  subst v
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_keepLow _ _ _ hj,bit_rd _ _ hj,bit_rd _ _ hj,trunc238,put]
  split
  · rename_i hit
    rw [BitVec.truncate,BitVec.getLsbD_setWidth,decide_eq_true (show 8*a+j-8*(a+20)<32 by omega),
      Bool.true_and,BitVec.getLsbD_and,BitVec.zeroExtend,BitVec.getLsbD_setWidth,
      show (16383 : Word)=BitVec.ofNat 64 (2^14-1) by decide,BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one,decide_eq_true (show 8*a+j-8*(a+20)<64 by omega),
      Bool.true_and,Bool.true_and]
    simp only [show ¬(j < 128) by omega, show j < 192 by omega, ↓reduceIte]
    by_cases lo : j < 174
    · rw [bit_rd _ _ (by omega),show 8*(a+20)+(8*a+j-8*(a+20))=8*a+j by omega]
      simp [show j + 64 < 238 by omega, show 8*a+j-8*(a+20) < 14 by omega, show 8*a+j-8*(a+20) < 16 by omega]
    · simp [show ¬(j + 64 < 238) by omega, show ¬(8*a+j-8*(a+20) < 14) by omega]
  · rename_i miss
    by_cases h1 : j < 128
    · simp [h1, show j < 238 by omega]
    · by_cases h2 : j < 192
      · simp [h1, h2, show j + 64 < 238 by omega]
      · simp [h1, h2, show j - 64 < 238 by omega]

def truncTop (m : Mem) (a w : Nat) :=
  put m (a+16) (rd m (a+16) 64 &&& BitVec.ofNat 64 (2^(w-192)-1))

theorem cutTop {m : Mem} {a w : Nat} {v : Dg} (lo : 192 ≤ w) (e : rd m a 256 = v) :
    rd (truncTop m a w) a 256 = keepLow w v := by
  subst v
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_keepLow _ _ _ hj,bit_rd _ _ hj,bit_rd _ _ hj,truncTop,put]
  split
  · rename_i hit
    rw [BitVec.getLsbD_and,bit_rd _ _ (by omega),BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one,decide_eq_true (show 8*a+j-8*(a+16)<64 by omega),
      Bool.true_and,show 8*(a+16)+(8*a+j-8*(a+16))=8*a+j by omega,
      Bool.and_comm]
    simp only [show ¬(j < 128) by omega, show j < 192 by omega, ↓reduceIte]
    by_cases h : j + 64 < w
    · simp [h,show 8*a+j-8*(a+16)<w-192 by omega]
    · simp [h,show ¬8*a+j-8*(a+16)<w-192 by omega]
  · rename_i miss
    by_cases h1 : j < 128
    · simp [h1, show j < w by omega]
    · by_cases h2 : j < 192
      · omega
      · simp [h1, h2, show j - 64 < w by omega]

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

def Clean (v : Dg) : Prop := v.extractLsb' 176 16 = 0

theorem cleanKeep {w : Nat} (v : Dg) (hw : w ≤ 240) : Clean (keepLow w v) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb',bit_keepLow _ _ _ (by omega)]
  simp [show ¬(176+j < 128) by omega, show 176+j < 192 by omega, show ¬(176+j+64 < w) by omega]

end C20A
