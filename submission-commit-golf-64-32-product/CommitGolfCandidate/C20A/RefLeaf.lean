import CommitGolfCandidate.C20A.Wires
import CommitGolfCandidate.C18.Trapdoor

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2048
set_option exponentiation.threshold 2048

open GradedParent GradedParent.C8 GradedTwoPermutation GradedTwoPermutation.Sampling
open GradedTwoPermutation.Sampling.C18
attribute [local irreducible] rd put

def ix (n : Nat) : Index := ⟨n % 16777216,Nat.mod_lt _ (by decide)⟩
def messages (m : Message) : MessageAt := fun n => m (ix n)
def tableOf (b : Ctx) : CompleteSaltTape120 := fun i => b.w i.val
def permOf (b : Ctx) := BiPermutation.equiv GradedTwoPermutation.Sampling.Block b.o.permutation
def refTree (b : Ctx) (m : Message) : Tree :=
  gradedHeap b.o.compression (tape b.o.compression (permOf b) m (tableOf b))

theorem index (i : Index) : ix i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem catSlice {l w r : Nat} (v : BitVec w) (a p : Nat) (h : p=a+l) :
    v.extractLsb' p r ++ v.extractLsb' a l = v.extractLsb' a (r+l) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb',decide_eq_true hj,Bool.true_and,BitVec.getLsbD_append]
  split
  · rename_i he;rw [BitVec.getLsbD_extractLsb',decide_eq_true he,Bool.true_and]
  · rw [BitVec.getLsbD_extractLsb',decide_eq_true (show j-l<r by omega),Bool.true_and,
        show p+(j-l)=a+j by omega]

theorem literal8 (v : BitVec 2048) (n : Nat) :
    packWords8 (fun j => v.extractLsb' (64*(n+j.val)) 64) = v.extractLsb' (64*n) 512 := by
  simp only [packWords8,packDigestWords]
  rw [catSlice (l:=64) (r:=64) v (64*(n+6)) (64*(n+7)) (by omega),
      catSlice (l:=64) (r:=128) v (64*(n+5)) (64*(n+6)) (by omega),
      catSlice (l:=64) (r:=192) v (64*(n+4)) (64*(n+5)) (by omega),
      catSlice (l:=64) (r:=64) v (64*(n+2)) (64*(n+3)) (by omega),
      catSlice (l:=64) (r:=128) v (64*(n+1)) (64*(n+2)) (by omega),
      catSlice (l:=64) (r:=192) v (64*(n+0)) (64*(n+1)) (by omega),
      catSlice (l:=256) (r:=256) v (64*(n+0)) (64*(n+4)) (by omega), Nat.add_zero]

theorem refQ' (b : Ctx) (m : Message) (i : Index) :
    qWord b (m i) i.val = qDig b.o.compression i (messageWords m i) := by
  unfold qWord qDig qInput c3pQInput c3pRInput
  by_cases he : i.val % 2 = 0
  · simp only [he, show c3pEven i from he, ↓reduceIte]
    have e := literal8 (m i) 0; simp only [zero_add,mul_zero] at e; rw [←e]; rfl
  · simp only [he, show ¬c3pEven i by unfold c3pEven; omega, ↓reduceIte]
    exact congrArg b.o.compression (literal8 (m i) 24).symm

theorem refR' (b : Ctx) (m : Message) (i : Index) :
    rWord b (m i) i.val = rDig b.o.compression i (messageWords m i) := by
  unfold rWord rDig rInput c3pRInput
  by_cases he : i.val % 2 = 0
  · simp only [he, show c3pEven i from he, ↓reduceIte]
    exact congrArg b.o.compression (literal8 (m i) 24).symm
  · simp only [he, show ¬c3pEven i by unfold c3pEven; omega, ↓reduceIte]
    exact congrArg b.o.compression (literal8 (m i) 16).symm

theorem refMid (m : Message) (i : Index) :
    BitVec.extractLsb' (n:=2048) 512 1024 (m i) = middle (messageWords m i) := by
  have e := catSlice (w:=2048) (l:=512) (r:=512) (m i) (64*8) (64*16) (by decide)
  rw [←literal8 (m i) 16,←literal8 (m i) 8] at e
  exact e.symm

theorem refMidOdd (m : Message) (i : Index) :
    BitVec.extractLsb' (n:=2048) 0 1024 (m i) = middleOdd (messageWords m i) := by
  have e := catSlice (w:=2048) (l:=512) (r:=512) (m i) (64*0) (64*8) (by decide)
  rw [←literal8 (m i) 8,←literal8 (m i) 0] at e
  exact e.symm

theorem refLow (b : Ctx) (m : Message) (i : Index) :
    lowWord b (m i) i.val = feedB (!decide (c3pEven i)) (qDig b.o.compression i (messageWords m i)) := by
  unfold lowWord feedB
  rw [refQ' b m i]
  by_cases he : i.val % 2 = 0
  · rw [if_pos he, if_neg (by unfold c3pEven; simp [he])]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [lo,low240,BitVec.getLsbD_extractLsb',decide_eq_true hj,
      decide_eq_true (show j<176+64 by omega),Bool.true_and,zero_add]
  · rw [if_neg he, if_pos (by unfold c3pEven; simp [he])]

theorem refWire (b : Ctx) (m : Message) (i : Index) :
    wire b (m i) i.val = input b.o.compression i (messageWords m i) (tableOf b i) := by
  have off : BitVec.ofNat 16 (outAt i.val) = offset i := by
    apply BitVec.eq_of_toNat_eq
    simp only [outAt,offset,BitVec.toNat_ofNat];omega
  have rem (v : Dg) : v.extractLsb' 64 176 = retainedB false v := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [retainedB,Bool.false_eq_true,↓reduceIte,hi,low240,BitVec.getLsbD_extractLsb',
      decide_eq_true hj,decide_eq_true (show 64+j<240 by omega),Bool.true_and,zero_add]
  unfold wire input
  by_cases he : i.val % 2 = 0
  · rw [if_pos he, if_pos (by unfold c3pEven; omega)]
    unfold inputEven
    have hq : qWord b (m i) i.val = c3pQ b.o.compression (messageWords m i) := by
      rw [refQ']; unfold qDig qInput; rw [if_pos (by unfold c3pEven; omega)]; rfl
    have hr : rWord b (m i) i.val = c3pR b.o.compression (messageWords m i) := by
      rw [refR']; unfold rDig rInput; rw [if_pos (by unfold c3pEven; omega)]; rfl
    rw [hq, hr, refMid m i, off, rem]; rfl
  · rw [if_neg he, if_neg (by unfold c3pEven; omega)]
    unfold inputOdd
    rw [refQ' b m i, refR' b m i, refMidOdd m i, off]; rfl

theorem leafForm_even (y : BitVec 1600) (u : BitVec 64) :
    (y.extractLsb' (8*168) 64 ^^^ u) ++ y.extractLsb' (8*176) 192 =
      rotr (y.extractLsb' 1344 256 ^^^ ((0 : BitVec 192) ++ u)) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [rotr, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor]
  by_cases h : j < 192
  · simp only [h, ↓reduceIte]
    simp [show j < 192 from h, show ¬ (64 + j < 64) by omega, show 64 + j < 256 by omega,
      show 64 + j - 64 = j by omega, show 1344 + (64 + j) = 8*176 + j by omega]
  · simp only [h, ↓reduceIte]
    simp [show j - 192 < 64 by omega, show 0 + (j - 192) < 64 by omega,
      show 1344 + (0 + (j-192)) = 8*168 + (j-192) by omega]
    intro; omega
theorem leafForm_odd (y : BitVec 1600) (u : BitVec 64) :
    y.extractLsb' 0 192 ++ (y.extractLsb' (8*24) 64 ^^^ u) =
      rotl (y.extractLsb' 0 256) ^^^ ((0 : BitVec 192) ++ u) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [rotl, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor]
  by_cases h : j < 64
  · simp only [h, ↓reduceIte]
    simp only [h, decide_true, Bool.true_and, Nat.zero_add, show 192 + j < 256 by omega,
      show 8*24 + j = 192+j by omega]
  · simp only [h, ↓reduceIte]
    simp [show j - 64 < 192 by omega]
    intro; omega

theorem refReply (b : Ctx) (m : Message) (i : Index) :
    reply b (m i) i.val =
      (permOf b).forward (input b.o.compression i (messageWords m i) (tableOf b i)) := by
  unfold reply
  rw [refWire b m i]
  rfl

theorem refDigest (b : Ctx) (m : Message) (i : Index) :
    leafVal b (m i) i.val = tape b.o.compression (permOf b) m (tableOf b) i := by
  unfold leafVal foldWord tape C18.digest maskB
  rw [refLow, refReply]
  unfold C18.rot C18.window win c3pDigestWindow c3pEven
  by_cases e : i.val % 2 = 0
  · rw [if_pos e, if_pos e, if_pos e, if_pos e, if_pos e]
    exact leafForm_even _ _
  · rw [if_neg e, if_neg e, if_neg e, if_neg e, if_neg e]
    exact leafForm_odd _ _

theorem foldWindow (i : Index) (r : GradedTwoPermutation.Sampling.Block) :
    r.extractLsb' (8*win i.val) 64 = lo 192 64 (C18.window i r) := by
  unfold C18.window win c3pDigestWindow c3pEven lo
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases e : i.val % 2 = 0
  · simp only [e, ↓reduceIte, c3pEvenDigest, BitVec.getLsbD_extractLsb', decide_eq_true hj,
      Bool.true_and]
    simp [show j < 256 by omega]
  · simp only [e, ↓reduceIte, rotl, outputDigest, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      decide_eq_true hj, Bool.true_and]
    simp [hj, show 192 + j < 256 by omega]

theorem refFold (b : Ctx) (m : Message) (i : Index) :
    foldWord b (m i) i.val = lo 192 64 (C18.window i (reply b (m i) i.val)) ^^^
      feedB (!decide (c3pEven i)) (qDig b.o.compression i (messageWords m i)) := by
  unfold foldWord
  rw [refLow]
  exact congrArg (· ^^^ feedB (!decide (c3pEven i)) (qDig b.o.compression i (messageWords m i))) (foldWindow i _)

end C20A
