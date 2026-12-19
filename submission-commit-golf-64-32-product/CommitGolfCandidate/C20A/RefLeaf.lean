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

theorem refQ (b : Ctx) (m : Message) (i : Index) :
    qWord b (m i) = c3pQ b.o.compression (messageWords m i) := by
  unfold qWord c3pQ c3pQInput
  have e := literal8 (m i) 0
  simp only [zero_add,mul_zero] at e
  rw [←e];rfl
theorem refR (b : Ctx) (m : Message) (i : Index) :
    rWord b (m i) = c3pR b.o.compression (messageWords m i) := by
  unfold rWord c3pR c3pRInput
  exact congrArg b.o.compression (literal8 (m i) 24).symm
theorem refMid (m : Message) (i : Index) :
    BitVec.extractLsb' (n:=2048) 512 1024 (m i) = middle (messageWords m i) := by
  have e := catSlice (w:=2048) (l:=512) (r:=512) (m i) (64*8) (64*16) (by decide)
  rw [←literal8 (m i) 16,←literal8 (m i) 8] at e
  exact e.symm

theorem refLow (b : Ctx) (m : Message) (i : Index) :
    lowWord b (m i) = feed (c3pQ b.o.compression (messageWords m i)) := by
  unfold lowWord
  rw [refQ b m i]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [feed,lo,low240,BitVec.getLsbD_extractLsb',decide_eq_true hj,
    decide_eq_true (show j<176+64 by omega),Bool.true_and,zero_add]

theorem refWire (b : Ctx) (m : Message) (i : Index) :
    wire b (m i) i.val = input b.o.compression i (messageWords m i) (tableOf b i) := by
  have off : BitVec.ofNat 16 (outAt i.val) = offset i := by
    apply BitVec.eq_of_toNat_eq
    simp only [outAt,offset,BitVec.toNat_ofNat];omega
  have rem (v : Dg) : v.extractLsb' 64 176 = retained v := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [C18.retained,hi,low240,BitVec.getLsbD_extractLsb',decide_eq_true hj,
      decide_eq_true (show 64+j<240 by omega),Bool.true_and,zero_add]
  have b239 : BitVec.extractLsb' 1912 8 (m i) = msgByte239 (messageWords m i) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have h1 : (BitVec.extractLsb' 1912 8 (m i)).getLsbD j = (m i).getLsbD (1912 + j) := by
      simp [BitVec.getLsbD_extractLsb', hj]
    rw [h1]
    simp only [msgByte239, messageWords, BitVec.getLsbD_extractLsb', decide_eq_true hj,
      decide_eq_true (show 56+j < 64 by omega), Bool.true_and, show 64*29 + (56+j) = 1912 + j by omega]
  unfold wire
  rw [refQ b m i,refR b m i,refMid m i,off,rem]
  erw [b239]
  rfl

theorem twistEven (y : Reply) (u : Word) :
    twistWord y u 168 = ((y.extractLsb' 1344 256 ^^^ ((0 : BitVec 192) ++ u)) ++ y.extractLsb' 0 1344) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [twistWord,BitVec.getLsbD_xor,BitVec.getLsbD_shiftLeft,BitVec.zeroExtend,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',zero_add]
  by_cases h : j<1344
  · simp [hj,h]
  have he : 1344+(j-1344)=j := by omega
  by_cases l : j-1344<64
  · simp [hj,h,he,l,show j-1344<256 by omega,show j-1344<1600 by omega,show 8*168=1344 by decide]
  · simp [hj,h,he,l,show j-1344<256 by omega,show 8*168=1344 by decide,
      BitVec.getLsbD_of_ge u (j-1344) (by omega)]

theorem twistOdd (y : Reply) (u : Word) :
    twistWord y u 0 = y.extractLsb' 256 1344 ++ (y.extractLsb' 0 256 ^^^ ((0 : BitVec 192) ++ u)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [twistWord,mul_zero,BitVec.shiftLeft_zero,BitVec.getLsbD_xor,BitVec.zeroExtend,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',zero_add]
  by_cases l : j<64
  · simp [l,hj,show j<256 by omega]
  by_cases h : j<256
  · simp [l,hj,h,BitVec.getLsbD_of_ge u j (by omega)]
  · simp [hj,h,BitVec.getLsbD_of_ge u j (by omega),show j-256<1344 by omega,
      show 256+(j-256)=j by omega]

theorem refReply (b : Ctx) (m : Message) (i : Index) :
    reply b (m i) i.val = toggle i (lowWord b (m i))
      ((permOf b).forward (input b.o.compression i (messageWords m i) (tableOf b i))) := by
  unfold reply
  rw [refWire b m i]
  unfold win toggle c3pSplit c3pEven
  split
  · exact twistEven _ _
  · exact twistOdd _ _

theorem refDigest (b : Ctx) (m : Message) (i : Index) :
    (reply b (m i) i.val).extractLsb' (8*win i.val) 256 =
    tape b.o.compression (permOf b) m (tableOf b) i := by
  have w (y : Reply) : y.extractLsb' (8*win i.val) 256 = c3pDigestWindow i y := by
    unfold win c3pDigestWindow c3pEven;split <;> rfl
  rw [w,refReply,window_toggle,refLow];rfl

end C20A
