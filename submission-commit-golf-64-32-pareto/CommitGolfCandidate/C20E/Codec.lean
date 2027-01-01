import CommitGolfCandidate.C20B.Streams
import CommitGolfCandidate.C20C.Levels
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- Absolute bit address in the checker. -/
def bitAt (s : MachineState) (p : Nat) := (s.getMem (bv (8*(p/64)))).getLsbD (p%64)

theorem bit_byte (s : MachineState) (p : Nat) :
    bitAt s p = (s.getByte (bv (p/8))).getLsbD (p%8) := by
  have e := C20B.byte_aligned s 0 (p/8) (by decide)
  simp only [Nat.zero_add] at e
  rw [bv,e,BitVec.getLsbD_extractLsb',decide_eq_true (by omega : p%8 < 8),Bool.true_and]
  rw [show p/8/8=p/64 by omega, show 8*(p/8%8)+p%8=p%64 by omega]
  rfl

theorem byte_bit (l : List Bool) {j : Nat} (hj : j < 8) :
    (byteOfBits l).getLsbD j = l.getD j false := by
  have e : byteOfBits l = (BitVec.ofBoolListLE l).setWidth 8 := by
    apply C20B.byte_of_bits_eq
    intro i hi
    simp [hi]
  rw [e]
  simp [hj]

theorem bytes_bit (l : List Bool) (j : Nat) :
    ((bitsToBytes l)[j/8]?.getD 0).getLsbD (j%8) = l.getD j false := by
  by_cases h : j/8 < (bitsToBytes l).length
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
    simp only [bitsToBytes,List.getElem_map,List.getElem_range]
    rw [byte_bit _ (by omega),List.getD_eq_getElem?_getD,List.getElem?_drop,
      show 8*(j/8)+j%8=j by omega];rfl
  · rw [List.getElem?_eq_none (by omega : (bitsToBytes l).length ≤ j/8)]
    simp only [bitsToBytes,List.length_map,List.length_range] at h
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : l.length ≤ j)]
    simp

/-- Byte addresses in stream A, absolute bit addresses in stream B. The
tail includes zero padding through the whole last machine word. -/
structure Decoder (s : MachineState) (A Q : Nat) (fs : Fields) : Prop where
  align : A%8 = 0
  low : proofBase ≤ A
  sep : 8*A+(fastBits fs).length ≤ Q
  lim : Q + (slowBits fs).length + 128 ≤ 68719476736*8
  fast : ∀ j, j < (fastBits fs).length → bitAt s (8*A+j) = (fastBits fs).getD j false
  slow : ∀ j, j < (slowBits fs).length + 64 → bitAt s (Q+j) = (slowBits fs).getD j false

theorem Decoder.move {s t : MachineState} {A Q : Nat} {fs : Fields}
    (h : Decoder s A Q fs)
    (mem : ∀ a, a%8=0 → a+8 ≤ W64 → proofBase ≤ a → t.getMem (bv a) = s.getMem (bv a)) :
    Decoder t A Q fs := by
  have lo := h.low
  have sep := h.sep
  have lim := h.lim
  have e (x : Nat) (l : 8*proofBase ≤ x) (u : x < 68719476736*8) :
      bitAt t x = bitAt s x := by
    unfold bitAt
    rw [mem _ (by omega) (by omega) (by unfold proofBase at *;omega)]
  refine ⟨h.align,lo,sep,lim,?_,?_⟩
  · intro j hj; exact (e _ (by omega) (by omega)).trans (h.fast j hj)
  · intro j hj; exact (e _ (by omega) (by omega)).trans (h.slow j hj)

theorem Decoder.drop {s : MachineState} {A Q : Nat} {xs ys : Fields}
    (h : Decoder s A Q (xs++ys)) :
    Decoder s (A+8*widths (· / 64) xs) (Q+widths (· % 64) xs) ys := by
  have f : fastBits (xs++ys) = fastBits xs ++ fastBits ys := List.flatMap_append
  have g : slowBits (xs++ys) = slowBits xs ++ slowBits ys := List.flatMap_append
  have len := C20B.fast_length xs
  have l : (slowBits xs).length = widths (· % 64) xs := (sections xs).2
  obtain ⟨al,lo,sep,lim,fast,slow⟩ := h
  rw [f,List.length_append] at sep
  rw [g,List.length_append] at lim
  rw [f,List.length_append] at fast
  rw [g,List.length_append] at slow
  refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
  · intro j hj
    rw [show 8*(A+8*widths (· / 64) xs)+j=8*A+((fastBits xs).length+j) by omega,
      fast _ (by omega), List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left];rfl
  · intro j hj
    rw [show Q+widths (· % 64) xs+j=Q+((slowBits xs).length+j) by omega,
      slow _ (by omega), List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left];rfl

theorem Decoder.tail {s : MachineState} {A Q w : Nat} {v : Digest} {fs : Fields}
    (h : Decoder s A Q ((w,v)::fs)) : Decoder s (A+8*(w/64)) (Q+w%64) fs := by
  simpa [widths] using Decoder.drop (xs := [(w,v)]) (ys := fs) h

end C20E
