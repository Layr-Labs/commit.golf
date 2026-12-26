import CommitGolfCandidate.C20B.Append

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

/-! Four 48-bit remainders, regrouped into three complete words before insertion.
`WordBits` gives zero padding above each piece, including the incoming carry. -/
def wholeBits (v : Word) := (List.range 64).map v.getLsbD

@[simp] theorem whole_length (v : Word) : (wholeBits v).length = 64 := by simp [wholeBits]

theorem whole_bits (v : Word) : WordBits v (wholeBits v) := by
  intro j hj
  simp [wholeBits,List.getD_eq_getElem?_getD,hj]

theorem WordBits.fuse {a b : Word} {xs ys : List Bool} (x : WordBits a xs) (y : WordBits b ys) :
    WordBits (a ||| (b <<< xs.length)) (xs ++ ys) := by
  intro j hj
  rw [List.getD_eq_getElem?_getD,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,x j hj]
  by_cases h : j < xs.length
  · rw [List.getElem?_append_left h]
    simp [List.getD_eq_getElem?_getD,h]
  · rw [List.getElem?_append_right (by omega),y _ (by omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none_iff.mpr (by omega : xs.length ≤ j),hj,h]

theorem WordBits.skip {a : Word} {xs : List Bool} (x : WordBits a xs) (h : xs.length ≤ 64) (n : Nat) :
    WordBits (a >>> n) (xs.drop n) := by
  intro j hj
  rw [BitVec.getLsbD_ushiftRight,List.getD_eq_getElem?_getD,List.getElem?_drop]
  by_cases hj' : n+j < 64
  · rw [x _ hj',List.getD_eq_getElem?_getD]
  · rw [BitVec.getLsbD_of_ge a _ (by omega),List.getElem?_eq_none_iff.mpr (by omega)];rfl

theorem regroup {a b : Word} {xs ys : List Bool} (x : WordBits a xs) (y : WordBits b ys)
    (small : xs.length ≤ 64) (big : 64 ≤ xs.length + ys.length) :
    xs ++ ys = wholeBits (a ||| (b <<< xs.length)) ++ ys.drop (64-xs.length) := by
  have first64 : (xs++ys).take 64 = wholeBits (a ||| (b <<< xs.length)) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left big]
    · intro j hj h'
      have hj' : j < 64 := by simpa using h'
      have ok := x.fuse y j hj'
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)] at ok
      simpa [wholeBits] using ok.symm
  rw [← first64,← show (xs++ys).drop 64 = ys.drop (64-xs.length) by rw [List.drop_append,List.drop_eq_nil_of_le small,List.nil_append]]
  exact (List.take_append_drop _ _).symm

theorem regroup4 {a b c d : Word} {xs ys zs ws : List Bool}
    (x : WordBits a xs) (y : WordBits b ys) (z : WordBits c zs) (w : WordBits d ws)
    (lx : xs.length = 48) (ly : ys.length = 48) (lz : zs.length = 48) (lw : ws.length = 48) :
    xs ++ ys ++ zs ++ ws = wholeBits (a ||| (b <<< (48 : Nat))) ++
      wholeBits ((b >>> (16 : Nat)) ||| (c <<< (32 : Nat))) ++
      wholeBits ((c >>> (32 : Nat)) ||| (d <<< (16 : Nat))) := by
  have eq1 := regroup x y (by omega) (by omega)
  have eq2 := regroup (y.skip (by omega) 16) z (by simp [ly]) (by simp [ly,lz])
  have eq3 := regroup (z.skip (by omega) 32) w (by simp [lz]) (by simp [lz,lw])
  simp only [lx,ly,lz,List.length_drop,Nat.reduceSub,List.drop_eq_nil_of_le (show ws.length ≤ 48 by omega),List.append_nil] at eq1 eq2 eq3
  rw [eq1,List.append_assoc _ _ zs,eq2,List.append_assoc _ _ ws,List.append_assoc _ _ ws,eq3,List.append_assoc]

theorem put_word {s : MachineState} {b : Nat} {xs : List Bool} {v carry : Word}
    (prev : Written s b xs) (prior : WordBits carry (remainder xs))
    (write : wordAt s (cursorAt b xs) = carry ||| (v <<< (xs.length%64))) :
    Written s b (xs ++ wholeBits v) ∧ WordBits (v >>> (64-xs.length%64)) (remainder (xs++wholeBits v)) := by
  have n : (xs ++ wholeBits v).length/64 = xs.length/64 + 1 := by rw [List.length_append,whole_length]; omega
  constructor
  · refine prev.extend ?_
    intro k lo hi
    rw [show k=xs.length/64 by omega,pending_append,show b+8*(xs.length/64)=cursorAt b xs from rfl,write,← remainder_size]
    exact prior.fuse (whole_bits v)
  · rw [remainder,n,Nat.mul_add,Nat.mul_one,← List.drop_drop,pending_append,← remainder_size,
      List.drop_append,List.drop_eq_nil_of_le (by rw [remainder_size];omega),List.nil_append]
    exact (whole_bits v).skip (by simp) _

theorem put_three {s : MachineState} {b : Nat} {xs : List Bool} {v w z carry : Word}
    (prev : Written s b xs) (prior : WordBits carry (remainder xs))
    (a1 : wordAt s (cursorAt b xs) = carry ||| (v <<< (xs.length%64)))
    (a2 : wordAt s (cursorAt b xs + 8) = (v >>> (64-xs.length%64)) ||| (w <<< (xs.length%64)))
    (a3 : wordAt s (cursorAt b xs + 16) = (w >>> (64-xs.length%64)) ||| (z <<< (xs.length%64))) :
    let all := xs ++ wholeBits v ++ wholeBits w ++ wholeBits z
    Written s b all ∧ WordBits (z >>> (64-xs.length%64)) (remainder all) := by
  obtain ⟨wr1,cr1⟩ := put_word prev prior a1
  have t2 : cursorAt b (xs++wholeBits v) = cursorAt b xs + 8 := by simp only [cursorAt,List.length_append,whole_length]; omega
  have t3 : cursorAt b (xs++wholeBits v++wholeBits w) = cursorAt b xs + 16 := by simp only [cursorAt,List.length_append,whole_length]; omega
  have u2 : (xs++wholeBits v).length%64 = xs.length%64 := by simp only [List.length_append,whole_length]; omega
  have u3 : (xs++wholeBits v++wholeBits w).length%64 = xs.length%64 := by simp only [List.length_append,whole_length]; omega
  obtain ⟨wr2,cr2⟩ := put_word (v := w) wr1 cr1 (by rw [t2,u2];exact a2)
  rw [u2] at cr2
  have last := put_word (v := z) wr2 cr2 (by rw [t3,u3];exact a3)
  rw [u3] at last
  exact last

end C20B
