import CommitGolfCandidate.C20B.Streams

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem remainder_size (bs : List Bool) : (remainder bs).length = bs.length%64 := by
  rw [remainder, List.length_drop]
  omega

theorem Written.extend {s : MachineState} {a : Nat} {xs ys : List Bool}
    (h : Written s a xs)
    (newWords : ∀ k, xs.length/64 ≤ k → k < (xs++ys).length/64 →
      WordBits (wordAt s (a+8*k)) ((xs++ys).drop (64*k))) :
    Written s a (xs++ys) := by
  intro k hk
  by_cases done : k < xs.length/64
  · intro j hj
    rw [h k done j hj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_drop, List.getElem?_drop, List.getElem?_append_left (by omega)]
  · exact newWords k (by omega) hk

theorem fast_extend {s : MachineState} {fs : Fields} {v : Digest} {w : Nat}
    (h : Written s proofBase (fastBits fs))
    (stored : ∀ k, k < w/64 →
      wordAt s (cursorAt proofBase (fastBits fs)+8*k) = (encodeVal w v).extractLsb' (64*k) 64) :
    Written s proofBase (fastBits fs ++ wordPart w v) := by
  refine h.extend ?_
  intro k lo hi
  have len : (wordPart w v).length = 64*(w/64) := by
    simp only [wordPart, fieldBits, List.length_take, List.length_map, List.length_range]
    omega
  rw [List.length_append, len] at hi
  have exactLen := fast_length fs
  let i := k - (fastBits fs).length/64
  have lt : i < w/64 := by unfold i; omega
  rw [show proofBase+8*k=cursorAt proofBase (fastBits fs)+8*i by unfold cursorAt i; omega,
    stored i lt]
  intro j hj
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and, List.getD_eq_getElem?_getD,
    List.getElem?_drop, List.getElem?_append_right (by omega),
    show 64*k+j-(fastBits fs).length = 64*i+j by unfold i; omega,
    wordPart, List.getElem?_take_of_lt (by omega), fieldBits,
    List.getElem?_eq_getElem (by simp; omega)]
  simp

theorem pending_append (xs ys : List Bool) :
    (xs ++ ys).drop (64*(xs.length/64)) = remainder xs ++ ys := by
  rw [List.drop_append_of_le_length (by omega)]
  rfl

/-- The old complete words and the new, possibly spilling, carry suffice
for the entire packed prefix. This includes the exact multiple of 64. -/
theorem slow_extend {s : MachineState} {base r : Nat} {xs : List Bool}
    {carry payload : Word}
    (prev : Written s base xs) (prior : WordBits carry (remainder xs))
    (hr : 0 < r) (bound : r < 64)
    (noSpill : xs.length%64+r < 64 →
      s.getReg .x24 = carry ||| (maskRemainder payload r <<< (xs.length%64)))
    (spill : 64 ≤ xs.length%64+r →
      wordAt s (cursorAt base xs) = carry ||| (maskRemainder payload r <<< (xs.length%64)) ∧
      s.getReg .x24 = maskRemainder payload r >>> (64-xs.length%64)) :
    let all := xs ++ (List.range r).map payload.getLsbD
    Written s base all ∧ WordBits (s.getReg .x24) (remainder all) := by
  let ys := (List.range r).map payload.getLsbD
  have len : (xs++ys).length = xs.length+r := by simp [ys]
  have assembled : WordBits (carry ||| (maskRemainder payload r <<< (xs.length%64)))
      (remainder xs ++ ys) := by
    have h := append_carry (payload := payload) prior hr bound
    rw [remainder_size] at h
    intro j hj
    rw [h j hj, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
    rfl
  change Written s base (xs ++ ys) ∧ WordBits _ (remainder (xs ++ ys))
  constructor
  · refine prev.extend ?_
    intro k lo hi
    have eq : k = xs.length/64 := by omega
    rw [eq, pending_append, show base+8*(xs.length/64) = cursorAt base xs from rfl, (spill (by omega)).1]
    exact assembled
  · by_cases small : xs.length%64+r < 64
    · rw [remainder, show (xs++ys).length/64=xs.length/64 by omega, pending_append, noSpill small]
      exact assembled
    · have eq : 64*((xs++ys).length/64) = 64*(xs.length/64)+64 := by omega
      rw [remainder, eq, ← List.drop_drop, pending_append, (spill (by omega)).2, ← remainder_size]
      exact spill_carry _ _ _ hr bound (by rw [remainder_size]; omega) (by rw [remainder_size]; omega)

end C20B
