import Mathlib.Data.List.Basic

namespace C20B

set_option autoImplicit false

/-- A little-endian word with zero padding after the indicated bit list. -/
def WordBits (word : BitVec 64) (bits : List Bool) : Prop :=
  ∀ j < 64, word.getLsbD j = bits.getD j false

/-- The immediate left and right shifts in the field writer. -/
def maskRemainder (word : BitVec 64) (width : Nat) : BitVec 64 :=
  (word <<< ((64 - width) % 64)) >>> ((64 - width) % 64)

theorem mask_remainder_bits (word : BitVec 64) (width j : Nat)
    (hw : 0 < width) (hr : width < 64) :
    (maskRemainder word width).getLsbD j = (decide (j < width) && word.getLsbD j) := by
  have sh : (64 - width) % 64 = 64 - width := Nat.mod_eq_of_lt (by omega)
  rw [maskRemainder, sh, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  have lo : ¬ (64 - width + j < 64 - width) := by omega
  have idx : 64 - width + j - (64 - width) = j := by omega
  have bound : 64 - width + j < 64 ↔ j < width := by omega
  simp [lo, idx, bound]

/-- The word assembled before the spill branch, including the no-spill carry. -/
theorem append_carry {old : List Bool} {carry payload : BitVec 64} {width : Nat}
    (h : WordBits carry old) (hw : 0 < width) (hr : width < 64) :
    WordBits (carry ||| (maskRemainder payload width <<< old.length))
      ((old ++ (List.range width).map payload.getLsbD).take 64) := by
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, h j hj]
  by_cases before : j < old.length
  · rw [List.getElem?_append_left before]
    simp [List.getD_eq_getElem?_getD, hj, before]
  · have past : old.length ≤ j := by omega
    rw [List.getElem?_append_right past]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (by omega : old.length ≤ j),
      Option.getD_none, Bool.false_or, decide_eq_true hj, decide_eq_false before, Bool.not_false,
      Bool.and_self, Bool.true_and, mask_remainder_bits payload width _ hw hr, List.getElem?_map]
    by_cases inside : j - old.length < width
    · simp [inside]
    · simp [inside]

/-- With a spill, the logical shift saves exactly the residual list after bit 63. -/
theorem spill_carry (old : List Bool) (payload : BitVec 64) (width : Nat)
    (hw : 0 < width) (hr : width < 64) (hu : old.length < 64) (spill : 64 ≤ old.length + width) :
    WordBits (maskRemainder payload width >>> (64 - old.length))
      ((old ++ (List.range width).map payload.getLsbD).drop 64) := by
  intro j _
  rw [BitVec.getLsbD_ushiftRight, mask_remainder_bits payload width _ hw hr,
    List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_append_right (by omega)]
  have idx : 64 + j - old.length = 64 - old.length + j := by omega
  rw [idx, List.getElem?_map]
  by_cases inside : 64 - old.length + j < width
  · simp [inside]
  · simp [inside]

end C20B
