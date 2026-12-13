import CommitGolfCandidate.TwoPermutationPackedCheckRecordData

namespace TwoPermutationPrototype.Packed.Checker
open CommitGolf CommitGolf.Riscv CommitGolfCandidate CommitGolfCandidate.ShortTree RiscvZkvm.Rv64
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.Checker (RecordInputFrame honestIndex)
open TwoPermutationPrototype.PackedCertificate (honestCheckInput)
open TwoPermutationPrototype.PackedHonest (honestHeap honest_projected_node)
set_option maxRecDepth 8192

def lowerWireSibling (state : MachineState) (ordinal level : Nat) : Digest :=
  if level ≤ 1 then readBuffer state (checkProofByte ordinal+16+32*level) 32
  else 0#16 ++ readBuffer state (checkProofByte ordinal+80+30*(level-2)) 30

private theorem later_sibling_internal (index : Index) (level : Nat) (later : 1 < level) (within : level < 16) :
    0 < Opening.lowerNode index level ^^^ 1 ∧ Opening.lowerNode index level ^^^ 1 < levelFull := by
  let node := Opening.lowerNode index level
  have bounded := index.isLt
  have scale : 2 ≤ (2:Nat)^level := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show 1 ≤ level by omega)
  have scaleBound : (2:Nat)^level ≤ 32768 :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show level ≤ 15 by omega)).trans (by decide)
  have lo : 2 ≤ node := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2:Nat)^level)).mpr
    change 2*2^level ≤ 16777216+index.val
    omega
  have scale4 : 4 ≤ (2:Nat)^level := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show 2 ≤ level by omega)
  have hi : node < 8388608 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:Nat)^level)).mpr
    have fit : (8388608:Nat)*4 ≤ 8388608*2^level := Nat.mul_le_mul_left _ scale4
    change 16777216+index.val < 8388608*2^level
    change index.val < 16777216 at bounded
    omega
  change 0 < node ^^^ 1 ∧ node ^^^ 1 < 8388608
  by_cases parity : node % 2 = 0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr parity)]
    omega
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))]
    omega

theorem canonical_lower_wire_sibling (oracle : Oracle) (message : Message)
    (positions : Positions) (salts : CompleteSaltTape) (ordinal : Nat) (present : ordinal < positions.card)
    (state : MachineState) (framed : RecordInputFrame (honestCheckInput oracle message positions salts) ordinal state)
    (level : Nat) (within : level < 16) :
    lowerWireSibling state ordinal level =
      honestHeap oracle message salts (Opening.lowerNode (honestIndex positions ordinal present) level ^^^ 1) := by
  by_cases first : level = 0
  · subst level
    simpa only [lowerWireSibling, Nat.zero_le, ite_true, Opening.lowerNode, Nat.pow_zero, Nat.div_one,
      Nat.mul_zero, Nat.add_zero] using
      packed_record_first_sibling oracle message positions salts ordinal present state framed
  by_cases second : level = 1
  · subst level
    simpa only [lowerWireSibling, le_refl, ite_true, Nat.mul_one, show 16+32 = 48 by rfl, Nat.add_assoc] using
      packed_record_second_sibling oracle message positions salts ordinal present state framed
  · rw [lowerWireSibling, ite_eq_right (show ¬ level ≤ 1 by omega)]
    let slot := level-2
    have restored : slot+2=level := by unfold slot; omega
    have actual := packed_record_later_sibling oracle message positions salts ordinal present state framed slot (by
      unfold slot
      omega)
    rw [restored] at actual
    rw [actual]
    obtain ⟨lo,hi⟩ := later_sibling_internal (honestIndex positions ordinal present) level (by omega) within
    exact honest_projected_node _ _ _ lo hi

end TwoPermutationPrototype.Packed.Checker
