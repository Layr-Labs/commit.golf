import CommitGolfCandidate.W64C7HonestUnpackWords

namespace CommitGolfCandidate.W64C7.HonestUnpack
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Sampling.Quartet
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckUnpack
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.CheckBits (natOfBits MEM_CAP)
open CommitGolfCandidate.W64C7.CheckCap (capNodeBits)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


def tails (x : Nat → BitVec 256) : BitVec 192 :=
  (x 5).extractLsb' 192 48 ++ (x 4).extractLsb' 192 48 ++
    (x 3).extractLsb' 192 48 ++ (x 2).extractLsb' 192 48

theorem lastWord (x : BitVec 256) (hb : x.toNat < 2 ^ 240) :
    x.extractLsb' 192 64 = (x.extractLsb' 192 48).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
    decide_eq_true hi, Bool.true_and, Bool.true_and]
  by_cases h : i < 48
  · simp [h]
  · rw [decide_eq_false h, Bool.false_and]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))

theorem unpack_tails (x : Nat → BitVec 256)
    (hb : ∀ j, 2 ≤ j → j < 6 → (x j).toNat < 2 ^ 240) :
    let d0 := (tails x).extractLsb' 0 64
    let d1 := (tails x).extractLsb' 64 64
    let d2 := (tails x).extractLsb' 128 64
    (d0 <<< 16) >>> 16 = (x 2).extractLsb' 192 64 ∧
    ((d0 >>> 48) ||| (d1 <<< 16)) <<< 16 >>> 16 = (x 3).extractLsb' 192 64 ∧
    ((d1 >>> 32) ||| (d2 <<< 32)) <<< 16 >>> 16 = (x 4).extractLsb' 192 64 ∧
    d2 >>> 16 = (x 5).extractLsb' 192 64 := by
  dsimp only
  rw [lastWord _ (hb 2 (by decide) (by decide)), lastWord _ (hb 3 (by decide) (by decide)),
    lastWord _ (hb 4 (by decide) (by decide)), lastWord _ (hb 5 (by decide) (by decide))]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi

    have rd : i < 16 ∨ (16 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 48) ∨ 48 ≤ i := by omega
    rcases rd with h|h|h|h <;>
      simp (disch := omega) only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or,
        BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, tails,
        decide_eq_true, decide_eq_false, ite_eq_left, ite_eq_right, Bool.true_and, Bool.false_and, Bool.and_true,
        Bool.and_false, Bool.not_false, Bool.not_true, Bool.false_or, Bool.or_false]
    all_goals congr 1; omega

end CommitGolfCandidate.W64C7.HonestUnpack
