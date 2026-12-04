import CommitGolfCandidate.QuadOpeningBytes
import CommitGolfCandidate.TwoPermutationPackedCopy
import CommitGolfCandidate.TwoPermutationPackedMemory
import RiscvZkvm.Rv64.Logic.ByteOps

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open TwoPermutationPrototype.Packed

theorem aligned_dword_above (base target : Nat) (baseAligned : base % 8 = 0)
    (above : base ≤ target) (fit : target+8 ≤ 2^64) :
    base ≤ (alignToDword (BitVec.ofNat 64 target)).toNat := by
  let word : Word := BitVec.ofNat 64 target
  let aligned := alignToDword word
  have wordAsNat : word.toNat = target := by
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : target < 2^64)]
  have alignedAtMost : aligned.toNat ≤ target := by
    rw [show aligned.toNat = word.toNat &&& (~~~7#64).toNat by exact BitVec.toNat_and _ _]
    exact Nat.and_le_left.trans (le_of_eq wordAsNat)
  have offset : byteOffset word < 8 := byteOffset_lt_8
  have whole := congrArg BitVec.toNat (alignToDword_add_byteOffset word)
  change (aligned+BitVec.ofNat 64 (byteOffset word)).toNat = word.toNat at whole
  rw [BitVec.toNat_add, wordAsNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : byteOffset word < 2^64),
    Nat.mod_eq_of_lt (by omega)] at whole
  have even := alignToDword_byteOffset_zero word
  change (aligned &&& 7#64).toNat = 0 at even
  rw [BitVec.toNat_and] at even
  change aligned.toNat &&& (2^3-1) = 0 at even
  rw [Nat.and_two_pow_sub_one_eq_mod] at even
  change base ≤ aligned.toNat
  omega

end TwoPermutationPrototype.QuadOpening
