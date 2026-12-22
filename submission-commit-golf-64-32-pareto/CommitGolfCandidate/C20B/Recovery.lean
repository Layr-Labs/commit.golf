import CommitGolfCandidate.C20B.Storage
import CommitGolfCandidate.C20B.Fixed

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

abbrev perm (o : Oracle) := BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation

def SaltAt (s : MachineState) (salt : Salt120) : Prop :=
  wordAt s 312 = salt.extractLsb' 0 64 ∧ (wordAt s 320).extractLsb' 0 56 = salt.extractLsb' 64 56

/-- The inverse writes 200 bytes to scratch. Word 23 and the low 56 bits of word 24 are
precisely the low 64 bits and high 56 bits of the 120-bit salt in the reference reconstruction. -/
theorem inverse_salt (s : MachineState) (o : Oracle) (d : TD) (i : Index) :
    SaltAt (writeBits s (bv 128) (o.permutation.symm (raw (sparse d) i)))
      (recoverSalt (sparse d) (perm o) i) := by
  let ans : BitVec 1600 := o.permutation.symm (raw (sparse d) i)
  have hsalt : recoverSalt (sparse d) (perm o) i = ans.extractLsb' 1472 120 := by
    change (ans.extractLsb' 1472 128).extractLsb' 0 120 = ans.extractLsb' 1472 120
    exact extract_extract ans (by decide : 0 + 120 ≤ 128)
  rw [hsalt]
  unfold SaltAt
  have w23 := write_bits_word s 128 23 ans (by decide) (by decide) (by decide)
  have w24 := write_bits_word s 128 24 ans (by decide) (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · rw [extract_extract ans (by decide : 0+64 ≤ 120)]
    exact w23
  · change (wordAt (writeBits s (bv 128) ans) (128 + 8 * 24)).extractLsb' 0 56 = _
    rw [w24, extract_extract ans (by decide : 0+56 ≤ 64), extract_extract ans (by decide : 64+56 ≤ 120)]

theorem inverse_frame (s : MachineState) (answer : BitVec 1600)
    (x : Word) (large : 328 ≤ x.toNat) :
    (writeBits s (bv 128) answer).getMem x = s.getMem x := by
  apply writeBits_memory_outside
  intro j hj eq
  rw [eq, align_toNat, BitVec.toNat_add, show (bv 128).toNat = 128 by decide,
    BitVec.toNat_ofNat] at large
  omega

/-- Word-level precondition at the shared argument block: `x10` addresses the stored reply, which is
the inverse's input as it stands. -/
structure Armed (s : MachineState) (d : TD) (i : Index) : Prop where
  stored : Stored d s
  tag : s.getReg .x5 = 0
  src : s.getReg .x10 = bv (8589934592 + replyAt i)

theorem inverse_args {s : MachineState} {d : TD} {i : Index} (sel : Armed s d i) :
    let t := seq s permArgs
    oracleInput t = some (.inr (.inr (raw (sparse d) i))) := by
  let t := seq s permArgs
  have src : t.getReg .x10 = bv (8589934592 + replyAt i) := sel.src
  have lim : i.val < 16777216 := i.isLt
  have bound : 8589934592 + replyAt i + 200 ≤ 68719476736 := by unfold replyAt pairAt; omega
  have al : (8589934592 + replyAt i)%8=0 := by unfold replyAt pairAt; omega
  have addr : (t.getReg .x10).toNat = 8589934592 + replyAt i := by
    rw [src, bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have buf : readBuffer t (8589934592 + replyAt i) 200 = raw (sparse d) i := by
    change readBuffer s _ 200 = _
    exact sel.stored.inverse_input i
  change oracleInput t = _
  have a : (t.getReg .x11).toNat = 200 := rfl
  have b : (t.getReg .x12).toNat = 128 := rfl
  have c : (t.getReg .x13).toNat = 2 := rfl
  simp [oracleInput, c, a, b, addr, al, rangeValid, MEMORY_BYTES,
    PERMUTATION_WIDTH, bound, buf]
  exact congrArg Sum.inr (BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _)))

/-- The inverse leaves every address at or above 328 unchanged. -/
theorem perm_frame {s : MachineState} (ans : BitVec 1600) (x : Word) (large : 328 ≤ x.toNat) :
    (writeBits (seq s permArgs) (bv 128) ans).mem x = s.mem x := by
  change (writeBits (seq s permArgs) (bv 128) ans).getMem x = _
  rw [inverse_frame _ _ x large]
  rfl

end C20B
