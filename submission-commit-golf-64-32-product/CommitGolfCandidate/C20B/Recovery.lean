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

/-- Word-level precondition just before the first SD at offset 2936. -/
structure Selected (s : MachineState) (d : TD) (i : Index) : Prop where
  stored : Stored d s
  tag : s.getReg .x5 = 0
  side : s.getReg .x1 = bv (i.val % 2)
  pair : s.getReg .x26 = bv (8589934592 + pairAt i)
  ptr : s.getReg .x2 + signExtend12 168 = bv (8589934592 + digestAt i)
  old : s.getReg .x7 = wordAt s (8589934592 + digestAt i)
  unmasked : s.getReg .x6 = s.getReg .x7 ^^^ (sparse d).lowWord i

theorem selected_valid {s : MachineState} {i : Index}
    (ptr : s.getReg .x2 + signExtend12 168 = bv (8589934592 + digestAt i)) :
    accessValid (s.getReg .x2 + signExtend12 168) 8 = true := by
  have bound : i.val < 16777216 := i.isLt
  rw [ptr]
  have addr : 8589934592 + digestAt i < 2^64 := by unfold digestAt pairAt; omega
  simp only [accessValid, rangeValid, bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt addr, MEMORY_BYTES,
    Bool.and_eq_true, decide_eq_true_eq]
  unfold digestAt pairAt
  omega

def unmask (s : MachineState) :=
  execInstrBr s (.SD .x2 .x6 168)

def restore (s : MachineState) :=
  execInstrBr s (.SD .x2 .x7 168)

theorem inverse_args {s : MachineState} {d : TD} {i : Index} (sel : Selected s d i) :
    let t := seq (unmask s) inverseArgs
    oracleInput t = some (.inr (.inr (raw (sparse d) i))) := by
  let t := seq (unmask s) inverseArgs
  have src : t.getReg .x10 = bv (8589934592 + replyAt i) := by
    change s.getReg .x26 + ((0#64 - s.getReg .x1) &&& signExtend12 200) = _
    have lt : i.val % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [C19B.Op.pick200 sel.side lt, sel.pair, BitVec.ofNat_add_ofNat]
    unfold replyAt
    rw [Nat.mul_comm _ 200, Nat.add_assoc]
  have lim : i.val < 16777216 := i.isLt
  have bound : 8589934592 + replyAt i + 200 ≤ 68719476736 := by unfold replyAt pairAt; omega
  have al : (8589934592 + replyAt i)%8=0 := by unfold replyAt pairAt; omega
  have addr : (t.getReg .x10).toNat = 8589934592 + replyAt i := by
    rw [src, bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have buf : readBuffer t (8589934592 + replyAt i) 200 = raw (sparse d) i := by
    change readBuffer (s.setMem (s.getReg .x2 + signExtend12 168) (s.getReg .x6)) _ 200 = _
    rw [sel.ptr, sel.unmasked, sel.old]
    exact sel.stored.inverse_input i
  change oracleInput t = _
  have a : (t.getReg .x11).toNat = 200 := rfl
  have b : (t.getReg .x12).toNat = 128 := rfl
  have c : (t.getReg .x13).toNat = 2 := rfl
  simp [oracleInput, c, a, b, addr, al, rangeValid, MEMORY_BYTES,
    PERMUTATION_WIDTH, bound, buf]
  exact congrArg Sum.inr (BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _)))

/-- The restored memory is identical to the entry memory at *every*
address at or above 328, across the inverse and both stores. -/
theorem restore_frame {s : MachineState} {d : TD} {i : Index}
    (sel : Selected s d i) (ans : BitVec 1600) (x : Word) (large : 328 ≤ x.toNat) :
    (restore (writeBits (seq (unmask s) inverseArgs) (bv 128) ans)).mem x = s.mem x := by
  let t := seq (unmask s) inverseArgs
  change ((writeBits t (bv 128) ans).setMem
    ((writeBits t (bv 128) ans).getReg .x2 + signExtend12 168)
    ((writeBits t (bv 128) ans).getReg .x7)).getMem x = _
  rw [writeBits_register, writeBits_register, show t.getReg .x2 = s.getReg .x2 from rfl,
    show t.getReg .x7 = s.getReg .x7 from rfl, sel.ptr, sel.old]
  by_cases same : x = bv (8589934592 + digestAt i)
  · rw [same, MachineState.getMem_setMem_eq]; rfl
  · rw [MachineState.getMem_setMem_ne same, inverse_frame _ _ x large]
    change (s.setMem (s.getReg .x2 + signExtend12 168) (s.getReg .x6)).getMem x = _
    rw [sel.ptr, MachineState.getMem_setMem_ne same]; rfl

end C20B
