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

def SaltAt (i : Index) (s : MachineState) (salt : Salt120) : Prop :=
  if i.val % 2 = 0 then
    wordAt s 1208 = salt.extractLsb' 0 64 ∧ wordAt s 1216 = salt.extractLsb' 64 64
  else
    wordAt s 1024 = salt.extractLsb' 0 64 ∧ wordAt s 1032 = salt.extractLsb' 64 64

/-- The inverse writes 200 bytes to scratch. For even positions, words 23–24 (1208, 1216) hold the
128-bit salt; for odd positions, words 0–1 (1024, 1032) hold it. -/
theorem inverse_salt (s : MachineState) (o : Oracle) (d : TD) (i : Index) :
    SaltAt i (writeBits s (bv 1024) (o.permutation.symm (raw (sparse d) i)))
      (recoverSalt (sparse d) (perm o) i) := by
  let ans : BitVec 1600 := o.permutation.symm (raw (sparse d) i)
  have hsalt : recoverSalt (sparse d) (perm o) i =
      if i.val % 2 = 0 then ans.extractLsb' 1472 128 else ans.extractLsb' 0 128 := by
    change saltFieldB (!decide (c3pEven i)) ans = _
    unfold saltFieldB c3pEven
    by_cases he : i.val % 2 = 0
    · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [he, decide_false, Bool.not_false, ↓reduceIte]; rfl
  rw [hsalt]
  unfold SaltAt
  by_cases he : i.val % 2 = 0
  · simp only [he, ↓reduceIte]
    have w23 := write_bits_word s 1024 23 ans (by decide) (by decide) (by decide)
    have w24 := write_bits_word s 1024 24 ans (by decide) (by decide) (by decide)
    exact ⟨w23.trans (extract_extract ans (by decide : 0+64 ≤ 128)).symm,
      w24.trans (extract_extract ans (by decide : 64+64 ≤ 128)).symm⟩
  · simp only [he, ↓reduceIte]
    have w0 := write_bits_word s 1024 0 ans (by decide) (by decide) (by decide)
    have w1 := write_bits_word s 1024 1 ans (by decide) (by decide) (by decide)
    exact ⟨w0.trans (extract_extract ans (by decide : 0+64 ≤ 128)).symm,
      w1.trans (extract_extract ans (by decide : 64+64 ≤ 128)).symm⟩

theorem inverse_frame (s : MachineState) (answer : BitVec 1600)
    (x : Word) (large : 1224 ≤ x.toNat) :
    (writeBits s (bv 1024) answer).getMem x = s.getMem x := by
  apply writeBits_memory_outside
  intro j hj eq
  rw [eq, align_toNat, BitVec.toNat_add, show (bv 1024).toNat = 1024 by decide,
    BitVec.toNat_ofNat] at large
  omega

/-- Word-level precondition at the shared argument block: `x10` addresses the stored reply, which is
the inverse's input as it stands. -/
structure Armed (s : MachineState) (d : TD) (i : Index) : Prop where
  stored : Stored d s
  tag : s.getReg .x5 = 0
  src : s.getReg .x10 = bv (4311744512 + replyAt i)

theorem inverse_args {s : MachineState} {d : TD} {i : Index} (sel : Armed s d i) :
    let t := seq s permArgs
    oracleInput t = some (.inr (.inr (raw (sparse d) i))) := by
  let t := seq s permArgs
  have src : t.getReg .x10 = bv (4311744512 + replyAt i) := sel.src
  have lim : i.val < 16777216 := i.isLt
  have bound : 4311744512 + replyAt i + 200 ≤ 68719476736 := by unfold replyAt pairAt; omega
  have al : (4311744512 + replyAt i)%8=0 := by unfold replyAt pairAt; omega
  have addr : (t.getReg .x10).toNat = 4311744512 + replyAt i := by
    rw [src, bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have buf : readBuffer t (4311744512 + replyAt i) 200 = raw (sparse d) i := by
    change readBuffer s _ 200 = _
    exact sel.stored.inverse_input i
  change oracleInput t = _
  have a : (t.getReg .x11).toNat = 200 := rfl
  have b : (t.getReg .x12).toNat = 1024 := rfl
  have c : (t.getReg .x13).toNat = 2 := rfl
  simp [oracleInput, c, a, b, addr, al, rangeValid, MEMORY_BYTES,
    PERMUTATION_WIDTH, bound, buf]
  exact congrArg Sum.inr (BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _)))

/-- The inverse leaves every address at or above 1224 unchanged. -/
theorem perm_frame {s : MachineState} (ans : BitVec 1600) (x : Word) (large : 1224 ≤ x.toNat) :
    (writeBits (seq s permArgs) (bv 1024) ans).mem x = s.mem x := by
  change (writeBits (seq s permArgs) (bv 1024) ans).getMem x = _
  rw [inverse_frame _ _ x large]
  rfl

end C20B
