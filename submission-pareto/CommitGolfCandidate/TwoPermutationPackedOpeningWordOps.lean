import CommitGolfCandidate.TwoPermutationPackedOpeningImage
import CommitGolfCandidate.TwoPermutationPackedOpeningBytes
import CommitGolfCandidate.TwoPermutationPackedOpeningCopy
import RiscvZkvm.Rv64.Logic.ByteOps

/-! Word-level memory facts for aligned LW/SW copies: one word store equals two consecutive
halfword stores, so a run of word copies has the memory effect of the halfword copy loop. -/
namespace TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open TwoPermutationPrototype.Packed
open CommitGolfCandidate.ProjectedHalfword (copyLoopMemory copyLoopMemory_congr advance)
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private theorem reg_setWord32 (s : MachineState) (a : Word) (v : BitVec 32) (r : Reg) :
    (s.setWord32 a v).getReg r = s.getReg r := by cases r <;> rfl

theorem mem_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).mem = s.mem := by cases r <;> rfl

theorem mem_setPC' (s : MachineState) (p : Word) : (s.setPC p).mem = s.mem := rfl

private theorem setWord32_mem_congr (t u : MachineState) (h : t.mem = u.mem) (a : Word) (v : BitVec 32) :
    (t.setWord32 a v).mem = (u.setWord32 a v).mem := by
  unfold MachineState.setWord32 MachineState.setMem MachineState.getMem
  rw [h]

theorem trunc_sext (v : BitVec 32) : (v.signExtend 64).truncate 32 = v := by
  ext i hi; simp [BitVec.truncate, BitVec.getLsbD_signExtend, hi]
  intro; omega

/-! ### Word store as two halfword stores -/

theorem align_parts (a : Word) : alignToDword a + BitVec.ofNat 64 (byteOffset a) = a :=
  alignToDword_add_byteOffset a

theorem offset_val (a : Word) : byteOffset a = a.toNat % 8 := by
  unfold byteOffset
  rw [show (7#64) = BitVec.ofNat 64 (2^3-1) by rfl, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (2^3-1) % 2^64 = 2^3-1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem align_val (a : Word) : (alignToDword a).toNat = a.toNat - a.toNat % 8 := by
  have whole := congrArg BitVec.toNat (align_parts a)
  have small : byteOffset a < 8 := byteOffset_lt_8
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : byteOffset a < 2^64)] at whole
  have z := alignToDword_byteOffset_zero a
  have zero : (alignToDword a).toNat % 8 = 0 := by
    have := offset_val (alignToDword a)
    unfold byteOffset at z this
    omega
  rw [offset_val] at whole small
  have lt := (alignToDword a).isLt
  have lt2 := a.isLt
  omega

/-- The second halfword of a four-byte aligned word lies in the same doubleword. -/
private theorem plus_two (a : Word) (four : a.toNat % 4 = 0) :
    alignToDword (a + 2#64) = alignToDword a ∧ byteOffset (a + 2#64) = byteOffset a + 2 := by
  have lt := a.isLt
  have bound : a.toNat + 2 < 2^64 := by omega
  have val : (a + 2#64).toNat = a.toNat + 2 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [align_val, align_val, val]
    omega
  · rw [offset_val, offset_val, val]
    omega

private theorem word_offset (a : Word) (four : a.toNat % 4 = 0) :
    byteOffset a = 0 ∨ byteOffset a = 4 := by
  rw [offset_val]
  omega

/-- Replacing a word equals replacing its two halfwords in order. -/
private theorem replace_word_halves (w m : Word) :
    replaceWord32 w 0 (extractWord32 m 0) =
      replaceHalfword (replaceHalfword w 0 (extractHalfword m 0)) 1 (extractHalfword m 1) ∧
    replaceWord32 w 0 (extractWord32 m 1) =
      replaceHalfword (replaceHalfword w 0 (extractHalfword m 2)) 1 (extractHalfword m 3) ∧
    replaceWord32 w 1 (extractWord32 m 0) =
      replaceHalfword (replaceHalfword w 2 (extractHalfword m 0)) 3 (extractHalfword m 1) ∧
    replaceWord32 w 1 (extractWord32 m 1) =
      replaceHalfword (replaceHalfword w 2 (extractHalfword m 2)) 3 (extractHalfword m 3) := by
  simp only [replaceWord32, replaceHalfword, extractWord32, extractHalfword]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]; interval_cases i <;> simp)

theorem word_as_halves (s : MachineState) (src dst : Word)
    (srcFour : src.toNat % 4 = 0) (dstFour : dst.toNat % 4 = 0)
    (apart : alignToDword src ≠ alignToDword dst) :
    (s.setWord32 dst (s.getWord32 src)).mem =
      (let t := s.setHalfword dst (s.getHalfword src)
       t.setHalfword (dst + 2#64) (t.getHalfword (src + 2#64))).mem := by
  obtain ⟨sa, so⟩ := plus_two src srcFour
  obtain ⟨da, dof⟩ := plus_two dst dstFour
  have readSecond : (s.setHalfword dst (s.getHalfword src)).getHalfword (src + 2#64) =
      s.getHalfword (src + 2#64) := by
    unfold MachineState.setHalfword MachineState.getHalfword MachineState.getMem MachineState.setMem
    simp only [sa]
    rw [if_neg (by simpa using apart)]
  simp only [readSecond]
  unfold MachineState.setWord32 MachineState.setHalfword MachineState.getWord32
    MachineState.getHalfword MachineState.getMem MachineState.setMem
  simp only [sa, so, da, dof]
  funext x
  by_cases hx : x = alignToDword dst
  · subst hx
    simp only [beq_self_eq_true, ite_true]
    have halves := replace_word_halves (s.mem (alignToDword dst)) (s.mem (alignToDword src))
    rcases word_offset src srcFour with hs | hs <;> rcases word_offset dst dstFour with hd | hd <;>
      simp only [hs, hd] <;> simp only [halves]
  · have ne : (x == alignToDword dst) = false := by simpa using hx
    simp only [ne]
    rfl

/-! ### The whole field -/

def wordLoopMemory : Nat → MachineState → Word → Word → MachineState
  | 0, state, _, _ => state
  | count+1, state, source, target =>
    wordLoopMemory count (state.setWord32 target (state.getWord32 source)) (source + 4#64) (target + 4#64)

theorem wordLoopMemory_congr (count : Nat) (left right : MachineState) (source target : Word)
    (same : left.mem = right.mem) :
    (wordLoopMemory count left source target).mem = (wordLoopMemory count right source target).mem := by
  induction count generalizing left right source target with
  | zero => exact same
  | succ count ih =>
    simp only [wordLoopMemory]
    apply ih
    simp only [MachineState.setWord32, MachineState.getWord32, MachineState.getMem,
      MachineState.setMem, same]

private theorem adv (a : Nat) : advance false (BitVec.ofNat 64 a) = BitVec.ofNat 64 (a+2) := by
  change BitVec.ofNat 64 a + BitVec.ofNat 64 2 = _
  rw [← BitVec.ofNat_add]

theorem ofNat_mod (a k : Nat) (bound : a < 2^64) (h : a % k = 0) :
    (BitVec.ofNat 64 a).toNat % k = 0 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]; exact h

theorem apart_dwords (source target : Nat) (sb : source < 2^64) (tb : target < 2^64)
    (sf : source % 4 = 0) (tf : target % 4 = 0) (far : source + 8 ≤ target) :
    alignToDword (BitVec.ofNat 64 source) ≠ alignToDword (BitVec.ofNat 64 target) := by
  intro eq
  have e := congrArg BitVec.toNat eq
  rw [align_val, align_val, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sb,
    Nat.mod_eq_of_lt tb] at e
  omega

theorem word_loop_halves (count : Nat) (s : MachineState) (source target : Nat)
    (sf : source % 4 = 0) (tf : target % 4 = 0) (far : source + 8 ≤ target)
    (fit : target + 4*count < 2^64) :
    (wordLoopMemory count s (BitVec.ofNat 64 source) (BitVec.ofNat 64 target)).mem =
      (copyLoopMemory false (2*count) s (BitVec.ofNat 64 source) (BitVec.ofNat 64 target)).mem := by
  induction count generalizing s source target with
  | zero => rfl
  | succ count ih =>
    rw [show 2*(count+1) = (2*count+1)+1 by omega]
    simp only [wordLoopMemory, copyLoopMemory, adv]
    have four (a : Nat) : BitVec.ofNat 64 a + 4#64 = BitVec.ofNat 64 (a+4) := by
      rw [show (4#64) = BitVec.ofNat 64 4 by rfl, ← BitVec.ofNat_add]
    have two (a : Nat) : BitVec.ofNat 64 a + 2#64 = BitVec.ofNat 64 (a+2) := by
      rw [show (2#64) = BitVec.ofNat 64 2 by rfl, ← BitVec.ofNat_add]
    rw [four, four, show source+2+2 = source+4 by omega, show target+2+2 = target+4 by omega]
    rw [ih _ (source+4) (target+4) (by omega) (by omega) (by omega) (by omega)]
    apply copyLoopMemory_congr
    have h := word_as_halves s (BitVec.ofNat 64 source) (BitVec.ofNat 64 target)
      (ofNat_mod _ _ (by omega) sf) (ofNat_mod _ _ (by omega) tf)
      (apart_dwords source target (by omega) (by omega) sf tf far)
    rw [two, two] at h
    exact h


end TwoPermutationPrototype.PackedOpening
