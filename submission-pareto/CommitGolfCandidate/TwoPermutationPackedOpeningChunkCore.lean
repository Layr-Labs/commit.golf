import CommitGolfCandidate.TwoPermutationPackedOpeningImage
import CommitGolfCandidate.TwoPermutationPackedOpeningBytes
import CommitGolfCandidate.TwoPermutationPackedOpeningCopy
import RiscvZkvm.Rv64.Logic.ByteOps

/-! Aligned chunk copies (LD/SD, LW/SW, LHU/SH through `x31`) and their memory effect: one
wide pair writes the same bytes as the corresponding run of halfword copies, so copied bytes
and frames follow from the halfword theorems. Nothing here refers to a particular code site. -/
namespace TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open TwoPermutationPrototype.Packed
open CommitGolfCandidate.ProjectedHalfword (copyLoopMemory copyLoopMemory_congr advance)
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def wordLoad (j : Nat) : Instr := .LW .x31 .x7 (BitVec.ofNat 12 (4*j))
def wordStore (j : Nat) : Instr := .SW .x21 .x31 (BitVec.ofNat 12 (4*j))

/-! ### One LW/SW pair -/

/-- A pair of word operations, as a function of the state before the load. -/
def pairStep (j : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr s (wordLoad j)) (wordStore j)

theorem small_sign (j : Nat) (bounded : j < 8) :
    signExtend12 (BitVec.ofNat 12 (4*j)) = BitVec.ofNat 64 (4*j) := by
  interval_cases j <;> rfl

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

theorem pair_register (j : Nat) (s : MachineState) (r : Reg) (keep : r ≠ .x31) :
    (pairStep j s).getReg r = s.getReg r := by
  simp only [pairStep, wordLoad, wordStore, execInstrBr, MachineState.getReg_setPC,
    reg_setWord32, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm keep)]

theorem pair_pc (j : Nat) (s : MachineState) : (pairStep j s).pc = s.pc + 4 + 4 := by
  simp only [pairStep, wordLoad, wordStore, execInstrBr]
  rfl

theorem pair_memory (j : Nat) (bounded : j < 8) (s : MachineState) :
    (pairStep j s).mem =
      (s.setWord32 (s.getReg .x21 + BitVec.ofNat 64 (4*j))
        (s.getWord32 (s.getReg .x7 + BitVec.ofNat 64 (4*j)))).mem := by
  simp only [pairStep, wordLoad, wordStore, execInstrBr, small_sign j bounded,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x7),
    MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x21),
    MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0), trunc_sext, mem_setPC']
  exact setWord32_mem_congr _ _ rfl _ _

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


inductive Width where
  | d
  | w
  | h
  deriving DecidableEq

def Width.bytes : Width → Nat
  | .d => 8
  | .w => 4
  | .h => 2

def chunkLoad : Width → Nat → Instr
  | .d, o => .LD .x31 .x7 (BitVec.ofNat 12 o)
  | .w, o => .LW .x31 .x7 (BitVec.ofNat 12 o)
  | .h, o => .LHU .x31 .x7 (BitVec.ofNat 12 o)

def chunkStore : Width → Nat → Instr
  | .d, o => .SD .x21 .x31 (BitVec.ofNat 12 o)
  | .w, o => .SW .x21 .x31 (BitVec.ofNat 12 o)
  | .h, o => .SH .x21 .x31 (BitVec.ofNat 12 o)

def chunkInstrs : Nat → List Width → List Instr
  | _, [] => []
  | o, w :: ws => chunkLoad w o :: chunkStore w o :: chunkInstrs (o + w.bytes) ws

def chunkStep (w : Width) (o : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr s (chunkLoad w o)) (chunkStore w o)

def chunkRun : Nat → List Width → MachineState → MachineState
  | _, [], s => s
  | o, w :: ws, s => chunkRun (o + w.bytes) ws (chunkStep w o s)

def halves : List Width → Nat
  | [] => 0
  | w :: ws => w.bytes / 2 + halves ws

/-- Every chunk offset is a multiple of its width, which divides `align`. -/
def ChunksAligned (align : Nat) : Nat → List Width → Prop
  | _, [] => True
  | o, w :: ws => o % w.bytes = 0 ∧ align % w.bytes = 0 ∧ ChunksAligned align (o + w.bytes) ws

instance (align o : Nat) (ws : List Width) : Decidable (ChunksAligned align o ws) := by
  induction ws generalizing o with
  | nil => exact isTrue trivial
  | cons w ws ih => unfold ChunksAligned; exact instDecidableAnd

theorem halves_bytes (o : Nat) (ws : List Width) : (chunkInstrs o ws).length = 2 * ws.length := by
  induction ws generalizing o with
  | nil => rfl
  | cons w ws ih => simp only [chunkInstrs, List.length_cons, ih]; omega

/-! ### Per-chunk facts -/

private theorem reg_setMem (s : MachineState) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl
private theorem reg_setHalfword (s : MachineState) (a : Word) (v : BitVec 16) (r : Reg) :
    (s.setHalfword a v).getReg r = s.getReg r := by cases r <;> rfl

theorem chunk_register (w : Width) (o : Nat) (s : MachineState) (r : Reg) (keep : r ≠ .x31) :
    (chunkStep w o s).getReg r = s.getReg r := by
  cases w <;>
  simp only [chunkStep, chunkLoad, chunkStore, execInstrBr, MachineState.getReg_setPC,
    reg_setMem, reg_setWord32, reg_setHalfword, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm keep)]

theorem chunk_pc (w : Width) (o : Nat) (s : MachineState) : (chunkStep w o s).pc = s.pc + 4 + 4 := by
  cases w <;> (simp only [chunkStep, chunkLoad, chunkStore, execInstrBr]; rfl)

theorem chunk_sign (o : Nat) (bounded : o < 64) :
    signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 o := by
  interval_cases o <;> rfl

private theorem trunc_zext16 (v : BitVec 16) : (v.zeroExtend 64).truncate 16 = v := by
  ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem eight_parts (a : Word) (eight : a.toNat % 8 = 0) (k : Nat) (hk : k < 4) :
    alignToDword (a + BitVec.ofNat 64 (2*k)) = a ∧ byteOffset (a + BitVec.ofNat 64 (2*k)) = 2*k := by
  have lt := a.isLt
  have val : (a + BitVec.ofNat 64 (2*k)).toNat = a.toNat + 2*k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [align_val, val]
    omega
  · rw [offset_val, val]
    omega

private theorem eight_chain (a : Word) (eight : a.toNat % 8 = 0) :
    (alignToDword a = a ∧ byteOffset a = 0) ∧
    (alignToDword (a + BitVec.ofNat 64 2) = a ∧ byteOffset (a + BitVec.ofNat 64 2) = 2) ∧
    (alignToDword (a + BitVec.ofNat 64 2 + BitVec.ofNat 64 2) = a ∧
      byteOffset (a + BitVec.ofNat 64 2 + BitVec.ofNat 64 2) = 4) ∧
    (alignToDword (a + BitVec.ofNat 64 2 + BitVec.ofNat 64 2 + BitVec.ofNat 64 2) = a ∧
      byteOffset (a + BitVec.ofNat 64 2 + BitVec.ofNat 64 2 + BitVec.ofNat 64 2) = 6) := by
  have e0 := eight_parts a eight 0 (by decide)
  have e1 := eight_parts a eight 1 (by decide)
  have e2 := eight_parts a eight 2 (by decide)
  have e3 := eight_parts a eight 3 (by decide)
  have z : a + BitVec.ofNat 64 (2*0) = a := by simp
  rw [z] at e0
  have q2 : a + BitVec.ofNat 64 2 + BitVec.ofNat 64 2 = a + BitVec.ofNat 64 (2*2) := by
    rw [BitVec.add_assoc]; rfl
  have q3 : a + BitVec.ofNat 64 2 + BitVec.ofNat 64 2 + BitVec.ofNat 64 2 = a + BitVec.ofNat 64 (2*3) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [q3, q2]
  exact ⟨e0, e1, e2, e3⟩

private theorem replace_dword_halves (w m : Word) :
    replaceHalfword (replaceHalfword (replaceHalfword (replaceHalfword w 0 (extractHalfword m 0))
      1 (extractHalfword m 1)) 2 (extractHalfword m 2)) 3 (extractHalfword m 3) = m := by
  simp only [replaceHalfword, extractHalfword]
  ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]; interval_cases i <;> simp

private theorem two_k (a : Nat) (k : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 (2*k) = BitVec.ofNat 64 (a + 2*k) :=
  (BitVec.ofNat_add a (2*k)).symm

/-- Four halfword copies between distinct aligned doublewords replace the target doubleword. -/
theorem dword_as_halves (s : MachineState) (src dst : Nat) (sb : src + 8 ≤ 2^64) (db : dst + 8 ≤ 2^64)
    (s8 : src % 8 = 0) (d8 : dst % 8 = 0) (apart : src ≠ dst) :
    (copyLoopMemory false 4 s (BitVec.ofNat 64 src) (BitVec.ofNat 64 dst)).mem =
      (s.setMem (BitVec.ofNat 64 dst) (s.getMem (BitVec.ofNat 64 src))).mem := by
  have sv : (BitVec.ofNat 64 src).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show src < 2^64 by omega)]; exact s8
  have dv : (BitVec.ofNat 64 dst).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show dst < 2^64 by omega)]; exact d8
  obtain ⟨⟨s0a, s0o⟩, ⟨s1a, s1o⟩, ⟨s2a, s2o⟩, ⟨s3a, s3o⟩⟩ := eight_chain _ sv
  obtain ⟨⟨d0a, d0o⟩, ⟨d1a, d1o⟩, ⟨d2a, d2o⟩, ⟨d3a, d3o⟩⟩ := eight_chain _ dv
  have ne : BitVec.ofNat 64 src ≠ BitVec.ofNat 64 dst := by
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact apart this
  have adv (a : Word) : advance false a = a + BitVec.ofNat 64 2 := rfl
  simp only [copyLoopMemory, adv]
  unfold MachineState.setHalfword MachineState.getHalfword MachineState.getMem MachineState.setMem
  simp only [s0a, s0o, s1a, s1o, s2a, s2o, s3a, s3o, d0a, d0o, d1a, d1o, d2a, d2o, d3a, d3o]
  funext x
  by_cases hx : x = BitVec.ofNat 64 dst
  · subst hx
    simp only [beq_self_eq_true, ite_true, show (BitVec.ofNat 64 src == BitVec.ofNat 64 dst) = false by
      simpa using ne]
    simp only [Bool.false_eq_true, ite_false]
    exact replace_dword_halves _ _
  · simp [hx]

/-- The memory effect of one chunk. -/
theorem chunk_memory (w : Width) (o : Nat) (s : MachineState) (src dst : Nat)
    (sreg : s.getReg .x7 = BitVec.ofNat 64 src) (dreg : s.getReg .x21 = BitVec.ofNat 64 dst)
    (small : o < 64) (sa : (src+o) % w.bytes = 0) (da : (dst+o) % w.bytes = 0)
    (far : src + 8 ≤ dst) (fit : dst + o + 8 < 2^64) :
    (chunkStep w o s).mem =
      (copyLoopMemory false (w.bytes/2) s (BitVec.ofNat 64 (src+o)) (BitVec.ofNat 64 (dst+o))).mem := by
  have sign := chunk_sign o small
  have sAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 (src+o) := by
    rw [sreg, sign, ← BitVec.ofNat_add]
  have dAddr (t : MachineState) (same : t.getReg .x21 = s.getReg .x21) :
      t.getReg .x21 + signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 (dst+o) := by
    rw [same, dreg, sign, ← BitVec.ofNat_add]
  cases w with
  | h =>
    simp only [chunkStep, chunkLoad, chunkStore, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x21),
      MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0), sAddr, dAddr s rfl, trunc_zext16,
      mem_setPC', Width.bytes, copyLoopMemory]
    unfold MachineState.setHalfword MachineState.setMem MachineState.getMem
    simp only [mem_setReg]
    rfl
  | w =>
    simp only [Width.bytes] at sa da ⊢
    have loop := word_loop_halves 1 s (src+o) (dst+o) sa da (by omega) (by omega)
    simp only [wordLoopMemory] at loop
    rw [show 4/2 = 2*1 by rfl, ← loop]
    simp only [chunkStep, chunkLoad, chunkStore, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x21),
      MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0), sAddr, dAddr s rfl, trunc_sext,
      mem_setPC']
    unfold MachineState.setWord32 MachineState.setMem MachineState.getMem
    simp only [mem_setPC', mem_setReg]
  | d =>
    simp only [Width.bytes] at sa da ⊢
    rw [show 8/2 = 4 by rfl, dword_as_halves s (src+o) (dst+o) (by omega) (by omega) sa da (by omega)]
    simp only [chunkStep, chunkLoad, chunkStore, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x21),
      MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0), sAddr, dAddr s rfl,
      mem_setPC']
    unfold MachineState.setMem MachineState.getMem
    simp only [mem_setPC', mem_setReg]

/-- Halfword runs compose. -/
theorem copyLoop_append (m n : Nat) (s : MachineState) (a b : Nat) :
    copyLoopMemory false (m + n) s (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      copyLoopMemory false n (copyLoopMemory false m s (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))
        (BitVec.ofNat 64 (a + 2*m)) (BitVec.ofNat 64 (b + 2*m)) := by
  induction m generalizing s a b with
  | zero => simp [copyLoopMemory]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [copyLoopMemory]
    have adv (x : Nat) : advance false (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x+2) := by
      change BitVec.ofNat 64 x + BitVec.ofNat 64 2 = _
      rw [← BitVec.ofNat_add]
    rw [adv, adv, ih, show a + 2 + 2*m = a + 2*(m+1) by omega, show b + 2 + 2*m = b + 2*(m+1) by omega]

theorem chunks_register (o : Nat) (ws : List Width) (s : MachineState) (r : Reg) (keep : r ≠ .x31) :
    (chunkRun o ws s).getReg r = s.getReg r := by
  induction ws generalizing o s with
  | nil => rfl
  | cons w ws ih => rw [chunkRun, ih, chunk_register _ _ _ r keep]

theorem chunks_pc (o : Nat) (ws : List Width) (s : MachineState) :
    (chunkRun o ws s).pc = s.pc + BitVec.ofNat 64 (8*ws.length) := by
  induction ws generalizing o s with
  | nil => simp [chunkRun]
  | cons w ws ih =>
    rw [chunkRun, ih, chunk_pc]
    simp only [List.length_cons]
    rw [show 8*(ws.length+1) = 8 + 8*ws.length by omega, BitVec.ofNat_add (n := 64) 8, BitVec.add_assoc,
      BitVec.add_assoc, ← BitVec.add_assoc 4]
    rfl

def chunkBytes : List Width → Nat
  | [] => 0
  | w :: ws => w.bytes + chunkBytes ws

theorem halves_eq (ws : List Width) : 2 * halves ws = chunkBytes ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => cases w <;> simp only [halves, chunkBytes, Width.bytes] <;> omega

theorem chunks_memory (o : Nat) (ws : List Width) (s : MachineState) (src dst align : Nat)
    (sreg : s.getReg .x7 = BitVec.ofNat 64 src) (dreg : s.getReg .x21 = BitVec.ofNat 64 dst)
    (aligned : ChunksAligned align o ws) (s8 : src % 8 = 0) (da : dst % align = 0)
    (small : o + chunkBytes ws ≤ 64) (far : src + 8 ≤ dst) (fit : dst + o + chunkBytes ws + 8 < 2^64) :
    (chunkRun o ws s).mem =
      (copyLoopMemory false (halves ws) s (BitVec.ofNat 64 (src+o)) (BitVec.ofNat 64 (dst+o))).mem := by
  induction ws generalizing o s with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨oa, wa, rest⟩ := aligned
    have wb : w.bytes ≤ 8 ∧ 8 % w.bytes = 0 ∧ 0 < w.bytes := by cases w <;> decide
    simp only [chunkBytes] at small fit
    rw [chunkRun, ih (o + w.bytes) (chunkStep w o s) ((chunk_register _ _ _ _ (by decide)).trans sreg)
      ((chunk_register _ _ _ _ (by decide)).trans dreg) rest (by omega) (by omega)]
    rw [halves, copyLoop_append, show src + o + 2*(w.bytes/2) = src + (o + w.bytes) by cases w <;> rfl,
      show dst + o + 2*(w.bytes/2) = dst + (o + w.bytes) by cases w <;> rfl]
    apply copyLoopMemory_congr
    apply chunk_memory w o s src dst sreg dreg (by cases w <;> simp [Width.bytes] at * <;> omega)
    · have : src % w.bytes = 0 := by
        rcases wb with ⟨_, e, _⟩
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero e) (Nat.dvd_of_mod_eq_zero s8))
      cases w <;> simp only [Width.bytes] at oa this ⊢ <;> omega
    · have : dst % w.bytes = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero wa) (Nat.dvd_of_mod_eq_zero da))
      cases w <;> simp only [Width.bytes] at oa this ⊢ <;> omega
    · exact far
    · cases w <;> simp [Width.bytes] at * <;> omega

/-! ### Execution -/

/-- The image holds the listed instructions from word `start`. -/
def CodeAt (start : Nat) (code : List Instr) : Prop :=
  ∀ i : Fin code.length, (openingImage.code[start+i.val]?).bind Opening.decodeBase = some code[i]

instance (start : Nat) (code : List Instr) : Decidable (CodeAt start code) := by
  unfold CodeAt; infer_instance

private theorem valid_of (a b : Nat) (aligned : a % b = 0) (bound : a + b ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) b = true := by
  have limit : MEMORY_BYTES < 2^64 := by decide
  simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2^64),
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨bound, aligned⟩

theorem copyLoop_words_before (count : Nat) (state : MachineState) (source target base address : Nat)
    (below : address < base) (upper : base ≤ target) (baseAligned : base % 8 = 0)
    (fit : target+2*count ≤ MEMORY_BYTES) :
    (ProjectedHalfword.copyLoopMemory false count state (BitVec.ofNat 64 source)
      (BitVec.ofNat 64 target)).getMem (BitVec.ofNat 64 address) =
      state.getMem (BitVec.ofNat 64 address) := by
  induction count generalizing state source target with
  | zero => rfl
  | succ count ih =>
    have shift (x : Nat) : ProjectedHalfword.advance false (BitVec.ofNat 64 x) =
        BitVec.ofNat 64 (x+2) := by
      rw [BitVec.ofNat_add]
      rfl
    simp only [ProjectedHalfword.copyLoopMemory, shift]
    rw [ih _ (source+2) (target+2) (by omega) (by omega)]
    unfold MachineState.setHalfword
    apply MachineState.getMem_setMem_ne
    intro equal
    have limit : MEMORY_BYTES+8 ≤ 2^64 := by decide
    have align := aligned_dword_above base target baseAligned upper (by omega)
    rw [← equal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : address < 2^64)] at align
    omega

end TwoPermutationPrototype.PackedOpening
