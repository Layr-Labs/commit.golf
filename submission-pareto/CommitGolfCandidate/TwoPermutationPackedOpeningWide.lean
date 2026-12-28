import CommitGolfCandidate.TwoPermutationPackedOpeningImage
import CommitGolfCandidate.TwoPermutationPackedOpeningBytes
import CommitGolfCandidate.TwoPermutationPackedOpeningCopy
import RiscvZkvm.Rv64.Logic.ByteOps

/-! Full-width (32-byte) sibling fields are copied with eight aligned LW/SW pairs followed by
`jal x0, 64`, which rejoins the original halfword block at its end. The record stride is
516 bytes, so every destination is four-byte aligned (but only every other record is
eight-byte aligned). The memory effect of one LW/SW pair equals two consecutive LHU/SH
pairs, so the copied bytes and the frame follow from the existing halfword theorems. -/
namespace TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open TwoPermutationPrototype.Packed
open CommitGolfCandidate.ProjectedHalfword (copyLoopMemory copyLoopMemory_congr advance)
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def wordLoad (j : Nat) : Instr := .LW .x31 .x7 (BitVec.ofNat 12 (4*j))
def wordStore (j : Nat) : Instr := .SW .x21 .x31 (BitVec.ofNat 12 (4*j))

def wideCode : List Instr :=
  [wordLoad 0, wordStore 0, wordLoad 1, wordStore 1, wordLoad 2, wordStore 2, wordLoad 3, wordStore 3,
   wordLoad 4, wordStore 4, wordLoad 5, wordStore 5, wordLoad 6, wordStore 6, wordLoad 7, wordStore 7,
   .JAL .x0 64]

def widePrefix (s : MachineState) (i : Nat) := (wideCode.take i).foldl execInstrBr s
def wideState (s : MachineState) := widePrefix s 17

private def WideDecoded (site : CopySite) (i : Fin 17) : Prop :=
  (openingImage.code[site.start+i.val]?).bind Opening.decodeBase =
    some (wideCode[i.val]?.getD .EBREAK)

private instance (site : CopySite) (i : Fin 17) : Decidable (WideDecoded site i) := by
  unfold WideDecoded
  infer_instance

set_option maxHeartbeats 6400000 in
private theorem wide_decoded (site : CopySite) (full : site.halfwords = 16) (i : Fin 17) :
    WideDecoded site i := by
  cases site with
  | nonce | cap => simp [CopySite.halfwords] at full
  | firstSibling => exact (show ∀ j : Fin 17, WideDecoded .firstSibling j by decide) i
  | sibling l =>
    exact (show ∀ k : Fin 15, CopySite.halfwords (.sibling k) = 16 →
      ∀ j : Fin 17, WideDecoded (.sibling k) j by decide) l full i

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

/-! ### Execution -/

private theorem wide_succ (s : MachineState) (i : Nat) (hi : i < 17) :
    widePrefix s (i+1) = execInstrBr (widePrefix s i) (wideCode[i]?.getD .EBREAK) := by
  have fits : i < wideCode.length := hi
  rw [widePrefix, widePrefix, List.take_succ_eq_append_getElem fits,
      List.foldl_append, List.getElem?_eq_getElem fits]
  rfl

private theorem wide_ordinary (s : MachineState) (i : Fin 17)
    (valid : memoryArgumentsValid s (wideCode[i.val]?.getD .EBREAK) = true) :
    ordinaryStep s (.base (wideCode[i.val]?.getD .EBREAK)) =
      some (execInstrBr s (wideCode[i.val]?.getD .EBREAK)) := by
  fin_cases i <;>
    simp [wideCode, wordLoad, wordStore] at valid ⊢ <;>
    exact ite_eq_left valid

private theorem prefix_pairs (s : MachineState) (n : Nat) (hn : n ≤ 8) :
    widePrefix s (2*n) = (List.range n).foldl (fun t j => pairStep j t) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ← ih (by omega)]
    rw [show 2*(n+1) = (2*n+1)+1 by omega, wide_succ s _ (by omega), wide_succ s _ (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, pairStep]
    have n8 : n < 8 := by omega
    have hl : wideCode[2*n]?.getD .EBREAK = wordLoad n := by
      interval_cases n <;> rfl
    have hs : wideCode[2*n+1]?.getD .EBREAK = wordStore n := by
      interval_cases n <;> rfl
    rw [hl, hs]

private theorem pairs_register (s : MachineState) (n : Nat) (r : Reg) (keep : r ≠ .x31) :
    ((List.range n).foldl (fun t j => pairStep j t) s).getReg r = s.getReg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [pair_register _ _ r keep, ih]

private theorem pairs_memory (s : MachineState) (n : Nat) (hn : n ≤ 8) (source target : Nat)
    (src : s.getReg .x7 = BitVec.ofNat 64 source) (dst : s.getReg .x21 = BitVec.ofNat 64 target) :
    ((List.range n).foldl (fun t j => pairStep j t) s).mem =
      (wordLoopMemory n s (BitVec.ofNat 64 source) (BitVec.ofNat 64 target)).mem := by
  -- Peel pairs from the back: the loop memory is the same sequence of stores.
  have shift (k : Nat) : ∀ (t : MachineState) (a b : Nat),
      (wordLoopMemory (k+1) t (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).mem =
        (let u := wordLoopMemory k t (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
         u.setWord32 (BitVec.ofNat 64 (b+4*k)) (u.getWord32 (BitVec.ofNat 64 (a+4*k)))).mem := by
    induction k with
    | zero => intro t a b; simp [wordLoopMemory]
    | succ k ih =>
      intro t a b
      have four (c : Nat) : BitVec.ofNat 64 c + 4#64 = BitVec.ofNat 64 (c+4) := by
        rw [show (4#64) = BitVec.ofNat 64 4 by rfl, ← BitVec.ofNat_add]
      rw [wordLoopMemory, four, four, ih]
      simp only [wordLoopMemory, four, show a+4+4*k = a+4*(k+1) by omega,
        show b+4+4*k = b+4*(k+1) by omega]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [pair_memory n (by omega), shift n s source target]
    have prev := ih (by omega)
    simp only [pairs_register s n .x21 (by decide), pairs_register s n .x7 (by decide), src, dst,
      ← BitVec.ofNat_add]
    unfold MachineState.setWord32 MachineState.getWord32 MachineState.getMem MachineState.setMem
    rw [prev]

private theorem prefix_full (s : MachineState) :
    wideState s = (widePrefix s 16).setPC ((widePrefix s 16).pc + 64) := by
  rw [wideState, wide_succ s 16 (by decide)]
  rfl

theorem wide_register (s : MachineState) (r : Reg) (keep : r ≠ .x31) :
    (wideState s).getReg r = s.getReg r := by
  rw [prefix_full, MachineState.getReg_setPC, show 16 = 2*8 by rfl, prefix_pairs s 8 (by decide),
    pairs_register s 8 r keep]

private theorem pairs_pc (s : MachineState) (n : Nat) :
    ((List.range n).foldl (fun t j => pairStep j t) s).pc = s.pc + BitVec.ofNat 64 (8*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [pair_pc, ih, BitVec.add_assoc, BitVec.add_assoc]
    congr 1
    rw [show 8*(n+1) = 8*n+8 by omega, BitVec.ofNat_add]
    rfl

theorem wide_pc (s : MachineState) (start : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4*start)) :
    (wideState s).pc = BitVec.ofNat 64 (4096 + 4*(start+32)) := by
  rw [prefix_full]
  change (widePrefix s (2*8)).pc + 64 = _
  rw [prefix_pairs s 8 (by decide), pairs_pc, pc]
  bv_omega

private theorem word_valid (a : Nat) (aligned : a%4 = 0) (bound : a+32 ≤ MEMORY_BYTES) (j : Nat) (hj : j < 8) :
    accessValid (BitVec.ofNat 64 a + BitVec.ofNat 64 (4*j)) 4 = true := by
  have limit : MEMORY_BYTES < 2^64 := by decide
  rw [← BitVec.ofNat_add]
  simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a+4*j < 2^64),
    Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem wide_run (site : CopySite) (s : MachineState) (full : site.halfwords = 16)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*site.start))
    (source dest : Nat) (src : s.getReg .x7 = BitVec.ofNat 64 source)
    (dst : s.getReg .x21 = BitVec.ofNat 64 dest)
    (alignedSrc : source%4 = 0) (alignedDst : dest%4 = 0)
    (apart : source+32 ≤ dest) (fit : dest+32 ≤ MEMORY_BYTES)
    (fuel : Nat) (coins : Bool) :
    execute openingImage (17+fuel) s coins =
      (do let z ← execute openingImage fuel (wideState s) coins
          return z.charge 17 0) := by
  have loads := word_valid source alignedSrc (by omega)
  have stores := word_valid dest alignedDst fit
  apply execute_unit_steps (states := widePrefix s)
  intro i hi
  refine ⟨.base (wideCode[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · have top := copy_site_inside site ⟨15, by omega⟩
    change site.start+2*15+1 < 685 at top
    apply packed_fetch_base _ (site.start+i) _ (by omega) _ (wide_decoded site full ⟨i,hi⟩)
    -- the pc after `i` straight-line steps
    have pcs : (widePrefix s i).pc = s.pc + BitVec.ofNat 64 (4*i) := by
      rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [show i = 2*k by omega, prefix_pairs s k (by omega), pairs_pc]
        congr 2; omega
      · have k8 : k < 8 := by omega
        rw [show i = 2*k+1 by omega, wide_succ s _ (by omega), prefix_pairs s k (by omega)]
        have hl : wideCode[2*k]?.getD .EBREAK = wordLoad k := by
          interval_cases k <;> rfl
        rw [hl]
        simp only [wordLoad, execInstrBr]
        change ((List.range k).foldl (fun t j => pairStep j t) s).pc + 4 = _
        rw [pairs_pc]
        bv_omega
    rw [pcs, pc]
    bv_omega
  · rw [wide_succ s i hi]
    apply wide_ordinary _ ⟨i,hi⟩
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · rcases (show k < 8 ∨ k = 8 by omega) with lt | eq
      · have hl : wideCode[i]?.getD .EBREAK = wordLoad k := by
          rw [show i = 2*k by omega]; interval_cases k <;> rfl
        rw [hl, show i = 2*k by omega, prefix_pairs s k (by omega)]
        simp only [memoryArgumentsValid, memAccess, wordLoad, small_sign k lt,
          pairs_register s k .x7 (by decide), src, loads k lt]
      · subst eq
        have hj : wideCode[i]?.getD .EBREAK = .JAL .x0 64 := by rw [show i = 16 by omega]; rfl
        rw [hj]
        rfl
    · have lt : k < 8 := by omega
      have hl : wideCode[2*k]?.getD .EBREAK = wordLoad k := by
        interval_cases k <;> rfl
      have hs : wideCode[i]?.getD .EBREAK = wordStore k := by
        rw [show i = 2*k+1 by omega]; interval_cases k <;> rfl
      rw [hs, show i = 2*k+1 by omega, wide_succ s _ (by omega), prefix_pairs s k (by omega), hl]
      simp only [memoryArgumentsValid, memAccess, wordStore, wordLoad, execInstrBr, small_sign k lt,
        MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x21),
        pairs_register s k .x21 (by decide), dst, stores k lt]
  · rcases (show i < 16 ∨ i = 16 by omega) with lt | eq
    · rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
      · have k8 : k < 8 := by omega
        have hl : wideCode[i]?.getD .EBREAK = wordLoad k := by
          rw [show i = 2*k by omega]; interval_cases k <;> rfl
        rw [hl]; rfl
      · have k8 : k < 8 := by omega
        have hs : wideCode[i]?.getD .EBREAK = wordStore k := by
          rw [show i = 2*k+1 by omega]; interval_cases k <;> rfl
        rw [hs]; rfl
    · subst eq; rfl

theorem wide_memory (s : MachineState) (source dest : Nat)
    (src : s.getReg .x7 = BitVec.ofNat 64 source)
    (dst : s.getReg .x21 = BitVec.ofNat 64 dest)
    (alignedSrc : source%4 = 0) (alignedDst : dest%4 = 0)
    (apart : source+32 ≤ dest) (fit : dest+32 ≤ MEMORY_BYTES) :
    ByteCopy s (wideState s) source dest 32 ∧
      ∀ base address : Nat, address < base → base ≤ dest → base%8 = 0 →
        (wideState s).getMem (BitVec.ofNat 64 address) = s.getMem (BitVec.ofNat 64 address) := by
  have limit : MEMORY_BYTES < 2^64 := by decide
  have mem : (wideState s).mem =
      (copyLoopMemory false 16 s (BitVec.ofNat 64 source) (BitVec.ofNat 64 dest)).mem := by
    rw [prefix_full]
    change (widePrefix s (2*8)).mem = _
    rw [prefix_pairs s 8 (by decide), pairs_memory s 8 (by decide) source dest src dst,
      word_loop_halves 8 s source dest alignedSrc alignedDst (by omega) (by omega)]
  obtain ⟨copied, frame⟩ := forward_disjoint_memory 16 s source dest
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨fun index inside => ?_, fun address outside => ?_⟩, ?_⟩
  · simpa only [MachineState.getByte, MachineState.getMem, mem] using copied index inside
  · simpa only [MachineState.getByte, MachineState.getMem, mem] using frame address outside
  · intro base address below upper aligned
    simpa only [MachineState.getMem, mem] using
      copyLoop_words_before 16 s source dest base address below upper aligned (by omega)

end TwoPermutationPrototype.PackedOpening
