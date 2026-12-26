import CommitGolfCandidate.SubroutineProofs

/-! Complete CPS specification of `sub_leaf_hash` (`160` steps, `247` cycles, `12` calls ->
`leafDigestQ`) in the `check` image (`subBase = 373`).

Layout (lane a4): call 0 (`+0 .. +37`) builds `leafCall0Input` in `H = SCRATCH_IO`: salt words, index,
the stash word (entry bytes `31 + 32 b`, `b < 8`), entry words `0..3` and tag byte `0`.
Calls `j = 1..7` (`+25 + 13 j .. +37 + 13 j`) copy entry words `4j .. 4j+3` to `H+32 .. H+56` and
write tag `j` into byte 63; the chaining value stays in `H .. H+32` (the compression output). -/

namespace CommitGolfCandidate
set_option maxRecDepth 16384
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

/-! ### Leaf Subroutine Instruction Blocks & Shared-Code Verification -/

def leafEcallSetup : List Instr :=
  [.ADDI .x5 .x0 0#12, .ADDI .x10 .x21 0#12, .ADDI .x11 .x0 64#12,
   .ADDI .x12 .x21 0#12, .ADDI .x13 .x0 0#12]

def leafStashBlock : List Instr :=
  [.LBU .x6 .x8 31#12, .SB .x21 .x6 24#12,
   .LBU .x6 .x8 63#12, .SB .x21 .x6 25#12,
   .LBU .x6 .x8 95#12, .SB .x21 .x6 26#12,
   .LBU .x6 .x8 127#12, .SB .x21 .x6 27#12,
   .LBU .x6 .x8 159#12, .SB .x21 .x6 28#12,
   .LBU .x6 .x8 191#12, .SB .x21 .x6 29#12,
   .LBU .x6 .x8 223#12, .SB .x21 .x6 30#12,
   .LBU .x6 .x8 255#12, .SB .x21 .x6 31#12]

def leafBlock0 : List Instr :=
  [.ADDI .x3 .x1 0#12, .SD .x21 .x15 0#12, .SD .x21 .x16 8#12, .SD .x21 .x17 16#12] ++
  leafStashBlock ++
  [.LD .x6 .x8 0#12,  .SD .x21 .x6 32#12,
   .LD .x6 .x8 8#12,  .SD .x21 .x6 40#12,
   .LD .x6 .x8 16#12, .SD .x21 .x6 48#12,
   .LD .x6 .x8 24#12, .SD .x21 .x6 56#12,
   .SB .x21 .x0 63#12,
   .ADDI .x7 .x0 0#12, .ADDI .x7 .x0 0#12, .ADDI .x7 .x0 0#12] ++ leafEcallSetup

def leafMidBlock (j : Nat) : List Instr :=
  [.LD .x6 .x8 (BitVec.ofNat 12 (32 * j)),      .SD .x21 .x6 32#12,
   .LD .x6 .x8 (BitVec.ofNat 12 (32 * j + 8)),  .SD .x21 .x6 40#12,
   .LD .x6 .x8 (BitVec.ofNat 12 (32 * j + 16)), .SD .x21 .x6 48#12,
   .LD .x6 .x8 (BitVec.ofNat 12 (32 * j + 24)), .SD .x21 .x6 56#12,
   .ADDI .x7 .x0 0#12, .ADDI .x7 .x0 0#12,
   .ADDI .x7 .x0 (BitVec.ofNat 12 j), .SB .x21 .x7 63#12]

/-- `check` contains `sub_leaf_hash` at `subBase` followed by `sub_harden4` and `sub_pack_pair31`. -/
structure HasLeafSubroutine {count : Nat} (packed : Packed count) (subBase : Nat) : Prop where
  core : HasCoreSubroutines packed subBase
  hL0 : BlockMatches packed subBase leafBlock0
  hE0 : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 37, by have := core.hBound; omega⟩) = some (.base .ECALL)
  hLj : ∀ j, 1 ≤ j → j ≤ 7 → BlockMatches packed (subBase + 25 + 13 * j) (leafMidBlock j)
  hEj : ∀ j (hj : 1 ≤ j ∧ j ≤ 7),
    decodeInstruction (packedGetDiv 32 packed ⟨subBase + 37 + 13 * j, by have := core.hBound; omega⟩) =
      some (.base .ECALL)
  hTag : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 129, by have := core.hBound; omega⟩) = some (.base (.ADDI .x14 .x0 32#12))
  hJal : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 130, by have := core.hBound; omega⟩) = some (.base (.JAL .x1 12#21))
  hRest : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 131, by have := core.hBound; omega⟩) = some (.base (.ADDI .x1 .x3 0#12))
  hRet : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 132, by have := core.hBound; omega⟩) = some (.base (.JALR .x0 .x1 0#12))

set_option maxRecDepth 8192 in
theorem check_has_leaf_subroutine : HasLeafSubroutine CommitGolf.Artifact.checkCode 373 where
  core := check_has_core_subroutines
  hL0 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE0 := rfl
  hLj := fun j hj1 hj7 => by
    interval_cases j <;> exact ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hEj := fun j hj => by
    obtain ⟨hj1, hj7⟩ := hj
    interval_cases j <;>
      (show decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨_, by decide⟩) = _; rfl)
  hTag := rfl
  hJal := rfl
  hRest := rfl
  hRet := rfl

/-! ### Local symbolic-execution helpers -/

/-- One- or eight-byte access validity (avoids unifying the access width). -/
theorem ls_acc (addr n : Nat) (hn : n = 1 ∨ n = 8) (hal : n = 8 → addr % 8 = 0)
    (hlt : addr + n ≤ MEMORY_BYTES) : accessValid (BitVec.ofNat 64 addr) n = true := by
  rcases hn with rfl | rfl
  · exact accessValid_1_of_lt addr hlt
  · exact accessValid_8_of_aligned addr (hal rfl) hlt

theorem ls_se12 (k : Nat) (hk : k < 2048) :
    signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 k := by
  have hlt : (BitVec.ofNat 12 k).toNat < 2048 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
  rw [signExtend12_of_lt_2048 _ hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem ls_getMem_setMem (s : MachineState) (a a' v : Word) :
    (s.setMem a v).getMem a' = if a' = a then v else s.getMem a' := by
  split_ifs with h
  · subst h; exact MachineState.getMem_setMem_eq
  · exact MachineState.getMem_setMem_ne h

theorem ls_ofNat_ne {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616)
    (h : a ≠ b) : (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = False := by
  simp only [eq_iff_iff, iff_false]
  intro heq
  have := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

theorem ls_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add (n := 64) a b).symm

theorem ls_align (x y : Nat) (_hx : x < 18446744073709551616) (hy : y = 8 * (x / 8)) :
    alignToDword (BitVec.ofNat 64 x) = BitVec.ofNat 64 y := by
  subst hy
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
  have hpow : 8 * (x / 8) = (x >>> 3) <<< 3 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [hpow, Nat.testBit_shiftLeft]
  by_cases h3 : k < 3
  · interval_cases k
    · simp [show Nat.testBit 7 0 = true by decide]
    · simp [show Nat.testBit 7 1 = true by decide]
    · simp [show Nat.testBit 7 2 = true by decide]
  · have h7k : Nat.testBit 7 k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [h7k, Bool.not_false, Bool.and_true, show 3 ≤ k by omega, decide_true, Bool.true_and,
      Nat.testBit_shiftRight]
    exact congrArg (Nat.testBit x) (by omega)

theorem ls_boff (x k : Nat) (hx : x < 18446744073709551616) (hk : k = x % 8) :
    byteOffset (BitVec.ofNat 64 x) = k := by
  unfold byteOffset
  rw [hk, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    show (7#64).toNat = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem ls_trunc_zext (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  ext i hi; simp [hi, show i < 64 by omega]

theorem ls_extractByte7 (w : Word64) : extractByte w 7 = w.extractLsb' 56 8 := by
  unfold extractByte; ext i hi; simp [hi] <;> omega

theorem ls_rb_getLsbD (w : Word64) (pos : Nat) (b : BitVec 8) (i : Nat) (hi : i < 64) :
    (replaceByte w pos b).getLsbD i =
      if pos * 8 ≤ i ∧ i < pos * 8 + 8 then b.getLsbD (i - pos * 8) else w.getLsbD i := by
  unfold replaceByte
  have hff : (0xFF#64 : Word64) = BitVec.ofNat 64 (2 ^ 8 - 1) := rfl
  simp only [hff, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, hi, decide_true,
    Bool.true_and]
  by_cases h1 : i < pos * 8
  · have h2 : ¬ (pos * 8 ≤ i ∧ i < pos * 8 + 8) := by omega
    simp [h1, h2]
  · by_cases h3 : i < pos * 8 + 8
    · have h2 : pos * 8 ≤ i ∧ i < pos * 8 + 8 := ⟨by omega, h3⟩
      simp [h1, h2, show i - pos * 8 < 8 by omega, show i - pos * 8 < 64 by omega]
    · have h2 : ¬ (pos * 8 ≤ i ∧ i < pos * 8 + 8) := by omega
      have hb := BitVec.getLsbD_of_ge b (i - pos * 8) (by omega)
      simp [h1, h2, show ¬ (i - pos * 8 < 8) by omega, hb]

/-- Replacing byte 7 by the low byte of `j < 256`. -/
theorem ls_tagWord (W : Word64) (j : Nat) (hj : j < 256) :
    replaceByte W 7 ((BitVec.ofNat 64 j).truncate 8) = BitVec.ofNat 8 j ++ W.extractLsb' 0 56 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ls_rb_getLsbD _ _ _ _ hi]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 56
  · simp [h, show ¬ (7 * 8 ≤ i) by omega]
  · simp [h, show 7 * 8 ≤ i by omega, show i < 7 * 8 + 8 by omega, BitVec.getLsbD_ofNat,
      show i - 56 < 8 by omega, show i - 56 < 64 by omega]

/-- Eight byte replacements fill a whole word. -/
theorem ls_stashWord (w : Word64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    replaceByte (replaceByte (replaceByte (replaceByte (replaceByte (replaceByte (replaceByte
      (replaceByte w 0 b0) 1 b1) 2 b2) 3 b3) 4 b4) 5 b5) 6 b6) 7 b7 =
      ((((((b7 ++ b6) ++ b5) ++ b4) ++ b3) ++ b2) ++ b1) ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ls_rb_getLsbD _ _ _ _ hi, BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem ls_wordOfEntry_top (e : Entry) (b : Nat) (hb : b < 8) :
    (wordOfEntry e (4 * b + 3)).extractLsb' 56 8 = e.extractLsb' (256 * b + 248) 8 := by
  unfold wordOfEntry
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    show 56 + i < 64 by omega]
  congr 1; omega

-- Symbolic execution simp set: unfold a concrete linear block and resolve register/memory reads.
open Lean Parser Tactic in
macro "ls_simp" "[" ts:simpLemma,* "]" loc:(location)? : tactic => `(tactic| simp (disch := omega) only [List.foldl_cons,
      List.foldl_nil, execInstrBr, MachineState.getReg_setPC, MachineState.getMem_setPC,
      MachineState.getMem_setReg, setMem_getReg, getReg_setReg_if, ls_getMem_setMem, ls_se12,
      ls_ofNat_add, ls_ofNat_ne, reduceCtorEq, ↓reduceIte, eq_self_iff_true, ite_true, ite_false,
      setPC_pc, setReg_pc, setMem_pc, $ts,*] $(loc)?)

/-- The entry (32 aligned words at `entryPtr`) and `H = SCRATCH_IO .. +64` are disjoint as Nat ranges. -/
theorem ls_disj (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ w < 32, ∀ k < 8, BitVec.ofNat 64 (entryPtr + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) :
    entryPtr + 256 ≤ SCRATCH_IO ∨ SCRATCH_IO + 64 ≤ entryPtr := by
  have hS : SCRATCH_IO = 17179869184 := rfl
  have hM : MEMORY_BYTES = 68719476736 := rfl
  by_contra hc
  rw [not_or] at hc
  by_cases hle : entryPtr ≤ SCRATCH_IO
  · have := hE_disj ((SCRATCH_IO - entryPtr) / 8) (by omega) 0 (by omega)
    exact this (congrArg (BitVec.ofNat 64) (by omega))
  · have := hE_disj 0 (by omega) ((entryPtr - SCRATCH_IO) / 8) (by omega)
    exact this (congrArg (BitVec.ofNat 64) (by omega))

def leafBlockNext (blk : List Instr) (state : MachineState) (d : Digest) : MachineState :=
  writeBits (blk.foldl execInstrBr state) (BitVec.ofNat 64 SCRATCH_IO) d

def LeafHashPost (state s' : MachineState) (d : Digest) : Prop :=
  s'.pc = (state.getReg .x1) &&& ~~~1#64 ∧
  (∀ k < 4, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 d k) ∧
  (∀ addr, (∀ k < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s'.getMem addr = state.getMem addr) ∧
  (∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] →
    s'.getReg r = state.getReg r)

def leafTailNext (s7 : MachineState) (h1 h2 h3 h4 : Digest) : MachineState :=
  let sTag := execInstrBr s7 (.ADDI .x14 .x0 32#12)
  let sJal := execInstrBr sTag (.JAL .x1 12#21)
  let sH := harden4Next sJal h1 h2 h3 h4
  execInstrBr (execInstrBr sH (.ADDI .x1 .x3 0#12)) (.JALR .x0 .x1 0#12)

def leafHashNext (state : MachineState) (y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4 : Digest) : MachineState :=
  let s0 := leafBlockNext leafBlock0 state y0
  let s1 := leafBlockNext (leafMidBlock 1) s0 y1
  let s2 := leafBlockNext (leafMidBlock 2) s1 y2
  let s3 := leafBlockNext (leafMidBlock 3) s2 y3
  let s4 := leafBlockNext (leafMidBlock 4) s3 y4
  let s5 := leafBlockNext (leafMidBlock 5) s4 y5
  let s6 := leafBlockNext (leafMidBlock 6) s5 y6
  let s7 := leafBlockNext (leafMidBlock 7) s6 y7
  leafTailNext s7 h1 h2 h3 h4

/-- Invariant at the start of leaf block `j` (`1 ≤ j ≤ 8`; `j = 8` is the harden call site `+129`). -/
def LeafInv (state s : MachineState) (subBase j : Nat) (y : Digest) : Prop :=
  s.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 25 + 13 * j)) ∧
  (∀ k < 4, s.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 y k) ∧
  (∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s.getMem a = state.getMem a) ∧
  (∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] →
    s.getReg r = state.getReg r) ∧
  s.getReg .x3 = state.getReg .x1 ∧
  CompressionABI s

/-! ### One linear block followed by a compression ECALL reading and writing `H` -/

theorem leaf_block_ecall {count : Nat} (packed : Packed count) (data : List Byte)
    (base : Nat) (blk : List Instr) (hmatch : BlockMatches packed base blk)
    (hlin : blk.all isLinearInstr = true) (eidx : Nat) (hlt : eidx < count)
    (hE : decodeInstruction (packedGetDiv 32 packed ⟨eidx, hlt⟩) = some (.base .ECALL))
    (heidx : eidx = base + blk.length)
    (hbound : 0x1000 + 4 * (base + blk.length + 1) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hval : ∀ (i : Nat) (hi : i < blk.length),
      memoryArgumentsValid ((blk.take i).foldl execInstrBr state) blk[i] = true)
    (habi : CompressionABI (blk.foldl execInstrBr state))
    (X : BitVec 512) (hX : readBuffer (blk.foldl execInstrBr state) SCRATCH_IO 64 = X) :
    (∀ d, (leafBlockNext blk state d).pc = BitVec.ofNat 64 (0x1000 + 4 * (base + blk.length + 1)) ∧
      CompressionABI (leafBlockNext blk state d) ∧
      (∀ k < 4, (leafBlockNext blk state d).getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 d k) ∧
      (∀ a, (∀ k < 4, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) →
        (leafBlockNext blk state d).getMem a = (blk.foldl execInstrBr state).getMem a) ∧
      (∀ r, (leafBlockNext blk state d).getReg r = (blk.foldl execInstrBr state).getReg r)) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (blk.length + 1 + fuel) state allowCoins =
        (do let y ← compQ X
            let res ← execute ⟨decode 32 packed, data⟩ fuel (leafBlockNext blk state y) allowCoins
            return res.charge (blockCycles blk + 8) 1) := by
  let sBlk := blk.foldl execInstrBr state
  have hpcB : sBlk.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + blk.length)) := by
    rw [pc_foldl_linear blk state hlin, hpc, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  refine ⟨fun d => ⟨?_, ?_, ?_, ?_, ?_⟩, fun fuel allowCoins => ?_⟩
  · rw [show (leafBlockNext blk state d).pc = sBlk.pc + 4 from writeBits_pc sBlk _ d, hpcB, pc_add_4]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · exact CompressionABI.transfer (s := sBlk) habi (fun r _ => writeBits_register sBlk _ d r)
  · exact (writeBits_256_getMem sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; norm_num [MEMORY_BYTES]) d).1
  · exact fun a ha => (writeBits_256_getMem sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega)
      (by unfold SCRATCH_IO; norm_num [MEMORY_BYTES]) d).2 a ha
  · exact fun r => writeBits_register sBlk _ d r
  · rw [show blk.length + 1 + fuel = blk.length + (fuel + 1) by omega]
    rw [execute_linear_block packed data base blk hmatch hlin (by omega) state hpc hval]
    subst heidx
    rw [execute_compress_ecall_packed packed data (base + blk.length) hlt hE (by omega) sBlk hpcB
      habi.1 habi.2.2.2.2 habi.2.2.1
      (by rw [habi.2.1, scratch_io_toNat]; exact scratch_io_al)
      (by rw [habi.2.2.2.1, scratch_io_toNat]; exact scratch_io_al)
      (by rw [habi.2.1, scratch_io_toNat]; exact scratch_io_rg64)
      (by rw [habi.2.2.2.1, scratch_io_toNat]; exact scratch_io_rg32)]
    rw [habi.2.1, habi.2.2.2.1, scratch_io_toNat, hX]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro y
    apply bind_congr; intro res
    rw [charge_charge]
    exact pure_charge_eq _ _ _ _ _ (by omega) (by omega)

/-! ### Call 0 (`+0 .. +37`, 38 steps, 45 cy, 1 call) -/

theorem leafBlock0_facts (state : MachineState)
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hdisj : entryPtr + 256 ≤ SCRATCH_IO ∨ SCRATCH_IO + 64 ≤ entryPtr)
    (entry : Entry) (hE_w : ∀ w < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (salt : Salt) (idx : Index)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx15 : state.getReg .x15 = salt.extractLsb' 0 64)
    (hx16 : state.getReg .x16 = (0#11) ++ salt.extractLsb' 64 53)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 idx.val)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO) :
    (∀ (i : Nat) (hi : i < leafBlock0.length),
      memoryArgumentsValid ((leafBlock0.take i).foldl execInstrBr state) leafBlock0[i] = true) ∧
    CompressionABI (leafBlock0.foldl execInstrBr state) ∧
    readBuffer (leafBlock0.foldl execInstrBr state) SCRATCH_IO 64 = leafCall0Input salt idx entry ∧
    (∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) →
      (leafBlock0.foldl execInstrBr state).getMem a = state.getMem a) ∧
    (leafBlock0.foldl execInstrBr state).getReg .x3 = state.getReg .x1 ∧
    (∀ r, r ∉ [.x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13] →
      (leafBlock0.foldl execInstrBr state).getReg r = state.getReg r) := by
  have hS : SCRATCH_IO = 17179869184 := rfl
  have hM : MEMORY_BYTES = 68719476736 := rfl
  have ew : ∀ w < 32, ∀ n, n = 8 * w →
      state.getMem (BitVec.ofNat 64 (entryPtr + n)) = wordOfEntry entry w := by
    intro w hw n hn; subst hn; exact hE_w w hw
  have ew0 : state.getMem (BitVec.ofNat 64 entryPtr) = wordOfEntry entry 0 := by
    simpa using hE_w 0 (by decide)
  have ew1 := ew 1 (by decide) 8 rfl
  have ew2 := ew 2 (by decide) 16 rfl
  have ew3 := ew 3 (by decide) 24 rfl
  have ew7 := ew 7 (by decide) 56 rfl
  have ew11 := ew 11 (by decide) 88 rfl
  have ew15 := ew 15 (by decide) 120 rfl
  have ew19 := ew 19 (by decide) 152 rfl
  have ew23 := ew 23 (by decide) 184 rfl
  have ew27 := ew 27 (by decide) 216 rfl
  have ew31 := ew 31 (by decide) 248 rfl
  have gA : ∀ n, n % 8 = 7 → n < 256 →
      alignToDword (BitVec.ofNat 64 (entryPtr + n)) = BitVec.ofNat 64 (entryPtr + (n - 7)) :=
    fun n h1 h2 => ls_align _ _ (by omega) (by omega)
  have gB : ∀ n, n % 8 = 7 → n < 256 → byteOffset (BitVec.ofNat 64 (entryPtr + n)) = 7 :=
    fun n h1 h2 => ls_boff _ _ (by omega) (by omega)
  have hA : ∀ n, 24 ≤ n → n < 32 →
      alignToDword (BitVec.ofNat 64 (SCRATCH_IO + n)) = BitVec.ofNat 64 (SCRATCH_IO + 24) :=
    fun n h1 h2 => ls_align _ _ (by omega) (by omega)
  have hB : ∀ n, 24 ≤ n → n < 32 → byteOffset (BitVec.ofNat 64 (SCRATCH_IO + n)) = n - 24 :=
    fun n h1 h2 => ls_boff _ _ (by omega) (by omega)
  have hal63 : alignToDword (BitVec.ofNat 64 (SCRATCH_IO + 63)) = BitVec.ofNat 64 (SCRATCH_IO + 56) :=
    ls_align _ _ (by omega) (by omega)
  have hbo63 : byteOffset (BitVec.ofNat 64 (SCRATCH_IO + 63)) = 7 := ls_boff _ _ (by omega) (by omega)
  have t0 : (wordOfEntry entry 3).extractLsb' 56 8 = entry.extractLsb' 248 8 := ls_wordOfEntry_top entry 0 (by decide)
  have t1 : (wordOfEntry entry 7).extractLsb' 56 8 = entry.extractLsb' 504 8 := ls_wordOfEntry_top entry 1 (by decide)
  have t2 : (wordOfEntry entry 11).extractLsb' 56 8 = entry.extractLsb' 760 8 := ls_wordOfEntry_top entry 2 (by decide)
  have t3 : (wordOfEntry entry 15).extractLsb' 56 8 = entry.extractLsb' 1016 8 := ls_wordOfEntry_top entry 3 (by decide)
  have t4 : (wordOfEntry entry 19).extractLsb' 56 8 = entry.extractLsb' 1272 8 := ls_wordOfEntry_top entry 4 (by decide)
  have t5 : (wordOfEntry entry 23).extractLsb' 56 8 = entry.extractLsb' 1528 8 := ls_wordOfEntry_top entry 5 (by decide)
  have t6 : (wordOfEntry entry 27).extractLsb' 56 8 = entry.extractLsb' 1784 8 := ls_wordOfEntry_top entry 6 (by decide)
  have t7 : (wordOfEntry entry 31).extractLsb' 56 8 = entry.extractLsb' 2040 8 := ls_wordOfEntry_top entry 7 (by decide)
  have hval : ∀ (i : Nat) (hi : i < leafBlock0.length),
      memoryArgumentsValid ((leafBlock0.take i).foldl execInstrBr state) leafBlock0[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [leafBlock0, leafStashBlock, leafEcallSetup, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (intro st; rfl)
      | (refine ⟨rfl, ?_⟩
         first
           | (rw [hx8, ls_se12 _ (by omega), ls_ofNat_add]
              exact ls_acc _ _ (by omega) (fun _ => by omega) (by omega))
           | (rw [hx8, show signExtend12 0#12 = 0 by decide, bv64_add_zero]
              exact accessValid_8_of_aligned _ (by omega) (by omega))
           | (rw [hx21, ls_se12 _ (by omega), ls_ofNat_add]
              exact ls_acc _ _ (by omega) (fun _ => by omega) (by omega))
           | (rw [hx21, show signExtend12 0#12 = 0 by decide, bv64_add_zero]
              exact accessValid_8_of_aligned _ (by omega) (by omega)))
  have hs : leafBlock0.foldl execInstrBr state = leafBlock0.foldl execInstrBr state := rfl
  conv at hs => rhs; simp only [leafBlock0, leafStashBlock, leafEcallSetup, List.cons_append, List.nil_append]
  ls_simp [MachineState.setByte, MachineState.getByte, hx8, hx15, hx16, hx17, hx21, getReg_x0,
    BitVec.zero_add, bv64_add_zero, show signExtend12 0#12 = 0 by decide, ew0, ew1, ew2, ew3, ew7, ew11, ew15, ew19, ew23, ew27, ew31,
    gA, gB, hA, hB, hal63, hbo63, ls_trunc_zext, ls_extractByte7] at hs
  have hreg : ∀ r, r ∉ [.x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13] →
      (leafBlock0.foldl execInstrBr state).getReg r = state.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h3, h5, h6, h7, h10, h11, h12, h13⟩ := hr
    rw [hs]; ls_simp [h3, h5, h6, h7, h10, h11, h12, h13]
  refine ⟨hval, ?_, ?_, ?_, ?_, hreg⟩
  · unfold CompressionABI
    rw [hs]; ls_simp [hx21, getReg_x0, BitVec.zero_add, bv64_add_zero, show signExtend12 0#12 = 0 by decide]
    repeat' constructor
  · rw [readBuffer_64_eq_ofWords8 _ SCRATCH_IO (by omega)]
    rw [hs]
    ls_simp [bv64_add_zero]
    rw [ls_stashWord, ls_tagWord _ 0 (by decide), t0, t1, t2, t3, t4, t5, t6, t7]
    rfl
  · intro a ha
    have h0 := ha 0 (by decide); have h1 := ha 1 (by decide); have h2 := ha 2 (by decide)
    have h3 := ha 3 (by decide); have h4 := ha 4 (by decide); have h5 := ha 5 (by decide)
    have h6 := ha 6 (by decide); have h7 := ha 7 (by decide)
    simp only [Nat.reduceMul, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7
    rw [hs]; ls_simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · rw [hs]; ls_simp [bv64_add_zero, show signExtend12 0#12 = 0 by decide]

theorem leafCall0_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * subBase))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ w < 32, ∀ k < 8, BitVec.ofNat 64 (entryPtr + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (entry : Entry) (hE_w : ∀ w < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (salt : Salt) (idx : Index)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx15 : state.getReg .x15 = salt.extractLsb' 0 64)
    (hx16 : state.getReg .x16 = (0#11) ++ salt.extractLsb' 64 53)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 idx.val)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO) :
    (∀ y0, LeafInv state (leafBlockNext leafBlock0 state y0) subBase 1 y0) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (38 + fuel) state allowCoins =
        (do let y0 ← compQ (leafCall0Input salt idx entry)
            let res ← execute ⟨decode 32 packed, data⟩ fuel (leafBlockNext leafBlock0 state y0) allowCoins
            return res.charge 45 1) := by
  have hdisj := ls_disj entryPtr hE_al hE_rg hE_disj
  obtain ⟨hval, habiB, hbuf, hmemB, hx3B, hregB⟩ :=
    leafBlock0_facts state entryPtr hE_al hE_rg hdisj entry hE_w salt idx hx8 hx15 hx16 hx17 hx21
  have hlen : leafBlock0.length = 37 := rfl
  have hcy : blockCycles leafBlock0 = 37 := rfl
  obtain ⟨hpost, hex⟩ := leaf_block_ecall packed data subBase leafBlock0 hsub.hL0 (by decide)
    (subBase + 37) (by have := hsub.core.hBound; omega) hsub.hE0 (by rw [hlen])
    (by rw [hlen]; omega) state hpc hval habiB _ hbuf
  refine ⟨fun y0 => ?_, fun fuel allowCoins => ?_⟩
  · obtain ⟨p1, p2, p3, p4, p5⟩ := hpost y0
    refine ⟨?_, p3, ?_, ?_, ?_, p2⟩
    · rw [p1, hlen]; try exact congrArg (BitVec.ofNat 64) (by omega)
    · intro a ha
      rw [p4 a (fun k hk => ha k (by omega)), hmemB a ha]
    · intro r hr
      rw [p5, hregB r (fun h => hr ((by decide : ∀ x ∈ [Reg.x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13],
        x ∈ [Reg.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29]) r h))]
    · rw [p5, hx3B]
  · have := hex fuel allowCoins
    rw [hlen, hcy] at this
    exact this

/-! ### Calls `j = 1..7` (`13` steps, `20` cy, `1` call each) -/

theorem leafMid_facts (j : Nat) (hj : 1 ≤ j ∧ j ≤ 7) (s : MachineState)
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hdisj : entryPtr + 256 ≤ SCRATCH_IO ∨ SCRATCH_IO + 64 ≤ entryPtr)
    (entry : Entry) (hE_w : ∀ w < 32, s.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (y : Digest) (hy : ∀ k < 4, s.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 y k)
    (habi : CompressionABI s) :
    (∀ (i : Nat) (hi : i < (leafMidBlock j).length),
      memoryArgumentsValid (((leafMidBlock j).take i).foldl execInstrBr s) (leafMidBlock j)[i] = true) ∧
    CompressionABI ((leafMidBlock j).foldl execInstrBr s) ∧
    readBuffer ((leafMidBlock j).foldl execInstrBr s) SCRATCH_IO 64 = leafCallJInput y entry j ∧
    (∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) →
      ((leafMidBlock j).foldl execInstrBr s).getMem a = s.getMem a) ∧
    (∀ r, r ≠ .x6 → r ≠ .x7 → ((leafMidBlock j).foldl execInstrBr s).getReg r = s.getReg r) := by
  have hS : SCRATCH_IO = 17179869184 := rfl
  have hM : MEMORY_BYTES = 68719476736 := rfl
  obtain ⟨hj1, hj7⟩ := hj
  have e0 : s.getMem (BitVec.ofNat 64 (entryPtr + 32 * j)) = wordOfEntry entry (4 * j) := by
    rw [← hE_w (4 * j) (by omega)]; congr 2; omega
  have e1 : s.getMem (BitVec.ofNat 64 (entryPtr + (32 * j + 8))) = wordOfEntry entry (4 * j + 1) := by
    rw [← hE_w (4 * j + 1) (by omega)]; congr 2; omega
  have e2 : s.getMem (BitVec.ofNat 64 (entryPtr + (32 * j + 16))) = wordOfEntry entry (4 * j + 2) := by
    rw [← hE_w (4 * j + 2) (by omega)]; congr 2; omega
  have e3 : s.getMem (BitVec.ofNat 64 (entryPtr + (32 * j + 24))) = wordOfEntry entry (4 * j + 3) := by
    rw [← hE_w (4 * j + 3) (by omega)]; congr 2; omega
  have y0 : s.getMem (BitVec.ofNat 64 SCRATCH_IO) = wordOf256 y 0 := by
    simpa using hy 0 (by decide)
  have y1 := hy 1 (by decide)
  have y2 := hy 2 (by decide)
  have y3 := hy 3 (by decide)
  simp only [Nat.mul_one, Nat.reduceMul] at y1 y2 y3
  have hal63 : alignToDword (BitVec.ofNat 64 (SCRATCH_IO + 63)) = BitVec.ofNat 64 (SCRATCH_IO + 56) :=
    ls_align _ _ (by omega) (by omega)
  have hbo63 : byteOffset (BitVec.ofNat 64 (SCRATCH_IO + 63)) = 7 := ls_boff _ _ (by omega) (by omega)
  have hs : (leafMidBlock j).foldl execInstrBr s = (leafMidBlock j).foldl execInstrBr s := rfl
  conv at hs => rhs; simp only [leafMidBlock]
  ls_simp [MachineState.setByte, hx8, hx21, e0, e1, e2, e3, hal63, hbo63, getReg_x0, BitVec.zero_add] at hs
  have hreg : ∀ r, r ≠ .x6 → r ≠ .x7 → ((leafMidBlock j).foldl execInstrBr s).getReg r = s.getReg r := by
    intro r h6 h7; rw [hs]; ls_simp [h6, h7]
  refine ⟨?_, ?_, ?_, ?_, hreg⟩
  · apply memValid_foldl_of_preserved
    intro ins hins
    simp only [leafMidBlock, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (intro st; rfl)
      | (refine ⟨by simp [leafMidBlock, instrDestReg], ?_⟩
         first
           | (rw [hx8, ls_se12 _ (by omega), ls_ofNat_add]
              exact accessValid_8_of_aligned _ (by omega) (by omega))
           | (rw [hx21, ls_se12 _ (by omega), ls_ofNat_add]
              exact ls_acc _ _ (by omega) (fun _ => by omega) (by omega)))
  · obtain ⟨a5, a10, a11, a12, a13⟩ := habi
    exact ⟨(hreg _ (by decide) (by decide)).trans a5, (hreg _ (by decide) (by decide)).trans a10,
      (hreg _ (by decide) (by decide)).trans a11, (hreg _ (by decide) (by decide)).trans a12,
      (hreg _ (by decide) (by decide)).trans a13⟩
  · rw [readBuffer_64_eq_ofWords8 _ SCRATCH_IO (by omega)]
    rw [hs]
    ls_simp [y0, y1, y2, y3]
    unfold leafCallJInput ofWords8 leafTail56
    rw [ofWords4_wordOf256, ls_tagWord _ j (by omega)]
  · intro a ha
    have h4 := ha 4 (by decide); have h5 := ha 5 (by decide)
    have h6 := ha 6 (by decide); have h7 := ha 7 (by decide)
    simp only [Nat.reduceMul] at h4 h5 h6 h7
    rw [hs]; ls_simp [h4, h5, h6, h7]

theorem leafMid_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (j : Nat) (hj : 1 ≤ j ∧ j ≤ 7)
    (state : MachineState)
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ w < 32, ∀ k < 8, BitVec.ofNat 64 (entryPtr + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (entry : Entry) (hE_w : ∀ w < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (s : MachineState) (y : Digest) (hinv : LeafInv state s subBase j y) :
    (∀ yj, LeafInv state (leafBlockNext (leafMidBlock j) s yj) subBase (j + 1) yj) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (13 + fuel) s allowCoins =
        (do let yj ← compQ (leafCallJInput y entry j)
            let res ← execute ⟨decode 32 packed, data⟩ fuel (leafBlockNext (leafMidBlock j) s yj) allowCoins
            return res.charge 20 1) := by
  obtain ⟨hpc, hy, hmem, hreg, hx3, habi⟩ := hinv
  have hdisj := ls_disj entryPtr hE_al hE_rg hE_disj
  have sE_w : ∀ w < 32, s.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
    fun w hw => (hmem _ (hE_disj w hw)).trans (hE_w w hw)
  have sx8 : s.getReg .x8 = BitVec.ofNat 64 entryPtr := (hreg .x8 (by decide)).trans hx8
  have sx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := (hreg .x21 (by decide)).trans hx21
  obtain ⟨hval, habiB, hbuf, hmemB, hregB⟩ :=
    leafMid_facts j hj s entryPtr hE_al hE_rg hdisj entry sE_w sx8 sx21 y hy habi
  have hlen : (leafMidBlock j).length = 12 := rfl
  have hcy : blockCycles (leafMidBlock j) = 12 := by
    simp [blockCycles, leafMidBlock, instructionCycles]
  obtain ⟨hpost, hex⟩ := leaf_block_ecall packed data (subBase + 25 + 13 * j) (leafMidBlock j)
    (hsub.hLj j hj.1 hj.2) (by simp [leafMidBlock, isLinearInstr])
    (subBase + 37 + 13 * j) (by have := hsub.core.hBound; omega) (hsub.hEj j hj) (by rw [hlen]; omega)
    (by rw [hlen]; omega) s hpc hval habiB _ hbuf
  refine ⟨fun yj => ?_, fun fuel allowCoins => ?_⟩
  · obtain ⟨p1, p2, p3, p4, p5⟩ := hpost yj
    refine ⟨?_, p3, ?_, ?_, ?_, p2⟩
    · rw [p1, hlen]; try exact congrArg (BitVec.ofNat 64) (by omega)
    · intro a ha
      rw [p4 a (fun k hk => ha k (by omega)), hmemB a ha]; exact hmem a ha
    · intro r hr
      have h6 : r ≠ .x6 := fun h => hr (by simp [h])
      have h7 : r ≠ .x7 := fun h => hr (by simp [h])
      rw [p5, hregB r h6 h7]; exact hreg r hr
    · rw [p5, hregB .x3 (by decide) (by decide)]; exact hx3
  · have := hex fuel allowCoins
    rw [hlen, hcy] at this
    exact this

/-! ### Complete Direct Specification of `sub_leaf_hash` (`160` steps, `247` cy, `12` calls) -/

private theorem sub_lt_count {subBase count k : Nat} (h : subBase + 197 ≤ count)
    (hk : k < 197) : subBase + k < count := by omega

private theorem sub_even (subBase k : Nat) : (0x1000 + 4 * (subBase + k)) % 2 = 0 := by omega

private theorem not_mem_sub (l₁ l₂ : List Reg)
    (hsub : l₁.all (fun r => decide (r ∈ l₂)) = true) {r : Reg} (hr : r ∉ l₂) : r ∉ l₁ := by
  intro hm
  rw [List.all_eq_true] at hsub
  exact hr (of_decide_eq_true (hsub r hm))

/-- The tail of `sub_leaf_hash`: tag setup, `JAL sub_harden4`, restore `x1`, return. -/
theorem leafTail_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (state : MachineState)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64)
    (s7 : MachineState) (y7 : Digest) (hinv : LeafInv state s7 subBase 8 y7) :
    (∀ h1 h2 h3 h4, LeafHashPost state (leafTailNext s7 h1 h2 h3 h4) (reduce17 h4)) ∧
    (∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (31 + fuel) s7 allowCoins =
        (do let h1 ← compQ (hardenInput y7 (BitVec.ofNat 8 0x20))
            let h2 ← compQ (hardenInput h1 (BitVec.ofNat 8 (0x20 + 1)))
            let h3 ← compQ (hardenInput h2 (BitVec.ofNat 8 (0x20 + 2)))
            let h4 ← compQ (hardenInput h3 (BitVec.ofNat 8 (0x20 + 3)))
            let res ← execute ⟨decode 32 packed, data⟩ fuel (leafTailNext s7 h1 h2 h3 h4) allowCoins
            return res.charge 62 4)) := by
  have hse_jal : signExtend21 12#21 = BitVec.ofNat 64 12 := by decide
  have hl_se12_0 : signExtend12 0#12 = 0 := by decide
  have hl_se12_32 : signExtend12 32#12 = BitVec.ofNat 64 32 := by decide
  have hmask4 : ∀ n : Nat, n < 2 ^ 64 → n % 2 = 0 → (BitVec.ofNat 64 n) &&& ~~~1#64 = BitVec.ofNat 64 n := by
    intro n hlt heven
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
    cases k with
    | zero =>
      simp only [show (1#64).getLsbD 0 = true by decide, Bool.not_true, Bool.and_false,
        BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and, Nat.testBit_zero]
      simp [heven]
    | succ k' =>
      have h1k : (1#64).getLsbD (k' + 1) = false := by
        rw [BitVec.getLsbD, BitVec.toNat_ofNat]
        exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      simp only [h1k, Bool.not_false, Bool.and_true]
  obtain ⟨h7_pc0, h7_y, h7_mem', h7_reg', h7_x3, h7_abi⟩ := hinv
  let sTag := execInstrBr s7 (.ADDI .x14 .x0 32#12)
  let sJal := execInstrBr sTag (.JAL .x1 12#21)
  have h7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 129)) := by
    rw [h7_pc0]; try exact congrArg (BitVec.ofNat 64) (by omega)
  have hTag_pc : sTag.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 130)) := by
    simp only [sTag, execInstrBr, setPC_pc, h7_pc, pc_add_4]
    exact congrArg (BitVec.ofNat 64) (by ring)
  have hJal_pc : sJal.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 133)) := by
    simp only [sJal, execInstrBr, setPC_pc, hTag_pc, hse_jal, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by ring)
  have hJal_x1 : sJal.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 131)) := by
    simp only [sJal, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if,
      reduceCtorEq, ↓reduceIte, hTag_pc, pc_add_4]
    exact congrArg (BitVec.ofNat 64) (by ring)
  have hJal_x14 : sJal.getReg .x14 = BitVec.ofNat 64 32 := by
    rw [getReg_execInstrBr_of_ne sTag _ .x14 (by decide)]
    simp only [sTag, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if,
      getReg_x0, reduceCtorEq, ↓reduceIte, hl_se12_32, BitVec.zero_add]
  have hJal_x21 : sJal.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := by
    rw [getReg_execInstrBr_of_ne sTag _ .x21 (by decide), getReg_execInstrBr_of_ne s7 _ .x21 (by decide)]
    exact (h7_reg' .x21 (by decide)).trans hx21
  have hJal_x22 : sJal.getReg .x22 = 17#64 := by
    rw [getReg_execInstrBr_of_ne sTag _ .x22 (by decide), getReg_execInstrBr_of_ne s7 _ .x22 (by decide)]
    exact (h7_reg' .x22 (by decide)).trans hx22
  have hJal_x3 : sJal.getReg .x3 = state.getReg .x1 := by
    rw [getReg_execInstrBr_of_ne sTag _ .x3 (by decide), getReg_execInstrBr_of_ne s7 _ .x3 (by decide)]
    exact h7_x3
  have hJal_mem : ∀ a, sJal.getMem a = s7.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write sTag _ a rfl).trans (getMem_execInstrBr_of_no_write s7 _ a rfl)
  have hJal_buf : readBuffer sJal SCRATCH_IO 32 = y7 := by
    rw [readBuffer_32_eq_ofWords4 sJal SCRATCH_IO (by decide)]
    rw [hJal_mem, hJal_mem, hJal_mem, hJal_mem,
        show SCRATCH_IO = SCRATCH_IO + 8 * 0 by decide, h7_y 0 (by decide),
        show SCRATCH_IO + 8 * 0 + 8 = SCRATCH_IO + 8 * 1 by decide, h7_y 1 (by decide),
        show SCRATCH_IO + 8 * 0 + 16 = SCRATCH_IO + 8 * 2 by decide, h7_y 2 (by decide),
        show SCRATCH_IO + 8 * 0 + 24 = SCRATCH_IO + 8 * 3 by decide, h7_y 3 (by decide)]
    exact ofWords4_wordOf256 y7
  obtain ⟨hh4_p, hh4_ex⟩ := sub_harden4_spec packed data subBase hsub.core hbound sJal hJal_pc
    hJal_x21 hJal_x22 (h7_abi.transfer (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        exact (getReg_execInstrBr_of_ne sTag (.JAL .x1 12#21) _ (by decide)).trans
          (getReg_execInstrBr_of_ne s7 (.ADDI .x14 .x0 32#12) _ (by decide)))) 0x20 (by decide) hJal_x14
  rw [hJal_buf] at hh4_ex
  refine ⟨fun h1 h2 h3 h4 => ?_, fun fuel allowCoins => ?_⟩
  · obtain ⟨hH_pc, hH_out, hH_mem, hH_reg⟩ := hh4_p h1 h2 h3 h4
    let sH := harden4Next sJal h1 h2 h3 h4
    let sRest := execInstrBr sH (.ADDI .x1 .x3 0#12)
    let sRet := execInstrBr sRest (.JALR .x0 .x1 0#12)
    have hRest_x1 : sRest.getReg .x1 = state.getReg .x1 := by
      simp only [sRest, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if,
        reduceCtorEq, ↓reduceIte, hl_se12_0, bv64_add_zero]
      exact (hH_reg .x3 (by decide)).trans hJal_x3
    have hRet_pc : sRet.pc = (state.getReg .x1) &&& ~~~1#64 := by
      simp only [sRet, execInstrBr, setPC_pc, hl_se12_0, bv64_add_zero, hRest_x1]
    have hRet_out : ∀ k < 4, sRet.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 (reduce17 h4) k :=
      fun k hk => (getMem_execInstrBr_of_no_write sRest _ _ rfl).trans
        ((getMem_execInstrBr_of_no_write sH _ _ rfl).trans (hH_out k hk))
    have hRet_mem : ∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → sRet.getMem a = state.getMem a :=
      fun a ha => (getMem_execInstrBr_of_no_write sRest _ a rfl).trans
        ((getMem_execInstrBr_of_no_write sH _ a rfl).trans
          ((hH_mem a ha).trans ((hJal_mem a).trans (h7_mem' a ha))))
    have hRet_reg : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] →
        sRet.getReg r = state.getReg r := fun r hr => by
      have hne1 : r ≠ .x1 := fun h => hr (by simp [h])
      have hne14 : r ≠ .x14 := fun h => hr (by simp [h])
      have hneH : r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] := not_mem_sub _ _ (by decide) hr
      have h1r : sRet.getReg r = sRest.getReg r := by
        simp only [sRet, execInstrBr, MachineState.getReg_setPC]
        by_cases h0 : r = .x0
        · subst h0; rfl
        · exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h0)
      rw [h1r, getReg_execInstrBr_of_ne sH _ r (by simp [instrDestReg, hne1.symm]),
          hH_reg r hneH,
          getReg_execInstrBr_of_ne sTag _ r (by simp [instrDestReg, hne1.symm]),
          getReg_execInstrBr_of_ne s7 _ r (by simp [instrDestReg, hne14.symm])]
      exact h7_reg' r hr
    exact ⟨hRet_pc, hRet_out, hRet_mem, hRet_reg⟩
  · rw [show 31 + fuel = ((27 + ((fuel + 1) + 1)) + 1) + 1 by ring]
    rw [execute_single_base packed data (subBase + 129) (.ADDI .x14 .x0 32#12)
      (sub_lt_count hsub.core.hBound (by decide))
      hsub.hTag (by simp) (pc_sub_bound hbound (by decide)) s7 h7_pc rfl]
    rw [execute_single_base packed data (subBase + 130) (.JAL .x1 12#21)
      (sub_lt_count hsub.core.hBound (by decide))
      hsub.hJal (by simp) (pc_sub_bound hbound (by decide)) sTag hTag_pc rfl]
    rw [hh4_ex ((fuel + 1) + 1) allowCoins]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro h1; apply bind_congr; intro h2; apply bind_congr; intro h3; apply bind_congr; intro h4
    obtain ⟨hH_pc, _, _, _⟩ := hh4_p h1 h2 h3 h4
    let sH := harden4Next sJal h1 h2 h3 h4
    let sRest := execInstrBr sH (.ADDI .x1 .x3 0#12)
    have hH_pc' : sH.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 131)) := by
      rw [hH_pc, hJal_x1]
      exact hmask4 _ (pc_sub_bound hbound (by decide)) (sub_even subBase 131)
    rw [execute_single_base packed data (subBase + 131) (.ADDI .x1 .x3 0#12)
      (sub_lt_count hsub.core.hBound (by decide))
      hsub.hRest (by simp) (pc_sub_bound hbound (by decide)) sH hH_pc' rfl]
    have hRest_pc : sRest.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 132)) := by
      simp only [sRest, execInstrBr, setPC_pc, hH_pc', pc_add_4]
      exact congrArg (BitVec.ofNat 64) (by ring)
    rw [execute_single_base packed data (subBase + 132) (.JALR .x0 .x1 0#12)
      (sub_lt_count hsub.core.hBound (by decide))
      hsub.hRet (by simp) (pc_sub_bound hbound (by decide)) sRest hRest_pc rfl]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro res
    simp only [charge_charge, instructionCycles]
    try rfl

/-- Complete direct specification of `sub_leaf_hash`: 160 steps, 247 cycles, 12 compression calls -> `leafHashNext`. -/
theorem sub_leaf_hash_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * subBase))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ w < 32, ∀ k < 8, BitVec.ofNat 64 (entryPtr + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (entry : Entry) (hE_w : ∀ w < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (salt : Salt) (idx : Index)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx15 : state.getReg .x15 = salt.extractLsb' 0 64)
    (hx16 : state.getReg .x16 = (0#11) ++ salt.extractLsb' 64 53)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 idx.val)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64) :
    (∀ y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4,
      LeafHashPost state (leafHashNext state y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4) (reduce17 h4)) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (160 + fuel) state allowCoins =
        (do let y0 ← compQ (leafCall0Input salt idx entry)
            let y1 ← compQ (leafCallJInput y0 entry 1)
            let y2 ← compQ (leafCallJInput y1 entry 2)
            let y3 ← compQ (leafCallJInput y2 entry 3)
            let y4 ← compQ (leafCallJInput y3 entry 4)
            let y5 ← compQ (leafCallJInput y4 entry 5)
            let y6 ← compQ (leafCallJInput y5 entry 6)
            let y7 ← compQ (leafCallJInput y6 entry 7)
            let h1 ← compQ (hardenInput y7 (BitVec.ofNat 8 0x20))
            let h2 ← compQ (hardenInput h1 (BitVec.ofNat 8 (0x20 + 1)))
            let h3 ← compQ (hardenInput h2 (BitVec.ofNat 8 (0x20 + 2)))
            let h4 ← compQ (hardenInput h3 (BitVec.ofNat 8 (0x20 + 3)))
            let res ← execute ⟨decode 32 packed, data⟩ fuel (leafHashNext state y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4) allowCoins
            return res.charge 247 12) := by
  obtain ⟨h0_p, h0_ex⟩ := leafCall0_spec packed data subBase hsub hbound state hpc entryPtr hE_al hE_rg hE_disj
    entry hE_w salt idx hx8 hx15 hx16 hx17 hx21
  have hmid := fun j (hj : 1 ≤ j ∧ j ≤ 7) s y (hinv : LeafInv state s subBase j y) =>
    leafMid_spec packed data subBase hsub hbound j hj state entryPtr hE_al hE_rg hE_disj entry hE_w hx8 hx21 s y hinv
  have htail := fun s7 y7 (hinv : LeafInv state s7 subBase 8 y7) =>
    leafTail_spec packed data subBase hsub hbound state hx21 hx22 s7 y7 hinv
  refine ⟨fun y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4 => ?_, fun fuel allowCoins => ?_⟩
  · have i0 := h0_p y0
    have i1 := (hmid 1 (by decide) _ _ i0).1 y1
    have i2 := (hmid 2 (by decide) _ _ i1).1 y2
    have i3 := (hmid 3 (by decide) _ _ i2).1 y3
    have i4 := (hmid 4 (by decide) _ _ i3).1 y4
    have i5 := (hmid 5 (by decide) _ _ i4).1 y5
    have i6 := (hmid 6 (by decide) _ _ i5).1 y6
    have i7 := (hmid 7 (by decide) _ _ i6).1 y7
    exact (htail _ _ i7).1 h1 h2 h3 h4
  · rw [show 160 + fuel = 38 + (13 + (13 + (13 + (13 + (13 + (13 + (13 + (31 + fuel)))))))) by omega]
    rw [h0_ex]
    apply bind_congr; intro y0
    have i0 := h0_p y0
    rw [(hmid 1 (by decide) _ _ i0).2]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro y1
    have i1 := (hmid 1 (by decide) _ _ i0).1 y1
    rw [(hmid 2 (by decide) _ _ i1).2]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro y2
    have i2 := (hmid 2 (by decide) _ _ i1).1 y2
    rw [(hmid 3 (by decide) _ _ i2).2]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro y3
    have i3 := (hmid 3 (by decide) _ _ i2).1 y3
    rw [(hmid 4 (by decide) _ _ i3).2]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro y4
    have i4 := (hmid 4 (by decide) _ _ i3).1 y4
    rw [(hmid 5 (by decide) _ _ i4).2]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro y5
    have i5 := (hmid 5 (by decide) _ _ i4).1 y5
    rw [(hmid 6 (by decide) _ _ i5).2]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro y6
    have i6 := (hmid 6 (by decide) _ _ i5).1 y6
    rw [(hmid 7 (by decide) _ _ i6).2]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro y7
    have i7 := (hmid 7 (by decide) _ _ i6).1 y7
    rw [(htail _ _ i7).2]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro h1; apply bind_congr; intro h2; apply bind_congr; intro h3
    apply bind_congr; intro h4; apply bind_congr; intro res
    simp only [charge_charge]

theorem sub_leaf_hash_map {count : Nat} {α : Type} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * subBase))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ w < 32, ∀ k < 8, BitVec.ofNat 64 (entryPtr + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (entry : Entry) (hE_w : ∀ w < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (salt : Salt) (idx : Index)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx15 : state.getReg .x15 = salt.extractLsb' 0 64)
    (hx16 : state.getReg .x16 = (0#11) ++ salt.extractLsb' 64 53)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 idx.val)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64)
    (fuel : Nat) (allowCoins : Bool)
    (proj : Execution → α) (hproj : ∀ e c o, proj (e.charge c o) = proj e)
    (cont : Digest → OracleComp World α)
    (hcont : ∀ s' d, LeafHashPost state s' d → proj <$> execute ⟨decode 32 packed, data⟩ fuel s' allowCoins = cont d) :
    proj <$> execute ⟨decode 32 packed, data⟩ (160 + fuel) state allowCoins =
      (leafDigestQ salt idx entry >>= cont) := by
  obtain ⟨hpost, hex⟩ := sub_leaf_hash_spec packed data subBase hsub hbound state hpc entryPtr hE_al hE_rg hE_disj
    entry hE_w salt idx hx8 hx15 hx16 hx17 hx21 hx22
  rw [hex fuel allowCoins]
  unfold leafDigestQ harden4Q
  simp only [map_bind, bind_assoc, pure_bind, map_pure, hproj]
  apply bind_congr; intro y0; apply bind_congr; intro y1; apply bind_congr; intro y2; apply bind_congr; intro y3
  apply bind_congr; intro y4; apply bind_congr; intro y5; apply bind_congr; intro y6; apply bind_congr; intro y7
  apply bind_congr; intro h1; apply bind_congr; intro h2; apply bind_congr; intro h3; apply bind_congr; intro h4
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using hcont _ _ (hpost y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4)

theorem sub_leaf_hash_oracle {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * subBase))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ w < 32, ∀ k < 8, BitVec.ofNat 64 (entryPtr + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (entry : Entry) (hE_w : ∀ w < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (salt : Salt) (idx : Index)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx15 : state.getReg .x15 = salt.extractLsb' 0 64)
    (hx16 : state.getReg .x16 = (0#11) ++ salt.extractLsb' 64 53)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 idx.val)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64) (oracle : Oracle) :
    ∃ s', LeafHashPost state s' (leafDigest oracle.compression salt idx entry) ∧
      ∀ fuel allowCoins,
        oracle.run (execute ⟨decode 32 packed, data⟩ (160 + fuel) state allowCoins) =
          (fun r => (r.1.charge 247 12, 12 + r.2)) <$>
            oracle.run (execute ⟨decode 32 packed, data⟩ fuel s' allowCoins) := by
  obtain ⟨hpost, hex⟩ := sub_leaf_hash_spec packed data subBase hsub hbound state hpc entryPtr hE_al hE_rg hE_disj
    entry hE_w salt idx hx8 hx15 hx16 hx17 hx21 hx22
  let y0 := oracle.compression (leafCall0Input salt idx entry)
  let y1 := oracle.compression (leafCallJInput y0 entry 1)
  let y2 := oracle.compression (leafCallJInput y1 entry 2)
  let y3 := oracle.compression (leafCallJInput y2 entry 3)
  let y4 := oracle.compression (leafCallJInput y3 entry 4)
  let y5 := oracle.compression (leafCallJInput y4 entry 5)
  let y6 := oracle.compression (leafCallJInput y5 entry 6)
  let y7 := oracle.compression (leafCallJInput y6 entry 7)
  let h1 := oracle.compression (hardenInput y7 (BitVec.ofNat 8 0x20))
  let h2 := oracle.compression (hardenInput h1 (BitVec.ofNat 8 (0x20 + 1)))
  let h3 := oracle.compression (hardenInput h2 (BitVec.ofNat 8 (0x20 + 2)))
  let h4 := oracle.compression (hardenInput h3 (BitVec.ofNat 8 (0x20 + 3)))
  refine ⟨leafHashNext state y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4, hpost y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4,
    fun fuel allowCoins => ?_⟩
  rw [hex fuel allowCoins]
  simp only [oracle_run_compQ_bind, oracle_run_bind_pure_charge, map_eq_bind_pure_comp,
    bind_assoc, pure_bind, Function.comp_def]
  apply bind_congr; intro ⟨_, _⟩
  apply congrArg pure; simp only [Prod.mk.injEq, true_and]; omega

end CommitGolfCandidate
