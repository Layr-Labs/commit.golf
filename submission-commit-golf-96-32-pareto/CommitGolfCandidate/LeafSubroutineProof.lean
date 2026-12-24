import CommitGolfCandidate.SubroutineProofs

/-! Complete CPS specification of `sub_leaf_hash` (`160` steps, `247` cycles, `12` calls ->
`leafDigestQ`), shared identically by `commit` (`subBase = 117`) and `check` (`subBase = 361`). -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

/-! ### Leaf Subroutine Instruction Blocks & Shared-Code Verification -/

def leafEcallSetup : List Instr :=
  [.ADDI .x5 .x0 0#12, .ADDI .x10 .x21 0#12, .ADDI .x11 .x0 96#12,
   .ADDI .x12 .x21 0#12, .ADDI .x13 .x0 0#12]

def leafBlock0 : List Instr :=
  [.ADDI .x3 .x1 0#12,
   .LD .x6 .x8 0#12,  .SD .x21 .x6 0#12,
   .LD .x6 .x8 8#12,  .SD .x21 .x6 8#12,
   .LD .x6 .x8 16#12, .SD .x21 .x6 16#12,
   .LD .x6 .x8 24#12, .SD .x21 .x6 24#12,
   .LD .x6 .x8 32#12, .SD .x21 .x6 32#12,
   .SD .x21 .x15 40#12,
   .SLLI .x6 .x17 56#6, .OR .x6 .x16 .x6, .SD .x21 .x6 48#12,
   .SRLI .x6 .x17 8#6, .SD .x21 .x6 56#12] ++ leafEcallSetup

def leafBlock1 : List Instr :=
  [.LD .x6 .x8 40#12, .SD .x21 .x6 32#12,
   .LD .x6 .x8 48#12, .SD .x21 .x6 40#12,
   .LD .x6 .x8 56#12, .SD .x21 .x6 48#12,
   .LD .x28 .x8 208#12,
   .SLLI .x6 .x28 8#6, .SRLI .x6 .x6 8#6,
   .ADDI .x7 .x0 1#12, .SLLI .x7 .x7 56#6, .OR .x6 .x6 .x7,
   .SD .x21 .x6 56#12]

def leafMidBlock (j : Nat) (prevReg nextReg : Reg) : List Instr :=
  let wOff := 8 * (5 + 3 * (j - 1))
  let tailOff := 8 * (25 + j)
  let sr1 := 64 - 8 * (j - 1)
  let sl2 := 8 * j
  [.LD .x6 .x8 (BitVec.ofNat 12 wOff),      .SD .x21 .x6 32#12,
   .LD .x6 .x8 (BitVec.ofNat 12 (wOff + 8)), .SD .x21 .x6 40#12,
   .LD .x6 .x8 (BitVec.ofNat 12 (wOff + 16)), .SD .x21 .x6 48#12,
   .LD nextReg .x8 (BitVec.ofNat 12 tailOff),
   .SRLI .x6 prevReg (BitVec.ofNat 6 sr1),
   .SLLI .x7 nextReg (BitVec.ofNat 6 sl2), .SRLI .x7 .x7 8#6, .OR .x6 .x6 .x7,
   .ADDI .x7 .x0 (BitVec.ofNat 12 j), .SLLI .x7 .x7 56#6, .OR .x6 .x6 .x7,
   .SD .x21 .x6 56#12]

def leafBlock7 : List Instr :=
  [.LD .x6 .x8 184#12, .SD .x21 .x6 32#12,
   .LD .x6 .x8 192#12, .SD .x21 .x6 40#12,
   .LD .x6 .x8 200#12, .SD .x21 .x6 48#12,
   .SRLI .x6 .x29 16#6,
   .ADDI .x7 .x0 7#12, .SLLI .x7 .x7 56#6, .OR .x6 .x6 .x7,
   .SD .x21 .x6 56#12]

/-- Both `commit` (`subBase = 117`) and `check` (`subBase = 361`) contain identical
`sub_leaf_hash`, `sub_harden4`, and `sub_pack_pair31` subroutines. -/
structure HasLeafSubroutine {count : Nat} (packed : Packed count) (subBase : Nat) : Prop where
  core : HasCoreSubroutines packed subBase
  hL0 : BlockMatches packed subBase leafBlock0
  hE0 : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 22, by have := core.hBound; omega⟩) = some (.base .ECALL)
  hL1 : BlockMatches packed (subBase + 23) leafBlock1
  hE1 : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 36, by have := core.hBound; omega⟩) = some (.base .ECALL)
  hL2 : BlockMatches packed (subBase + 37) (leafMidBlock 2 .x28 .x29)
  hE2 : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 52, by have := core.hBound; omega⟩) = some (.base .ECALL)
  hL3 : BlockMatches packed (subBase + 53) (leafMidBlock 3 .x29 .x28)
  hE3 : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 68, by have := core.hBound; omega⟩) = some (.base .ECALL)
  hL4 : BlockMatches packed (subBase + 69) (leafMidBlock 4 .x28 .x29)
  hE4 : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 84, by have := core.hBound; omega⟩) = some (.base .ECALL)
  hL5 : BlockMatches packed (subBase + 85) (leafMidBlock 5 .x29 .x28)
  hE5 : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 100, by have := core.hBound; omega⟩) = some (.base .ECALL)
  hL6 : BlockMatches packed (subBase + 101) (leafMidBlock 6 .x28 .x29)
  hE6 : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 116, by have := core.hBound; omega⟩) = some (.base .ECALL)
  hL7 : BlockMatches packed (subBase + 117) leafBlock7
  hE7 : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 128, by have := core.hBound; omega⟩) = some (.base .ECALL)
  hTag : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 129, by have := core.hBound; omega⟩) = some (.base (.ADDI .x14 .x0 32#12))
  hJal : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 130, by have := core.hBound; omega⟩) = some (.base (.JAL .x1 12#21))
  hRest : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 131, by have := core.hBound; omega⟩) = some (.base (.ADDI .x1 .x3 0#12))
  hRet : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 132, by have := core.hBound; omega⟩) = some (.base (.JALR .x0 .x1 0#12))

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 8000 in
theorem commit_has_leaf_subroutine : HasLeafSubroutine CommitGolf.Artifact.commitCode 117 where
  core := commit_has_core_subroutines
  hL0 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE0 := rfl
  hL1 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE1 := rfl
  hL2 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE2 := rfl
  hL3 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE3 := rfl
  hL4 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE4 := rfl
  hL5 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE5 := rfl
  hL6 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE6 := rfl
  hL7 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE7 := rfl
  hTag := rfl
  hJal := rfl
  hRest := rfl
  hRet := rfl

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 8000 in
theorem check_has_leaf_subroutine : HasLeafSubroutine CommitGolf.Artifact.checkCode 373 where
  core := check_has_core_subroutines
  hL0 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE0 := rfl
  hL1 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE1 := rfl
  hL2 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE2 := rfl
  hL3 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE3 := rfl
  hL4 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE4 := rfl
  hL5 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE5 := rfl
  hL6 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE6 := rfl
  hL7 := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
  hE7 := rfl
  hTag := rfl
  hJal := rfl
  hRest := rfl
  hRet := rfl

/-! ### Local Arithmetic & Sign-Extend Helpers -/

private theorem l_io_off_ne {a b : Nat} (ha : a < 64) (hb : b < 64) (hne : a ≠ b) :
    BitVec.ofNat 64 (SCRATCH_IO + a) ≠ BitVec.ofNat 64 (SCRATCH_IO + b) := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  have h1 : SCRATCH_IO + a < 2 ^ 64 := by unfold SCRATCH_IO; omega
  have h2 : SCRATCH_IO + b < 2 ^ 64 := by unfold SCRATCH_IO; omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hn
  omega

private theorem l_io_add (off : Nat) :
    BitVec.ofNat 64 SCRATCH_IO + BitVec.ofNat 64 off = BitVec.ofNat 64 (SCRATCH_IO + off) :=
  (BitVec.ofNat_add (n := 64) SCRATCH_IO off).symm

private theorem l_se12_ofNat (k : Nat) (hk : k < 2048) :
    signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 k := by
  have hlt : (BitVec.ofNat 12 k).toNat < 2048 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
  rw [signExtend12_of_lt_2048 _ hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem l_se12_0 : signExtend12 0#12 = 0 := by decide
private theorem l_se12_1 : signExtend12 1#12 = BitVec.ofNat 64 1 := by decide
private theorem l_se12_7 : signExtend12 7#12 = BitVec.ofNat 64 7 := by decide
private theorem l_se12_8 : signExtend12 8#12 = BitVec.ofNat 64 8 := by decide
private theorem l_se12_16 : signExtend12 16#12 = BitVec.ofNat 64 16 := by decide
private theorem l_se12_24 : signExtend12 24#12 = BitVec.ofNat 64 24 := by decide
private theorem l_se12_32 : signExtend12 32#12 = BitVec.ofNat 64 32 := by decide
private theorem l_se12_40 : signExtend12 40#12 = BitVec.ofNat 64 40 := by decide
private theorem l_se12_48 : signExtend12 48#12 = BitVec.ofNat 64 48 := by decide
private theorem l_se12_56 : signExtend12 56#12 = BitVec.ofNat 64 56 := by decide
private theorem l_se12_64 : signExtend12 64#12 = BitVec.ofNat 64 64 := by decide
private theorem l_se12_96 : signExtend12 96#12 = BitVec.ofNat 64 96 := by decide
private theorem l_se12_184 : signExtend12 184#12 = BitVec.ofNat 64 184 := by decide
private theorem l_se12_192 : signExtend12 192#12 = BitVec.ofNat 64 192 := by decide
private theorem l_se12_200 : signExtend12 200#12 = BitVec.ofNat 64 200 := by decide
private theorem l_se12_208 : signExtend12 208#12 = BitVec.ofNat 64 208 := by decide

private theorem ecallSetup_regs (s : MachineState) (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO) :
    (leafEcallSetup.foldl execInstrBr s).getReg .x5 = 0#64 ∧
    (leafEcallSetup.foldl execInstrBr s).getReg .x10 = BitVec.ofNat 64 SCRATCH_IO ∧
    (leafEcallSetup.foldl execInstrBr s).getReg .x11 = 96#64 ∧
    (leafEcallSetup.foldl execInstrBr s).getReg .x12 = BitVec.ofNat 64 SCRATCH_IO ∧
    (leafEcallSetup.foldl execInstrBr s).getReg .x13 = 0#64 := by
  simp only [leafEcallSetup, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
    hx21, l_se12_0, l_se12_96, bv64_add_zero, BitVec.zero_add]
  repeat constructor

private theorem ecallSetup_mem (s : MachineState) (addr : Word) :
    (leafEcallSetup.foldl execInstrBr s).getMem addr = s.getMem addr :=
  foldl_execInstrBr_getMem_outside_sd .x21 [] leafEcallSetup s addr (by decide) (by simp)

def leafBlockNext (blk : List Instr) (state : MachineState) (d : Digest) : MachineState :=
  writeBits (blk.foldl execInstrBr state) (BitVec.ofNat 64 SCRATCH_IO) d

def LeafHashPost (state s' : MachineState) (d : Digest) : Prop :=
  s'.pc = (state.getReg .x1) &&& ~~~1#64 ∧
  (∀ k < 4, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 d k) ∧
  (∀ addr, (∀ k < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s'.getMem addr = state.getMem addr) ∧
  (∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] →
    s'.getReg r = state.getReg r)

def leafHashNext (state : MachineState) (y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4 : Digest) : MachineState :=
  let s0 := leafBlockNext leafBlock0 state y0
  let s1 := leafBlockNext leafBlock1 s0 y1
  let s2 := leafBlockNext (leafMidBlock 2 .x28 .x29) s1 y2
  let s3 := leafBlockNext (leafMidBlock 3 .x29 .x28) s2 y3
  let s4 := leafBlockNext (leafMidBlock 4 .x28 .x29) s3 y4
  let s5 := leafBlockNext (leafMidBlock 5 .x29 .x28) s4 y5
  let s6 := leafBlockNext (leafMidBlock 6 .x28 .x29) s5 y6
  let s7 := leafBlockNext leafBlock7 s6 y7
  let sTag := execInstrBr s7 (.ADDI .x14 .x0 32#12)
  let sJal := execInstrBr sTag (.JAL .x1 12#21)
  let sH := harden4Next sJal h1 h2 h3 h4
  execInstrBr (execInstrBr sH (.ADDI .x1 .x3 0#12)) (.JALR .x0 .x1 0#12)

/-! ### Call 0 (`+0 .. +22`, 23 steps, 30 cy, 1 call) -/

private theorem leafCall0_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * subBase))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ j < 32, ∀ k < 8, BitVec.ofNat 64 (entryPtr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (entry : Entry) (hE_w : ∀ j < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * j)) = wordOfEntry entry j)
    (salt : Salt) (idx : Index)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx15 : state.getReg .x15 = salt.extractLsb' 0 64)
    (hx16 : state.getReg .x16 = (0#11) ++ salt.extractLsb' 64 53)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 idx.val)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hio_hi : ZeroIOHi state) :
    (∀ y0,
      (leafBlockNext leafBlock0 state y0).pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 23)) ∧
      (leafBlockNext leafBlock0 state y0).getReg .x3 = state.getReg .x1 ∧
      (∀ j < 4, (leafBlockNext leafBlock0 state y0).getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y0 j) ∧
      (∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
        (leafBlockNext leafBlock0 state y0).getMem addr = state.getMem addr) ∧
      (∀ r, r ∉ [.x3, .x5, .x6, .x10, .x11, .x12, .x13] →
        (leafBlockNext leafBlock0 state y0).getReg r = state.getReg r) ∧
      CompressionABI (leafBlockNext leafBlock0 state y0)) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (23 + fuel) state allowCoins =
        (do let y0 ← compQ (leafCall0Input salt idx entry)
            let res ← execute ⟨decode 32 packed, data⟩ fuel (leafBlockNext leafBlock0 state y0) allowCoins
            return res.charge 30 1) := by
  have hE_add : ∀ off : Nat, BitVec.ofNat 64 entryPtr + BitVec.ofNat 64 off = BitVec.ofNat 64 (entryPtr + off) :=
    fun off => (BitVec.ofNat_add (n := 64) entryPtr off).symm
  let sBlk := leafBlock0.foldl execInstrBr state
  have hBlk_valid : ∀ (i : Nat) (hi : i < leafBlock0.length),
      memoryArgumentsValid ((leafBlock0.take i).foldl execInstrBr state) leafBlock0[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [leafBlock0, leafEcallSetup, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (intro s; rfl)
      | (refine ⟨by decide, ?_⟩
         simp only [hx8, hx21, l_se12_0, l_se12_8, l_se12_16, l_se12_24, l_se12_32, l_se12_40,
           l_se12_48, l_se12_56, bv64_add_zero, hE_add, l_io_add]
         exact accessValid_8_of_aligned _
           (by first | (unfold SCRATCH_IO; omega) | omega)
           (by first | (unfold SCRATCH_IO MEMORY_BYTES; omega) | omega))
  -- Split leafBlock0 into 9 micro-chunks
  let b0 : List Instr := [.ADDI .x3 .x1 0#12, .LD .x6 .x8 0#12, .SD .x21 .x6 0#12]
  let b1 : List Instr := [.LD .x6 .x8 8#12, .SD .x21 .x6 8#12]
  let b2 : List Instr := [.LD .x6 .x8 16#12, .SD .x21 .x6 16#12]
  let b3 : List Instr := [.LD .x6 .x8 24#12, .SD .x21 .x6 24#12]
  let b4 : List Instr := [.LD .x6 .x8 32#12, .SD .x21 .x6 32#12]
  let b5 : List Instr := [.SD .x21 .x15 40#12]
  let b6 : List Instr := [.SLLI .x6 .x17 56#6, .OR .x6 .x16 .x6, .SD .x21 .x6 48#12]
  let b7 : List Instr := [.SRLI .x6 .x17 8#6, .SD .x21 .x6 56#12]
  have hsplit : leafBlock0 = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ leafEcallSetup := rfl
  let s0 := b0.foldl execInstrBr state
  let s1 := b1.foldl execInstrBr s0
  let s2 := b2.foldl execInstrBr s1
  let s3 := b3.foldl execInstrBr s2
  let s4 := b4.foldl execInstrBr s3
  let s5 := b5.foldl execInstrBr s4
  let s6 := b6.foldl execInstrBr s5
  let s7 := b7.foldl execInstrBr s6
  let s8 := leafEcallSetup.foldl execInstrBr s7
  have hsBlk_eq : sBlk = s8 := by simp only [sBlk, hsplit, List.foldl_append, s0, s1, s2, s3, s4, s5, s6, s7, s8]
  -- Register preservation helper for prefix stages
  have hp8 : s0.getReg .x8 = BitVec.ofNat 64 entryPtr ∧ s1.getReg .x8 = BitVec.ofNat 64 entryPtr ∧
      s2.getReg .x8 = BitVec.ofNat 64 entryPtr ∧ s3.getReg .x8 = BitVec.ofNat 64 entryPtr := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x8 (by decide)).trans hx8
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x8 (by decide)).trans h0
    have h2 := (foldl_execInstrBr_getReg_preserved b2 s1 .x8 (by decide)).trans h1
    have h3 := (foldl_execInstrBr_getReg_preserved b3 s2 .x8 (by decide)).trans h2
    exact ⟨h0, h1, h2, h3⟩
  have hp21 : s0.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s1.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s2.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s3.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s4.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s5.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s6.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s7.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x21 (by decide)).trans hx21
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x21 (by decide)).trans h0
    have h2 := (foldl_execInstrBr_getReg_preserved b2 s1 .x21 (by decide)).trans h1
    have h3 := (foldl_execInstrBr_getReg_preserved b3 s2 .x21 (by decide)).trans h2
    have h4 := (foldl_execInstrBr_getReg_preserved b4 s3 .x21 (by decide)).trans h3
    have h5 := (foldl_execInstrBr_getReg_preserved b5 s4 .x21 (by decide)).trans h4
    have h6 := (foldl_execInstrBr_getReg_preserved b6 s5 .x21 (by decide)).trans h5
    have h7 := (foldl_execInstrBr_getReg_preserved b7 s6 .x21 (by decide)).trans h6
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have hp15 : s4.getReg .x15 = salt.extractLsb' 0 64 := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x15 (by decide)).trans hx15
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x15 (by decide)).trans h0
    have h2 := (foldl_execInstrBr_getReg_preserved b2 s1 .x15 (by decide)).trans h1
    have h3 := (foldl_execInstrBr_getReg_preserved b3 s2 .x15 (by decide)).trans h2
    exact (foldl_execInstrBr_getReg_preserved b4 s3 .x15 (by decide)).trans h3
  have hp16 : s5.getReg .x16 = (0#11) ++ salt.extractLsb' 64 53 := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x16 (by decide)).trans hx16
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x16 (by decide)).trans h0
    have h2 := (foldl_execInstrBr_getReg_preserved b2 s1 .x16 (by decide)).trans h1
    have h3 := (foldl_execInstrBr_getReg_preserved b3 s2 .x16 (by decide)).trans h2
    have h4 := (foldl_execInstrBr_getReg_preserved b4 s3 .x16 (by decide)).trans h3
    exact (foldl_execInstrBr_getReg_preserved b5 s4 .x16 (by decide)).trans h4
  have hp17 : s5.getReg .x17 = BitVec.ofNat 64 idx.val ∧ s6.getReg .x17 = BitVec.ofNat 64 idx.val := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x17 (by decide)).trans hx17
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x17 (by decide)).trans h0
    have h2 := (foldl_execInstrBr_getReg_preserved b2 s1 .x17 (by decide)).trans h1
    have h3 := (foldl_execInstrBr_getReg_preserved b3 s2 .x17 (by decide)).trans h2
    have h4 := (foldl_execInstrBr_getReg_preserved b4 s3 .x17 (by decide)).trans h3
    have h5 := (foldl_execInstrBr_getReg_preserved b5 s4 .x17 (by decide)).trans h4
    exact ⟨h5, (foldl_execInstrBr_getReg_preserved b6 s5 .x17 (by decide)).trans h5⟩
  have hsBlk_x3 : sBlk.getReg .x3 = state.getReg .x1 := by
    have hs0_x3 : s0.getReg .x3 = state.getReg .x1 := by
      simp only [s0, b0, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
        setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, l_se12_0, bv64_add_zero]
    have hrest : (b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ leafEcallSetup).all
        (fun ins => decide (instrDestReg ins ≠ some .x3)) = true := by decide
    rw [show sBlk = (b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ leafEcallSetup).foldl execInstrBr s0 by
      simp only [sBlk, hsplit, List.foldl_append, s0]]
    exact (foldl_execInstrBr_getReg_preserved _ s0 .x3 hrest).trans hs0_x3
  -- Outside memory per stage
  have hm0 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 0) → s0.getMem a = state.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [0] b0 state a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hx21, l_io_add]; exact h)
  have hm1 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8) → s1.getMem a = s0.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [8] b1 s0 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hp21.1, l_io_add]; exact h)
  have hm2 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 16) → s2.getMem a = s1.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [16] b2 s1 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hp21.2.1, l_io_add]; exact h)
  have hm3 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 24) → s3.getMem a = s2.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [24] b3 s2 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hp21.2.2.1, l_io_add]; exact h)
  have hm4 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 32) → s4.getMem a = s3.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [32] b4 s3 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hp21.2.2.2.1, l_io_add]; exact h)
  have hm5 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 40) → s5.getMem a = s4.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [40] b5 s4 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hp21.2.2.2.2.1, l_io_add]; exact h)
  have hm6 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 48) → s6.getMem a = s5.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [48] b6 s5 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hp21.2.2.2.2.2.1, l_io_add]; exact h)
  have hm7 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → s7.getMem a = s6.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [56] b7 s6 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hp21.2.2.2.2.2.2.1, l_io_add]; exact h)
  -- Each written word 0..7
  have hw0 : s0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 0)) = wordOfEntry entry 0 := by
    simp only [s0, b0, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem, setReg_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx8, hx21, l_se12_0, bv64_add_zero, Nat.add_zero, MachineState.getMem_setMem_eq]
    simpa only [Nat.mul_zero, Nat.add_zero] using hE_w 0 (by decide)
  have hw1 : s1.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8)) = wordOfEntry entry 1 := by
    simp only [s1, b1, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hp8.1, hp21.1, l_se12_8, hE_add, l_io_add, MachineState.getMem_setMem_eq]
    rw [hm0 _ (by simpa only [Nat.mul_zero] using hE_disj 1 (by decide) 0 (by decide))]
    exact hE_w 1 (by decide)
  have hw2 : s2.getMem (BitVec.ofNat 64 (SCRATCH_IO + 16)) = wordOfEntry entry 2 := by
    simp only [s2, b2, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hp8.2.1, hp21.2.1, l_se12_16, hE_add, l_io_add, MachineState.getMem_setMem_eq]
    rw [hm1 _ (hE_disj 2 (by decide) 1 (by decide)),
        hm0 _ (by simpa only [Nat.mul_zero] using hE_disj 2 (by decide) 0 (by decide))]
    exact hE_w 2 (by decide)
  have hw3 : s3.getMem (BitVec.ofNat 64 (SCRATCH_IO + 24)) = wordOfEntry entry 3 := by
    simp only [s3, b3, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hp8.2.2.1, hp21.2.2.1, l_se12_24, hE_add, l_io_add, MachineState.getMem_setMem_eq]
    rw [hm2 _ (hE_disj 3 (by decide) 2 (by decide)), hm1 _ (hE_disj 3 (by decide) 1 (by decide)),
        hm0 _ (by simpa only [Nat.mul_zero] using hE_disj 3 (by decide) 0 (by decide))]
    exact hE_w 3 (by decide)
  have hw4 : s4.getMem (BitVec.ofNat 64 (SCRATCH_IO + 32)) = wordOfEntry entry 4 := by
    simp only [s4, b4, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hp8.2.2.2, hp21.2.2.2.1, l_se12_32, hE_add, l_io_add, MachineState.getMem_setMem_eq]
    rw [hm3 _ (hE_disj 4 (by decide) 3 (by decide)), hm2 _ (hE_disj 4 (by decide) 2 (by decide)),
        hm1 _ (hE_disj 4 (by decide) 1 (by decide)),
        hm0 _ (by simpa only [Nat.mul_zero] using hE_disj 4 (by decide) 0 (by decide))]
    exact hE_w 4 (by decide)
  have hw5 : s5.getMem (BitVec.ofNat 64 (SCRATCH_IO + 40)) = salt.extractLsb' 0 64 := by
    simp only [s5, b5, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      hp21.2.2.2.2.1, hp15, l_se12_40, l_io_add, MachineState.getMem_setMem_eq]
  have hw6 : s6.getMem (BitVec.ofNat 64 (SCRATCH_IO + 48)) =
      ((0#11) ++ salt.extractLsb' 64 53) ||| (BitVec.ofNat 64 idx.val <<< 56) := by
    simp only [s6, b6, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hp21.2.2.2.2.2.1, hp16, hp17.1, l_se12_48, l_io_add, MachineState.getMem_setMem_eq]
    rfl
  have hw7 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) = BitVec.ofNat 64 idx.val >>> 8 := by
    simp only [s7, b7, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hp21.2.2.2.2.2.2.1, hp17.2, l_se12_56, l_io_add, MachineState.getMem_setMem_eq]
    rfl
  have hsBlk_buf64 : readBuffer sBlk SCRATCH_IO 64 = leafCall0Input_512 salt idx entry := by
    have h0 : s7.getMem (BitVec.ofNat 64 SCRATCH_IO) = wordOfEntry entry 0 := by
      rw [show SCRATCH_IO = SCRATCH_IO + 0 by omega,
          hm7 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm6 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm5 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm4 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm3 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm2 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm1 _ (l_io_off_ne (by decide) (by decide) (by decide)), hw0]
    have h1 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8)) = wordOfEntry entry 1 := by
      rw [hm7 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm6 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm5 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm4 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm3 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm2 _ (l_io_off_ne (by decide) (by decide) (by decide)), hw1]
    have h2 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 16)) = wordOfEntry entry 2 := by
      rw [hm7 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm6 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm5 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm4 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm3 _ (l_io_off_ne (by decide) (by decide) (by decide)), hw2]
    have h3 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 24)) = wordOfEntry entry 3 := by
      rw [hm7 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm6 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm5 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm4 _ (l_io_off_ne (by decide) (by decide) (by decide)), hw3]
    have h4 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 32)) = wordOfEntry entry 4 := by
      rw [hm7 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm6 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm5 _ (l_io_off_ne (by decide) (by decide) (by decide)), hw4]
    have h5 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 40)) = salt.extractLsb' 0 64 := by
      rw [hm7 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm6 _ (l_io_off_ne (by decide) (by decide) (by decide)), hw5]
    have h6 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 48)) =
        ((0#11) ++ salt.extractLsb' 64 53) ||| (BitVec.ofNat 64 idx.val <<< 56) := by
      rw [hm7 _ (l_io_off_ne (by decide) (by decide) (by decide)), hw6]
    rw [hsBlk_eq, readBuffer_64_eq_ofWords8 s8 SCRATCH_IO (by unfold SCRATCH_IO; omega)]
    rw [ecallSetup_mem, ecallSetup_mem, ecallSetup_mem, ecallSetup_mem,
        ecallSetup_mem, ecallSetup_mem, ecallSetup_mem, ecallSetup_mem,
        h0, h1, h2, h3, h4, h5, h6, hw7]
    rfl
  have hsBlk_regs : CompressionABI sBlk := by
    rw [hsBlk_eq]; exact ecallSetup_regs s7 hp21.2.2.2.2.2.2.2
  have hsBlk_pc : sBlk.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 22)) := by
    rw [pc_foldl_linear leafBlock0 state (by decide), hpc, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by simp only [leafBlock0, leafEcallSetup, List.length_append,
      List.length_cons, List.length_nil]; omega)
  have hsBlk_mem_out : ∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
      sBlk.getMem addr = state.getMem addr := fun addr hout =>
    foldl_execInstrBr_getMem_outside_sd .x21 [0, 8, 16, 24, 32, 40, 48, 56] leafBlock0 state addr
      (by decide) (fun off hoff => by
        rw [hx21, l_io_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hout 0 (by decide)
        · exact hout 1 (by decide)
        · exact hout 2 (by decide)
        · exact hout 3 (by decide)
        · exact hout 4 (by decide)
        · exact hout 5 (by decide)
        · exact hout 6 (by decide)
        · exact hout 7 (by decide))
  have hsBlk_reg_pres : ∀ r, r ∉ [.x3, .x5, .x6, .x10, .x11, .x12, .x13] →
      sBlk.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved leafBlock0 state r
      (reg_not_in_block leafBlock0 [.x3, .x5, .x6, .x10, .x11, .x12, .x13] (by decide) r hr)
  refine ⟨fun y0 => ?_, fun fuel allowCoins => ?_⟩
  · refine ⟨?_, (writeBits_register sBlk _ y0 .x3).trans hsBlk_x3,
      (writeBits_256_getMem sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) y0).1,
      fun addr hout => ((writeBits_256_getMem sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega)
        (by unfold SCRATCH_IO; omega) y0).2 addr (fun j hj => hout j (by omega))).trans (hsBlk_mem_out addr hout),
      (fun r hr => (writeBits_register sBlk _ y0 r).trans (hsBlk_reg_pres r hr)),
      CompressionABI.transfer (s := sBlk) hsBlk_regs (fun r _ => writeBits_register sBlk _ y0 r)⟩
    rw [show (leafBlockNext leafBlock0 state y0).pc = sBlk.pc + 4 from writeBits_pc sBlk _ y0, hsBlk_pc, pc_add_4]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [show 23 + fuel = leafBlock0.length + (fuel + 1) by change 23 + fuel = 22 + (fuel + 1); omega]
    rw [execute_linear_block packed data subBase leafBlock0 hsub.hL0 (by decide)
      (by have := pc_sub_bound hbound (by decide : 22 ≤ 197); simpa only [leafBlock0, leafEcallSetup, List.length_append, List.length_cons, List.length_nil] using this)
      state hpc hBlk_valid]
    rw [execute_compress_ecall_packed packed data (subBase + 22)
      (Nat.lt_of_lt_of_le (by omega : subBase + 22 < subBase + 197) hsub.core.hBound)
      hsub.hE0 (pc_sub_bound hbound (by decide)) sBlk hsBlk_pc hsBlk_regs.1 hsBlk_regs.2.2.2.2 hsBlk_regs.2.2.1
      (by rw [hsBlk_regs.2.1, scratch_io_toNat]; exact scratch_io_al)
      (by rw [hsBlk_regs.2.2.2.1, scratch_io_toNat]; exact scratch_io_al)
      (by rw [hsBlk_regs.2.1, scratch_io_toNat]; exact scratch_io_rg96)
      (by rw [hsBlk_regs.2.2.2.1, scratch_io_toNat]; exact scratch_io_rg32)]
    rw [hsBlk_regs.2.1, hsBlk_regs.2.2.2.1, scratch_io_toNat,
        readBuffer_96_eq_pad96 sBlk (hio_hi.of_mem_outside8 hsBlk_mem_out), hsBlk_buf64]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro y0
    apply bind_congr; intro res
    have hcy : blockCycles leafBlock0 = 22 := rfl
    simp only [charge_charge, hcy]

/-! ### Call 1 (`+23 .. +36`, 14 steps, 21 cy, 1 call) -/

private theorem leafCall1_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 23)))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ j < 32, ∀ k < 8, BitVec.ofNat 64 (entryPtr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (entry : Entry) (hE_w : ∀ j < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * j)) = wordOfEntry entry j)
    (y0 : Digest) (hy0 : ∀ j < 4, state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y0 j)
    (habi : CompressionABI state)
    (hio_hi : ZeroIOHi state)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO) :
    (∀ y1,
      (leafBlockNext leafBlock1 state y1).pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 37)) ∧
      (leafBlockNext leafBlock1 state y1).getReg .x28 = wordOfEntry entry 26 ∧
      (∀ j < 4, (leafBlockNext leafBlock1 state y1).getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y1 j) ∧
      (∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
        (leafBlockNext leafBlock1 state y1).getMem addr = state.getMem addr) ∧
      (∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28] →
        (leafBlockNext leafBlock1 state y1).getReg r = state.getReg r) ∧
      CompressionABI (leafBlockNext leafBlock1 state y1)) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (14 + fuel) state allowCoins =
        (do let y1 ← compQ (leafCallJInput y0 entry 1)
            let res ← execute ⟨decode 32 packed, data⟩ fuel (leafBlockNext leafBlock1 state y1) allowCoins
            return res.charge 21 1) := by
  have hE_add : ∀ off : Nat, BitVec.ofNat 64 entryPtr + BitVec.ofNat 64 off = BitVec.ofNat 64 (entryPtr + off) :=
    fun off => (BitVec.ofNat_add (n := 64) entryPtr off).symm
  let sBlk := leafBlock1.foldl execInstrBr state
  have hBlk_valid : ∀ (i : Nat) (hi : i < leafBlock1.length),
      memoryArgumentsValid ((leafBlock1.take i).foldl execInstrBr state) leafBlock1[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [leafBlock1, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (intro s; rfl)
      | (refine ⟨by decide, ?_⟩
         simp only [hx8, hx21, l_se12_32, l_se12_40, l_se12_48, l_se12_56, l_se12_208, hE_add, l_io_add]
         exact accessValid_8_of_aligned _
           (by first | (unfold SCRATCH_IO; omega) | omega)
           (by first | (unfold SCRATCH_IO MEMORY_BYTES; omega) | omega))
  let b0 : List Instr := [.LD .x6 .x8 40#12, .SD .x21 .x6 32#12]
  let b1 : List Instr := [.LD .x6 .x8 48#12, .SD .x21 .x6 40#12]
  let b2 : List Instr := [.LD .x6 .x8 56#12, .SD .x21 .x6 48#12]
  let b3 : List Instr := [.LD .x28 .x8 208#12]
  let b4 : List Instr := [.SLLI .x6 .x28 8#6, .SRLI .x6 .x6 8#6,
    .ADDI .x7 .x0 1#12, .SLLI .x7 .x7 56#6, .OR .x6 .x6 .x7, .SD .x21 .x6 56#12]
  have hsplit : leafBlock1 = b0 ++ b1 ++ b2 ++ b3 ++ b4 := rfl
  let s0 := b0.foldl execInstrBr state
  let s1 := b1.foldl execInstrBr s0
  let s2 := b2.foldl execInstrBr s1
  let s3 := b3.foldl execInstrBr s2
  let s4 := b4.foldl execInstrBr s3
  have hsBlk_eq : sBlk = s4 := by simp only [sBlk, hsplit, List.foldl_append, s0, s1, s2, s3, s4]
  have hp8 : s0.getReg .x8 = BitVec.ofNat 64 entryPtr ∧ s1.getReg .x8 = BitVec.ofNat 64 entryPtr ∧
      s2.getReg .x8 = BitVec.ofNat 64 entryPtr := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x8 (by decide)).trans hx8
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x8 (by decide)).trans h0
    exact ⟨h0, h1, (foldl_execInstrBr_getReg_preserved b2 s1 .x8 (by decide)).trans h1⟩
  have hp21 : s0.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s1.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s2.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s3.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s4.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x21 (by decide)).trans hx21
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x21 (by decide)).trans h0
    have h2 := (foldl_execInstrBr_getReg_preserved b2 s1 .x21 (by decide)).trans h1
    have h3 := (foldl_execInstrBr_getReg_preserved b3 s2 .x21 (by decide)).trans h2
    exact ⟨h0, h1, h2, h3, (foldl_execInstrBr_getReg_preserved b4 s3 .x21 (by decide)).trans h3⟩
  have hm0 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 32) → s0.getMem a = state.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [32] b0 state a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hx21, l_io_add]; exact h)
  have hm1 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 40) → s1.getMem a = s0.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [40] b1 s0 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hp21.1, l_io_add]; exact h)
  have hm2 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 48) → s2.getMem a = s1.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [48] b2 s1 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hp21.2.1, l_io_add]; exact h)
  have hm3 : ∀ a, s3.getMem a = s2.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x21 [] b3 s2 a (by decide) (by simp)
  have hm4 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → s4.getMem a = s3.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [56] b4 s3 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hp21.2.2.2.1, l_io_add]; exact h)
  have hw4 : s0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 32)) = wordOfEntry entry 5 := by
    simp only [s0, b0, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx8, hx21, l_se12_40, l_se12_32, hE_add, l_io_add, MachineState.getMem_setMem_eq]
    exact hE_w 5 (by decide)
  have hw5 : s1.getMem (BitVec.ofNat 64 (SCRATCH_IO + 40)) = wordOfEntry entry 6 := by
    simp only [s1, b1, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hp8.1, hp21.1, l_se12_48, l_se12_40, hE_add, l_io_add, MachineState.getMem_setMem_eq]
    rw [hm0 _ (hE_disj 6 (by decide) 4 (by decide))]
    exact hE_w 6 (by decide)
  have hw6 : s2.getMem (BitVec.ofNat 64 (SCRATCH_IO + 48)) = wordOfEntry entry 7 := by
    simp only [s2, b2, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hp8.2.1, hp21.2.1, l_se12_56, l_se12_48, hE_add, l_io_add, MachineState.getMem_setMem_eq]
    rw [hm1 _ (hE_disj 7 (by decide) 5 (by decide)), hm0 _ (hE_disj 7 (by decide) 4 (by decide))]
    exact hE_w 7 (by decide)
  have hs3_x28 : s3.getReg .x28 = wordOfEntry entry 26 := by
    simp only [s3, b3, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, hp8.2.2, l_se12_208, hE_add]
    rw [hm2 _ (hE_disj 26 (by decide) 6 (by decide)), hm1 _ (hE_disj 26 (by decide) 5 (by decide)),
        hm0 _ (hE_disj 26 (by decide) 4 (by decide))]
    exact hE_w 26 (by decide)
  have hsBlk_x28 : sBlk.getReg .x28 = wordOfEntry entry 26 := by
    rw [hsBlk_eq]
    have h4 := (foldl_execInstrBr_getReg_preserved b4 s3 .x28 (by decide)).trans hs3_x28
    exact h4
  have hw7 : s4.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) = BitVec.ofNat 8 1 ++ leafTail56 entry 1 := by
    rw [← leafTail56_word_1 entry]
    simp only [s4, b4, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hp21.2.2.2.1, hs3_x28, l_se12_1, l_se12_56, BitVec.zero_add, l_io_add,
      MachineState.getMem_setMem_eq]
    rfl
  have hsBlk_mem_lo : ∀ j < 4, sBlk.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y0 j := fun j hj => by
    rw [hsBlk_eq,
        hm4 _ (l_io_off_ne (by omega) (by decide) (by omega)), hm3,
        hm2 _ (l_io_off_ne (by omega) (by decide) (by omega)),
        hm1 _ (l_io_off_ne (by omega) (by decide) (by omega)),
        hm0 _ (l_io_off_ne (by omega) (by decide) (by omega))]
    exact hy0 j hj
  have hsBlk_buf64 : readBuffer sBlk SCRATCH_IO 64 = leafCallJInput_512 y0 entry 1 := by
    rw [read_compression_halves sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega)]
    have hlo : readBuffer sBlk SCRATCH_IO 32 = y0 := by
      rw [readBuffer_32_eq_ofWords4 sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega)]
      rw [show SCRATCH_IO = SCRATCH_IO + 8 * 0 by omega, hsBlk_mem_lo 0 (by decide),
          show SCRATCH_IO + 8 * 0 + 8 = SCRATCH_IO + 8 * 1 by omega, hsBlk_mem_lo 1 (by decide),
          show SCRATCH_IO + 8 * 0 + 16 = SCRATCH_IO + 8 * 2 by omega, hsBlk_mem_lo 2 (by decide),
          show SCRATCH_IO + 8 * 0 + 24 = SCRATCH_IO + 8 * 3 by omega, hsBlk_mem_lo 3 (by decide)]
      exact ofWords4_wordOf256 y0
    have hhi : readBuffer sBlk (SCRATCH_IO + 32) 32 =
        ofWords4 (wordOfEntry entry 5) (wordOfEntry entry 6) (wordOfEntry entry 7)
          (BitVec.ofNat 8 1 ++ leafTail56 entry 1) := by
      rw [readBuffer_32_eq_ofWords4 sBlk (SCRATCH_IO + 32) (by unfold SCRATCH_IO; omega)]
      rw [show SCRATCH_IO + 32 + 8 = SCRATCH_IO + 40 by omega,
          show SCRATCH_IO + 32 + 16 = SCRATCH_IO + 48 by omega,
          show SCRATCH_IO + 32 + 24 = SCRATCH_IO + 56 by omega,
          hsBlk_eq]
      rw [hm4 _ (l_io_off_ne (by decide) (by decide) (by decide)), hm3,
          hm2 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm1 _ (l_io_off_ne (by decide) (by decide) (by decide)), hw4]
      rw [hm4 _ (l_io_off_ne (by decide) (by decide) (by decide)), hm3,
          hm2 _ (l_io_off_ne (by decide) (by decide) (by decide)), hw5]
      rw [hm4 _ (l_io_off_ne (by decide) (by decide) (by decide)), hm3, hw6, hw7]
    rw [hlo, hhi]
    rfl
  have hsBlk_regs : CompressionABI sBlk := by
    apply habi.transfer
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact foldl_execInstrBr_getReg_preserved leafBlock1 state _ (by decide)
  have hsBlk_pc : sBlk.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 36)) := by
    rw [pc_foldl_linear leafBlock1 state (by decide), hpc, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by simp only [leafBlock1, List.length_append,
      List.length_cons, List.length_nil]; omega)
  have hsBlk_mem_out : ∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
      sBlk.getMem addr = state.getMem addr := fun addr hout =>
    foldl_execInstrBr_getMem_outside_sd .x21 [32, 40, 48, 56] leafBlock1 state addr
      (by decide) (fun off hoff => by
        rw [hx21, l_io_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl
        · exact hout 4 (by decide)
        · exact hout 5 (by decide)
        · exact hout 6 (by decide)
        · exact hout 7 (by decide))
  have hsBlk_reg_pres : ∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28] →
      sBlk.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved leafBlock1 state r
      (reg_not_in_block leafBlock1 [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28] (by decide) r hr)
  refine ⟨fun y1 => ?_, fun fuel allowCoins => ?_⟩
  · refine ⟨?_, (writeBits_register sBlk _ y1 .x28).trans hsBlk_x28,
      (writeBits_256_getMem sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) y1).1,
      fun addr hout => ((writeBits_256_getMem sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega)
        (by unfold SCRATCH_IO; omega) y1).2 addr (fun j hj => hout j (by omega))).trans (hsBlk_mem_out addr hout),
      (fun r hr => (writeBits_register sBlk _ y1 r).trans (hsBlk_reg_pres r hr)),
      CompressionABI.transfer (s := sBlk) hsBlk_regs (fun r _ => writeBits_register sBlk _ y1 r)⟩
    rw [show (leafBlockNext leafBlock1 state y1).pc = sBlk.pc + 4 from writeBits_pc sBlk _ y1, hsBlk_pc, pc_add_4]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [show 14 + fuel = leafBlock1.length + (fuel + 1) by change 14 + fuel = 13 + (fuel + 1); omega]
    rw [execute_linear_block packed data (subBase + 23) leafBlock1 hsub.hL1 (by decide)
      (pc_sub_bound2 hbound (by decide))
      state hpc hBlk_valid]
    rw [execute_compress_ecall_packed packed data (subBase + 36)
      (Nat.lt_of_lt_of_le (by omega : subBase + 36 < subBase + 197) hsub.core.hBound)
      hsub.hE1 (pc_sub_bound hbound (by decide)) sBlk hsBlk_pc hsBlk_regs.1 hsBlk_regs.2.2.2.2 hsBlk_regs.2.2.1
      (by rw [hsBlk_regs.2.1, scratch_io_toNat]; exact scratch_io_al)
      (by rw [hsBlk_regs.2.2.2.1, scratch_io_toNat]; exact scratch_io_al)
      (by rw [hsBlk_regs.2.1, scratch_io_toNat]; exact scratch_io_rg96)
      (by rw [hsBlk_regs.2.2.2.1, scratch_io_toNat]; exact scratch_io_rg32)]
    rw [hsBlk_regs.2.1, hsBlk_regs.2.2.2.1, scratch_io_toNat,
        readBuffer_96_eq_pad96 sBlk (hio_hi.of_mem_outside8 hsBlk_mem_out), hsBlk_buf64]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro y1
    apply bind_congr; intro res
    have hcy : blockCycles leafBlock1 = 13 := rfl
    simp only [charge_charge, hcy]

/-! ### Parameterized Calls `j = 2..6` (`16` steps, `23` cy, `1` call each) -/

private theorem sub_mid_bound {subBase a : Nat} (h : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (ha : a + 16 ≤ 197) : 0x1000 + 4 * (subBase + a + 16) < 2 ^ 64 := by omega

private theorem sub_lt_count {subBase count k : Nat} (h : subBase + 197 ≤ count)
    (hk : k < 197) : subBase + k < count := by omega

private theorem sub_mid_lt_count {subBase count a : Nat} (h : subBase + 197 ≤ count)
    (ha : a + 15 < 197) : subBase + a + 15 < count := by omega

private theorem sub_even (subBase k : Nat) : (0x1000 + 4 * (subBase + k)) % 2 = 0 := by omega

private theorem leafCallMid_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (blkBase j : Nat) (prevReg nextReg : Reg)
    (hj : 2 ≤ j ∧ j ≤ 6)
    (hregs : (prevReg = .x28 ∧ nextReg = .x29) ∨ (prevReg = .x29 ∧ nextReg = .x28))
    (hBlkMatch : BlockMatches packed blkBase (leafMidBlock j prevReg nextReg))
    (hEcall_lt : blkBase + 15 < count)
    (hEcall : decodeInstruction (packedGetDiv 32 packed ⟨blkBase + 15, hEcall_lt⟩) = some (.base .ECALL))
    (hbound : 0x1000 + 4 * (blkBase + 16) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * blkBase))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ w < 32, ∀ k < 8, BitVec.ofNat 64 (entryPtr + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (entry : Entry) (hE_w : ∀ w < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (yPrev : Digest) (hyPrev : ∀ k < 4, state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 yPrev k)
    (habi : CompressionABI state)
    (hio_hi : ZeroIOHi state)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hprev : state.getReg prevReg = wordOfEntry entry (24 + j)) :
    (∀ yj,
      (leafBlockNext (leafMidBlock j prevReg nextReg) state yj).pc = BitVec.ofNat 64 (0x1000 + 4 * (blkBase + 16)) ∧
      (leafBlockNext (leafMidBlock j prevReg nextReg) state yj).getReg nextReg = wordOfEntry entry (25 + j) ∧
      (∀ k < 4, (leafBlockNext (leafMidBlock j prevReg nextReg) state yj).getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 yj k) ∧
      (∀ addr, (∀ k < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) →
        (leafBlockNext (leafMidBlock j prevReg nextReg) state yj).getMem addr = state.getMem addr) ∧
      (∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29] →
        (leafBlockNext (leafMidBlock j prevReg nextReg) state yj).getReg r = state.getReg r) ∧
      CompressionABI (leafBlockNext (leafMidBlock j prevReg nextReg) state yj)) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (16 + fuel) state allowCoins =
        (do let yj ← compQ (leafCallJInput yPrev entry j)
            let res ← execute ⟨decode 32 packed, data⟩ fuel (leafBlockNext (leafMidBlock j prevReg nextReg) state yj) allowCoins
            return res.charge 23 1) := by
  have hE_add : ∀ off : Nat, BitVec.ofNat 64 entryPtr + BitVec.ofNat 64 off = BitVec.ofNat 64 (entryPtr + off) :=
    fun off => (BitVec.ofNat_add (n := 64) entryPtr off).symm
  let b := 5 + 3 * (j - 1)
  let wOff := 8 * b
  let tailOff := 8 * (25 + j)
  let sr1 := 64 - 8 * (j - 1)
  let sl2 := 8 * j
  have hnext_ne8 : nextReg ≠ .x8 := by rcases hregs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hnext_ne21 : nextReg ≠ .x21 := by rcases hregs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hnext_ne_prev : prevReg ≠ nextReg := by rcases hregs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hnext_in : nextReg ∈ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29] := by
    rcases hregs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  let blk := leafMidBlock j prevReg nextReg
  let sBlk := blk.foldl execInstrBr state
  have hblk_lin : blk.all isLinearInstr = true := by
    simp only [blk, leafMidBlock, List.cons_append, List.nil_append,
      List.all_cons, List.all_nil, isLinearInstr, Bool.and_true]
  have hblk_len : blk.length = 15 := by
    simp only [blk, leafMidBlock, List.length_append, List.length_cons, List.length_nil]
  have hblk_cy : blockCycles blk = 15 := by
    simp only [blk, blockCycles, leafMidBlock, List.cons_append,
      List.nil_append, List.map, instructionCycles, List.sum_cons, List.sum_nil]
    rfl
  have hblk_no8 : blk.all (fun ins => decide (instrDestReg ins ≠ some .x8)) = true := by
    rcases hregs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [blk, leafMidBlock, instrDestReg]
  have hblk_no21 : blk.all (fun ins => decide (instrDestReg ins ≠ some .x21)) = true := by
    rcases hregs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [blk, leafMidBlock, instrDestReg]
  have hBlk_valid : ∀ (i : Nat) (hi : i < blk.length),
      memoryArgumentsValid ((blk.take i).foldl execInstrBr state) blk[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [blk, leafMidBlock, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (intro s; rfl)
      | (refine ⟨hblk_no8, ?_⟩
         simp only [hx8, l_se12_ofNat _ (by omega : 8 * (5 + 3 * (j - 1)) < 2048),
           l_se12_ofNat _ (by omega : 8 * (5 + 3 * (j - 1)) + 8 < 2048),
           l_se12_ofNat _ (by omega : 8 * (5 + 3 * (j - 1)) + 16 < 2048),
           l_se12_ofNat _ (by omega : 8 * (25 + j) < 2048), hE_add]
         exact accessValid_8_of_aligned _ (by omega) (by omega))
      | (refine ⟨hblk_no21, ?_⟩
         simp only [hx21, l_se12_32, l_se12_40, l_se12_48, l_se12_56, l_io_add]
         exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega))
  -- Split blk into 6 micro-chunks
  let b0 : List Instr := [.LD .x6 .x8 (BitVec.ofNat 12 wOff), .SD .x21 .x6 32#12]
  let b1 : List Instr := [.LD .x6 .x8 (BitVec.ofNat 12 (wOff + 8)), .SD .x21 .x6 40#12]
  let b2 : List Instr := [.LD .x6 .x8 (BitVec.ofNat 12 (wOff + 16)), .SD .x21 .x6 48#12]
  let b3 : List Instr := [.LD nextReg .x8 (BitVec.ofNat 12 tailOff)]
  let b4 : List Instr := [.SRLI .x6 prevReg (BitVec.ofNat 6 sr1),
    .SLLI .x7 nextReg (BitVec.ofNat 6 sl2), .SRLI .x7 .x7 8#6, .OR .x6 .x6 .x7,
    .ADDI .x7 .x0 (BitVec.ofNat 12 j), .SLLI .x7 .x7 56#6, .OR .x6 .x6 .x7, .SD .x21 .x6 56#12]
  have hsplit : blk = b0 ++ b1 ++ b2 ++ b3 ++ b4 := rfl
  let s0 := b0.foldl execInstrBr state
  let s1 := b1.foldl execInstrBr s0
  let s2 := b2.foldl execInstrBr s1
  let s3 := b3.foldl execInstrBr s2
  let s4 := b4.foldl execInstrBr s3
  have hsBlk_eq : sBlk = s4 := by simp only [sBlk, hsplit, List.foldl_append, s0, s1, s2, s3, s4]
  have hp8 : s0.getReg .x8 = BitVec.ofNat 64 entryPtr ∧ s1.getReg .x8 = BitVec.ofNat 64 entryPtr ∧
      s2.getReg .x8 = BitVec.ofNat 64 entryPtr := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x8 (by simp [b0, instrDestReg])).trans hx8
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x8 (by simp [b1, instrDestReg])).trans h0
    exact ⟨h0, h1, (foldl_execInstrBr_getReg_preserved b2 s1 .x8 (by simp [b2, instrDestReg])).trans h1⟩
  have hp21 : s0.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s1.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s2.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s3.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s4.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x21 (by simp [b0, instrDestReg])).trans hx21
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x21 (by simp [b1, instrDestReg])).trans h0
    have h2 := (foldl_execInstrBr_getReg_preserved b2 s1 .x21 (by simp [b2, instrDestReg])).trans h1
    have h3 := (foldl_execInstrBr_getReg_preserved b3 s2 .x21 (by simp [b3, instrDestReg, hnext_ne21])).trans h2
    exact ⟨h0, h1, h2, h3, (foldl_execInstrBr_getReg_preserved b4 s3 .x21 (by simp [b4, instrDestReg])).trans h3⟩
  have hprev_s3 : s3.getReg prevReg = wordOfEntry entry (24 + j) := by
    have hprev_ne6 : .x6 ≠ prevReg := by rcases hregs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state prevReg (by simp [b0, instrDestReg, hprev_ne6])).trans hprev
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 prevReg (by simp [b1, instrDestReg, hprev_ne6])).trans h0
    have h2 := (foldl_execInstrBr_getReg_preserved b2 s1 prevReg (by simp [b2, instrDestReg, hprev_ne6])).trans h1
    exact (foldl_execInstrBr_getReg_preserved b3 s2 prevReg (by simp [b3, instrDestReg, hnext_ne_prev.symm])).trans h2
  have hm0 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 32) → s0.getMem a = state.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [32] b0 state a
      (by simp only [b0, List.all_cons, List.all_nil, writesOnlySD, instrDestReg, instrIsMemWrite]; rfl)
      (by intro o ho; simp at ho; subst ho; rw [hx21, l_io_add]; exact h)
  have hm1 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 40) → s1.getMem a = s0.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [40] b1 s0 a
      (by simp only [b1, List.all_cons, List.all_nil, writesOnlySD, instrDestReg, instrIsMemWrite]; rfl)
      (by intro o ho; simp at ho; subst ho; rw [hp21.1, l_io_add]; exact h)
  have hm2 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 48) → s2.getMem a = s1.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [48] b2 s1 a
      (by simp only [b2, List.all_cons, List.all_nil, writesOnlySD, instrDestReg, instrIsMemWrite]; rfl)
      (by intro o ho; simp at ho; subst ho; rw [hp21.2.1, l_io_add]; exact h)
  have hm3 : ∀ a, s3.getMem a = s2.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x21 [] b3 s2 a
      (by rcases hregs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [b3, List.all_cons, List.all_nil, writesOnlySD, instrDestReg, instrIsMemWrite] <;> rfl)
      (by simp)
  have hm4 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → s4.getMem a = s3.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [56] b4 s3 a
      (by simp only [b4, List.all_cons, List.all_nil, writesOnlySD, instrDestReg, instrIsMemWrite]; rfl)
      (by intro o ho; simp at ho; subst ho; rw [hp21.2.2.2.1, l_io_add]; exact h)
  have hw4 : s0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 32)) = wordOfEntry entry b := by
    simp only [s0, b0, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx8, hx21, l_se12_ofNat wOff (by omega), l_se12_32, hE_add, l_io_add,
      MachineState.getMem_setMem_eq]
    exact hE_w b (by omega)
  have hw5 : s1.getMem (BitVec.ofNat 64 (SCRATCH_IO + 40)) = wordOfEntry entry (b + 1) := by
    simp only [s1, b1, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hp8.1, hp21.1, l_se12_ofNat (wOff + 8) (by omega), l_se12_40, hE_add, l_io_add,
      MachineState.getMem_setMem_eq]
    have hadd1 : entryPtr + (wOff + 8) = entryPtr + 8 * (b + 1) := by omega
    rw [hadd1, hm0 _ (hE_disj (b + 1) (by omega) 4 (by decide))]
    exact hE_w (b + 1) (by omega)
  have hw6 : s2.getMem (BitVec.ofNat 64 (SCRATCH_IO + 48)) = wordOfEntry entry (b + 2) := by
    simp only [s2, b2, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hp8.2.1, hp21.2.1, l_se12_ofNat (wOff + 16) (by omega), l_se12_48, hE_add, l_io_add,
      MachineState.getMem_setMem_eq]
    have hadd2 : entryPtr + (wOff + 16) = entryPtr + 8 * (b + 2) := by omega
    rw [hadd2, hm1 _ (hE_disj (b + 2) (by omega) 5 (by decide)),
        hm0 _ (hE_disj (b + 2) (by omega) 4 (by decide))]
    exact hE_w (b + 2) (by omega)
  have hs3_next : s3.getReg nextReg = wordOfEntry entry (25 + j) := by
    have hne0 : nextReg ≠ .x0 := by rcases hregs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    simp only [s3, b3, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, hne0, ↓reduceIte, hp8.2.2, l_se12_ofNat tailOff (by omega), hE_add]
    rw [hm2 _ (hE_disj (25 + j) (by omega) 6 (by decide)),
        hm1 _ (hE_disj (25 + j) (by omega) 5 (by decide)),
        hm0 _ (hE_disj (25 + j) (by omega) 4 (by decide))]
    exact hE_w (25 + j) (by omega)
  have hsBlk_next : sBlk.getReg nextReg = wordOfEntry entry (25 + j) := by
    rw [hsBlk_eq]
    have hb4_ne : b4.all (fun ins => decide (instrDestReg ins ≠ some nextReg)) = true := by
      rcases hregs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [b4, instrDestReg]
    exact (foldl_execInstrBr_getReg_preserved b4 s3 nextReg hb4_ne).trans hs3_next
  have hw7 : s4.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) = BitVec.ofNat 8 j ++ leafTail56 entry j := by
    rw [← leafTail56_word_mid entry j hj]
    have hne6 : nextReg ≠ .x6 := by rcases hregs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    have hne7 : nextReg ≠ .x7 := by rcases hregs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    have hsr1_nat : (BitVec.ofNat 6 sr1).toNat = sr1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsl2_nat : (BitVec.ofNat 6 sl2).toNat = sl2 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [s4, b4, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, hne6, ↓reduceIte,
      hp21.2.2.2.1, hprev_s3, hs3_next, l_se12_ofNat j (by omega), l_se12_56, BitVec.zero_add,
      l_io_add, MachineState.getMem_setMem_eq, hsr1_nat, hsl2_nat]
    rfl
  have hsBlk_mem_lo : ∀ k < 4, sBlk.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 yPrev k := fun k hk => by
    rw [hsBlk_eq,
        hm4 _ (l_io_off_ne (by omega) (by decide) (by omega)), hm3,
        hm2 _ (l_io_off_ne (by omega) (by decide) (by omega)),
        hm1 _ (l_io_off_ne (by omega) (by decide) (by omega)),
        hm0 _ (l_io_off_ne (by omega) (by decide) (by omega))]
    exact hyPrev k hk
  have hsBlk_buf64 : readBuffer sBlk SCRATCH_IO 64 = leafCallJInput_512 yPrev entry j := by
    rw [read_compression_halves sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega)]
    have hlo : readBuffer sBlk SCRATCH_IO 32 = yPrev := by
      rw [readBuffer_32_eq_ofWords4 sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega)]
      rw [show SCRATCH_IO = SCRATCH_IO + 8 * 0 by omega, hsBlk_mem_lo 0 (by decide),
          show SCRATCH_IO + 8 * 0 + 8 = SCRATCH_IO + 8 * 1 by omega, hsBlk_mem_lo 1 (by decide),
          show SCRATCH_IO + 8 * 0 + 16 = SCRATCH_IO + 8 * 2 by omega, hsBlk_mem_lo 2 (by decide),
          show SCRATCH_IO + 8 * 0 + 24 = SCRATCH_IO + 8 * 3 by omega, hsBlk_mem_lo 3 (by decide)]
      exact ofWords4_wordOf256 yPrev
    have hhi : readBuffer sBlk (SCRATCH_IO + 32) 32 =
        ofWords4 (wordOfEntry entry b) (wordOfEntry entry (b + 1)) (wordOfEntry entry (b + 2))
          (BitVec.ofNat 8 j ++ leafTail56 entry j) := by
      rw [readBuffer_32_eq_ofWords4 sBlk (SCRATCH_IO + 32) (by unfold SCRATCH_IO; omega)]
      rw [show SCRATCH_IO + 32 + 8 = SCRATCH_IO + 40 by omega,
          show SCRATCH_IO + 32 + 16 = SCRATCH_IO + 48 by omega,
          show SCRATCH_IO + 32 + 24 = SCRATCH_IO + 56 by omega,
          hsBlk_eq]
      rw [hm4 _ (l_io_off_ne (by decide) (by decide) (by decide)), hm3,
          hm2 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm1 _ (l_io_off_ne (by decide) (by decide) (by decide)), hw4]
      rw [hm4 _ (l_io_off_ne (by decide) (by decide) (by decide)), hm3,
          hm2 _ (l_io_off_ne (by decide) (by decide) (by decide)), hw5]
      rw [hm4 _ (l_io_off_ne (by decide) (by decide) (by decide)), hm3, hw6, hw7]
    rw [hlo, hhi]
    rfl
  have hsBlk_regs : CompressionABI sBlk := by
    apply habi.transfer
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact foldl_execInstrBr_getReg_preserved blk state _ (by rcases hregs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [blk, leafMidBlock, instrDestReg])
  have hsBlk_pc : sBlk.pc = BitVec.ofNat 64 (0x1000 + 4 * (blkBase + 15)) := by
    rw [pc_foldl_linear blk state hblk_lin, hpc, hblk_len, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hsBlk_mem_out : ∀ addr, (∀ k < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) →
      sBlk.getMem addr = state.getMem addr := fun addr hout =>
    foldl_execInstrBr_getMem_outside_sd .x21 [32, 40, 48, 56] blk state addr
      (by rcases hregs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [blk, leafMidBlock, List.cons_append, List.nil_append, List.all_cons, List.all_nil, writesOnlySD, instrDestReg, instrIsMemWrite] <;> rfl)
      (fun off hoff => by
        rw [hx21, l_io_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl
        · exact hout 4 (by decide)
        · exact hout 5 (by decide)
        · exact hout 6 (by decide)
        · exact hout 7 (by decide))
  have hsBlk_reg_pres : ∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29] →
      sBlk.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved blk state r
      (reg_not_in_block blk [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29]
        (by rcases hregs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [blk, leafMidBlock, instrDestReg]) r hr)
  refine ⟨fun yj => ?_, fun fuel allowCoins => ?_⟩
  · refine ⟨?_, (writeBits_register sBlk _ yj nextReg).trans hsBlk_next,
      (writeBits_256_getMem sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) yj).1,
      fun addr hout => ((writeBits_256_getMem sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega)
        (by unfold SCRATCH_IO; omega) yj).2 addr (fun k hk => hout k (by omega))).trans (hsBlk_mem_out addr hout),
      (fun r hr => (writeBits_register sBlk _ yj r).trans (hsBlk_reg_pres r hr)),
      CompressionABI.transfer (s := sBlk) hsBlk_regs (fun r _ => writeBits_register sBlk _ yj r)⟩
    rw [show (leafBlockNext (leafMidBlock j prevReg nextReg) state yj).pc = sBlk.pc + 4 from writeBits_pc sBlk _ yj, hsBlk_pc, pc_add_4]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [show 16 + fuel = blk.length + (fuel + 1) by rw [hblk_len]; omega]
    have hbd15 : 0x1000 + 4 * (blkBase + 15) < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) hbound
    rw [execute_linear_block packed data blkBase blk hBlkMatch hblk_lin (by rw [hblk_len]; exact hbd15)
      state hpc hBlk_valid]
    rw [execute_compress_ecall_packed packed data (blkBase + 15)
      hEcall_lt
      hEcall hbd15 sBlk hsBlk_pc hsBlk_regs.1 hsBlk_regs.2.2.2.2 hsBlk_regs.2.2.1
      (by rw [hsBlk_regs.2.1, scratch_io_toNat]; exact scratch_io_al)
      (by rw [hsBlk_regs.2.2.2.1, scratch_io_toNat]; exact scratch_io_al)
      (by rw [hsBlk_regs.2.1, scratch_io_toNat]; exact scratch_io_rg96)
      (by rw [hsBlk_regs.2.2.2.1, scratch_io_toNat]; exact scratch_io_rg32)]
    rw [hsBlk_regs.2.1, hsBlk_regs.2.2.2.1, scratch_io_toNat,
        readBuffer_96_eq_pad96 sBlk (hio_hi.of_mem_outside8 hsBlk_mem_out), hsBlk_buf64]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro yj
    apply bind_congr; intro res
    simp only [charge_charge, hblk_cy]

/-! ### Call 7 (`+117 .. +128`, 12 steps, 19 cy, 1 call) -/

private theorem leafCall7_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 117)))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ w < 32, ∀ k < 8, BitVec.ofNat 64 (entryPtr + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (entry : Entry) (hE_w : ∀ w < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (y6 : Digest) (hy6 : ∀ k < 4, state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 y6 k)
    (habi : CompressionABI state)
    (hio_hi : ZeroIOHi state)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx29 : state.getReg .x29 = wordOfEntry entry 31) :
    (∀ y7,
      (leafBlockNext leafBlock7 state y7).pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 129)) ∧
      (∀ k < 4, (leafBlockNext leafBlock7 state y7).getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 y7 k) ∧
      (∀ addr, (∀ k < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) →
        (leafBlockNext leafBlock7 state y7).getMem addr = state.getMem addr) ∧
      (∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13] →
        (leafBlockNext leafBlock7 state y7).getReg r = state.getReg r) ∧
      CompressionABI (leafBlockNext leafBlock7 state y7)) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (12 + fuel) state allowCoins =
        (do let y7 ← compQ (leafCallJInput y6 entry 7)
            let res ← execute ⟨decode 32 packed, data⟩ fuel (leafBlockNext leafBlock7 state y7) allowCoins
            return res.charge 19 1) := by
  have hE_add : ∀ off : Nat, BitVec.ofNat 64 entryPtr + BitVec.ofNat 64 off = BitVec.ofNat 64 (entryPtr + off) :=
    fun off => (BitVec.ofNat_add (n := 64) entryPtr off).symm
  let sBlk := leafBlock7.foldl execInstrBr state
  have hBlk_valid : ∀ (i : Nat) (hi : i < leafBlock7.length),
      memoryArgumentsValid ((leafBlock7.take i).foldl execInstrBr state) leafBlock7[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [leafBlock7, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (intro s; rfl)
      | (refine ⟨by decide, ?_⟩
         simp only [hx8, hx21, l_se12_32, l_se12_40, l_se12_48, l_se12_56,
           l_se12_184, l_se12_192, l_se12_200, hE_add, l_io_add]
         exact accessValid_8_of_aligned _
           (by first | (unfold SCRATCH_IO; omega) | omega)
           (by first | (unfold SCRATCH_IO MEMORY_BYTES; omega) | omega))
  let b0 : List Instr := [.LD .x6 .x8 184#12, .SD .x21 .x6 32#12]
  let b1 : List Instr := [.LD .x6 .x8 192#12, .SD .x21 .x6 40#12]
  let b2 : List Instr := [.LD .x6 .x8 200#12, .SD .x21 .x6 48#12]
  let b3 : List Instr := [.SRLI .x6 .x29 16#6, .ADDI .x7 .x0 7#12,
    .SLLI .x7 .x7 56#6, .OR .x6 .x6 .x7, .SD .x21 .x6 56#12]
  have hsplit : leafBlock7 = b0 ++ b1 ++ b2 ++ b3 := rfl
  let s0 := b0.foldl execInstrBr state
  let s1 := b1.foldl execInstrBr s0
  let s2 := b2.foldl execInstrBr s1
  let s3 := b3.foldl execInstrBr s2
  have hsBlk_eq : sBlk = s3 := by simp only [sBlk, hsplit, List.foldl_append, s0, s1, s2, s3]
  have hp8 : s0.getReg .x8 = BitVec.ofNat 64 entryPtr ∧ s1.getReg .x8 = BitVec.ofNat 64 entryPtr := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x8 (by decide)).trans hx8
    exact ⟨h0, (foldl_execInstrBr_getReg_preserved b1 s0 .x8 (by decide)).trans h0⟩
  have hp21 : s0.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s1.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s2.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s3.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x21 (by decide)).trans hx21
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x21 (by decide)).trans h0
    have h2 := (foldl_execInstrBr_getReg_preserved b2 s1 .x21 (by decide)).trans h1
    exact ⟨h0, h1, h2, (foldl_execInstrBr_getReg_preserved b3 s2 .x21 (by decide)).trans h2⟩
  have hp29 : s2.getReg .x29 = wordOfEntry entry 31 := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x29 (by decide)).trans hx29
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x29 (by decide)).trans h0
    exact (foldl_execInstrBr_getReg_preserved b2 s1 .x29 (by decide)).trans h1
  have hm0 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 32) → s0.getMem a = state.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [32] b0 state a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hx21, l_io_add]; exact h)
  have hm1 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 40) → s1.getMem a = s0.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [40] b1 s0 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hp21.1, l_io_add]; exact h)
  have hm2 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 48) → s2.getMem a = s1.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [48] b2 s1 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hp21.2.1, l_io_add]; exact h)
  have hm3 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → s3.getMem a = s2.getMem a := fun a h =>
    foldl_execInstrBr_getMem_outside_sd .x21 [56] b3 s2 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hp21.2.2.1, l_io_add]; exact h)
  have hw4 : s0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 32)) = wordOfEntry entry 23 := by
    simp only [s0, b0, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx8, hx21, l_se12_184, l_se12_32, hE_add, l_io_add, MachineState.getMem_setMem_eq]
    exact hE_w 23 (by decide)
  have hw5 : s1.getMem (BitVec.ofNat 64 (SCRATCH_IO + 40)) = wordOfEntry entry 24 := by
    simp only [s1, b1, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hp8.1, hp21.1, l_se12_192, l_se12_40, hE_add, l_io_add, MachineState.getMem_setMem_eq]
    rw [hm0 _ (hE_disj 24 (by decide) 4 (by decide))]
    exact hE_w 24 (by decide)
  have hw6 : s2.getMem (BitVec.ofNat 64 (SCRATCH_IO + 48)) = wordOfEntry entry 25 := by
    simp only [s2, b2, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hp8.2, hp21.2.1, l_se12_200, l_se12_48, hE_add, l_io_add, MachineState.getMem_setMem_eq]
    rw [hm1 _ (hE_disj 25 (by decide) 5 (by decide)), hm0 _ (hE_disj 25 (by decide) 4 (by decide))]
    exact hE_w 25 (by decide)
  have hw7 : s3.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) = BitVec.ofNat 8 7 ++ leafTail56 entry 7 := by
    rw [← leafTail56_word_7 entry]
    simp only [s3, b3, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hp21.2.2.1, hp29, l_se12_7, l_se12_56, BitVec.zero_add, l_io_add,
      MachineState.getMem_setMem_eq]
    rfl
  have hsBlk_mem_lo : ∀ k < 4, sBlk.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 y6 k := fun k hk => by
    rw [hsBlk_eq,
        hm3 _ (l_io_off_ne (by omega) (by decide) (by omega)),
        hm2 _ (l_io_off_ne (by omega) (by decide) (by omega)),
        hm1 _ (l_io_off_ne (by omega) (by decide) (by omega)),
        hm0 _ (l_io_off_ne (by omega) (by decide) (by omega))]
    exact hy6 k hk
  have hsBlk_buf64 : readBuffer sBlk SCRATCH_IO 64 = leafCallJInput_512 y6 entry 7 := by
    rw [read_compression_halves sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega)]
    have hlo : readBuffer sBlk SCRATCH_IO 32 = y6 := by
      rw [readBuffer_32_eq_ofWords4 sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega)]
      rw [show SCRATCH_IO = SCRATCH_IO + 8 * 0 by omega, hsBlk_mem_lo 0 (by decide),
          show SCRATCH_IO + 8 * 0 + 8 = SCRATCH_IO + 8 * 1 by omega, hsBlk_mem_lo 1 (by decide),
          show SCRATCH_IO + 8 * 0 + 16 = SCRATCH_IO + 8 * 2 by omega, hsBlk_mem_lo 2 (by decide),
          show SCRATCH_IO + 8 * 0 + 24 = SCRATCH_IO + 8 * 3 by omega, hsBlk_mem_lo 3 (by decide)]
      exact ofWords4_wordOf256 y6
    have hhi : readBuffer sBlk (SCRATCH_IO + 32) 32 =
        ofWords4 (wordOfEntry entry 23) (wordOfEntry entry 24) (wordOfEntry entry 25)
          (BitVec.ofNat 8 7 ++ leafTail56 entry 7) := by
      rw [readBuffer_32_eq_ofWords4 sBlk (SCRATCH_IO + 32) (by unfold SCRATCH_IO; omega)]
      rw [show SCRATCH_IO + 32 + 8 = SCRATCH_IO + 40 by omega,
          show SCRATCH_IO + 32 + 16 = SCRATCH_IO + 48 by omega,
          show SCRATCH_IO + 32 + 24 = SCRATCH_IO + 56 by omega,
          hsBlk_eq]
      rw [hm3 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm2 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm1 _ (l_io_off_ne (by decide) (by decide) (by decide)), hw4]
      rw [hm3 _ (l_io_off_ne (by decide) (by decide) (by decide)),
          hm2 _ (l_io_off_ne (by decide) (by decide) (by decide)), hw5]
      rw [hm3 _ (l_io_off_ne (by decide) (by decide) (by decide)), hw6, hw7]
    rw [hlo, hhi]
    rfl
  have hsBlk_regs : CompressionABI sBlk := by
    apply habi.transfer
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact foldl_execInstrBr_getReg_preserved leafBlock7 state _ (by decide)
  have hsBlk_pc : sBlk.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 128)) := by
    rw [pc_foldl_linear leafBlock7 state (by decide), hpc, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by simp only [leafBlock7, List.length_append,
      List.length_cons, List.length_nil]; omega)
  have hsBlk_mem_out : ∀ addr, (∀ k < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) →
      sBlk.getMem addr = state.getMem addr := fun addr hout =>
    foldl_execInstrBr_getMem_outside_sd .x21 [32, 40, 48, 56] leafBlock7 state addr
      (by decide) (fun off hoff => by
        rw [hx21, l_io_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl
        · exact hout 4 (by decide)
        · exact hout 5 (by decide)
        · exact hout 6 (by decide)
        · exact hout 7 (by decide))
  have hsBlk_reg_pres : ∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13] →
      sBlk.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved leafBlock7 state r
      (reg_not_in_block leafBlock7 [.x5, .x6, .x7, .x10, .x11, .x12, .x13] (by decide) r hr)
  refine ⟨fun y7 => ?_, fun fuel allowCoins => ?_⟩
  · refine ⟨?_,
      (writeBits_256_getMem sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) y7).1,
      fun addr hout => ((writeBits_256_getMem sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega)
        (by unfold SCRATCH_IO; omega) y7).2 addr (fun k hk => hout k (by omega))).trans (hsBlk_mem_out addr hout),
      (fun r hr => (writeBits_register sBlk _ y7 r).trans (hsBlk_reg_pres r hr)),
      CompressionABI.transfer (s := sBlk) hsBlk_regs (fun r _ => writeBits_register sBlk _ y7 r)⟩
    rw [show (leafBlockNext leafBlock7 state y7).pc = sBlk.pc + 4 from writeBits_pc sBlk _ y7, hsBlk_pc, pc_add_4]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [show 12 + fuel = leafBlock7.length + (fuel + 1) by change 12 + fuel = 11 + (fuel + 1); omega]
    rw [execute_linear_block packed data (subBase + 117) leafBlock7 hsub.hL7 (by decide)
      (pc_sub_bound2 hbound (by decide))
      state hpc hBlk_valid]
    rw [execute_compress_ecall_packed packed data (subBase + 128)
      (Nat.lt_of_lt_of_le (by omega : subBase + 128 < subBase + 197) hsub.core.hBound)
      hsub.hE7 (pc_sub_bound hbound (by decide)) sBlk hsBlk_pc hsBlk_regs.1 hsBlk_regs.2.2.2.2 hsBlk_regs.2.2.1
      (by rw [hsBlk_regs.2.1, scratch_io_toNat]; exact scratch_io_al)
      (by rw [hsBlk_regs.2.2.2.1, scratch_io_toNat]; exact scratch_io_al)
      (by rw [hsBlk_regs.2.1, scratch_io_toNat]; exact scratch_io_rg96)
      (by rw [hsBlk_regs.2.2.2.1, scratch_io_toNat]; exact scratch_io_rg32)]
    rw [hsBlk_regs.2.1, hsBlk_regs.2.2.2.1, scratch_io_toNat,
        readBuffer_96_eq_pad96 sBlk (hio_hi.of_mem_outside8 hsBlk_mem_out), hsBlk_buf64]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro y7
    apply bind_congr; intro res
    have hcy : blockCycles leafBlock7 = 11 := rfl
    simp only [charge_charge, hcy]

private theorem not_mem_sub (l₁ l₂ : List Reg)
    (hsub : l₁.all (fun r => decide (r ∈ l₂)) = true) {r : Reg} (hr : r ∉ l₂) : r ∉ l₁ := by
  intro hm
  rw [List.all_eq_true] at hsub
  exact hr (of_decide_eq_true (hsub r hm))

/-! ### Complete Direct Specification of `sub_leaf_hash` (`160` steps, `247` cy, `12` calls) -/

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
    (hx22 : state.getReg .x22 = 17#64)
    (hio_hi : ZeroIOHi state) :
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
  have hse_jal : signExtend21 12#21 = BitVec.ofNat 64 12 := by decide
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
  obtain ⟨h0_p, h0_ex⟩ := leafCall0_spec packed data subBase hsub hbound state hpc entryPtr hE_al hE_rg hE_disj
    entry hE_w salt idx hx8 hx15 hx16 hx17 hx21 hio_hi
  have hchain : ∀ y0 y1 y2 y3 y4 y5 y6 y7,
      let s0 := leafBlockNext leafBlock0 state y0
      let s1 := leafBlockNext leafBlock1 s0 y1
      let s2 := leafBlockNext (leafMidBlock 2 .x28 .x29) s1 y2
      let s3 := leafBlockNext (leafMidBlock 3 .x29 .x28) s2 y3
      let s4 := leafBlockNext (leafMidBlock 4 .x28 .x29) s3 y4
      let s5 := leafBlockNext (leafMidBlock 5 .x29 .x28) s4 y5
      let s6 := leafBlockNext (leafMidBlock 6 .x28 .x29) s5 y6
      let s7 := leafBlockNext leafBlock7 s6 y7
      (∀ h1 h2 h3 h4, LeafHashPost state (leafHashNext state y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4) (reduce17 h4)) ∧
      (∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (31 + fuel) s7 allowCoins =
          (do let h1 ← compQ (hardenInput y7 (BitVec.ofNat 8 0x20))
              let h2 ← compQ (hardenInput h1 (BitVec.ofNat 8 (0x20 + 1)))
              let h3 ← compQ (hardenInput h2 (BitVec.ofNat 8 (0x20 + 2)))
              let h4 ← compQ (hardenInput h3 (BitVec.ofNat 8 (0x20 + 3)))
              let res ← execute ⟨decode 32 packed, data⟩ fuel
                (leafHashNext state y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4) allowCoins
              return res.charge 62 4)) := by
    intro y0 y1 y2 y3 y4 y5 y6 y7
    let s0 := leafBlockNext leafBlock0 state y0
    have h0 := h0_p y0
    have h0_ew : ∀ w < 32, s0.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
      fun w hw => (h0.2.2.2.1 _ (hE_disj w hw)).trans (hE_w w hw)
    have h0_hi : ZeroIOHi s0 := hio_hi.of_mem_outside8 h0.2.2.2.1
    have h1 := (leafCall1_spec packed data subBase hsub hbound s0 h0.1 entryPtr hE_al hE_rg hE_disj
      entry h0_ew y0 h0.2.2.1 h0.2.2.2.2.2 h0_hi ((h0.2.2.2.2.1 .x8 (by decide)).trans hx8) ((h0.2.2.2.2.1 .x21 (by decide)).trans hx21)).1 y1
    let s1 := leafBlockNext leafBlock1 s0 y1
    have h1_mem' : ∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s1.getMem a = state.getMem a :=
      fun a ha => (h1.2.2.2.1 a ha).trans (h0.2.2.2.1 a ha)
    have h1_ew : ∀ w < 32, s1.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
      fun w hw => (h1_mem' _ (hE_disj w hw)).trans (hE_w w hw)
    have h1_x3 : s1.getReg .x3 = state.getReg .x1 := (h1.2.2.2.2.1 .x3 (by decide)).trans h0.2.1
    have h1_reg' : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → s1.getReg r = state.getReg r :=
      fun r hr => (h1.2.2.2.2.1 r (not_mem_sub _ _ (by decide) hr)).trans (h0.2.2.2.2.1 r (not_mem_sub _ _ (by decide) hr))
    have h2 := (leafCallMid_spec packed data (subBase + 37) 2 .x28 .x29 (by decide) (Or.inl ⟨rfl, rfl⟩)
      hsub.hL2 (sub_mid_lt_count hsub.core.hBound (by decide)) (by simpa only [Nat.add_assoc] using hsub.hE2) (sub_mid_bound hbound (by decide))
      s1 h1.1 entryPtr hE_al hE_rg hE_disj entry h1_ew y1 h1.2.2.1 h1.2.2.2.2.2 (hio_hi.of_mem_outside8 h1_mem')
      ((h1_reg' .x8 (by decide)).trans hx8) ((h1_reg' .x21 (by decide)).trans hx21) h1.2.1).1 y2
    let s2 := leafBlockNext (leafMidBlock 2 .x28 .x29) s1 y2
    have h2_mem' : ∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s2.getMem a = state.getMem a :=
      fun a ha => (h2.2.2.2.1 a ha).trans (h1_mem' a ha)
    have h2_ew : ∀ w < 32, s2.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
      fun w hw => (h2_mem' _ (hE_disj w hw)).trans (hE_w w hw)
    have h2_x3 : s2.getReg .x3 = state.getReg .x1 := (h2.2.2.2.2.1 .x3 (by decide)).trans h1_x3
    have h2_reg' : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → s2.getReg r = state.getReg r :=
      fun r hr => (h2.2.2.2.2.1 r (not_mem_sub _ _ (by decide) hr)).trans (h1_reg' r hr)
    have h3 := (leafCallMid_spec packed data (subBase + 53) 3 .x29 .x28 (by decide) (Or.inr ⟨rfl, rfl⟩)
      hsub.hL3 (sub_mid_lt_count hsub.core.hBound (by decide)) (by simpa only [Nat.add_assoc] using hsub.hE3) (sub_mid_bound hbound (by decide))
      s2 h2.1 entryPtr hE_al hE_rg hE_disj entry h2_ew y2 h2.2.2.1 h2.2.2.2.2.2 (hio_hi.of_mem_outside8 h2_mem')
      ((h2_reg' .x8 (by decide)).trans hx8) ((h2_reg' .x21 (by decide)).trans hx21) h2.2.1).1 y3
    let s3 := leafBlockNext (leafMidBlock 3 .x29 .x28) s2 y3
    have h3_mem' : ∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s3.getMem a = state.getMem a :=
      fun a ha => (h3.2.2.2.1 a ha).trans (h2_mem' a ha)
    have h3_ew : ∀ w < 32, s3.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
      fun w hw => (h3_mem' _ (hE_disj w hw)).trans (hE_w w hw)
    have h3_x3 : s3.getReg .x3 = state.getReg .x1 := (h3.2.2.2.2.1 .x3 (by decide)).trans h2_x3
    have h3_reg' : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → s3.getReg r = state.getReg r :=
      fun r hr => (h3.2.2.2.2.1 r (not_mem_sub _ _ (by decide) hr)).trans (h2_reg' r hr)
    have h4 := (leafCallMid_spec packed data (subBase + 69) 4 .x28 .x29 (by decide) (Or.inl ⟨rfl, rfl⟩)
      hsub.hL4 (sub_mid_lt_count hsub.core.hBound (by decide)) (by simpa only [Nat.add_assoc] using hsub.hE4) (sub_mid_bound hbound (by decide))
      s3 h3.1 entryPtr hE_al hE_rg hE_disj entry h3_ew y3 h3.2.2.1 h3.2.2.2.2.2 (hio_hi.of_mem_outside8 h3_mem')
      ((h3_reg' .x8 (by decide)).trans hx8) ((h3_reg' .x21 (by decide)).trans hx21) h3.2.1).1 y4
    let s4 := leafBlockNext (leafMidBlock 4 .x28 .x29) s3 y4
    have h4_mem' : ∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s4.getMem a = state.getMem a :=
      fun a ha => (h4.2.2.2.1 a ha).trans (h3_mem' a ha)
    have h4_ew : ∀ w < 32, s4.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
      fun w hw => (h4_mem' _ (hE_disj w hw)).trans (hE_w w hw)
    have h4_x3 : s4.getReg .x3 = state.getReg .x1 := (h4.2.2.2.2.1 .x3 (by decide)).trans h3_x3
    have h4_reg' : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → s4.getReg r = state.getReg r :=
      fun r hr => (h4.2.2.2.2.1 r (not_mem_sub _ _ (by decide) hr)).trans (h3_reg' r hr)
    have h5 := (leafCallMid_spec packed data (subBase + 85) 5 .x29 .x28 (by decide) (Or.inr ⟨rfl, rfl⟩)
      hsub.hL5 (sub_mid_lt_count hsub.core.hBound (by decide)) (by simpa only [Nat.add_assoc] using hsub.hE5) (sub_mid_bound hbound (by decide))
      s4 h4.1 entryPtr hE_al hE_rg hE_disj entry h4_ew y4 h4.2.2.1 h4.2.2.2.2.2 (hio_hi.of_mem_outside8 h4_mem')
      ((h4_reg' .x8 (by decide)).trans hx8) ((h4_reg' .x21 (by decide)).trans hx21) h4.2.1).1 y5
    let s5 := leafBlockNext (leafMidBlock 5 .x29 .x28) s4 y5
    have h5_mem' : ∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s5.getMem a = state.getMem a :=
      fun a ha => (h5.2.2.2.1 a ha).trans (h4_mem' a ha)
    have h5_ew : ∀ w < 32, s5.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
      fun w hw => (h5_mem' _ (hE_disj w hw)).trans (hE_w w hw)
    have h5_x3 : s5.getReg .x3 = state.getReg .x1 := (h5.2.2.2.2.1 .x3 (by decide)).trans h4_x3
    have h5_reg' : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → s5.getReg r = state.getReg r :=
      fun r hr => (h5.2.2.2.2.1 r (not_mem_sub _ _ (by decide) hr)).trans (h4_reg' r hr)
    have h6 := (leafCallMid_spec packed data (subBase + 101) 6 .x28 .x29 (by decide) (Or.inl ⟨rfl, rfl⟩)
      hsub.hL6 (sub_mid_lt_count hsub.core.hBound (by decide)) (by simpa only [Nat.add_assoc] using hsub.hE6) (sub_mid_bound hbound (by decide))
      s5 h5.1 entryPtr hE_al hE_rg hE_disj entry h5_ew y5 h5.2.2.1 h5.2.2.2.2.2 (hio_hi.of_mem_outside8 h5_mem')
      ((h5_reg' .x8 (by decide)).trans hx8) ((h5_reg' .x21 (by decide)).trans hx21) h5.2.1).1 y6
    let s6 := leafBlockNext (leafMidBlock 6 .x28 .x29) s5 y6
    have h6_mem' : ∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s6.getMem a = state.getMem a :=
      fun a ha => (h6.2.2.2.1 a ha).trans (h5_mem' a ha)
    have h6_ew : ∀ w < 32, s6.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
      fun w hw => (h6_mem' _ (hE_disj w hw)).trans (hE_w w hw)
    have h6_x3 : s6.getReg .x3 = state.getReg .x1 := (h6.2.2.2.2.1 .x3 (by decide)).trans h5_x3
    have h6_reg' : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → s6.getReg r = state.getReg r :=
      fun r hr => (h6.2.2.2.2.1 r (not_mem_sub _ _ (by decide) hr)).trans (h5_reg' r hr)
    have h7 := (leafCall7_spec packed data subBase hsub hbound s6 h6.1 entryPtr hE_al hE_rg hE_disj
      entry h6_ew y6 h6.2.2.1 h6.2.2.2.2.2 (hio_hi.of_mem_outside8 h6_mem') ((h6_reg' .x8 (by decide)).trans hx8) ((h6_reg' .x21 (by decide)).trans hx21) h6.2.1).1 y7
    let s7 := leafBlockNext leafBlock7 s6 y7
    have h7_mem' : ∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s7.getMem a = state.getMem a :=
      fun a ha => (h7.2.2.1 a ha).trans (h6_mem' a ha)
    have h7_x3 : s7.getReg .x3 = state.getReg .x1 := (h7.2.2.2.1 .x3 (by decide)).trans h6_x3
    have h7_reg' : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → s7.getReg r = state.getReg r :=
      fun r hr => (h7.2.2.2.1 r (not_mem_sub _ _ (by decide) hr)).trans (h6_reg' r hr)
    let sTag := execInstrBr s7 (.ADDI .x14 .x0 32#12)
    let sJal := execInstrBr sTag (.JAL .x1 12#21)
    have h7_pc : s7.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 129)) := h7.1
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
        getReg_x0, reduceCtorEq, ↓reduceIte, l_se12_32, BitVec.zero_add]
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
          show SCRATCH_IO = SCRATCH_IO + 8 * 0 by decide, h7.2.1 0 (by decide),
          show SCRATCH_IO + 8 * 0 + 8 = SCRATCH_IO + 8 * 1 by decide, h7.2.1 1 (by decide),
          show SCRATCH_IO + 8 * 0 + 16 = SCRATCH_IO + 8 * 2 by decide, h7.2.1 2 (by decide),
          show SCRATCH_IO + 8 * 0 + 24 = SCRATCH_IO + 8 * 3 by decide, h7.2.1 3 (by decide)]
      exact ofWords4_wordOf256 y7
    obtain ⟨hh4_p, hh4_ex⟩ := sub_harden4_spec packed data subBase hsub.core hbound sJal hJal_pc
      hJal_x21 hJal_x22 (h7.2.2.2.2.transfer (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;>
          exact (getReg_execInstrBr_of_ne sTag (.JAL .x1 12#21) _ (by decide)).trans
            (getReg_execInstrBr_of_ne s7 (.ADDI .x14 .x0 32#12) _ (by decide))))
      (hio_hi.of_mem_outside8 fun a ha => (hJal_mem a).trans (h7_mem' a ha)) 0x20 (by decide) hJal_x14
    rw [hJal_buf] at hh4_ex
    refine ⟨fun h1 h2 h3 h4 => ?_, fun fuel allowCoins => ?_⟩
    · obtain ⟨hH_pc, hH_out, hH_mem, hH_reg⟩ := hh4_p h1 h2 h3 h4
      let sH := harden4Next sJal h1 h2 h3 h4
      let sRest := execInstrBr sH (.ADDI .x1 .x3 0#12)
      let sRet := execInstrBr sRest (.JALR .x0 .x1 0#12)
      have hRest_x1 : sRest.getReg .x1 = state.getReg .x1 := by
        simp only [sRest, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if,
          reduceCtorEq, ↓reduceIte, l_se12_0, bv64_add_zero]
        exact (hH_reg .x3 (by decide)).trans hJal_x3
      have hRet_pc : sRet.pc = (state.getReg .x1) &&& ~~~1#64 := by
        simp only [sRet, execInstrBr, setPC_pc, l_se12_0, bv64_add_zero, hRest_x1]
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
        hsub.hTag (by simp) (pc_sub_bound hbound (by decide)) s7 h7.1 rfl]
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
  refine ⟨fun y0 y1 y2 y3 y4 y5 y6 y7 h1 h2 h3 h4 => (hchain y0 y1 y2 y3 y4 y5 y6 y7).1 h1 h2 h3 h4,
    fun fuel allowCoins => ?_⟩
  rw [show 160 + fuel = 23 + (14 + (16 + (16 + (16 + (16 + (16 + (12 + (31 + fuel)))))))) by omega]
  rw [h0_ex]
  apply bind_congr; intro y0
  let s0 := leafBlockNext leafBlock0 state y0
  have h0 := h0_p y0
  have h0_ew : ∀ w < 32, s0.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
    fun w hw => (h0.2.2.2.1 _ (hE_disj w hw)).trans (hE_w w hw)
  obtain ⟨h1_p, h1_ex⟩ := leafCall1_spec packed data subBase hsub hbound s0 h0.1 entryPtr hE_al hE_rg hE_disj
    entry h0_ew y0 h0.2.2.1 h0.2.2.2.2.2 (hio_hi.of_mem_outside8 h0.2.2.2.1) ((h0.2.2.2.2.1 .x8 (by decide)).trans hx8) ((h0.2.2.2.2.1 .x21 (by decide)).trans hx21)
  rw [h1_ex]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y1
  let s1 := leafBlockNext leafBlock1 s0 y1
  have h1 := h1_p y1
  have h1_mem' : ∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s1.getMem a = state.getMem a :=
    fun a ha => (h1.2.2.2.1 a ha).trans (h0.2.2.2.1 a ha)
  have h1_ew : ∀ w < 32, s1.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
    fun w hw => (h1_mem' _ (hE_disj w hw)).trans (hE_w w hw)
  have h1_reg' : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → s1.getReg r = state.getReg r :=
    fun r hr => (h1.2.2.2.2.1 r (not_mem_sub _ _ (by decide) hr)).trans (h0.2.2.2.2.1 r (not_mem_sub _ _ (by decide) hr))
  obtain ⟨h2_p, h2_ex⟩ := leafCallMid_spec packed data (subBase + 37) 2 .x28 .x29 (by decide) (Or.inl ⟨rfl, rfl⟩)
    hsub.hL2 (sub_mid_lt_count hsub.core.hBound (by decide)) (by simpa only [Nat.add_assoc] using hsub.hE2) (sub_mid_bound hbound (by decide))
    s1 h1.1 entryPtr hE_al hE_rg hE_disj entry h1_ew y1 h1.2.2.1 h1.2.2.2.2.2 (hio_hi.of_mem_outside8 h1_mem')
    ((h1_reg' .x8 (by decide)).trans hx8) ((h1_reg' .x21 (by decide)).trans hx21) h1.2.1
  rw [h2_ex]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y2
  let s2 := leafBlockNext (leafMidBlock 2 .x28 .x29) s1 y2
  have h2 := h2_p y2
  have h2_mem' : ∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s2.getMem a = state.getMem a :=
    fun a ha => (h2.2.2.2.1 a ha).trans (h1_mem' a ha)
  have h2_ew : ∀ w < 32, s2.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
    fun w hw => (h2_mem' _ (hE_disj w hw)).trans (hE_w w hw)
  have h2_reg' : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → s2.getReg r = state.getReg r :=
    fun r hr => (h2.2.2.2.2.1 r (not_mem_sub _ _ (by decide) hr)).trans (h1_reg' r hr)
  obtain ⟨h3_p, h3_ex⟩ := leafCallMid_spec packed data (subBase + 53) 3 .x29 .x28 (by decide) (Or.inr ⟨rfl, rfl⟩)
    hsub.hL3 (sub_mid_lt_count hsub.core.hBound (by decide)) (by simpa only [Nat.add_assoc] using hsub.hE3) (sub_mid_bound hbound (by decide))
    s2 h2.1 entryPtr hE_al hE_rg hE_disj entry h2_ew y2 h2.2.2.1 h2.2.2.2.2.2 (hio_hi.of_mem_outside8 h2_mem')
    ((h2_reg' .x8 (by decide)).trans hx8) ((h2_reg' .x21 (by decide)).trans hx21) h2.2.1
  rw [h3_ex]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y3
  let s3 := leafBlockNext (leafMidBlock 3 .x29 .x28) s2 y3
  have h3 := h3_p y3
  have h3_mem' : ∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s3.getMem a = state.getMem a :=
    fun a ha => (h3.2.2.2.1 a ha).trans (h2_mem' a ha)
  have h3_ew : ∀ w < 32, s3.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
    fun w hw => (h3_mem' _ (hE_disj w hw)).trans (hE_w w hw)
  have h3_reg' : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → s3.getReg r = state.getReg r :=
    fun r hr => (h3.2.2.2.2.1 r (not_mem_sub _ _ (by decide) hr)).trans (h2_reg' r hr)
  obtain ⟨h4_p, h4_ex⟩ := leafCallMid_spec packed data (subBase + 69) 4 .x28 .x29 (by decide) (Or.inl ⟨rfl, rfl⟩)
    hsub.hL4 (sub_mid_lt_count hsub.core.hBound (by decide)) (by simpa only [Nat.add_assoc] using hsub.hE4) (sub_mid_bound hbound (by decide))
    s3 h3.1 entryPtr hE_al hE_rg hE_disj entry h3_ew y3 h3.2.2.1 h3.2.2.2.2.2 (hio_hi.of_mem_outside8 h3_mem')
    ((h3_reg' .x8 (by decide)).trans hx8) ((h3_reg' .x21 (by decide)).trans hx21) h3.2.1
  rw [h4_ex]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y4
  let s4 := leafBlockNext (leafMidBlock 4 .x28 .x29) s3 y4
  have h4 := h4_p y4
  have h4_mem' : ∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s4.getMem a = state.getMem a :=
    fun a ha => (h4.2.2.2.1 a ha).trans (h3_mem' a ha)
  have h4_ew : ∀ w < 32, s4.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
    fun w hw => (h4_mem' _ (hE_disj w hw)).trans (hE_w w hw)
  have h4_reg' : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → s4.getReg r = state.getReg r :=
    fun r hr => (h4.2.2.2.2.1 r (not_mem_sub _ _ (by decide) hr)).trans (h3_reg' r hr)
  obtain ⟨h5_p, h5_ex⟩ := leafCallMid_spec packed data (subBase + 85) 5 .x29 .x28 (by decide) (Or.inr ⟨rfl, rfl⟩)
    hsub.hL5 (sub_mid_lt_count hsub.core.hBound (by decide)) (by simpa only [Nat.add_assoc] using hsub.hE5) (sub_mid_bound hbound (by decide))
    s4 h4.1 entryPtr hE_al hE_rg hE_disj entry h4_ew y4 h4.2.2.1 h4.2.2.2.2.2 (hio_hi.of_mem_outside8 h4_mem')
    ((h4_reg' .x8 (by decide)).trans hx8) ((h4_reg' .x21 (by decide)).trans hx21) h4.2.1
  rw [h5_ex]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y5
  let s5 := leafBlockNext (leafMidBlock 5 .x29 .x28) s4 y5
  have h5 := h5_p y5
  have h5_mem' : ∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s5.getMem a = state.getMem a :=
    fun a ha => (h5.2.2.2.1 a ha).trans (h4_mem' a ha)
  have h5_ew : ∀ w < 32, s5.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
    fun w hw => (h5_mem' _ (hE_disj w hw)).trans (hE_w w hw)
  have h5_reg' : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → s5.getReg r = state.getReg r :=
    fun r hr => (h5.2.2.2.2.1 r (not_mem_sub _ _ (by decide) hr)).trans (h4_reg' r hr)
  obtain ⟨h6_p, h6_ex⟩ := leafCallMid_spec packed data (subBase + 101) 6 .x28 .x29 (by decide) (Or.inl ⟨rfl, rfl⟩)
    hsub.hL6 (sub_mid_lt_count hsub.core.hBound (by decide)) (by simpa only [Nat.add_assoc] using hsub.hE6) (sub_mid_bound hbound (by decide))
    s5 h5.1 entryPtr hE_al hE_rg hE_disj entry h5_ew y5 h5.2.2.1 h5.2.2.2.2.2 (hio_hi.of_mem_outside8 h5_mem')
    ((h5_reg' .x8 (by decide)).trans hx8) ((h5_reg' .x21 (by decide)).trans hx21) h5.2.1
  rw [h6_ex]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y6
  let s6 := leafBlockNext (leafMidBlock 6 .x28 .x29) s5 y6
  have h6 := h6_p y6
  have h6_mem' : ∀ a, (∀ k < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s6.getMem a = state.getMem a :=
    fun a ha => (h6.2.2.2.1 a ha).trans (h5_mem' a ha)
  have h6_ew : ∀ w < 32, s6.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w :=
    fun w hw => (h6_mem' _ (hE_disj w hw)).trans (hE_w w hw)
  have h6_reg' : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → s6.getReg r = state.getReg r :=
    fun r hr => (h6.2.2.2.2.1 r (not_mem_sub _ _ (by decide) hr)).trans (h5_reg' r hr)
  obtain ⟨_, h7_ex⟩ := leafCall7_spec packed data subBase hsub hbound s6 h6.1 entryPtr hE_al hE_rg hE_disj
    entry h6_ew y6 h6.2.2.1 h6.2.2.2.2.2 (hio_hi.of_mem_outside8 h6_mem') ((h6_reg' .x8 (by decide)).trans hx8) ((h6_reg' .x21 (by decide)).trans hx21) h6.2.1
  rw [h7_ex]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y7
  rw [(hchain y0 y1 y2 y3 y4 y5 y6 y7).2 fuel allowCoins]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro h1; apply bind_congr; intro h2; apply bind_congr; intro h3; apply bind_congr; intro h4
  apply bind_congr; intro res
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
    (hio_hi : ZeroIOHi state)
    (fuel : Nat) (allowCoins : Bool)
    (proj : Execution → α) (hproj : ∀ e c o, proj (e.charge c o) = proj e)
    (cont : Digest → OracleComp World α)
    (hcont : ∀ s' d, LeafHashPost state s' d → proj <$> execute ⟨decode 32 packed, data⟩ fuel s' allowCoins = cont d) :
    proj <$> execute ⟨decode 32 packed, data⟩ (160 + fuel) state allowCoins =
      (leafDigestQ salt idx entry >>= cont) := by
  obtain ⟨hpost, hex⟩ := sub_leaf_hash_spec packed data subBase hsub hbound state hpc entryPtr hE_al hE_rg hE_disj
    entry hE_w salt idx hx8 hx15 hx16 hx17 hx21 hx22 hio_hi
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
    (hx22 : state.getReg .x22 = 17#64)
    (hio_hi : ZeroIOHi state) (oracle : Oracle) :
    ∃ s', LeafHashPost state s' (leafDigest oracle.compression salt idx entry) ∧
      ∀ fuel allowCoins,
        oracle.run (execute ⟨decode 32 packed, data⟩ (160 + fuel) state allowCoins) =
          (fun r => (r.1.charge 247 12, 12 + r.2)) <$>
            oracle.run (execute ⟨decode 32 packed, data⟩ fuel s' allowCoins) := by
  obtain ⟨hpost, hex⟩ := sub_leaf_hash_spec packed data subBase hsub hbound state hpc entryPtr hE_al hE_rg hE_disj
    entry hE_w salt idx hx8 hx15 hx16 hx17 hx21 hx22 hio_hi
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
