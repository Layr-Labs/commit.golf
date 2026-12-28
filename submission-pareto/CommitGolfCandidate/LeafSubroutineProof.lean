import CommitGolfCandidate.SubroutineProofs

/-! Complete CPS specification of `ck_sub_leaf_hash` at word `929..994` of `check`
(`281` steps, `361` cycles, `11` oracle calls: 2 permutation + 9 compression -> `leafDigestQ`). -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp OracleSpec

/-! ### Instruction Blocks of `ck_sub_leaf_hash` (`subBase = 929`) -/

def leafInitBlock : List Instr :=
  [.ADDI .x3 .x1 0x0#12,
   .SD .x21 .x0 0x0#12, .SD .x21 .x0 0x8#12, .SD .x21 .x0 0x10#12, .SD .x21 .x0 0x18#12,
   .SD .x21 .x0 0x20#12, .SD .x21 .x0 0x28#12, .SD .x21 .x0 0x30#12, .SD .x21 .x0 0x38#12,
   .ADDI .x6 .x0 0x1#12, .SD .x21 .x6 0x40#12,
   .ADDI .x10 .x0 0x0#12, .ADDI .x11 .x0 0x80#12]

def leafCpBody (srcOff : BitVec 12) : List Instr :=
  [.ADD .x6 .x8 .x10,
   .LD .x7 .x6 srcOff,
   .ADD .x6 .x21 .x10,
   .SD .x6 .x7 0x48#12,
   .ADDI .x10 .x10 0x8#12]

def leafPerm1Setup : List Instr :=
  [.ADDI .x5 .x0 0x0#12,
   .ADDI .x10 .x21 0x0#12,
   .ADDI .x11 .x0 0xc8#12,
   .ADDI .x12 .x21 0x0#12,
   .ADDI .x13 .x0 0x1#12]

def leafCp2Init : List Instr :=
  [.ADDI .x10 .x0 0x0#12,
   .ADDI .x11 .x0 0x80#12]

def leafPerm2Setup : List Instr :=
  [.ADDI .x10 .x21 0x0#12,
   .ADDI .x11 .x0 0xc8#12,
   .ADDI .x12 .x21 0x0#12,
   .ADDI .x13 .x0 0x1#12]

def leafCall0Setup : List Instr :=
  [.SD .x21 .x15 0x20#12,
   .SD .x21 .x16 0x28#12,
   .SD .x21 .x17 0x30#12,
   .SD .x21 .x0 0x38#12,
   .ADDI .x10 .x21 0x0#12,
   .ADDI .x11 .x0 0x40#12,
   .ADDI .x12 .x21 0x0#12,
   .ADDI .x13 .x0 0x0#12]

def leafH8Init : List Instr :=
  [.SD .x21 .x0 0x20#12,
   .SD .x21 .x0 0x28#12,
   .SD .x21 .x0 0x30#12,
   .ADDI .x14 .x0 0x20#12,
   .ADDI .x15 .x0 0x28#12]

def leafRedBlock : List Instr :=
  [.LD .x6 .x21 0x18#12,
   .SRLI .x7 .x6 0x23#6,
   .REMU .x7 .x7 .x22,
   .SLLI .x7 .x7 0x23#6,
   .SLLI .x6 .x6 0x1d#6,
   .SRLI .x6 .x6 0x1d#6,
   .OR .x6 .x6 .x7,
   .SD .x21 .x6 0x18#12]

structure HasLeafSubroutine {count : Nat} (packed : Packed count) (subBase : Nat) : Prop where
  hBound : subBase + 66 ≤ count
  hInit : BlockMatches packed subBase leafInitBlock
  hCp1 : BlockMatches packed (subBase + 13) (leafCpBody 0x0#12)
  hCp1Br : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 18, by omega⟩) = some (.base (.BLTU .x10 .x11 0x1fec#13))
  hP1Set : BlockMatches packed (subBase + 19) leafPerm1Setup
  hP1Call : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 24, by omega⟩) = some (.base .ECALL)
  hCp2Init : BlockMatches packed (subBase + 25) leafCp2Init
  hCp2 : BlockMatches packed (subBase + 27) (leafCpBody 0x80#12)
  hCp2Br : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 32, by omega⟩) = some (.base (.BLTU .x10 .x11 0x1fec#13))
  hP2Set : BlockMatches packed (subBase + 33) leafPerm2Setup
  hP2Call : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 37, by omega⟩) = some (.base .ECALL)
  hC0Set : BlockMatches packed (subBase + 38) leafCall0Setup
  hC0Call : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 46, by omega⟩) = some (.base .ECALL)
  hH8Init : BlockMatches packed (subBase + 47) leafH8Init
  hH8Pre : BlockMatches packed (subBase + 52) harden5PreEcallBlock
  hH8Call : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 54, by omega⟩) = some (.base .ECALL)
  hH8Inc : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 55, by omega⟩) = some (.base (.ADDI .x14 .x14 0x1#12))
  hH8Br : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 56, by omega⟩) = some (.base (.BLTU .x14 .x15 0x1ff0#13))
  hRed : BlockMatches packed (subBase + 57) leafRedBlock
  hRet : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 65, by omega⟩) = some (.base (.JALR .x0 .x3 0x0#12))

set_option exponentiation.threshold 2048 in
private theorem ck_lf_init : BlockMatches CommitGolf.Artifact.checkCode 929 leafInitBlock := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem ck_lf_cp1 : BlockMatches CommitGolf.Artifact.checkCode 942 (leafCpBody 0x0#12) := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem ck_lf_cp1br : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨947, by decide⟩) = some (.base (.BLTU .x10 .x11 0x1fec#13)) := rfl
set_option exponentiation.threshold 2048 in
private theorem ck_lf_p1set : BlockMatches CommitGolf.Artifact.checkCode 948 leafPerm1Setup := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem ck_lf_p1call : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨953, by decide⟩) = some (.base .ECALL) := rfl
set_option exponentiation.threshold 2048 in
private theorem ck_lf_cp2init : BlockMatches CommitGolf.Artifact.checkCode 954 leafCp2Init := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem ck_lf_cp2 : BlockMatches CommitGolf.Artifact.checkCode 956 (leafCpBody 0x80#12) := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem ck_lf_cp2br : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨961, by decide⟩) = some (.base (.BLTU .x10 .x11 0x1fec#13)) := rfl
set_option exponentiation.threshold 2048 in
private theorem ck_lf_p2set : BlockMatches CommitGolf.Artifact.checkCode 962 leafPerm2Setup := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem ck_lf_p2call : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨966, by decide⟩) = some (.base .ECALL) := rfl
set_option exponentiation.threshold 2048 in
private theorem ck_lf_c0set : BlockMatches CommitGolf.Artifact.checkCode 967 leafCall0Setup := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem ck_lf_c0call : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨975, by decide⟩) = some (.base .ECALL) := rfl
set_option exponentiation.threshold 2048 in
private theorem ck_lf_h8init : BlockMatches CommitGolf.Artifact.checkCode 976 leafH8Init := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem ck_lf_h8pre : BlockMatches CommitGolf.Artifact.checkCode 981 harden5PreEcallBlock := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem ck_lf_h8call : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨983, by decide⟩) = some (.base .ECALL) := rfl
set_option exponentiation.threshold 2048 in
private theorem ck_lf_h8inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨984, by decide⟩) = some (.base (.ADDI .x14 .x14 0x1#12)) := rfl
set_option exponentiation.threshold 2048 in
private theorem ck_lf_h8br : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨985, by decide⟩) = some (.base (.BLTU .x14 .x15 0x1ff0#13)) := rfl
set_option exponentiation.threshold 2048 in
private theorem ck_lf_red : BlockMatches CommitGolf.Artifact.checkCode 986 leafRedBlock := ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem ck_lf_ret : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨994, by decide⟩) = some (.base (.JALR .x0 .x3 0x0#12)) := rfl

theorem check_has_leaf_subroutine : HasLeafSubroutine CommitGolf.Artifact.checkCode 929 :=
  ⟨by decide, ck_lf_init, ck_lf_cp1, ck_lf_cp1br, ck_lf_p1set, ck_lf_p1call, ck_lf_cp2init, ck_lf_cp2,
   ck_lf_cp2br, ck_lf_p2set, ck_lf_p2call, ck_lf_c0set, ck_lf_c0call, ck_lf_h8init, ck_lf_h8pre,
   ck_lf_h8call, ck_lf_h8inc, ck_lf_h8br, ck_lf_red, ck_lf_ret⟩

attribute [local irreducible] CommitGolf.Artifact.checkCode CommitGolf.Artifact.checkData

/-! ### Postcondition & Local Helpers -/

def LeafHashPost (state s' : MachineState) (d : Digest) : Prop :=
  s'.pc = (state.getReg .x1) &&& ~~~1#64 ∧
  (∀ k < 4, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 d k) ∧
  (∀ addr, (∀ k < 25, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s'.getMem addr = state.getMem addr) ∧
  (∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] →
    s'.getReg r = state.getReg r)

private theorem ls_io_ne {a b : Nat} (ha : a < 1024) (hb : b < 1024) (hne : a ≠ b) :
    BitVec.ofNat 64 (SCRATCH_IO + a) ≠ BitVec.ofNat 64 (SCRATCH_IO + b) := by
  intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, SCRATCH_IO] at this; omega

private theorem ls_se12_0 : signExtend12 0x0#12 = BitVec.ofNat 64 0 := by decide
private theorem ls_se12_1 : signExtend12 0x1#12 = BitVec.ofNat 64 1 := by decide
private theorem ls_se12_16 : signExtend12 0x10#12 = BitVec.ofNat 64 16 := by decide
private theorem ls_se12_24 : signExtend12 0x18#12 = BitVec.ofNat 64 24 := by decide
private theorem ls_se12_32 : signExtend12 0x20#12 = BitVec.ofNat 64 32 := by decide
private theorem ls_se12_40 : signExtend12 0x28#12 = BitVec.ofNat 64 40 := by decide
private theorem ls_se12_48 : signExtend12 0x30#12 = BitVec.ofNat 64 48 := by decide
private theorem ls_se12_56 : signExtend12 0x38#12 = BitVec.ofNat 64 56 := by decide
private theorem ls_se12_64 : signExtend12 0x40#12 = BitVec.ofNat 64 64 := by decide
private theorem ls_getReg_setMem (s : MachineState) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := rfl
private theorem ls_getMem_setPC (s : MachineState) (p a : Word) :
    (s.setPC p).getMem a = s.getMem a := rfl
private theorem ls_se12_8 : signExtend12 0x8#12 = BitVec.ofNat 64 8 := by decide
private theorem ls_se12_72 : signExtend12 0x48#12 = BitVec.ofNat 64 72 := by decide
private theorem ls_se12_128 : signExtend12 0x80#12 = BitVec.ofNat 64 128 := by decide
private theorem ls_se13_neg (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ 2048) :
    signExtend13 (BitVec.ofNat 13 (8192 - k)) = BitVec.ofNat 64 (2 ^ 64 - k) := by
  apply BitVec.eq_of_toInt_eq; unfold signExtend13
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8192 - k < 2 ^ 13),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64),
    show ¬ (2 * (8192 - k) < 2 ^ 13) by omega, show ¬ (2 * (2 ^ 64 - k) < 2 ^ 64) by omega, ↓reduceIte]
  omega
private theorem ls_se13_neg20 : signExtend13 0x1fec#13 = BitVec.ofNat 64 (2 ^ 64 - 20) := ls_se13_neg 20 (by decide) (by decide)
private theorem ls_se13_neg16 : signExtend13 0x1ff0#13 = BitVec.ofNat 64 (2 ^ 64 - 16) := ls_se13_neg 16 (by decide) (by decide)
private theorem ls_bd_le {subBase k : Nat} (h : 0x1000 + 4 * (subBase + 66) < 2 ^ 64) (hk : k ≤ 66) :
    0x1000 + 4 * (subBase + k) < 2 ^ 64 := by omega
private theorem ls_cnt_lt {subBase count k : Nat} (h : subBase + 66 ≤ count) (hk : k < 66) :
    subBase + k < count := by omega

private theorem ls_bltu_reg (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BLTU r1 r2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split_ifs <;> rfl

private theorem ls_bltu_mem (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BLTU r1 r2 imm)).getMem a = s.getMem a := by
  dsimp only [execInstrBr]; split_ifs <;> rfl

private theorem ls_io_rg200 : SCRATCH_IO + 200 ≤ MEMORY_BYTES := by unfold SCRATCH_IO MEMORY_BYTES; omega
private theorem ls_reg_not_mem_sub (l1 l2 : List Reg) (hsub : l1.all (· ∈ l2) = true) (r : Reg) (hr : r ∉ l2) : r ∉ l1 :=
  fun h => hr (by simpa using List.all_eq_true.mp hsub r h)

/-! ### Reusable 16-Dword Copy Loop (`ck_lh_cp1` & `ck_lh_cp2`, `96` steps, `96` cycles) -/

private theorem leaf_cp_step {count : Nat} (packed : Packed count) (data : List Byte)
    (cpBase : Nat) (hBound : cpBase + 6 ≤ count) (hbd64 : 0x1000 + 4 * (cpBase + 6) < 2 ^ 64)
    (srcOff : Nat) (hOff : srcOff = 0 ∨ srcOff = 128)
    (hBody : BlockMatches packed cpBase (leafCpBody (BitVec.ofNat 12 srcOff)))
    (hBr : decodeInstruction (packedGetDiv 32 packed ⟨cpBase + 5, by omega⟩) = some (.base (.BLTU .x10 .x11 0x1fec#13)))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (m : Nat) (hm : m < 16)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * cpBase))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (8 * m))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 128) :
    let s1 := execInstrBr ((leafCpBody (BitVec.ofNat 12 srcOff)).foldl execInstrBr s) (.BLTU .x10 .x11 0x1fec#13)
    s1.pc = BitVec.ofNat 64 (0x1000 + 4 * (if m + 1 < 16 then cpBase else cpBase + 6)) ∧
    s1.getReg .x10 = BitVec.ofNat 64 (8 * (m + 1)) ∧
    (∀ r, r ∉ [.x6, .x7, .x10] → s1.getReg r = s.getReg r) ∧
    s1.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + m))) =
      s.getMem (BitVec.ofNat 64 (entryPtr + srcOff + 8 * m)) ∧
    (∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + m)) → s1.getMem a = s.getMem a) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (6 + fuel) s allowCoins =
        (execute ⟨decode 32 packed, data⟩ fuel s1 allowCoins >>= fun res => pure (res.charge 6 0)) := by
  have hseOff : signExtend12 (BitVec.ofNat 12 srcOff) = BitVec.ofNat 64 srcOff := by
    rcases hOff with rfl | rfl <;> decide
  set blk := leafCpBody (BitVec.ofNat 12 srcOff)
  set sB := blk.foldl execInstrBr s
  have hval : ∀ (i : Nat) (hi : i < blk.length),
      memoryArgumentsValid ((blk.take i).foldl execInstrBr s) blk[i] = true := by
    intro i hi
    simp only [blk, leafCpBody, List.length_cons, List.length_nil] at hi
    interval_cases i
    · rfl
    · simp only [List.take, List.foldl_cons, List.foldl_nil, blk, leafCpBody, List.getElem_cons_succ,
        List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC,
        ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx8, hx10, hseOff, ← BitVec.ofNat_add]
      exact accessValid_8_of_aligned (entryPtr + 8 * m + srcOff) (by rcases hOff with rfl | rfl <;> omega) (by rcases hOff with rfl | rfl <;> omega)
    · rfl
    · simp only [List.take, List.foldl_cons, List.foldl_nil, blk, leafCpBody, List.getElem_cons_succ,
        List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC,
        ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21, hx10, ls_se12_72, ← BitVec.ofNat_add]
      exact accessValid_8_of_aligned (SCRATCH_IO + 8 * m + 72) (by unfold SCRATCH_IO; omega)
        (by unfold SCRATCH_IO MEMORY_BYTES; omega)
    · rfl
  have hsB_pc : sB.pc = BitVec.ofNat 64 (0x1000 + 4 * (cpBase + 5)) := by
    rw [pc_foldl_linear blk s (by rcases hOff with rfl | rfl <;> decide), hpc, ← BitVec.ofNat_add]; congr 1
  have hsB_reg : ∀ r, r ∉ [Reg.x6, .x7, .x10] → sB.getReg r = s.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved blk s r (reg_not_in_block blk [.x6, .x7, .x10] (by rcases hOff with rfl | rfl <;> decide) r hr)
  have hsB_x10 : sB.getReg .x10 = BitVec.ofNat 64 (8 * (m + 1)) := by
    simp only [sB, blk, leafCpBody, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx10, ls_se12_8, ← BitVec.ofNat_add]; congr 1
  have hsB_x11 : sB.getReg .x11 = BitVec.ofNat 64 128 := (hsB_reg .x11 (by decide)).trans hx11
  have hsB_mem_eq : sB.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + m))) =
      s.getMem (BitVec.ofNat 64 (entryPtr + srcOff + 8 * m)) := by
    simp only [sB, blk, leafCpBody, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx8, hx10, hx21, hseOff, ls_se12_72,
      ← BitVec.ofNat_add]
    rw [show SCRATCH_IO + 8 * m + 72 = SCRATCH_IO + 8 * (9 + m) by omega, MachineState.getMem_setMem_eq,
        show entryPtr + 8 * m + srcOff = entryPtr + srcOff + 8 * m by omega]
  have hsB_mem_out : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + m)) → sB.getMem a = s.getMem a := fun a ha => by
    simp only [sB, blk, leafCpBody, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21, hx10, ls_se12_72, ← BitVec.ofNat_add]
    rw [show SCRATCH_IO + 8 * m + 72 = SCRATCH_IO + 8 * (9 + m) by omega]
    exact MachineState.getMem_setMem_ne ha
  have hult : BitVec.ult (sB.getReg .x10) (sB.getReg .x11) = decide (m + 1 < 16) := by
    rw [hsB_x10, hsB_x11]
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * (m + 1) < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 128 < 2 ^ 64)]
    by_cases hlt : m + 1 < 16 <;> simp [hlt, show (8 * (m + 1) < 128) ↔ (m + 1 < 16) by omega]
  refine ⟨?_, (ls_bltu_reg sB _ _ _ .x10).trans hsB_x10, fun r hr => (ls_bltu_reg sB _ _ _ r).trans (hsB_reg r hr),
    (ls_bltu_mem sB _ _ _ _).trans hsB_mem_eq, fun a ha => (ls_bltu_mem sB _ _ _ a).trans (hsB_mem_out a ha), ?_⟩
  · change (execInstrBr sB (.BLTU .x10 .x11 0x1fec#13)).pc = _
    simp only [execInstrBr, hult, hsB_pc, ls_se13_neg20, pc_add_4]
    by_cases hlt : m + 1 < 16
    · simp only [hlt, decide_true, ↓reduceIte, setPC_pc, ← BitVec.ofNat_add]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
      have hw : 0x1000 + 4 * (cpBase + 5) + (2 ^ 64 - 20) = 2 ^ 64 + (0x1000 + 4 * cpBase) := by omega
      rw [hw, Nat.add_mod_left]
    · simp only [hlt, decide_false, ↓reduceIte, setPC_pc]; congr 1
  · intro fuel allowCoins
    have h6 : 6 + fuel = blk.length + (fuel + 1) := by change 6 + fuel = 5 + (fuel + 1); omega
    rw [h6, execute_linear_block packed data cpBase blk hBody (by rcases hOff with rfl | rfl <;> decide) (by omega) s hpc hval,
        execute_single_base packed data (cpBase + 5) (.BLTU .x10 .x11 0x1fec#13) (by omega) hBr (by simp)
          (by omega) sB hsB_pc rfl]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro res
    have hcy : blockCycles blk = 5 := by rcases hOff with rfl | rfl <;> rfl
    simp only [charge_charge, hcy, instructionCycles]

private theorem leaf_cp_loop {count : Nat} (packed : Packed count) (data : List Byte)
    (cpBase : Nat) (hBound : cpBase + 6 ≤ count) (hbd64 : 0x1000 + 4 * (cpBase + 6) < 2 ^ 64)
    (srcOff : Nat) (hOff : srcOff = 0 ∨ srcOff = 128)
    (hBody : BlockMatches packed cpBase (leafCpBody (BitVec.ofNat 12 srcOff)))
    (hBr : decodeInstruction (packedGetDiv 32 packed ⟨cpBase + 5, by omega⟩) = some (.base (.BLTU .x10 .x11 0x1fec#13)))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ w < 32, ∀ k < 25, BitVec.ofNat 64 (entryPtr + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * cpBase))
    (entry : Entry) (hE_w : ∀ w < 32, s.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 0)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 128) :
    ∃ s', s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (cpBase + 6)) ∧
      (∀ r, r ∉ [.x6, .x7, .x10] → s'.getReg r = s.getReg r) ∧
      (∀ j < 16, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + j))) = wordOfEntry entry (srcOff / 8 + j)) ∧
      (∀ a, (∀ j < 16, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + j))) → s'.getMem a = s.getMem a) ∧
      ∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (96 + fuel) s allowCoins =
          (execute ⟨decode 32 packed, data⟩ fuel s' allowCoins >>= fun res => pure (res.charge 96 0)) := by
  have hstep := fun m hm => leaf_cp_step packed data cpBase hBound hbd64 srcOff hOff hBody hBr entryPtr hE_al hE_rg m hm
  clear hBody hBr
  have hgo : ∀ rem m, m < 16 → m + rem = 16 → ∀ st,
      st.pc = BitVec.ofNat 64 (0x1000 + 4 * cpBase) →
      st.getReg .x8 = BitVec.ofNat 64 entryPtr →
      st.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO →
      st.getReg .x10 = BitVec.ofNat 64 (8 * m) →
      st.getReg .x11 = BitVec.ofNat 64 128 →
      (∀ j < m, st.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + j))) = wordOfEntry entry (srcOff / 8 + j)) →
      (∀ a, (∀ j < m, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + j))) → st.getMem a = s.getMem a) →
      (∀ r, r ∉ [.x6, .x7, .x10] → st.getReg r = s.getReg r) →
      ∃ st', st'.pc = BitVec.ofNat 64 (0x1000 + 4 * (cpBase + 6)) ∧
        (∀ r, r ∉ [.x6, .x7, .x10] → st'.getReg r = s.getReg r) ∧
        (∀ j < 16, st'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + j))) = wordOfEntry entry (srcOff / 8 + j)) ∧
        (∀ a, (∀ j < 16, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + j))) → st'.getMem a = s.getMem a) ∧
        ∀ fuel allowCoins,
          execute ⟨decode 32 packed, data⟩ (6 * rem + fuel) st allowCoins =
            (execute ⟨decode 32 packed, data⟩ fuel st' allowCoins >>= fun res => pure (res.charge (6 * rem) 0)) := by
    intro rem
    induction rem with
    | zero => intro m hmlt hm; omega
    | succ r ih =>
      intro m hmlt hm st hst_pc hst_8 hst_21 hst_10 hst_11 hdone hframe hreg
      obtain ⟨pc1, x10_1, reg1, mem1, out1, ex1⟩ :=
        hstep m (by omega) st hst_pc hst_8 hst_21 hst_10 hst_11
      set st1 := execInstrBr ((leafCpBody (BitVec.ofNat 12 srcOff)).foldl execInstrBr st) (.BLTU .x10 .x11 0x1fec#13)
      have hsrc_eq : st.getMem (BitVec.ofNat 64 (entryPtr + srcOff + 8 * m)) = wordOfEntry entry (srcOff / 8 + m) := by
        have haddr : entryPtr + srcOff + 8 * m = entryPtr + 8 * (srcOff / 8 + m) := by rcases hOff with rfl | rfl <;> omega
        rw [haddr, hframe _ (fun j hj => hE_disj (srcOff / 8 + m) (by rcases hOff with rfl | rfl <;> omega) (9 + j) (by omega))]
        exact hE_w (srcOff / 8 + m) (by rcases hOff with rfl | rfl <;> omega)
      have hdone1 : ∀ j < m + 1, st1.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + j))) = wordOfEntry entry (srcOff / 8 + j) := by
        intro j hj
        by_cases hjm : j = m
        · subst hjm; exact mem1.trans hsrc_eq
        · exact (out1 _ (ls_io_ne (by omega) (by omega) (by omega))).trans (hdone j (by omega))
      have hframe1 : ∀ a, (∀ j < m + 1, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * (9 + j))) → st1.getMem a = s.getMem a :=
        fun a ha => (out1 a (ha m (by omega))).trans (hframe a (fun j hj => ha j (by omega)))
      have hreg1 : ∀ r, r ∉ [Reg.x6, .x7, .x10] → st1.getReg r = s.getReg r :=
        fun r hr => (reg1 r hr).trans (hreg r hr)
      cases r with
      | zero =>
        simp only [show ¬ (m + 1 < 16) by omega, ↓reduceIte] at pc1
        exact ⟨st1, pc1, hreg1, fun j hj => hdone1 j (by omega), fun a ha => hframe1 a (fun j hj => ha j (by omega)), ex1⟩
      | succ r' =>
        simp only [show m + 1 < 16 by omega, ↓reduceIte] at pc1
        obtain ⟨st2, pc2, reg2, done2, frame2, ex2⟩ := ih (m + 1) (by omega) (by omega) st1 pc1
          ((reg1 .x8 (by decide)).trans hst_8) ((reg1 .x21 (by decide)).trans hst_21) x10_1
          ((reg1 .x11 (by decide)).trans hst_11) hdone1 hframe1 hreg1
        refine ⟨st2, pc2, reg2, done2, frame2, fun fuel allowCoins => ?_⟩
        rw [show 6 * (r' + 1 + 1) + fuel = 6 + (6 * (r' + 1) + fuel) by omega, ex1, ex2]
        simp only [bind_assoc, pure_bind]
        apply bind_congr; intro res; simp only [charge_charge]; rw [show 6 * (r' + 1) + 6 = 6 * (r' + 1 + 1) by omega]
  exact hgo 16 0 (by decide) rfl s hpc hx8 hx21 hx10 hx11 (fun j hj => by omega) (fun a _ => rfl) (fun r _ => rfl)

/-! ### Reusable 8-Round Hardening Loop (`ck_lh_hloop`, `40` steps, `96` cycles, `8` calls) -/

private theorem leaf_h8_step {count : Nat} (packed : Packed count) (data : List Byte)
    (loopBase : Nat) (hBound : loopBase + 5 ≤ count) (hbd64 : 0x1000 + 4 * (loopBase + 5) < 2 ^ 64)
    (hPre : BlockMatches packed loopBase harden5PreEcallBlock)
    (hCall : decodeInstruction (packedGetDiv 32 packed ⟨loopBase + 2, by omega⟩) = some (.base .ECALL))
    (hInc : decodeInstruction (packedGetDiv 32 packed ⟨loopBase + 3, by omega⟩) = some (.base (.ADDI .x14 .x14 0x1#12)))
    (hBr : decodeInstruction (packedGetDiv 32 packed ⟨loopBase + 4, by omega⟩) = some (.base (.BLTU .x14 .x15 0x1ff0#13)))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * loopBase))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (habi : CompressionABI s)
    (tag : Nat) (htag : tag < 0x28)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 tag)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 0x28)
    (y : Digest) (hy : ∀ j < 4, s.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y j)
    (hZero : ∀ j ∈ [4, 5, 6], s.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) :
    ∃ stepFn : Digest → MachineState,
      (∀ d,
        (stepFn d).pc = BitVec.ofNat 64 (0x1000 + 4 * (if tag + 1 < 0x28 then loopBase else loopBase + 5)) ∧
        (stepFn d).getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
        CompressionABI (stepFn d) ∧
        (stepFn d).getReg .x14 = BitVec.ofNat 64 (tag + 1) ∧
        (stepFn d).getReg .x15 = BitVec.ofNat 64 0x28 ∧
        (∀ r, r ∉ [.x6, .x14] → (stepFn d).getReg r = s.getReg r) ∧
        (∀ j < 4, (stepFn d).getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d j) ∧
        (∀ j ∈ [4, 5, 6], (stepFn d).getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) ∧
        (∀ a, (∀ j < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → (stepFn d).getMem a = s.getMem a)) ∧
      ∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (5 + fuel) s allowCoins =
          (do let d ← compQ (hardenInput y (BitVec.ofNat 8 tag))
              let res ← execute ⟨decode 32 packed, data⟩ fuel (stepFn d) allowCoins
              return res.charge 12 1) := by
  let sPre := harden5PreEcallBlock.foldl execInstrBr s
  have hPre_val : ∀ (i : Nat) (hi : i < harden5PreEcallBlock.length),
      memoryArgumentsValid ((harden5PreEcallBlock.take i).foldl execInstrBr s) harden5PreEcallBlock[i] = true := by
    intro i hi
    simp only [harden5PreEcallBlock, List.length_cons, List.length_nil] at hi
    interval_cases i
    · rfl
    · simp only [List.take, List.foldl_cons, List.foldl_nil, harden5PreEcallBlock, List.getElem_cons_succ,
        List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC,
        ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21, ls_se12_56, ← BitVec.ofNat_add]
      exact accessValid_8_of_aligned (SCRATCH_IO + 56) (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)
  have hsPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * (loopBase + 2)) := by
    rw [pc_foldl_linear _ _ (by decide), hpc, ← BitVec.ofNat_add]; congr 1
  have hsPre_reg : ∀ r, r ≠ .x6 → sPre.getReg r = s.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved harden5PreEcallBlock s r
      (reg_not_in_block harden5PreEcallBlock [.x6] (by decide) r (by simpa using hr))
  have hsPre_out : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → sPre.getMem a = s.getMem a := fun a ha => by
    simp only [sPre, harden5PreEcallBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      setPC_getMem, MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21, ls_se12_56, ← BitVec.ofNat_add]
    exact MachineState.getMem_setMem_ne ha
  have hsPre_56 : sPre.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) = BitVec.ofNat 64 tag <<< 56 := by
    simp only [sPre, harden5PreEcallBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      setPC_getMem, MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21, ls_se12_56, ← BitVec.ofNat_add]
    rw [MachineState.getMem_setMem_eq, hx14]; rfl
  have hsPre_in : readBuffer sPre SCRATCH_IO 64 = hardenInput y (BitVec.ofNat 8 tag) := by
    rw [readBuffer_64_eq_ofWords8 sPre SCRATCH_IO scratch_io_al]
    have hne : ∀ k < 7, BitVec.ofNat 64 (SCRATCH_IO + 8 * k) ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) :=
      fun k hk => ls_io_ne (by omega) (by omega) (by omega)
    have hm0 := (hsPre_out _ (hne 0 (by decide))).trans (hy 0 (by decide))
    have hm1 := (hsPre_out _ (hne 1 (by decide))).trans (hy 1 (by decide))
    have hm2 := (hsPre_out _ (hne 2 (by decide))).trans (hy 2 (by decide))
    have hm3 := (hsPre_out _ (hne 3 (by decide))).trans (hy 3 (by decide))
    have hm4 := (hsPre_out _ (hne 4 (by decide))).trans (hZero 4 (by decide))
    have hm5 := (hsPre_out _ (hne 5 (by decide))).trans (hZero 5 (by decide))
    have hm6 := (hsPre_out _ (hne 6 (by decide))).trans (hZero 6 (by decide))
    simp only [Nat.mul_zero, Nat.add_zero] at hm0
    rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hsPre_56]
    unfold ofWords8; rw [ofWords4_wordOf256]
    exact hardenInput_ofWords4 y tag (by omega)
  let stepFn : Digest → MachineState := fun d =>
    let sE := writeBits sPre (BitVec.ofNat 64 SCRATCH_IO) d
    execInstrBr (execInstrBr sE (.ADDI .x14 .x14 0x1#12)) (.BLTU .x14 .x15 0x1ff0#13)
  have hpost_aux : ∀ (sE : MachineState) (d : Digest),
      sE.pc = BitVec.ofNat 64 (0x1000 + 4 * (loopBase + 3)) →
      (∀ r, r ≠ .x6 → sE.getReg r = s.getReg r) →
      (∀ j < 4, sE.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d j) →
      (∀ j ∈ [4, 5, 6], sE.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) →
      (∀ a, (∀ j < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → sE.getMem a = s.getMem a) →
      let sB := execInstrBr (execInstrBr sE (.ADDI .x14 .x14 0x1#12)) (.BLTU .x14 .x15 0x1ff0#13)
      sB.pc = BitVec.ofNat 64 (0x1000 + 4 * (if tag + 1 < 0x28 then loopBase else loopBase + 5)) ∧
      sB.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ CompressionABI sB ∧
      sB.getReg .x14 = BitVec.ofNat 64 (tag + 1) ∧ sB.getReg .x15 = BitVec.ofNat 64 0x28 ∧
      (∀ r, r ∉ [.x6, .x14] → sB.getReg r = s.getReg r) ∧
      (∀ j < 4, sB.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d j) ∧
      (∀ j ∈ [4, 5, 6], sB.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) ∧
      (∀ a, (∀ j < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → sB.getMem a = s.getMem a) := by
    intro sE d hEpc hEreg hElo hEhi hEout sB
    let sI := execInstrBr sE (.ADDI .x14 .x14 0x1#12)
    have hsI_pc : sI.pc = BitVec.ofNat 64 (0x1000 + 4 * (loopBase + 4)) := by
      simp only [sI, execInstrBr, setPC_pc, hEpc, pc_add_4]; congr 1
    have hsI_14 : sI.getReg .x14 = BitVec.ofNat 64 (tag + 1) := by
      simp only [sI, execInstrBr, MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, ↓reduceIte,
        hEreg .x14 (by decide), hx14, ls_se12_1, ← BitVec.ofNat_add]; rfl
    have hsI_15 : sI.getReg .x15 = BitVec.ofNat 64 0x28 := by
      simp only [sI, execInstrBr, MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, reduceCtorEq,
        ↓reduceIte, hEreg .x15 (by decide), hx15]
    have hsB_mem : ∀ a, sB.getMem a = sE.getMem a := fun a =>
      (ls_bltu_mem sI .x14 .x15 _ a).trans (by simp only [sI, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg])
    have hbltu : BitVec.ult (sI.getReg .x14) (sI.getReg .x15) = decide (tag + 1 < 0x28) := by
      rw [hsI_14, hsI_15]
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tag + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 0x28 < 2 ^ 64)]
    have hreg_out : ∀ r, r ∉ [Reg.x6, .x14] → sB.getReg r = s.getReg r := fun r hr => by
      have h6 : r ≠ .x6 := fun h => hr (by simp [h])
      have h14 : r ≠ .x14 := fun h => hr (by simp [h])
      rw [ls_bltu_reg]; simp only [sI, execInstrBr, MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, h14, ↓reduceIte, hEreg r h6]
    refine ⟨?_, (hreg_out .x21 (by decide)).trans hx21,
      habi.transfer (fun r hr => hreg_out r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)),
      (ls_bltu_reg sI _ _ _ .x14).trans hsI_14, (ls_bltu_reg sI _ _ _ .x15).trans hsI_15, hreg_out,
      fun j hj => (hsB_mem _).trans (hElo j hj), fun j hj => (hsB_mem _).trans (hEhi j hj),
      fun a ha => (hsB_mem a).trans (hEout a ha)⟩
    change (execInstrBr sI (.BLTU .x14 .x15 0x1ff0#13)).pc = _
    simp only [execInstrBr, hbltu, hsI_pc, ls_se13_neg16, pc_add_4]
    by_cases hlt : tag + 1 < 0x28
    · simp only [hlt, decide_true, ↓reduceIte, setPC_pc, ← BitVec.ofNat_add]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
      have hw : 0x1000 + 4 * (loopBase + 4) + (2 ^ 64 - 16) = 2 ^ 64 + (0x1000 + 4 * loopBase) := by omega
      rw [hw, Nat.add_mod_left]
    · simp only [hlt, decide_false, ↓reduceIte, setPC_pc]; congr 1
  refine ⟨stepFn, fun d => ?_, fun fuel allowCoins => ?_⟩
  · have hw := writeBits_256_getMem sPre SCRATCH_IO scratch_io_al (by unfold SCRATCH_IO; omega) d
    exact hpost_aux (writeBits sPre (BitVec.ofNat 64 SCRATCH_IO) d) d
      (by rw [writeBits_pc, hsPre_pc, pc_add_4]; congr 1)
      (fun r hr => (writeBits_register sPre _ d r).trans (hsPre_reg r hr))
      hw.1
      (fun j hj => by
        have hj_rng : j = 4 ∨ j = 5 ∨ j = 6 := by simpa using hj
        rw [hw.2 _ (fun k hk => ls_io_ne (by omega) (by omega) (by omega))]
        exact (hsPre_out _ (ls_io_ne (by omega) (by omega) (by omega))).trans (hZero j hj))
      (fun a ha => (hw.2 a (fun k hk => ha k (by omega))).trans (hsPre_out a (ha 7 (by decide))))
  · rw [show 5 + fuel = harden5PreEcallBlock.length + (3 + fuel) by change 5 + fuel = 2 + (3 + fuel); omega,
        execute_linear_block packed data loopBase harden5PreEcallBlock hPre (by decide) (by simp [harden5PreEcallBlock]; omega) s hpc hPre_val]
    have habiPre : CompressionABI sPre := habi.transfer (fun r hr => hsPre_reg r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide))
    rw [show 3 + fuel = (2 + fuel) + 1 by omega,
        execute_compress_ecall_packed packed data (loopBase + 2) (by omega) hCall (by omega) sPre hsPre_pc
          habiPre.1 habiPre.2.2.2.2 habiPre.2.2.1
          (by rw [habiPre.2.1, scratch_io_toNat]; exact scratch_io_al)
          (by rw [habiPre.2.2.2.1, scratch_io_toNat]; exact scratch_io_al)
          (by rw [habiPre.2.1, scratch_io_toNat]; exact scratch_io_rg64)
          (by rw [habiPre.2.2.2.1, scratch_io_toNat]; exact scratch_io_rg32) (2 + fuel) allowCoins,
        habiPre.2.1, scratch_io_toNat, habiPre.2.2.2.1, hsPre_in]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro d
    set sE := writeBits sPre (BitVec.ofNat 64 SCRATCH_IO) d
    have hsE_pc : sE.pc = BitVec.ofNat 64 (0x1000 + 4 * (loopBase + 3)) := by
      rw [writeBits_pc, hsPre_pc, pc_add_4]; congr 1
    rw [show 2 + fuel = (1 + fuel) + 1 by omega,
        execute_single_base packed data (loopBase + 3) (.ADDI .x14 .x14 0x1#12) (by omega) hInc (by simp)
          (by omega) sE hsE_pc rfl]
    set sI := execInstrBr sE (.ADDI .x14 .x14 0x1#12)
    have hsI_pc : sI.pc = BitVec.ofNat 64 (0x1000 + 4 * (loopBase + 4)) := by
      simp only [sI, execInstrBr, setPC_pc, hsE_pc, pc_add_4]; congr 1
    simp only [bind_assoc, pure_bind]
    rw [show 1 + fuel = fuel + 1 by omega,
        execute_single_base packed data (loopBase + 4) (.BLTU .x14 .x15 0x1ff0#13) (by omega) hBr (by simp)
          (by omega) sI hsI_pc rfl]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro res
    have hcy : blockCycles harden5PreEcallBlock = 2 := rfl
    simp only [charge_charge, hcy, instructionCycles]

/-! ### Complete Specification of `ck_sub_leaf_hash` (`281` steps, `361` cycles, `11` calls) -/

private theorem leaf_red_ret_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 66) < 2 ^ 64)
    (state s8 : MachineState) (y8 : Digest)
    (hpc : s8.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 57)))
    (hx3 : s8.getReg .x3 = state.getReg .x1)
    (hx21 : s8.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : s8.getReg .x22 = 21#64)
    (hreg : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] →
      s8.getReg r = state.getReg r)
    (hmem : ∀ k < 4, s8.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 y8 k)
    (hout : ∀ a, (∀ k < 25, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s8.getMem a = state.getMem a) :
    ∃ s', LeafHashPost state s' (reduce21 y8) ∧
      ∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (9 + fuel) s8 allowCoins =
          (execute ⟨decode 32 packed, data⟩ fuel s' allowCoins >>= fun res => pure (res.charge 12 0)) := by
  have hcnt_65 : subBase + 65 < count := ls_cnt_lt hsub.hBound (by decide)
  have hRed : BlockMatches packed (subBase + 57) leafRedBlock := hsub.hRed
  have hRet : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 65, hcnt_65⟩) = some (.base (.JALR .x0 .x3 0x0#12)) := hsub.hRet
  have hbd_65 : 0x1000 + 4 * (subBase + 65) < 2 ^ 64 := ls_bd_le hbound (by decide)
  have hbd_red : 0x1000 + 4 * (subBase + 57 + leafRedBlock.length) < 2 ^ 64 := by
    simpa only [leafRedBlock, List.length_cons, List.length_nil, Nat.add_assoc] using hbd_65
  clear hsub
  set sR := leafRedBlock.foldl execInstrBr s8
  have hval : ∀ (i : Nat) (hi : i < leafRedBlock.length),
      memoryArgumentsValid ((leafRedBlock.take i).foldl execInstrBr s8) leafRedBlock[i] = true := by
    intro i hi
    simp only [leafRedBlock, List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp only [List.take, List.foldl_nil, leafRedBlock, List.getElem_cons_zero, memoryArgumentsValid,
        memAccess, hx21, ls_se12_24, ← BitVec.ofNat_add]
      exact accessValid_8_of_aligned (SCRATCH_IO + 24) (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [List.take, List.foldl_cons, List.foldl_nil, leafRedBlock, List.getElem_cons_succ,
        List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC,
        ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21, ls_se12_24, ← BitVec.ofNat_add]
      exact accessValid_8_of_aligned (SCRATCH_IO + 24) (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)
  have hsR_pc : sR.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 65)) := by
    rw [pc_foldl_linear leafRedBlock s8 (by decide), hpc, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by simp [leafRedBlock]; omega)
  have hsR_reg : ∀ r, r ∉ [Reg.x6, .x7] → sR.getReg r = s8.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved leafRedBlock s8 r (reg_not_in_block leafRedBlock [.x6, .x7] (by decide) r hr)
  have hsR_mem_24 : sR.getMem (BitVec.ofNat 64 (SCRATCH_IO + 24)) = wordOf256 (reduce21 y8) 3 := by
    have hred := (reduce21_wordOf256 y8).2.2.2
    have h24 : s8.getMem (BitVec.ofNat 64 (SCRATCH_IO + 24)) = wordOf256 y8 3 := hmem 3 (by decide)
    have hsh35 : (0x23#6).toNat = 35 := rfl
    have hsh29 : (0x1d#6).toNat = 29 := rfl
    simp only [sR, leafRedBlock, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21, hx22, ls_se12_24,
      ← BitVec.ofNat_add, MachineState.getMem_setMem_eq, h24, hsh35, hsh29]
    rw [← hred]
  have hsR_mem_out : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 24) → sR.getMem a = s8.getMem a := fun a ha => by
    simp only [sR, leafRedBlock, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21, ls_se12_24, ← BitVec.ofNat_add]
    exact MachineState.getMem_setMem_ne ha
  set sRet := execInstrBr sR (.JALR .x0 .x3 0x0#12)
  refine ⟨sRet, ?_, fun fuel allowCoins => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [sRet, execInstrBr, setPC_pc, setReg_pc, hsR_reg .x3 (by decide), hx3, ls_se12_0, BitVec.add_zero]
    · intro k hk
      have hred := reduce21_wordOf256 y8
      have hsRet_m : sRet.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = sR.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) := by
        simp only [sRet, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      rw [hsRet_m]
      interval_cases k
      · rw [hsR_mem_out _ (ls_io_ne (by omega) (by omega) (by omega)), hmem 0 (by decide), hred.1]
      · rw [hsR_mem_out _ (ls_io_ne (by omega) (by omega) (by omega)), hmem 1 (by decide), hred.2.1]
      · rw [hsR_mem_out _ (ls_io_ne (by omega) (by omega) (by omega)), hmem 2 (by decide), hred.2.2.1]
      · exact hsR_mem_24
    · intro a ha
      have hsRet_m : sRet.getMem a = sR.getMem a := by simp only [sRet, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      rw [hsRet_m, hsR_mem_out a (ha 3 (by decide))]; exact hout a ha
    · intro r hr
      have hjalr_reg : ∀ (st : MachineState) (reg : Reg),
          (execInstrBr st (.JALR .x0 .x3 0x0#12)).getReg reg = st.getReg reg := fun st reg => by
        dsimp only [execInstrBr]; rw [MachineState.getReg_setPC, getReg_setReg_if]
        split_ifs with h1 h2
        · subst h1; exact (getReg_x0 st).symm
        · exact False.elim (h2 rfl)
        · rfl
      have hsRet_r : sRet.getReg r = sR.getReg r := hjalr_reg sR r
      have hn67 : r ∉ [Reg.x6, .x7] := ls_reg_not_mem_sub _ _ (by decide) r hr
      exact hsRet_r.trans ((hsR_reg r hn67).trans (hreg r hr))
  · rw [show 9 + fuel = leafRedBlock.length + (fuel + 1) by change 9 + fuel = 8 + (fuel + 1); omega,
        execute_linear_block packed data (subBase + 57) leafRedBlock hRed (by decide) hbd_red s8 hpc hval,
        execute_single_base packed data (subBase + 65) (.JALR .x0 .x3 0x0#12) hcnt_65
          hRet (by simp) hbd_65 sR hsR_pc rfl]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro res
    have hcy : blockCycles leafRedBlock = 11 := rfl
    simp only [charge_charge, hcy, instructionCycles]

/-- Helper: folding 8 zero-stores `SD .x21 .x0 (8*k)` over `SCRATCH_IO`. -/
private theorem ls_zero8_fold (s : MachineState) (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO) :
    let bZ : List Instr := ([0, 8, 16, 24, 32, 40, 48, 56].map fun k => Instr.SD .x21 .x0 (BitVec.ofNat 12 k))
    let sZ := bZ.foldl execInstrBr s
    (∀ r, sZ.getReg r = s.getReg r) ∧
    (∀ j < 8, sZ.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) ∧
    (∀ a, (∀ j < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → sZ.getMem a = s.getMem a) := by
  have hstep : ∀ (offs : List Nat) (st : MachineState),
      st.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO → (∀ o ∈ offs, o < 64) →
      (∀ r, ((offs.map fun k => Instr.SD .x21 .x0 (BitVec.ofNat 12 k)).foldl execInstrBr st).getReg r = st.getReg r) ∧
      (∀ o ∈ offs, ((offs.map fun k => Instr.SD .x21 .x0 (BitVec.ofNat 12 k)).foldl execInstrBr st).getMem (BitVec.ofNat 64 (SCRATCH_IO + o)) = 0#64) ∧
      (∀ a, (∀ o ∈ offs, a ≠ BitVec.ofNat 64 (SCRATCH_IO + o)) →
        ((offs.map fun k => Instr.SD .x21 .x0 (BitVec.ofNat 12 k)).foldl execInstrBr st).getMem a = st.getMem a) := by
    intro offs
    induction offs with
    | nil => intro st _ _; exact ⟨fun _ => rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
    | cons o rest ih =>
      intro st h21 hlt
      simp only [List.map_cons, List.foldl_cons]
      have ho : o < 64 := hlt o (by simp)
      have hse : signExtend12 (BitVec.ofNat 12 o) = BitVec.ofNat 64 o := by
        rw [signExtend12_of_lt_2048 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      let st1 := execInstrBr st (.SD .x21 .x0 (BitVec.ofNat 12 o))
      have h1_reg : ∀ r, st1.getReg r = st.getReg r := fun r => by
        simp only [st1, execInstrBr, MachineState.getReg_setPC, ls_getReg_setMem]
      have h1_eq : st1.getMem (BitVec.ofNat 64 (SCRATCH_IO + o)) = 0#64 := by
        simp only [st1, execInstrBr, MachineState.getMem_setPC, getReg_x0, h21, hse, ← BitVec.ofNat_add,
          MachineState.getMem_setMem_eq]
      have h1_ne : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + o) → st1.getMem a = st.getMem a := fun a ha => by
        simp only [st1, execInstrBr, MachineState.getMem_setPC, h21, hse, ← BitVec.ofNat_add]
        exact MachineState.getMem_setMem_ne ha
      obtain ⟨ih_r, ih_m, ih_o⟩ := ih st1 ((h1_reg .x21).trans h21) (fun k hk => hlt k (by simp [hk]))
      refine ⟨fun r => (ih_r r).trans (h1_reg r), ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hrest
        · by_cases hdup : ∃ k ∈ rest, BitVec.ofNat 64 (SCRATCH_IO + q) = BitVec.ofNat 64 (SCRATCH_IO + k)
          · obtain ⟨k, hk, heq⟩ := hdup; rw [heq]; exact ih_m k hk
          · have hnd : ∀ k ∈ rest, BitVec.ofNat 64 (SCRATCH_IO + q) ≠ BitVec.ofNat 64 (SCRATCH_IO + k) :=
              fun k hk h => hdup ⟨k, hk, h⟩
            rw [ih_o _ hnd]; exact h1_eq
        · exact ih_m q hrest
      · intro a ha
        rw [ih_o a (fun k hk => ha k (by simp [hk]))]
        exact h1_ne a (ha o (by simp))
  obtain ⟨hr, hm, ho⟩ := hstep [0, 8, 16, 24, 32, 40, 48, 56] s hx21 (by decide)
  refine ⟨hr, fun j hj => ?_, fun a ha => ho a (fun o ho' => ?_)⟩
  · interval_cases j
    · exact hm 0 (by decide)
    · exact hm 8 (by decide)
    · exact hm 16 (by decide)
    · exact hm 24 (by decide)
    · exact hm 32 (by decide)
    · exact hm 40 (by decide)
    · exact hm 48 (by decide)
    · exact hm 56 (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
    rcases ho' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha 0 (by decide)
    · exact ha 1 (by decide)
    · exact ha 2 (by decide)
    · exact ha 3 (by decide)
    · exact ha 4 (by decide)
    · exact ha 5 (by decide)
    · exact ha 6 (by decide)
    · exact ha 7 (by decide)

/-- Init block (`leafInitBlock`, 13 st/cy) spec returning opaque post-state `sInit`. -/
private theorem leaf_init_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hInit : BlockMatches packed subBase leafInitBlock)
    (hbd13 : 0x1000 + 4 * (subBase + leafInitBlock.length) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * subBase))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO) :
    ∃ sInit,
      sInit.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 13)) ∧
      (∀ r, r ∉ [.x3, .x6, .x10, .x11] → sInit.getReg r = state.getReg r) ∧
      sInit.getReg .x3 = state.getReg .x1 ∧
      sInit.getReg .x10 = 0#64 ∧
      sInit.getReg .x11 = 128#64 ∧
      (∀ j < 9, sInit.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = if j < 8 then 0#64 else 1#64) ∧
      (∀ a, (∀ j < 9, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → sInit.getMem a = state.getMem a) ∧
      ∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (13 + fuel) state allowCoins =
          (execute ⟨decode 32 packed, data⟩ fuel sInit allowCoins >>= fun res => pure (res.charge 13 0)) := by
  let bPre : List Instr := [.ADDI .x3 .x1 0x0#12]
  let bZ : List Instr := ([0, 8, 16, 24, 32, 40, 48, 56].map fun k => Instr.SD .x21 .x0 (BitVec.ofNat 12 k))
  let bPost : List Instr := [.ADDI .x6 .x0 0x1#12, .SD .x21 .x6 0x40#12, .ADDI .x10 .x0 0x0#12, .ADDI .x11 .x0 0x80#12]
  have hsp : leafInitBlock = bPre ++ bZ ++ bPost := rfl
  let sPre := bPre.foldl execInstrBr state
  let sZ := bZ.foldl execInstrBr sPre
  let sInit := leafInitBlock.foldl execInstrBr state
  have hsInit_eq : sInit = bPost.foldl execInstrBr sZ := by simp only [sInit, sZ, sPre, hsp, List.foldl_append]
  have hval : ∀ (i : Nat) (hi : i < leafInitBlock.length),
      memoryArgumentsValid ((leafInitBlock.take i).foldl execInstrBr state) leafInitBlock[i] = true := by
    intro i hi
    have hx21_pres : ∀ k, ((leafInitBlock.take k).foldl execInstrBr state).getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := fun k => by
      have hreg := reg_not_in_block leafInitBlock [.x3, .x6, .x10, .x11] (by decide) .x21 (by decide)
      rw [foldl_execInstrBr_getReg_preserved _ state .x21
        (List.all_eq_true.mpr (fun ins hins => List.all_eq_true.mp hreg ins (List.mem_of_mem_take hins))), hx21]
    simp only [leafInitBlock, List.length_cons, List.length_nil] at hi
    interval_cases i
    all_goals try rfl
    all_goals (
      conv_lhs => arg 2; simp only [leafInitBlock, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx21_pres, ls_se12_0, ls_se12_8, ls_se12_16, ls_se12_24,
        ls_se12_32, ls_se12_40, ls_se12_48, ls_se12_56, ls_se12_64, ← BitVec.ofNat_add]
      exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega))
  have hsPre_21 : sPre.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := by
    simp only [sPre, bPre, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21]
  have hsPre_mem : ∀ a, sPre.getMem a = state.getMem a := fun a => by
    simp only [sPre, bPre, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨hZ_reg, hZ_mem, hZ_out⟩ := ls_zero8_fold sPre hsPre_21
  have hsZ_21 : sZ.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := (hZ_reg .x21).trans hsPre_21
  have hsInit_mem_64 : sInit.getMem (BitVec.ofNat 64 (SCRATCH_IO + 64)) = 1#64 := by
    rw [hsInit_eq]
    simp only [bPost, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hsZ_21, ls_se12_64, ← BitVec.ofNat_add, MachineState.getMem_setMem_eq]; decide
  have hsInit_mem_ne64 : ∀ a, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 64) → sInit.getMem a = sZ.getMem a := fun a ha => by
    rw [hsInit_eq]
    simp only [bPost, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hsZ_21, ls_se12_64, ← BitVec.ofNat_add]
    rw [MachineState.getMem_setMem_ne ha, MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine ⟨sInit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun fuel allowCoins => ?_⟩
  · rw [pc_foldl_linear leafInitBlock state (by decide), hpc, ← BitVec.ofNat_add]; congr 1
  · intro r hr
    exact foldl_execInstrBr_getReg_preserved leafInitBlock state r
      (reg_not_in_block leafInitBlock [.x3, .x6, .x10, .x11] (by decide) r hr)
  · simp only [sInit, leafInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, ls_se12_0, BitVec.add_zero]
  · simp only [sInit, leafInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  · simp only [sInit, leafInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  · intro j hj
    by_cases h8 : j < 8
    · simp only [h8, ↓reduceIte]
      rw [hsInit_mem_ne64 _ (ls_io_ne (by omega) (by omega) (by omega))]; exact hZ_mem j h8
    · have hj8 : j = 8 := by omega
      subst hj8; simp only [show ¬ (8 < 8) by decide, ↓reduceIte]; exact hsInit_mem_64
  · intro a ha
    rw [hsInit_mem_ne64 a (ha 8 (by decide)), hZ_out a (fun j hj => ha j (by omega)), hsPre_mem]
  · rw [show 13 + fuel = leafInitBlock.length + fuel by rfl,
        execute_linear_block packed data subBase leafInitBlock hInit (by decide) hbd13 state hpc hval]
    have hcy : blockCycles leafInitBlock = 13 := rfl
    simp only [hcy]; rfl

/-- Four consecutive rounds of `leaf_h8_step` (`t, t+1, t+2, t+3`: `20` steps, `48` cycles, `4` calls). -/
private theorem leaf_h4_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (loopBase : Nat) (hBound : loopBase + 5 ≤ count) (hbd64 : 0x1000 + 4 * (loopBase + 5) < 2 ^ 64)
    (hPre : BlockMatches packed loopBase harden5PreEcallBlock)
    (hCall : decodeInstruction (packedGetDiv 32 packed ⟨loopBase + 2, by omega⟩) = some (.base .ECALL))
    (hInc : decodeInstruction (packedGetDiv 32 packed ⟨loopBase + 3, by omega⟩) = some (.base (.ADDI .x14 .x14 0x1#12)))
    (hBr : decodeInstruction (packedGetDiv 32 packed ⟨loopBase + 4, by omega⟩) = some (.base (.BLTU .x14 .x15 0x1ff0#13)))
    (state s0 : MachineState) (t : Nat) (ht : t + 4 ≤ 0x28) (y0 : Digest)
    (hpc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * loopBase))
    (hx21 : s0.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (habi : CompressionABI s0)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 t)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 0x28)
    (hy : ∀ j < 4, s0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y0 j)
    (hz : ∀ j ∈ [4, 5, 6], s0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64)
    (hx3 : s0.getReg .x3 = state.getReg .x1) (hx22 : s0.getReg .x22 = 21#64)
    (hkeep : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → s0.getReg r = state.getReg r)
    (hfr : ∀ a, (∀ k < 25, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → s0.getMem a = state.getMem a) :
    ∃ fn4 : Digest → Digest → Digest → Digest → MachineState,
      (∀ d1 d2 d3 d4,
        let sf := fn4 d1 d2 d3 d4
        sf.pc = BitVec.ofNat 64 (0x1000 + 4 * (if t + 4 < 0x28 then loopBase else loopBase + 5)) ∧
        sf.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ CompressionABI sf ∧
        sf.getReg .x14 = BitVec.ofNat 64 (t + 4) ∧ sf.getReg .x15 = BitVec.ofNat 64 0x28 ∧
        (∀ j < 4, sf.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d4 j) ∧
        (∀ j ∈ [4, 5, 6], sf.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) ∧
        sf.getReg .x3 = state.getReg .x1 ∧ sf.getReg .x22 = 21#64 ∧
        (∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → sf.getReg r = state.getReg r) ∧
        (∀ a, (∀ k < 25, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → sf.getMem a = state.getMem a)) ∧
      ∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (20 + fuel) s0 allowCoins =
          (do let d1 ← compQ (hardenInput y0 (BitVec.ofNat 8 t))
              let d2 ← compQ (hardenInput d1 (BitVec.ofNat 8 (t + 1)))
              let d3 ← compQ (hardenInput d2 (BitVec.ofNat 8 (t + 2)))
              let d4 ← compQ (hardenInput d3 (BitVec.ofNat 8 (t + 3)))
              let res ← execute ⟨decode 32 packed, data⟩ fuel (fn4 d1 d2 d3 d4) allowCoins
              return res.charge 48 4) := by
  have h1 := fun st tag y htag hspc h21 hab h14 h15 hy' hz' =>
    leaf_h8_step packed data loopBase hBound hbd64 hPre hCall hInc hBr st hspc h21 hab tag htag h14 h15 y hy' hz'
  clear hPre hCall hInc hBr
  obtain ⟨f1, hf1, he1⟩ := h1 s0 t y0 (by omega) hpc hx21 habi hx14 hx15 hy hz
  have hstep2 : ∀ d1, ∃ f234 : Digest → Digest → Digest → MachineState,
      (∀ d2 d3 d4,
        let sf := f234 d2 d3 d4
        sf.pc = BitVec.ofNat 64 (0x1000 + 4 * (if t + 4 < 0x28 then loopBase else loopBase + 5)) ∧
        sf.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ CompressionABI sf ∧
        sf.getReg .x14 = BitVec.ofNat 64 (t + 4) ∧ sf.getReg .x15 = BitVec.ofNat 64 0x28 ∧
        (∀ j < 4, sf.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d4 j) ∧
        (∀ j ∈ [4, 5, 6], sf.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) ∧
        sf.getReg .x3 = state.getReg .x1 ∧ sf.getReg .x22 = 21#64 ∧
        (∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → sf.getReg r = state.getReg r) ∧
        (∀ a, (∀ k < 25, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → sf.getMem a = state.getMem a)) ∧
      ∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (15 + fuel) (f1 d1) allowCoins =
          (do let d2 ← compQ (hardenInput d1 (BitVec.ofNat 8 (t + 1)))
              let d3 ← compQ (hardenInput d2 (BitVec.ofNat 8 (t + 2)))
              let d4 ← compQ (hardenInput d3 (BitVec.ofNat 8 (t + 3)))
              let res ← execute ⟨decode 32 packed, data⟩ fuel (f234 d2 d3 d4) allowCoins
              return res.charge 36 3) := by
    intro d1; obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hf1 d1
    simp only [show t + 1 < 0x28 by omega, ↓reduceIte] at p1
    obtain ⟨f2, hf2, he2⟩ := h1 (f1 d1) (t + 1) d1 (by omega) p1 p2 p3 p4 p5 p7 p8
    have hstep3 : ∀ d2, ∃ f34 : Digest → Digest → MachineState,
        (∀ d3 d4,
          let sf := f34 d3 d4
          sf.pc = BitVec.ofNat 64 (0x1000 + 4 * (if t + 4 < 0x28 then loopBase else loopBase + 5)) ∧
          sf.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ CompressionABI sf ∧
          sf.getReg .x14 = BitVec.ofNat 64 (t + 4) ∧ sf.getReg .x15 = BitVec.ofNat 64 0x28 ∧
          (∀ j < 4, sf.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d4 j) ∧
          (∀ j ∈ [4, 5, 6], sf.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) ∧
          sf.getReg .x3 = state.getReg .x1 ∧ sf.getReg .x22 = 21#64 ∧
          (∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → sf.getReg r = state.getReg r) ∧
          (∀ a, (∀ k < 25, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → sf.getMem a = state.getMem a)) ∧
        ∀ fuel allowCoins,
          execute ⟨decode 32 packed, data⟩ (10 + fuel) (f2 d2) allowCoins =
            (do let d3 ← compQ (hardenInput d2 (BitVec.ofNat 8 (t + 2)))
                let d4 ← compQ (hardenInput d3 (BitVec.ofNat 8 (t + 3)))
                let res ← execute ⟨decode 32 packed, data⟩ fuel (f34 d3 d4) allowCoins
                return res.charge 24 2) := by
      intro d2; obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hf2 d2
      simp only [show t + 1 + 1 < 0x28 by omega, ↓reduceIte] at q1
      obtain ⟨f3, hf3, he3⟩ := h1 (f2 d2) (t + 2) d2 (by omega) q1 q2 q3 (by simpa only [Nat.add_assoc] using q4) q5 q7 q8
      have hstep4 : ∀ d3, ∃ f4 : Digest → MachineState,
          (∀ d4,
            let sf := f4 d4
            sf.pc = BitVec.ofNat 64 (0x1000 + 4 * (if t + 4 < 0x28 then loopBase else loopBase + 5)) ∧
            sf.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ CompressionABI sf ∧
            sf.getReg .x14 = BitVec.ofNat 64 (t + 4) ∧ sf.getReg .x15 = BitVec.ofNat 64 0x28 ∧
            (∀ j < 4, sf.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d4 j) ∧
            (∀ j ∈ [4, 5, 6], sf.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) ∧
            sf.getReg .x3 = state.getReg .x1 ∧ sf.getReg .x22 = 21#64 ∧
            (∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → sf.getReg r = state.getReg r) ∧
            (∀ a, (∀ k < 25, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → sf.getMem a = state.getMem a)) ∧
          ∀ fuel allowCoins,
            execute ⟨decode 32 packed, data⟩ (5 + fuel) (f3 d3) allowCoins =
              (do let d4 ← compQ (hardenInput d3 (BitVec.ofNat 8 (t + 3)))
                  let res ← execute ⟨decode 32 packed, data⟩ fuel (f4 d4) allowCoins
                  return res.charge 12 1) := by
        intro d3; obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hf3 d3
        simp only [show t + 2 + 1 < 0x28 by omega, ↓reduceIte] at r1
        obtain ⟨f4, hf4, he4⟩ := h1 (f3 d3) (t + 3) d3 (by omega) r1 r2 r3 (by simpa only [Nat.add_assoc] using r4) r5 r7 r8
        refine ⟨f4, fun d4 => ?_, he4⟩
        obtain ⟨s1', s2', s3', s4', s5', s6', s7', s8', s9'⟩ := hf4 d4
        have hr_keep : ∀ r, r ∉ [Reg.x6, .x14] → (f4 d4).getReg r = s0.getReg r := fun r hr =>
          (s6' r hr).trans ((r6 r hr).trans ((q6 r hr).trans (p6 r hr)))
        have ha_fr : ∀ a, (∀ j < 8, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → (f4 d4).getMem a = s0.getMem a := fun a ha =>
          (s9' a ha).trans ((r9 a ha).trans ((q9 a ha).trans (p9 a ha)))
        exact ⟨by simpa only [Nat.add_assoc] using s1', s2', s3', by simpa only [Nat.add_assoc] using s4', s5',
          s7', s8', (hr_keep .x3 (by decide)).trans hx3, (hr_keep .x22 (by decide)).trans hx22,
          fun r hr => (hr_keep r (ls_reg_not_mem_sub _ _ (by decide) r hr)).trans (hkeep r hr),
          fun a ha => (ha_fr a (fun j hj => ha j (by omega))).trans (hfr a ha)⟩
      choose f34 hf34 using hstep4
      refine ⟨f34, fun d3 d4 => (hf34 d3).1 d4, fun fuel allowCoins => ?_⟩
      rw [show 10 + fuel = 5 + (5 + fuel) by omega, he3]
      apply bind_congr; intro d3; rw [(hf34 d3).2]; simp only [bind_assoc, pure_bind]
      apply bind_congr; intro d4; apply bind_congr; intro res; simp only [charge_charge]
    choose f234 hf234 using hstep3
    refine ⟨f234, fun d2 d3 d4 => (hf234 d2).1 d3 d4, fun fuel allowCoins => ?_⟩
    rw [show 15 + fuel = 5 + (10 + fuel) by omega, he2]
    apply bind_congr; intro d2; rw [(hf234 d2).2]; simp only [bind_assoc, pure_bind]
    apply bind_congr; intro d3; apply bind_congr; intro d4; apply bind_congr; intro res; simp only [charge_charge]
  choose fn4 hfn4 using hstep2
  refine ⟨fn4, fun d1 d2 d3 d4 => (hfn4 d1).1 d2 d3 d4, fun fuel allowCoins => ?_⟩
  rw [show 20 + fuel = 5 + (15 + fuel) by omega, he1]
  apply bind_congr; intro d1; rw [(hfn4 d1).2]; simp only [bind_assoc, pure_bind]
  apply bind_congr; intro d2; apply bind_congr; intro d3; apply bind_congr; intro d4
  apply bind_congr; intro res; simp only [charge_charge]

/-- All 8 hardening rounds (`0x20..0x27`) + `reduce21` + `JALR` return (`49` steps, `108` cycles, `8` calls). -/
private theorem leaf_h8_red_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 66) < 2 ^ 64)
    (state sH0 : MachineState) (y0 : Digest)
    (hpc : sH0.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 52)))
    (hx21 : sH0.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (habi : CompressionABI sH0)
    (hx14 : sH0.getReg .x14 = BitVec.ofNat 64 0x20)
    (hx15 : sH0.getReg .x15 = BitVec.ofNat 64 0x28)
    (hy : ∀ j < 4, sH0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y0 j)
    (hz : ∀ j ∈ [4, 5, 6], sH0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64)
    (hx3 : sH0.getReg .x3 = state.getReg .x1) (hx22 : sH0.getReg .x22 = 21#64)
    (hkeep : ∀ r, r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] → sH0.getReg r = state.getReg r)
    (hfr : ∀ a, (∀ k < 25, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → sH0.getMem a = state.getMem a) :
    ∃ fn8 : Digest → Digest → Digest → Digest → Digest → Digest → Digest → Digest → MachineState,
      (∀ y1 y2 y3 y4 y5 y6 y7 y8, LeafHashPost state (fn8 y1 y2 y3 y4 y5 y6 y7 y8) (reduce21 y8)) ∧
      ∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (49 + fuel) sH0 allowCoins =
          (do let y1 ← compQ (hardenInput y0 (BitVec.ofNat 8 0x20))
              let y2 ← compQ (hardenInput y1 (BitVec.ofNat 8 0x21))
              let y3 ← compQ (hardenInput y2 (BitVec.ofNat 8 0x22))
              let y4 ← compQ (hardenInput y3 (BitVec.ofNat 8 0x23))
              let y5 ← compQ (hardenInput y4 (BitVec.ofNat 8 0x24))
              let y6 ← compQ (hardenInput y5 (BitVec.ofNat 8 0x25))
              let y7 ← compQ (hardenInput y6 (BitVec.ofNat 8 0x26))
              let y8 ← compQ (hardenInput y7 (BitVec.ofNat 8 0x27))
              let res ← execute ⟨decode 32 packed, data⟩ fuel (fn8 y1 y2 y3 y4 y5 y6 y7 y8) allowCoins
              return res.charge 108 8) := by
  have hBnd : subBase + 52 + 5 ≤ count := by have := hsub.hBound; omega
  have hbd57 : 0x1000 + 4 * (subBase + 52 + 5) < 2 ^ 64 := by simpa only [Nat.add_assoc] using ls_bd_le hbound (by decide : 57 ≤ 66)
  have hH4 := fun st t ht y => leaf_h4_spec packed data (subBase + 52) hBnd hbd57
    hsub.hH8Pre (by simpa only [Nat.add_assoc] using hsub.hH8Call)
    (by simpa only [Nat.add_assoc] using hsub.hH8Inc) (by simpa only [Nat.add_assoc] using hsub.hH8Br) state st t ht y
  have hRed := fun s8 y8 => leaf_red_ret_spec packed data subBase hsub hbound state s8 y8
  clear hsub
  obtain ⟨fA, hfA, heA⟩ := hH4 sH0 0x20 (by decide) y0 hpc hx21 habi hx14 hx15 hy hz hx3 hx22 hkeep hfr
  have hB : ∀ y1 y2 y3 y4, ∃ gB : Digest → Digest → Digest → Digest → MachineState,
      (∀ y5 y6 y7 y8, LeafHashPost state (gB y5 y6 y7 y8) (reduce21 y8)) ∧
      ∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (29 + fuel) (fA y1 y2 y3 y4) allowCoins =
          (do let y5 ← compQ (hardenInput y4 (BitVec.ofNat 8 0x24))
              let y6 ← compQ (hardenInput y5 (BitVec.ofNat 8 0x25))
              let y7 ← compQ (hardenInput y6 (BitVec.ofNat 8 0x26))
              let y8 ← compQ (hardenInput y7 (BitVec.ofNat 8 0x27))
              let res ← execute ⟨decode 32 packed, data⟩ fuel (gB y5 y6 y7 y8) allowCoins
              return res.charge 60 4) := by
    intro y1 y2 y3 y4
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hfA y1 y2 y3 y4
    simp only [show 0x20 + 4 < 0x28 by decide, ↓reduceIte] at p1
    obtain ⟨fB, hfB, heB⟩ := hH4 (fA y1 y2 y3 y4) 0x24 (by decide) y4 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
    have hR : ∀ y5 y6 y7 y8, ∃ sFin, LeafHashPost state sFin (reduce21 y8) ∧
        ∀ fuel allowCoins, execute ⟨decode 32 packed, data⟩ (9 + fuel) (fB y5 y6 y7 y8) allowCoins =
          (execute ⟨decode 32 packed, data⟩ fuel sFin allowCoins >>= fun res => pure (res.charge 12 0)) := by
      intro y5 y6 y7 y8
      obtain ⟨q1, q2, _, _, _, q6, _, q8, q9, q10, q11⟩ := hfB y5 y6 y7 y8
      simp only [show ¬ (0x24 + 4 < 0x28) by decide, ↓reduceIte, Nat.add_assoc] at q1
      exact hRed (fB y5 y6 y7 y8) y8 q1 q8 q2 q9 q10 q6 q11
    have hR' : ∀ y5 y6 y7, ∃ g : Digest → MachineState,
        (∀ y8, LeafHashPost state (g y8) (reduce21 y8)) ∧
        ∀ y8 fuel allowCoins, execute ⟨decode 32 packed, data⟩ (9 + fuel) (fB y5 y6 y7 y8) allowCoins =
          (execute ⟨decode 32 packed, data⟩ fuel (g y8) allowCoins >>= fun res => pure (res.charge 12 0)) := fun y5 y6 y7 => by
      choose g hg using hR y5 y6 y7; exact ⟨g, fun y8 => (hg y8).1, fun y8 => (hg y8).2⟩
    refine ⟨fun y5 y6 y7 y8 => (hR' y5 y6 y7).choose y8, fun y5 y6 y7 y8 => (hR' y5 y6 y7).choose_spec.1 y8, fun fuel allowCoins => ?_⟩
    rw [show 29 + fuel = 20 + (9 + fuel) by omega, heB]
    apply bind_congr; intro y5; apply bind_congr; intro y6; apply bind_congr; intro y7; apply bind_congr; intro y8
    rw [(hR' y5 y6 y7).choose_spec.2 y8]; simp only [bind_assoc, pure_bind]
    apply bind_congr; intro res; simp only [charge_charge]
  refine ⟨fun y1 y2 y3 y4 y5 y6 y7 y8 => (hB y1 y2 y3 y4).choose y5 y6 y7 y8,
    fun y1 y2 y3 y4 y5 y6 y7 y8 => (hB y1 y2 y3 y4).choose_spec.1 y5 y6 y7 y8, fun fuel allowCoins => ?_⟩
  rw [show 49 + fuel = 20 + (29 + fuel) by omega, heA]
  apply bind_congr; intro y1; apply bind_congr; intro y2; apply bind_congr; intro y3; apply bind_congr; intro y4
  rw [(hB y1 y2 y3 y4).choose_spec.2]; simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y5; apply bind_congr; intro y6; apply bind_congr; intro y7; apply bind_congr; intro y8
  apply bind_congr; intro res; simp only [charge_charge]

set_option maxRecDepth 2000 in
/-- Call0 + leafH8Init + 8 hardening rounds + reduce21 + return (`63` st, `129` cy, `9` comp calls) from opaque `sP2`. -/
private theorem leaf_call0_h8_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 66) < 2 ^ 64)
    (state sP2 : MachineState) (s2 : PermState) (salt : Salt) (idx : Index)
    (hpc : sP2.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 38)))
    (hx3 : sP2.getReg .x3 = state.getReg .x1)
    (hx5 : sP2.getReg .x5 = 0#64)
    (hx15 : sP2.getReg .x15 = salt.extractLsb' 0 64)
    (hx16 : sP2.getReg .x16 = (0#11) ++ salt.extractLsb' 64 53)
    (hx17 : sP2.getReg .x17 = BitVec.ofNat 64 idx.val)
    (hx21 : sP2.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : sP2.getReg .x22 = 21#64)
    (hkeep : ∀ r, r ∉ [.x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13] → sP2.getReg r = state.getReg r)
    (hlo : ∀ j < 4, sP2.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf1600 s2 j)
    (hfr : ∀ a, (∀ k < 25, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → sP2.getMem a = state.getMem a) :
    ∃ fn9 : Digest → Digest → Digest → Digest → Digest → Digest → Digest → Digest → Digest → MachineState,
      (∀ y0 y1 y2 y3 y4 y5 y6 y7 y8, LeafHashPost state (fn9 y0 y1 y2 y3 y4 y5 y6 y7 y8) (reduce21 y8)) ∧
      ∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (63 + fuel) sP2 allowCoins =
          (do let y0 ← compQ (leafCall0Input (out256 s2) salt idx)
              let y1 ← compQ (hardenInput y0 (BitVec.ofNat 8 0x20))
              let y2 ← compQ (hardenInput y1 (BitVec.ofNat 8 0x21))
              let y3 ← compQ (hardenInput y2 (BitVec.ofNat 8 0x22))
              let y4 ← compQ (hardenInput y3 (BitVec.ofNat 8 0x23))
              let y5 ← compQ (hardenInput y4 (BitVec.ofNat 8 0x24))
              let y6 ← compQ (hardenInput y5 (BitVec.ofNat 8 0x25))
              let y7 ← compQ (hardenInput y6 (BitVec.ofNat 8 0x26))
              let y8 ← compQ (hardenInput y7 (BitVec.ofNat 8 0x27))
              let res ← execute ⟨decode 32 packed, data⟩ fuel (fn9 y0 y1 y2 y3 y4 y5 y6 y7 y8) allowCoins
              return res.charge 129 9) := by
  have hbd46 := ls_bd_le hbound (by decide : 46 ≤ 66)
  have hbd52 := ls_bd_le hbound (by decide : 52 ≤ 66)
  have hcnt46 := ls_cnt_lt hsub.hBound (by decide : 46 < 66)
  have hC0Set_b : BlockMatches packed (subBase + 38) leafCall0Setup := hsub.hC0Set
  have hC0Call_b : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 46, hcnt46⟩) = some (.base .ECALL) := hsub.hC0Call
  have hH8Init_b : BlockMatches packed (subBase + 47) leafH8Init := hsub.hH8Init
  have hH8Red := fun sH0 y0 => leaf_h8_red_spec packed data subBase hsub hbound state sH0 y0
  clear hsub
  let sC0Pre := leafCall0Setup.foldl execInstrBr sP2
  have hC0Pre_val : ∀ (i : Nat) (hi : i < leafCall0Setup.length),
      memoryArgumentsValid ((leafCall0Setup.take i).foldl execInstrBr sP2) leafCall0Setup[i] = true := by
    intro i hi
    have hx21p : ∀ k, ((leafCall0Setup.take k).foldl execInstrBr sP2).getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := fun k => by
      have hreg := reg_not_in_block leafCall0Setup [.x10, .x11, .x12, .x13] (by decide) .x21 (by decide)
      rw [foldl_execInstrBr_getReg_preserved _ sP2 .x21
        (List.all_eq_true.mpr (fun ins hins => List.all_eq_true.mp hreg ins (List.mem_of_mem_take hins))), hx21]
    simp only [leafCall0Setup, List.length_cons, List.length_nil] at hi
    interval_cases i
    all_goals try rfl
    all_goals (
      conv_lhs => arg 2; simp only [leafCall0Setup, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [memoryArgumentsValid, memAccess, hx21p, ls_se12_32, ls_se12_40, ls_se12_48, ls_se12_56, ← BitVec.ofNat_add]
      exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega))
  have hC0Pre_pc : sC0Pre.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 46)) := by
    rw [pc_foldl_linear leafCall0Setup sP2 (by decide), hpc, ← BitVec.ofNat_add]; congr 1
  have hC0Pre_reg : ∀ r, r ∉ [Reg.x10, .x11, .x12, .x13] → sC0Pre.getReg r = sP2.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved leafCall0Setup sP2 r (reg_not_in_block leafCall0Setup [.x10, .x11, .x12, .x13] (by decide) r hr)
  have hC0Pre_abi : CompressionABI sC0Pre := by
    refine ⟨(hC0Pre_reg .x5 (by decide)).trans hx5, ?_, ?_, ?_, ?_⟩
    all_goals simp only [sC0Pre, leafCall0Setup, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hx21, ls_se12_0, BitVec.add_zero]
    all_goals decide
  have hC0Pre_out : ∀ a, (∀ j ∈ [4, 5, 6, 7], a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → sC0Pre.getMem a = sP2.getMem a := fun a ha => by
    simp only [sC0Pre, leafCall0Setup, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21,
      ls_se12_32, ls_se12_40, ls_se12_48, ls_se12_56, ← BitVec.ofNat_add]
    have h7 := ha 7 (by decide); have h6 := ha 6 (by decide); have h5 := ha 5 (by decide); have h4 := ha 4 (by decide)
    simp only [Nat.reduceMul] at h7 h6 h5 h4
    rw [MachineState.getMem_setMem_ne h7, MachineState.getMem_setPC, MachineState.getMem_setMem_ne h6,
        MachineState.getMem_setPC, MachineState.getMem_setMem_ne h5, MachineState.getMem_setPC, MachineState.getMem_setMem_ne h4]
  have hC0Pre_in : readBuffer sC0Pre SCRATCH_IO 64 = leafCall0Input (out256 s2) salt idx := by
    rw [readBuffer_64_eq_ofWords8 sC0Pre SCRATCH_IO scratch_io_al]
    have hw_lo : ∀ j < 4, sC0Pre.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 (out256 s2) j := fun j hj => by
      rw [hC0Pre_out _ (fun k hk => by rcases (by simpa using hk : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl <;> exact ls_io_ne (by omega) (by omega) (by omega)),
          hlo j hj, wordOf256_out256 s2 j hj]
    have hw0 := hw_lo 0 (by decide); simp only [Nat.mul_zero, Nat.add_zero] at hw0
    have hw4 : sC0Pre.getMem (BitVec.ofNat 64 (SCRATCH_IO + 32)) = salt.extractLsb' 0 64 := by
      simp only [sC0Pre, leafCall0Setup, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21,
        ls_se12_32, ls_se12_40, ls_se12_48, ls_se12_56, ← BitVec.ofNat_add]
      rw [MachineState.getMem_setMem_ne (ls_io_ne (by omega) (by omega) (by omega)), MachineState.getMem_setPC,
          MachineState.getMem_setMem_ne (ls_io_ne (by omega) (by omega) (by omega)), MachineState.getMem_setPC,
          MachineState.getMem_setMem_ne (ls_io_ne (by omega) (by omega) (by omega)), MachineState.getMem_setPC,
          MachineState.getMem_setMem_eq, hx15]
    have hw5 : sC0Pre.getMem (BitVec.ofNat 64 (SCRATCH_IO + 40)) = (0#11) ++ salt.extractLsb' 64 53 := by
      simp only [sC0Pre, leafCall0Setup, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21,
        ls_se12_32, ls_se12_40, ls_se12_48, ls_se12_56, ← BitVec.ofNat_add]
      rw [MachineState.getMem_setMem_ne (ls_io_ne (by omega) (by omega) (by omega)), MachineState.getMem_setPC,
          MachineState.getMem_setMem_ne (ls_io_ne (by omega) (by omega) (by omega)), MachineState.getMem_setPC,
          MachineState.getMem_setMem_eq, hx16]
    have hw6 : sC0Pre.getMem (BitVec.ofNat 64 (SCRATCH_IO + 48)) = BitVec.ofNat 64 idx.val := by
      simp only [sC0Pre, leafCall0Setup, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21,
        ls_se12_32, ls_se12_40, ls_se12_48, ls_se12_56, ← BitVec.ofNat_add]
      rw [MachineState.getMem_setMem_ne (ls_io_ne (by omega) (by omega) (by omega)), MachineState.getMem_setPC,
          MachineState.getMem_setMem_eq, hx17]
    have hw7 : sC0Pre.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) = 0#64 := by
      simp only [sC0Pre, leafCall0Setup, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hx21,
        ls_se12_32, ls_se12_40, ls_se12_48, ls_se12_56, ← BitVec.ofNat_add, MachineState.getMem_setMem_eq]
    rw [hw0, hw_lo 1 (by decide), hw_lo 2 (by decide), hw_lo 3 (by decide), hw4, hw5, hw6, hw7]
    exact leafCall0Input_ofWords8 (out256 s2) salt idx
  have hAfter0_aux : ∀ (y0 : Digest) (sC0 : MachineState),
      sC0.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 47)) →
      (∀ r, sC0.getReg r = sC0Pre.getReg r) →
      (∀ j < 4, sC0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y0 j) →
      (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → sC0.getMem addr = sC0Pre.getMem addr) →
      ∃ fn8 : Digest → Digest → Digest → Digest → Digest → Digest → Digest → Digest → MachineState,
      (∀ y1 y2 y3 y4 y5 y6 y7 y8, LeafHashPost state (fn8 y1 y2 y3 y4 y5 y6 y7 y8) (reduce21 y8)) ∧
      ∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (54 + fuel) sC0 allowCoins =
          (do let y1 ← compQ (hardenInput y0 (BitVec.ofNat 8 0x20))
              let y2 ← compQ (hardenInput y1 (BitVec.ofNat 8 0x21))
              let y3 ← compQ (hardenInput y2 (BitVec.ofNat 8 0x22))
              let y4 ← compQ (hardenInput y3 (BitVec.ofNat 8 0x23))
              let y5 ← compQ (hardenInput y4 (BitVec.ofNat 8 0x24))
              let y6 ← compQ (hardenInput y5 (BitVec.ofNat 8 0x25))
              let y7 ← compQ (hardenInput y6 (BitVec.ofNat 8 0x26))
              let y8 ← compQ (hardenInput y7 (BitVec.ofNat 8 0x27))
              let res ← execute ⟨decode 32 packed, data⟩ fuel (fn8 y1 y2 y3 y4 y5 y6 y7 y8) allowCoins
              return res.charge 113 8) := by
    intro y0 sC0 hC0_pc hC0_reg hC0_w1 hC0_w2
    have hC0_w : (∀ j < 4, sC0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y0 j) ∧
        (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → sC0.getMem addr = sC0Pre.getMem addr) := ⟨hC0_w1, hC0_w2⟩
    have hC0_x21 : sC0.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := (hC0_reg .x21).trans ((hC0Pre_reg .x21 (by decide)).trans hx21)
    let sH0 := leafH8Init.foldl execInstrBr sC0
    have hH0_val : ∀ (i : Nat) (hi : i < leafH8Init.length),
        memoryArgumentsValid ((leafH8Init.take i).foldl execInstrBr sC0) leafH8Init[i] = true := by
      intro i hi
      have hx21p : ∀ k, ((leafH8Init.take k).foldl execInstrBr sC0).getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := fun k => by
        have hreg := reg_not_in_block leafH8Init [.x14, .x15] (by decide) .x21 (by decide)
        rw [foldl_execInstrBr_getReg_preserved _ sC0 .x21
          (List.all_eq_true.mpr (fun ins hins => List.all_eq_true.mp hreg ins (List.mem_of_mem_take hins))), hC0_x21]
      simp only [leafH8Init, List.length_cons, List.length_nil] at hi
      interval_cases i
      all_goals try rfl
      all_goals (
        conv_lhs => arg 2; simp only [leafH8Init, List.getElem_cons_succ, List.getElem_cons_zero]
        simp only [memoryArgumentsValid, memAccess, hx21p, ls_se12_32, ls_se12_40, ls_se12_48, ← BitVec.ofNat_add]
        exact accessValid_8_of_aligned _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega))
    have hH0_pc : sH0.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 52)) := by
      rw [pc_foldl_linear leafH8Init sC0 (by decide), hC0_pc, ← BitVec.ofNat_add]; congr 1
    have hH0_reg : ∀ r, r ∉ [Reg.x14, .x15] → sH0.getReg r = sC0.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved leafH8Init sC0 r (reg_not_in_block leafH8Init [.x14, .x15] (by decide) r hr)
    have hH0_abi : CompressionABI sH0 := hC0Pre_abi.transfer (fun r hr =>
      (hH0_reg r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hC0_reg r))
    have hH0_x14 : sH0.getReg .x14 = BitVec.ofNat 64 0x20 := by
      simp only [sH0, leafH8Init, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have hH0_x15 : sH0.getReg .x15 = BitVec.ofNat 64 0x28 := by
      simp only [sH0, leafH8Init, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have hH0_out : ∀ a, (∀ j ∈ [4, 5, 6], a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → sH0.getMem a = sC0.getMem a := fun a ha => by
      simp only [sH0, leafH8Init, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getReg_setPC, ls_getReg_setMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hC0_x21,
        ls_se12_32, ls_se12_40, ls_se12_48, ← BitVec.ofNat_add]
      have h6 := ha 6 (by decide); have h5 := ha 5 (by decide); have h4 := ha 4 (by decide)
      simp only [Nat.reduceMul] at h6 h5 h4
      rw [MachineState.getMem_setMem_ne h6, MachineState.getMem_setPC, MachineState.getMem_setMem_ne h5,
          MachineState.getMem_setPC, MachineState.getMem_setMem_ne h4]
    have hH0_z : ∀ j ∈ [4, 5, 6], sH0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64 := fun j hj => by
      simp only [sH0, leafH8Init, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getReg_setPC, ls_getReg_setMem, getReg_x0, hC0_x21, ls_se12_32, ls_se12_40, ls_se12_48, ← BitVec.ofNat_add]
      rcases (by simpa using hj : j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl
      · rw [MachineState.getMem_setMem_ne (ls_io_ne (by omega) (by omega) (by omega)), MachineState.getMem_setPC,
            MachineState.getMem_setMem_ne (ls_io_ne (by omega) (by omega) (by omega)), MachineState.getMem_setPC, MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne (ls_io_ne (by omega) (by omega) (by omega)), MachineState.getMem_setPC, MachineState.getMem_setMem_eq]
      · exact MachineState.getMem_setMem_eq
    have hH0_keep : ∀ r, r ∉ [Reg.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] →
        sH0.getReg r = state.getReg r := fun r hr =>
      (hH0_reg r (ls_reg_not_mem_sub _ _ (by decide) r hr)).trans
        ((hC0_reg r).trans ((hC0Pre_reg r (ls_reg_not_mem_sub _ _ (by decide) r hr)).trans
          (hkeep r (ls_reg_not_mem_sub _ _ (by decide) r hr))))
    have hH0_fr : ∀ a, (∀ k < 25, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → sH0.getMem a = state.getMem a := fun a ha => by
      rw [hH0_out a (fun j hj => by rcases (by simpa using hj : j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl <;> exact ha _ (by decide)),
          hC0_w.2 a (fun k hk => ha k (by omega)),
          hC0Pre_out a (fun j hj => by rcases (by simpa using hj : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl <;> exact ha _ (by decide)),
          hfr a ha]
    obtain ⟨fn8, hf8, he8⟩ := hH8Red sH0 y0 hH0_pc ((hH0_reg .x21 (by decide)).trans hC0_x21) hH0_abi hH0_x14 hH0_x15
      (fun j hj => (hH0_out _ (fun k hk => by rcases (by simpa using hk : k = 4 ∨ k = 5 ∨ k = 6) with rfl | rfl | rfl <;> exact ls_io_ne (by omega) (by omega) (by omega))).trans (hC0_w.1 j hj))
      hH0_z ((hH0_reg .x3 (by decide)).trans ((hC0_reg .x3).trans ((hC0Pre_reg .x3 (by decide)).trans hx3)))
      ((hH0_keep .x22 (by decide)).trans ((hkeep .x22 (by decide)).symm.trans hx22)) hH0_keep hH0_fr
    refine ⟨fn8, hf8, fun fuel allowCoins => ?_⟩
    rw [show 54 + fuel = leafH8Init.length + (49 + fuel) by change 54 + fuel = 5 + (49 + fuel); omega,
        execute_linear_block packed data (subBase + 47) leafH8Init hH8Init_b (by decide)
          (by simpa only [leafH8Init, List.length_cons, List.length_nil, Nat.add_assoc] using hbd52) sC0 hC0_pc hH0_val,
        he8]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro y1; apply bind_congr; intro y2; apply bind_congr; intro y3; apply bind_congr; intro y4
    apply bind_congr; intro y5; apply bind_congr; intro y6; apply bind_congr; intro y7; apply bind_congr; intro y8
    apply bind_congr; intro res; have hcy : blockCycles leafH8Init = 5 := rfl; simp only [charge_charge, hcy]
  have hAfter0 := fun y0 =>
    let w := writeBits_256_getMem sC0Pre SCRATCH_IO scratch_io_al (by unfold SCRATCH_IO; omega) y0
    hAfter0_aux y0 (writeBits sC0Pre (BitVec.ofNat 64 SCRATCH_IO) y0)
      (by rw [writeBits_pc, hC0Pre_pc, pc_add_4]; congr 1) (writeBits_register sC0Pre _ y0) w.1 w.2
  choose fn9 hfn9 using hAfter0
  refine ⟨fn9, fun y0 => (hfn9 y0).1, fun fuel allowCoins => ?_⟩
  rw [show 63 + fuel = leafCall0Setup.length + ((54 + fuel) + 1) by change 63 + fuel = 8 + ((54 + fuel) + 1); omega,
      execute_linear_block packed data (subBase + 38) leafCall0Setup hC0Set_b (by decide)
        (by simpa only [leafCall0Setup, List.length_cons, List.length_nil, Nat.add_assoc] using hbd46) sP2 hpc hC0Pre_val,
      execute_compress_ecall_packed packed data (subBase + 46) hcnt46 hC0Call_b hbd46
        sC0Pre hC0Pre_pc hC0Pre_abi.1 hC0Pre_abi.2.2.2.2 hC0Pre_abi.2.2.1
        (by rw [hC0Pre_abi.2.1, scratch_io_toNat]; exact scratch_io_al)
        (by rw [hC0Pre_abi.2.2.2.1, scratch_io_toNat]; exact scratch_io_al)
        (by rw [hC0Pre_abi.2.1, scratch_io_toNat]; exact scratch_io_rg64)
        (by rw [hC0Pre_abi.2.2.2.1, scratch_io_toNat]; exact scratch_io_rg32) (54 + fuel) allowCoins,
      hC0Pre_abi.2.1, scratch_io_toNat, hC0Pre_abi.2.2.2.1, hC0Pre_in]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y0; rw [(hfn9 y0).2]; simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y1; apply bind_congr; intro y2; apply bind_congr; intro y3; apply bind_congr; intro y4
  apply bind_congr; intro y5; apply bind_congr; intro y6; apply bind_congr; intro y7; apply bind_congr; intro y8
  apply bind_congr; intro res; have hcy : blockCycles leafCall0Setup = 8 := rfl; simp only [charge_charge, hcy]

/-- Complete direct specification of `ck_sub_leaf_hash`: 281 steps, 361 cycles, 11 calls (2 perm + 9 comp). -/
theorem sub_leaf_hash_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 66) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * subBase))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ w < 32, ∀ k < 25, BitVec.ofNat 64 (entryPtr + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (entry : Entry) (hE_w : ∀ w < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (salt : Salt) (idx : Index)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx15 : state.getReg .x15 = salt.extractLsb' 0 64)
    (hx16 : state.getReg .x16 = (0#11) ++ salt.extractLsb' 64 53)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 idx.val)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 21#64) :
    ∃ nextFn : PermState → PermState → Digest → Digest → Digest → Digest → Digest → Digest → Digest → Digest → Digest → MachineState,
      (∀ s1 s2 y0 y1 y2 y3 y4 y5 y6 y7 y8,
        LeafHashPost state (nextFn s1 s2 y0 y1 y2 y3 y4 y5 y6 y7 y8) (reduce21 y8)) ∧
      ∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (281 + fuel) state allowCoins =
          (do let s1 ← permQ (leafPermIn0 entry)
              let s2 ← permQ (leafPermIn1 s1 entry)
              let y0 ← compQ (leafCall0Input (out256 s2) salt idx)
              let y1 ← compQ (hardenInput y0 (BitVec.ofNat 8 0x20))
              let y2 ← compQ (hardenInput y1 (BitVec.ofNat 8 0x21))
              let y3 ← compQ (hardenInput y2 (BitVec.ofNat 8 0x22))
              let y4 ← compQ (hardenInput y3 (BitVec.ofNat 8 0x23))
              let y5 ← compQ (hardenInput y4 (BitVec.ofNat 8 0x24))
              let y6 ← compQ (hardenInput y5 (BitVec.ofNat 8 0x25))
              let y7 ← compQ (hardenInput y6 (BitVec.ofNat 8 0x26))
              let y8 ← compQ (hardenInput y7 (BitVec.ofNat 8 0x27))
              let res ← execute ⟨decode 32 packed, data⟩ fuel (nextFn s1 s2 y0 y1 y2 y3 y4 y5 y6 y7 y8) allowCoins
              return res.charge 361 11) := by
  have hbd_sub : ∀ k ≤ 66, 0x1000 + 4 * (subBase + k) < 2 ^ 64 := fun k hk => ls_bd_le hbound hk
  have hcnt_sub : ∀ k < 66, subBase + k < count := fun k hk => ls_cnt_lt hsub.hBound hk
  have hBnd_all : subBase + 66 ≤ count := hsub.hBound
  have hInit_b : BlockMatches packed subBase leafInitBlock := hsub.hInit
  have hCp1_b : BlockMatches packed (subBase + 13) (leafCpBody 0x0#12) := hsub.hCp1
  have hCp1Br_b : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 18, hcnt_sub 18 (by decide)⟩) = some (.base (.BLTU .x10 .x11 0x1fec#13)) := hsub.hCp1Br
  have hP1Set_b : BlockMatches packed (subBase + 19) leafPerm1Setup := hsub.hP1Set
  have hP1Call_b : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 24, hcnt_sub 24 (by decide)⟩) = some (.base .ECALL) := hsub.hP1Call
  have hCp2Init_b : BlockMatches packed (subBase + 25) leafCp2Init := hsub.hCp2Init
  have hCp2_b : BlockMatches packed (subBase + 27) (leafCpBody 0x80#12) := hsub.hCp2
  have hCp2Br_b : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 32, hcnt_sub 32 (by decide)⟩) = some (.base (.BLTU .x10 .x11 0x1fec#13)) := hsub.hCp2Br
  have hP2Set_b : BlockMatches packed (subBase + 33) leafPerm2Setup := hsub.hP2Set
  have hP2Call_b : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 37, hcnt_sub 37 (by decide)⟩) = some (.base .ECALL) := hsub.hP2Call
  have hCall0H8 := fun sP2 s2 => leaf_call0_h8_spec packed data subBase hsub hbound state sP2 s2 salt idx
  clear hsub
  obtain ⟨sInit, hsInit_pc, hsInit_reg, hsInit_x3, hsInit_x10, hsInit_x11, hsInit_lo, hsInit_out, hsInit_ex⟩ :=
    leaf_init_spec packed data subBase hInit_b (by simpa only [leafInitBlock, List.length_cons, List.length_nil] using hbd_sub 13 (by decide)) state hpc hx21
  obtain ⟨sCp1, hCp1_pc, hCp1_reg, hCp1_hi, hCp1_out, hCp1_ex⟩ :=
    leaf_cp_loop packed data (subBase + 13) (by omega) (by simpa only [Nat.add_assoc] using hbd_sub 19 (by decide)) 0 (Or.inl rfl)
      hCp1_b (by simpa only [Nat.add_assoc] using hCp1Br_b) entryPtr hE_al hE_rg hE_disj sInit hsInit_pc entry
      (fun w hw => (hsInit_out _ (fun j hj => hE_disj w hw j (by omega))).trans (hE_w w hw))
      ((hsInit_reg .x8 (by decide)).trans hx8) ((hsInit_reg .x21 (by decide)).trans hx21) hsInit_x10 hsInit_x11
  let sP1Pre := leafPerm1Setup.foldl execInstrBr sCp1
  have hP1Pre_pc : sP1Pre.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 24)) := by
    rw [pc_foldl_linear leafPerm1Setup sCp1 (by decide), hCp1_pc, ← BitVec.ofNat_add]; congr 1
  have hP1Pre_mem : ∀ a, sP1Pre.getMem a = sCp1.getMem a := fun a => by
    simp only [sP1Pre, leafPerm1Setup, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hP1Pre_reg : ∀ r, r ∉ [Reg.x5, .x10, .x11, .x12, .x13] → sP1Pre.getReg r = sCp1.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved leafPerm1Setup sCp1 r (reg_not_in_block leafPerm1Setup [.x5, .x10, .x11, .x12, .x13] (by decide) r hr)
  have hP1Pre_x21 : sCp1.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := (hCp1_reg .x21 (by decide)).trans ((hsInit_reg .x21 (by decide)).trans hx21)
  have hP1Pre_abi : sP1Pre.getReg .x5 = 0#64 ∧ sP1Pre.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO ∧
      sP1Pre.getReg .x11 = 200#64 ∧ sP1Pre.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO ∧ sP1Pre.getReg .x13 = 1#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [sP1Pre, leafPerm1Setup, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hP1Pre_x21, ls_se12_0, BitVec.add_zero]
    all_goals decide
  have hP1Pre_in : readBuffer sP1Pre SCRATCH_IO 200 = leafPermIn0 entry := by
    apply readBuffer_200_eq_of_words sP1Pre SCRATCH_IO scratch_io_al _ (fun j hj => ?_)
    rw [hP1Pre_mem, wordOf1600_leafPermIn0 entry j hj]
    by_cases h9 : j < 9
    · rw [hCp1_out _ (fun k hk => ls_io_ne (by omega) (by omega) (by omega)), hsInit_lo j h9]
      by_cases h8 : j < 8 <;> simp [h8, show j = 8 ↔ ¬ (j < 8) by omega]
    · simp only [show ¬ (j < 8) by omega, show j ≠ 8 by omega, ↓reduceIte]
      rw [show SCRATCH_IO + 8 * j = SCRATCH_IO + 8 * (9 + (j - 9)) by omega, hCp1_hi (j - 9) (by omega)]
      unfold wordOfEntry; simp
  have hcont : ∀ s1 : PermState,
      ∃ fn1 : PermState → Digest → Digest → Digest → Digest → Digest → Digest → Digest → Digest → Digest → MachineState,
        (∀ s2 y0 y1 y2 y3 y4 y5 y6 y7 y8, LeafHashPost state (fn1 s2 y0 y1 y2 y3 y4 y5 y6 y7 y8) (reduce21 y8)) ∧
        ∀ fuel allowCoins,
          execute ⟨decode 32 packed, data⟩ (166 + fuel) (writeBits sP1Pre (BitVec.ofNat 64 SCRATCH_IO) s1) allowCoins =
            (do let s2 ← permQ (leafPermIn1 s1 entry)
                let y0 ← compQ (leafCall0Input (out256 s2) salt idx)
                let y1 ← compQ (hardenInput y0 (BitVec.ofNat 8 0x20))
                let y2 ← compQ (hardenInput y1 (BitVec.ofNat 8 0x21))
                let y3 ← compQ (hardenInput y2 (BitVec.ofNat 8 0x22))
                let y4 ← compQ (hardenInput y3 (BitVec.ofNat 8 0x23))
                let y5 ← compQ (hardenInput y4 (BitVec.ofNat 8 0x24))
                let y6 ← compQ (hardenInput y5 (BitVec.ofNat 8 0x25))
                let y7 ← compQ (hardenInput y6 (BitVec.ofNat 8 0x26))
                let y8 ← compQ (hardenInput y7 (BitVec.ofNat 8 0x27))
                let res ← execute ⟨decode 32 packed, data⟩ fuel (fn1 s2 y0 y1 y2 y3 y4 y5 y6 y7 y8) allowCoins
                return res.charge 239 10) := by
    intro s1
    let sP1 := writeBits sP1Pre (BitVec.ofNat 64 SCRATCH_IO) s1
    have hP1_pc : sP1.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 25)) := by rw [writeBits_pc, hP1Pre_pc, pc_add_4]; congr 1
    have hP1_reg : ∀ r, sP1.getReg r = sP1Pre.getReg r := writeBits_register sP1Pre _ s1
    have hP1_w := writeBits_1600_getMem sP1Pre SCRATCH_IO scratch_io_al (by unfold SCRATCH_IO; omega) s1
    have hP1_out : ∀ a, (∀ k < 25, a ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) → sP1.getMem a = state.getMem a := fun a ha => by
      rw [hP1_w.2 a ha, hP1Pre_mem, hCp1_out a (fun j hj => ha (9 + j) (by omega)), hsInit_out a (fun j hj => ha j (by omega))]
    let sCp2In := leafCp2Init.foldl execInstrBr sP1
    have hCp2In_pc : sCp2In.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 27)) := by
      rw [pc_foldl_linear leafCp2Init sP1 (by decide), hP1_pc, ← BitVec.ofNat_add]; congr 1
    have hCp2In_mem : ∀ a, sCp2In.getMem a = sP1.getMem a := fun a => by
      simp only [sCp2In, leafCp2Init, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hCp2In_reg : ∀ r, r ∉ [Reg.x10, .x11] → sCp2In.getReg r = sP1.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved leafCp2Init sP1 r (reg_not_in_block leafCp2Init [.x10, .x11] (by decide) r hr)
    have hCp2In_10 : sCp2In.getReg .x10 = BitVec.ofNat 64 0 := by
      simp only [sCp2In, leafCp2Init, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have hCp2In_11 : sCp2In.getReg .x11 = BitVec.ofNat 64 128 := by
      simp only [sCp2In, leafCp2Init, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have hCp2In_x8 : sCp2In.getReg .x8 = BitVec.ofNat 64 entryPtr :=
      (hCp2In_reg .x8 (by decide)).trans ((hP1_reg .x8).trans ((hP1Pre_reg .x8 (by decide)).trans ((hCp1_reg .x8 (by decide)).trans ((hsInit_reg .x8 (by decide)).trans hx8))))
    have hCp2In_x21 : sCp2In.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO :=
      (hCp2In_reg .x21 (by decide)).trans ((hP1_reg .x21).trans ((hP1Pre_reg .x21 (by decide)).trans hP1Pre_x21))
    obtain ⟨sCp2, hCp2_pc, hCp2_reg, hCp2_hi, hCp2_out, hCp2_ex⟩ :=
      leaf_cp_loop packed data (subBase + 27) (by omega) (by simpa only [Nat.add_assoc] using hbd_sub 33 (by decide)) 128 (Or.inr rfl)
        hCp2_b (by simpa only [Nat.add_assoc] using hCp2Br_b) entryPtr hE_al hE_rg hE_disj sCp2In hCp2In_pc entry
        (fun w hw => (hCp2In_mem _).trans ((hP1_out _ (hE_disj w hw)).trans (hE_w w hw)))
        hCp2In_x8 hCp2In_x21 hCp2In_10 hCp2In_11
    let sP2Pre := leafPerm2Setup.foldl execInstrBr sCp2
    have hP2Pre_pc : sP2Pre.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 37)) := by
      rw [pc_foldl_linear leafPerm2Setup sCp2 (by decide), hCp2_pc, ← BitVec.ofNat_add]; congr 1
    have hP2Pre_mem : ∀ a, sP2Pre.getMem a = sCp2.getMem a := fun a => by
      simp only [sP2Pre, leafPerm2Setup, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hP2Pre_reg : ∀ r, r ∉ [Reg.x10, .x11, .x12, .x13] → sP2Pre.getReg r = sCp2.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved leafPerm2Setup sCp2 r (reg_not_in_block leafPerm2Setup [.x10, .x11, .x12, .x13] (by decide) r hr)
    have hP2Pre_x21 : sCp2.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := (hCp2_reg .x21 (by decide)).trans hCp2In_x21
    have hP2Pre_x5 : sP2Pre.getReg .x5 = 0#64 :=
      (hP2Pre_reg .x5 (by decide)).trans ((hCp2_reg .x5 (by decide)).trans ((hCp2In_reg .x5 (by decide)).trans ((hP1_reg .x5).trans hP1Pre_abi.1)))
    have hP2Pre_abi : sP2Pre.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO ∧ sP2Pre.getReg .x11 = 200#64 ∧
        sP2Pre.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO ∧ sP2Pre.getReg .x13 = 1#64 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals simp only [sP2Pre, leafPerm2Setup, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hP2Pre_x21, ls_se12_0, BitVec.add_zero]
      all_goals decide
    have hP2Pre_in : readBuffer sP2Pre SCRATCH_IO 200 = leafPermIn1 s1 entry := by
      apply readBuffer_200_eq_of_words sP2Pre SCRATCH_IO scratch_io_al _ (fun j hj => ?_)
      rw [hP2Pre_mem, wordOf1600_leafPermIn1 s1 entry j hj]
      by_cases h9 : j < 9
      · simp only [h9, ↓reduceIte]; rw [hCp2_out _ (fun k hk => ls_io_ne (by omega) (by omega) (by omega)), hCp2In_mem, hP1_w.1 j (by omega)]
      · simp only [h9, ↓reduceIte]; rw [show SCRATCH_IO + 8 * j = SCRATCH_IO + 8 * (9 + (j - 9)) by omega, hCp2_hi (j - 9) (by omega)]
        unfold wordOfEntry; simp
    have hP2_keep_pre : ∀ r, r ∉ [Reg.x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13] → sP2Pre.getReg r = state.getReg r := fun r hr =>
      (hP2Pre_reg r (ls_reg_not_mem_sub _ _ (by decide) r hr)).trans
        ((hCp2_reg r (ls_reg_not_mem_sub _ _ (by decide) r hr)).trans
          ((hCp2In_reg r (ls_reg_not_mem_sub _ _ (by decide) r hr)).trans
            ((hP1_reg r).trans ((hP1Pre_reg r (ls_reg_not_mem_sub _ _ (by decide) r hr)).trans
              ((hCp1_reg r (ls_reg_not_mem_sub _ _ (by decide) r hr)).trans
                (hsInit_reg r (ls_reg_not_mem_sub _ _ (by decide) r hr)))))))
    have hP2_x3_pre : sP2Pre.getReg .x3 = state.getReg .x1 :=
      (hP2Pre_reg .x3 (by decide)).trans ((hCp2_reg .x3 (by decide)).trans ((hCp2In_reg .x3 (by decide)).trans
        ((hP1_reg .x3).trans ((hP1Pre_reg .x3 (by decide)).trans ((hCp1_reg .x3 (by decide)).trans hsInit_x3)))))
    have hcont2 : ∀ s2 : PermState,
        ∃ fn9 : Digest → Digest → Digest → Digest → Digest → Digest → Digest → Digest → Digest → MachineState,
          (∀ y0 y1 y2 y3 y4 y5 y6 y7 y8, LeafHashPost state (fn9 y0 y1 y2 y3 y4 y5 y6 y7 y8) (reduce21 y8)) ∧
          ∀ fuel allowCoins,
            execute ⟨decode 32 packed, data⟩ (63 + fuel) (writeBits sP2Pre (BitVec.ofNat 64 SCRATCH_IO) s2) allowCoins =
              (do let y0 ← compQ (leafCall0Input (out256 s2) salt idx)
                  let y1 ← compQ (hardenInput y0 (BitVec.ofNat 8 0x20))
                  let y2 ← compQ (hardenInput y1 (BitVec.ofNat 8 0x21))
                  let y3 ← compQ (hardenInput y2 (BitVec.ofNat 8 0x22))
                  let y4 ← compQ (hardenInput y3 (BitVec.ofNat 8 0x23))
                  let y5 ← compQ (hardenInput y4 (BitVec.ofNat 8 0x24))
                  let y6 ← compQ (hardenInput y5 (BitVec.ofNat 8 0x25))
                  let y7 ← compQ (hardenInput y6 (BitVec.ofNat 8 0x26))
                  let y8 ← compQ (hardenInput y7 (BitVec.ofNat 8 0x27))
                  let res ← execute ⟨decode 32 packed, data⟩ fuel (fn9 y0 y1 y2 y3 y4 y5 y6 y7 y8) allowCoins
                  return res.charge 129 9) := by
      intro s2
      let sP2 := writeBits sP2Pre (BitVec.ofNat 64 SCRATCH_IO) s2
      have hP2_pc : sP2.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 38)) := by rw [writeBits_pc, hP2Pre_pc, pc_add_4]; congr 1
      have hP2_reg : ∀ r, sP2.getReg r = sP2Pre.getReg r := writeBits_register sP2Pre _ s2
      have hP2_w := writeBits_1600_getMem sP2Pre SCRATCH_IO scratch_io_al (by unfold SCRATCH_IO; omega) s2
      have hP2_keep : ∀ r, r ∉ [Reg.x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13] → sP2.getReg r = state.getReg r :=
        fun r hr => (hP2_reg r).trans (hP2_keep_pre r hr)
      exact hCall0H8 sP2 s2 hP2_pc ((hP2_reg .x3).trans hP2_x3_pre) ((hP2_reg .x5).trans hP2Pre_x5)
        ((hP2_keep .x15 (by decide)).trans hx15) ((hP2_keep .x16 (by decide)).trans hx16)
        ((hP2_keep .x17 (by decide)).trans hx17) ((hP2_keep .x21 (by decide)).trans hx21)
        ((hP2_keep .x22 (by decide)).trans hx22) hP2_keep (fun j hj => hP2_w.1 j (by omega))
        (fun a ha => by rw [hP2_w.2 a ha, hP2Pre_mem, hCp2_out a (fun j hj => ha (9 + j) (by omega)), hCp2In_mem, hP1_out a ha])
    choose fn1 hfn1 using hcont2
    refine ⟨fn1, fun s2 => (hfn1 s2).1, fun fuel allowCoins => ?_⟩
    rw [show 166 + fuel = leafCp2Init.length + (96 + (leafPerm2Setup.length + ((63 + fuel) + 1))) by change 166 + fuel = 2 + (96 + (4 + ((63 + fuel) + 1))); omega,
        execute_linear_block packed data (subBase + 25) leafCp2Init hCp2Init_b (by decide)
          (by simpa only [leafCp2Init, List.length_cons, List.length_nil, Nat.add_assoc] using hbd_sub 27 (by decide)) sP1 hP1_pc
          (fun i hi => by simp [leafCp2Init] at hi; interval_cases i <;> rfl),
        hCp2_ex,
        execute_linear_block packed data (subBase + 33) leafPerm2Setup hP2Set_b (by decide)
          (by simpa only [leafPerm2Setup, List.length_cons, List.length_nil, Nat.add_assoc] using hbd_sub 37 (by decide)) sCp2 hCp2_pc
          (fun i hi => by simp [leafPerm2Setup] at hi; interval_cases i <;> rfl),
        execute_perm_ecall_packed packed data (subBase + 37) (hcnt_sub 37 (by decide)) hP2Call_b (hbd_sub 37 (by decide))
          sP2Pre hP2Pre_pc hP2Pre_x5 hP2Pre_abi.2.2.2 hP2Pre_abi.2.1
          (by rw [hP2Pre_abi.1, scratch_io_toNat]; exact scratch_io_al)
          (by rw [hP2Pre_abi.2.2.1, scratch_io_toNat]; exact scratch_io_al)
          (by rw [hP2Pre_abi.1, scratch_io_toNat]; exact ls_io_rg200)
          (by rw [hP2Pre_abi.2.2.1, scratch_io_toNat]; exact ls_io_rg200) (63 + fuel) allowCoins,
        hP2Pre_abi.1, scratch_io_toNat, hP2Pre_abi.2.2.1, hP2Pre_in]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro s2; rw [(hfn1 s2).2]; simp only [bind_assoc, pure_bind]
    apply bind_congr; intro y0; apply bind_congr; intro y1; apply bind_congr; intro y2; apply bind_congr; intro y3
    apply bind_congr; intro y4; apply bind_congr; intro y5; apply bind_congr; intro y6; apply bind_congr; intro y7
    apply bind_congr; intro y8; apply bind_congr; intro res
    have hcy1 : blockCycles leafCp2Init = 2 := rfl
    have hcy2 : blockCycles leafPerm2Setup = 4 := rfl
    simp only [charge_charge, hcy1, hcy2]
  choose nextFn hnf using hcont
  refine ⟨nextFn, fun s1 => (hnf s1).1, fun fuel allowCoins => ?_⟩
  rw [show 281 + fuel = 13 + (96 + (leafPerm1Setup.length + ((166 + fuel) + 1))) by change 281 + fuel = 13 + (96 + (5 + ((166 + fuel) + 1))); omega,
      hsInit_ex, hCp1_ex,
      execute_linear_block packed data (subBase + 19) leafPerm1Setup hP1Set_b (by decide)
        (by simpa only [leafPerm1Setup, List.length_cons, List.length_nil, Nat.add_assoc] using hbd_sub 24 (by decide)) sCp1 hCp1_pc
        (fun i hi => by simp [leafPerm1Setup] at hi; interval_cases i <;> rfl),
      execute_perm_ecall_packed packed data (subBase + 24) (hcnt_sub 24 (by decide)) hP1Call_b (hbd_sub 24 (by decide))
        sP1Pre hP1Pre_pc hP1Pre_abi.1 hP1Pre_abi.2.2.2.2 hP1Pre_abi.2.2.1
        (by rw [hP1Pre_abi.2.1, scratch_io_toNat]; exact scratch_io_al)
        (by rw [hP1Pre_abi.2.2.2.1, scratch_io_toNat]; exact scratch_io_al)
        (by rw [hP1Pre_abi.2.1, scratch_io_toNat]; exact ls_io_rg200)
        (by rw [hP1Pre_abi.2.2.2.1, scratch_io_toNat]; exact ls_io_rg200) (166 + fuel) allowCoins,
      hP1Pre_abi.2.1, scratch_io_toNat, hP1Pre_abi.2.2.2.1, hP1Pre_in]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro s1; rw [(hnf s1).2]; simp only [bind_assoc, pure_bind]
  apply bind_congr; intro s2; apply bind_congr; intro y0; apply bind_congr; intro y1; apply bind_congr; intro y2
  apply bind_congr; intro y3; apply bind_congr; intro y4; apply bind_congr; intro y5; apply bind_congr; intro y6
  apply bind_congr; intro y7; apply bind_congr; intro y8; apply bind_congr; intro res
  have hcy1 : blockCycles leafPerm1Setup = 5 := rfl
  simp only [charge_charge, hcy1]

theorem sub_leaf_hash_map {count : Nat} {α : Type} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 66) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * subBase))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ w < 32, ∀ k < 25, BitVec.ofNat 64 (entryPtr + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (entry : Entry) (hE_w : ∀ w < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (salt : Salt) (idx : Index)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx15 : state.getReg .x15 = salt.extractLsb' 0 64)
    (hx16 : state.getReg .x16 = (0#11) ++ salt.extractLsb' 64 53)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 idx.val)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 21#64)
    (fuel : Nat) (allowCoins : Bool)
    (proj : Execution → α) (hproj : ∀ e c o, proj (e.charge c o) = proj e)
    (cont : Digest → OracleComp World α)
    (hcont : ∀ s' d, LeafHashPost state s' d → proj <$> execute ⟨decode 32 packed, data⟩ fuel s' allowCoins = cont d) :
    proj <$> execute ⟨decode 32 packed, data⟩ (281 + fuel) state allowCoins =
      (leafDigestQ salt idx entry >>= cont) := by
  obtain ⟨nextFn, hpost, hex⟩ := sub_leaf_hash_spec packed data subBase hsub hbound state hpc entryPtr hE_al hE_rg hE_disj
    entry hE_w salt idx hx8 hx15 hx16 hx17 hx21 hx22
  rw [hex fuel allowCoins]
  unfold leafDigestQ leafDigestWithEH leafEHashQ harden8Q
  simp only [map_bind, bind_assoc, pure_bind, map_pure, hproj]
  apply bind_congr; intro s1; apply bind_congr; intro s2; apply bind_congr; intro y0
  apply bind_congr; intro y1; apply bind_congr; intro y2; apply bind_congr; intro y3; apply bind_congr; intro y4
  apply bind_congr; intro y5; apply bind_congr; intro y6; apply bind_congr; intro y7; apply bind_congr; intro y8
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using hcont _ _ (hpost s1 s2 y0 y1 y2 y3 y4 y5 y6 y7 y8)

/-- Deterministic `oracle.run` form of `ck_sub_leaf_hash` matching `leafDigest`. -/
theorem sub_leaf_hash_oracle {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasLeafSubroutine packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 66) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * subBase))
    (entryPtr : Nat) (hE_al : entryPtr % 8 = 0) (hE_rg : entryPtr + 256 ≤ MEMORY_BYTES)
    (hE_disj : ∀ w < 32, ∀ k < 25, BitVec.ofNat 64 (entryPtr + 8 * w) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (entry : Entry) (hE_w : ∀ w < 32, state.getMem (BitVec.ofNat 64 (entryPtr + 8 * w)) = wordOfEntry entry w)
    (salt : Salt) (idx : Index)
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 entryPtr)
    (hx15 : state.getReg .x15 = salt.extractLsb' 0 64)
    (hx16 : state.getReg .x16 = (0#11) ++ salt.extractLsb' 64 53)
    (hx17 : state.getReg .x17 = BitVec.ofNat 64 idx.val)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 21#64)
    (oracle : Oracle) (fuel : Nat) (allowCoins : Bool) :
    ∃ s', LeafHashPost state s' (leafDigest oracle.compression oracle.permutation salt idx entry) ∧
      oracle.run (execute ⟨decode 32 packed, data⟩ (281 + fuel) state allowCoins) =
        (fun r => (r.1.charge 361 11, 11 + r.2)) <$>
          oracle.run (execute ⟨decode 32 packed, data⟩ fuel s' allowCoins) := by
  obtain ⟨nextFn, hpost, hex⟩ := sub_leaf_hash_spec packed data subBase hsub hbound state hpc entryPtr hE_al hE_rg hE_disj
    entry hE_w salt idx hx8 hx15 hx16 hx17 hx21 hx22
  set s1 := oracle.permutation (leafPermIn0 entry)
  set s2 := oracle.permutation (leafPermIn1 s1 entry)
  set y0 := oracle.compression (leafCall0Input (out256 s2) salt idx)
  set y1 := oracle.compression (hardenInput y0 (BitVec.ofNat 8 0x20))
  set y2 := oracle.compression (hardenInput y1 (BitVec.ofNat 8 0x21))
  set y3 := oracle.compression (hardenInput y2 (BitVec.ofNat 8 0x22))
  set y4 := oracle.compression (hardenInput y3 (BitVec.ofNat 8 0x23))
  set y5 := oracle.compression (hardenInput y4 (BitVec.ofNat 8 0x24))
  set y6 := oracle.compression (hardenInput y5 (BitVec.ofNat 8 0x25))
  set y7 := oracle.compression (hardenInput y6 (BitVec.ofNat 8 0x26))
  set y8 := oracle.compression (hardenInput y7 (BitVec.ofNat 8 0x27))
  have hleaf : reduce21 y8 = leafDigest oracle.compression oracle.permutation salt idx entry := rfl
  refine ⟨nextFn s1 s2 y0 y1 y2 y3 y4 y5 y6 y7 y8, hleaf ▸ hpost s1 s2 y0 y1 y2 y3 y4 y5 y6 y7 y8, ?_⟩
  rw [hex fuel allowCoins]
  rw [oracle_run_permQ_bind, oracle_run_permQ_bind, oracle_run_compQ_bind,
      oracle_run_compQ_bind, oracle_run_compQ_bind, oracle_run_compQ_bind, oracle_run_compQ_bind,
      oracle_run_compQ_bind, oracle_run_compQ_bind, oracle_run_compQ_bind, oracle_run_compQ_bind,
      oracle_run_bind_pure_charge]
  simp only [Functor.map_map]
  congr 1; funext ⟨e, c⟩; simp only [Function.comp_def]; congr 1; omega

end CommitGolfCandidate
