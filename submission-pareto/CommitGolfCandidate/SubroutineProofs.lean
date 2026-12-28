import CommitGolfCandidate.Programs
import CommitGolfCandidate.WriteMemory
import CommitGolfCandidate.SpecScheme

/-! Reusable linear-block execution engine and exact RV64IM proofs for the three
subroutines shared verbatim by `commit` (at instruction index 117) and `check`
(at instruction index 361):
  - `sub_harden4`     (+133 .. +159, 27 static insns, 27 steps, 58 cy, 4 comp calls)
  - `sub_pack_pair31` (+160 .. +196, 37 static insns, 37 steps, 44 cy, 1 comp call)
  - `sub_leaf_hash`   (+0   .. +132, 133 static insns + sub_harden4, 160 steps, 247 cy, 12 comp calls) -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

/-! ### Universal Linear-Block Execution Engine -/

/-- Instructions that unconditionally advance `pc` by `+4` and never trap except via `memAccess`. -/
def isLinearInstr : Instr → Bool
  | .ADD .. | .SUB .. | .SLL .. | .SRL .. | .SRA .. | .AND .. | .OR .. | .XOR ..
  | .SLT .. | .SLTU .. | .ADDI .. | .ANDI .. | .ORI .. | .XORI .. | .SLTI .. | .SLTIU ..
  | .SLLI .. | .SRLI .. | .SRAI .. | .LUI .. | .AUIPC ..
  | .LD .. | .SD .. | .LW .. | .LWU .. | .SW .. | .LB .. | .LH .. | .LBU .. | .LHU .. | .SB .. | .SH ..
  | .MUL .. | .MULH .. | .MULHSU .. | .MULHU .. | .DIV .. | .DIVU .. | .REM .. | .REMU .. => true
  | _ => false

theorem ordinaryStep_of_linear (state : MachineState) (ins : Instr)
    (hlin : isLinearInstr ins = true)
    (hmem : memoryArgumentsValid state ins = true) :
    ordinaryStep state (.base ins) = some (execInstrBr state ins) := by
  cases ins <;> simp_all [isLinearInstr, ordinaryStep]

theorem pc_execInstrBr_of_linear (state : MachineState) (ins : Instr)
    (hlin : isLinearInstr ins = true) :
    (execInstrBr state ins).pc = state.pc + 4 := by
  cases ins <;> simp_all [isLinearInstr, execInstrBr, MachineState.setPC]

/-- Division-based `Packed.get` avoiding O(2048)-deep kernel `Nat.shiftRight` recursion. -/
def packedGetDiv (bits : Nat) : {count : Nat} → Packed count → Fin count → BitVec bits
  | _, .chunk _ payload, index => BitVec.ofNat bits (payload / 2 ^ (bits * index.val))
  | _, @Packed.join leftCount rightCount left right, index =>
    if h : index.val < leftCount then packedGetDiv bits left ⟨index.val, h⟩
    else packedGetDiv bits right ⟨index.val - leftCount, by omega⟩

theorem packed_get_eq_getDiv (bits : Nat) : {count : Nat} → (p : Packed count) → (i : Fin count) →
    p.get bits i = packedGetDiv bits p i
  | _, .chunk _ _, _ => by simp only [Packed.get, packedGetDiv, Nat.shiftRight_eq_div_pow]
  | _, .join l r, _ => by
    simp only [Packed.get, packedGetDiv]
    split_ifs with h
    · exact packed_get_eq_getDiv bits l _
    · exact packed_get_eq_getDiv bits r _

/-- Check that a packed image decodes to `blk` starting at instruction index `baseIdx`. -/
def BlockMatches {count : Nat} (packed : Packed count) (baseIdx : Nat) (blk : List Instr) : Prop :=
  ∃ (h : baseIdx + blk.length ≤ count),
    ∀ (i : Fin blk.length),
      decodeInstruction (packedGetDiv 32 packed ⟨baseIdx + i.val, by omega⟩) = some (.base blk[i.val])

theorem BlockMatches.get {count : Nat} {packed : Packed count} {baseIdx : Nat} {blk : List Instr}
    (hm : BlockMatches packed baseIdx blk) (i : Nat) (hi : i < blk.length) :
    decodeInstruction (packed.get 32 ⟨baseIdx + i, by have := hm.1; omega⟩) = some (.base blk[i]) := by
  rw [packed_get_eq_getDiv]
  exact hm.2 ⟨i, hi⟩

theorem BlockMatches.tail {count : Nat} {packed : Packed count} {baseIdx : Nat}
    {ins : Instr} {rest : List Instr}
    (hm : BlockMatches packed baseIdx (ins :: rest)) :
    BlockMatches packed (baseIdx + 1) rest := by
  have hlen : baseIdx + 1 + rest.length ≤ count := by have := hm.1; simp at this; omega
  refine ⟨hlen, fun i => ?_⟩
  have h1 := hm.2 ⟨i.val + 1, by simp⟩
  simp only [List.getElem_cons_succ] at h1
  refine Eq.trans ?_ h1
  congr 1; congr 1
  exact Fin.ext (by dsimp; omega)

/-- Total cycle cost of a list of base RV64IM instructions. -/
def blockCycles (blk : List Instr) : Nat :=
  (blk.map fun ins => instructionCycles (.base ins)).sum

/-- Execute an entire linear basic block in one step, automatically advancing PC by `4 * blk.length`. -/
theorem execute_linear_block {count : Nat} (packed : Packed count) (data : List Byte)
    (baseIdx : Nat) (blk : List Instr)
    (hmatch : BlockMatches packed baseIdx blk)
    (hlin : blk.all isLinearInstr = true)
    (hbound : 0x1000 + 4 * (baseIdx + blk.length) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * baseIdx))
    (hmem : ∀ (i : Nat) (hi : i < blk.length),
      memoryArgumentsValid ((blk.take i).foldl execInstrBr state) blk[i] = true)
    (fuel : Nat) (allowCoins : Bool) :
    execute ⟨decode 32 packed, data⟩ (blk.length + fuel) state allowCoins =
      (do let result ← execute ⟨decode 32 packed, data⟩ fuel (blk.foldl execInstrBr state) allowCoins
          return result.charge (blockCycles blk) 0) := by
  induction blk generalizing baseIdx state with
  | nil =>
    simp [blockCycles, Execution.charge]
  | cons ins rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hlin
    simp only [List.length_cons, blockCycles, List.map_cons, List.sum_cons, List.foldl_cons]
    have hidx_lt : baseIdx < count := by have := hmatch.1; simp at this; omega
    have hdec0 : decodeInstruction (packed.get 32 ⟨baseIdx, hidx_lt⟩) = some (.base ins) := by
      have h0 := hmatch.get 0 (by simp)
      simpa only [Nat.add_zero, List.getElem_cons_zero] using h0
    have hfetch0 : fetch ⟨decode 32 packed, data⟩ state = some (.base ins) := by
      unfold fetch
      have hpcNat : state.pc.toNat = 0x1000 + 4 * baseIdx := by
        rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hbound; omega)]
      have hcond : 0x1000 ≤ state.pc.toNat ∧ state.pc.toNat % 4 = 0 := by omega
      have hdiv : (state.pc.toNat - 0x1000) / 4 = baseIdx := by omega
      simp only [hcond, and_self, ↓reduceIte, hdiv]
      have hget : (decode 32 packed)[baseIdx]? = some (packed.get 32 ⟨baseIdx, hidx_lt⟩) := by
        rw [List.getElem?_eq_getElem (by simpa using hidx_lt)]
        simp [decode]
      rw [hget]
      exact hdec0
    have hstep0 : ordinaryStep state (.base ins) = some (execInstrBr state ins) := by
      have h0 := hmem 0 (by simp)
      simp only [List.take_zero, List.foldl_nil, List.getElem_cons_zero] at h0
      exact ordinaryStep_of_linear state ins hlin.1 h0
    have hpc1 : (execInstrBr state ins).pc = BitVec.ofNat 64 (0x1000 + 4 * (baseIdx + 1)) := by
      rw [pc_execInstrBr_of_linear state ins hlin.1, hpc]
      change BitVec.ofNat 64 (0x1000 + 4 * baseIdx) + BitVec.ofNat 64 4 = _
      rw [← BitVec.ofNat_add]
      congr 1
    have hmatch_rest : BlockMatches packed (baseIdx + 1) rest := hmatch.tail
    have hmem_rest : ∀ (i : Nat) (hi : i < rest.length),
        memoryArgumentsValid ((rest.take i).foldl execInstrBr (execInstrBr state ins)) rest[i] = true := by
      intro i hi
      have hi' := hmem (i + 1) (by simp; omega)
      simpa only [List.take_succ_cons, List.foldl_cons, List.getElem_cons_succ] using hi'
    rw [show rest.length + 1 + fuel = (rest.length + fuel) + 1 by omega]
    rw [execute_ordinary_step _ _ _ _ _ _ hfetch0 hstep0]
    rw [ih (baseIdx + 1) hmatch_rest hlin.2 (by simp at hbound; omega)
      (execInstrBr state ins) hpc1 hmem_rest]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro res
    cases res with
    | mk ex st cy ca =>
      simp only [Execution.charge, blockCycles, Nat.zero_add, Nat.add_assoc]

/-! ### Exact Shared Subroutine Instruction Blocks -/

def harden4InitBlock : List Instr :=
  [.SD .x21 .x0 32#12, .SD .x21 .x0 40#12, .SD .x21 .x0 48#12]

def harden4PreEcallBlock : List Instr :=
  [.SLLI .x6 .x14 56#6, .SD .x21 .x6 56#12]

def harden4Advance : List Instr := [.ADDI .x14 .x14 1#12]

def harden4EpilogueBlock : List Instr :=
  [.LD .x6 .x21 24#12, .SRLI .x7 .x6 35#6, .REMU .x7 .x7 .x22,
   .SLLI .x7 .x7 35#6, .SLLI .x6 .x6 29#6, .SRLI .x6 .x6 29#6,
   .OR .x6 .x6 .x7, .SD .x21 .x6 24#12]

def packPair31Block : List Instr :=
  [.LD .x6 .x15 0#12, .SD .x21 .x6 0#12,
   .LD .x6 .x15 8#12, .SD .x21 .x6 8#12,
   .LD .x6 .x15 16#12, .SD .x21 .x6 16#12,
   .LD .x6 .x15 24#12, .SD .x21 .x6 24#12,
   .LD .x6 .x16 0#12, .SD .x21 .x6 32#12,
   .LD .x6 .x16 8#12, .SD .x21 .x6 40#12,
   .LD .x6 .x16 16#12, .SD .x21 .x6 48#12,
   .LD .x28 .x16 24#12, .SLLI .x7 .x14 56#6, .OR .x6 .x28 .x7, .SD .x21 .x6 56#12,
   .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12,
   .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12,
   .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12,
   .ADDI .x5 .x0 0#12, .ADDI .x10 .x21 0#12, .ADDI .x11 .x0 64#12,
   .ADDI .x12 .x21 0#12, .ADDI .x13 .x0 0#12]

/-- Predicate that a packed image contains our shared `sub_harden4` and `sub_pack_pair31`
at offsets `subBase + 133` and `subBase + 160`. -/
structure HasCoreSubroutines {count : Nat} (packed : Packed count) (subBase : Nat) : Prop where
  hBound : subBase + 197 ≤ count
  hH4Init : BlockMatches packed (subBase + 133) harden4InitBlock
  hPre0 : BlockMatches packed (subBase + 136) harden4PreEcallBlock
  hCall0 : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 138, by omega⟩) = some (.base .ECALL)
  hInc0 : BlockMatches packed (subBase + 139) harden4Advance
  hPre1 : BlockMatches packed (subBase + 140) harden4PreEcallBlock
  hCall1 : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 142, by omega⟩) = some (.base .ECALL)
  hInc1 : BlockMatches packed (subBase + 143) harden4Advance
  hPre2 : BlockMatches packed (subBase + 144) harden4PreEcallBlock
  hCall2 : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 146, by omega⟩) = some (.base .ECALL)
  hInc2 : BlockMatches packed (subBase + 147) harden4Advance
  hPre3 : BlockMatches packed (subBase + 148) harden4PreEcallBlock
  hCall3 : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 150, by omega⟩) = some (.base .ECALL)
  hH4Epi : BlockMatches packed (subBase + 151) harden4EpilogueBlock
  hH4Ret : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 159, by omega⟩) = some (.base (.JALR .x0 .x1 0#12))
  hPPBlk : BlockMatches packed (subBase + 160) packPair31Block
  hPPEcall : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 195, by omega⟩) = some (.base .ECALL)
  hPPRet : decodeInstruction (packedGetDiv 32 packed ⟨subBase + 196, by omega⟩) = some (.base (.JALR .x0 .x1 0#12))

set_option exponentiation.threshold 2048 in
private theorem check_h4_init : BlockMatches CommitGolf.Artifact.checkCode (373 + 133) harden4InitBlock :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem check_h4_pre0 : BlockMatches CommitGolf.Artifact.checkCode (373 + 136) harden4PreEcallBlock :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem check_h4_inc0 : BlockMatches CommitGolf.Artifact.checkCode (373 + 139) harden4Advance :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem check_h4_pre1 : BlockMatches CommitGolf.Artifact.checkCode (373 + 140) harden4PreEcallBlock :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem check_h4_inc1 : BlockMatches CommitGolf.Artifact.checkCode (373 + 143) harden4Advance :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem check_h4_pre2 : BlockMatches CommitGolf.Artifact.checkCode (373 + 144) harden4PreEcallBlock :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem check_h4_inc2 : BlockMatches CommitGolf.Artifact.checkCode (373 + 147) harden4Advance :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem check_h4_pre3 : BlockMatches CommitGolf.Artifact.checkCode (373 + 148) harden4PreEcallBlock :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem check_h4_epi : BlockMatches CommitGolf.Artifact.checkCode (373 + 151) harden4EpilogueBlock :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem check_pp_0 : BlockMatches CommitGolf.Artifact.checkCode (373 + 160) (packPair31Block.take 9) :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem check_pp_1 : BlockMatches CommitGolf.Artifact.checkCode (373 + 169) ((packPair31Block.drop 9).take 9) :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem check_pp_2 : BlockMatches CommitGolf.Artifact.checkCode (373 + 178) ((packPair31Block.drop 18).take 9) :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem check_pp_3 : BlockMatches CommitGolf.Artifact.checkCode (373 + 187) (packPair31Block.drop 27) :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
private theorem check_pp_blk : BlockMatches CommitGolf.Artifact.checkCode (373 + 160) packPair31Block := by
  refine ⟨by decide, fun i => ?_⟩
  have hlt := i.isLt
  have hlen : packPair31Block.length = 35 := rfl
  by_cases h1 : i.val < 9
  · have h := check_pp_0.2 ⟨i.val, by simp [hlen]; omega⟩
    have hget : (packPair31Block.take 9)[i.val]'(by simp [hlen]; omega) = packPair31Block[i.val] := by
      simp [List.getElem_take]
    simpa only [hget] using h
  · by_cases h2 : i.val < 18
    · have h := check_pp_1.2 ⟨i.val - 9, by simp [hlen]; omega⟩
      have hidx : 373 + 169 + (i.val - 9) = 373 + 160 + i.val := by omega
      have hget : ((packPair31Block.drop 9).take 9)[i.val - 9]'(by simp [hlen]; omega) = packPair31Block[i.val] := by
        simp [List.getElem_take, List.getElem_drop, show 9 + (i.val - 9) = i.val by omega]
      simpa only [hidx, hget] using h
    · by_cases h3 : i.val < 27
      · have h := check_pp_2.2 ⟨i.val - 18, by simp [hlen]; omega⟩
        have hidx : 373 + 178 + (i.val - 18) = 373 + 160 + i.val := by omega
        have hget : ((packPair31Block.drop 18).take 9)[i.val - 18]'(by simp [hlen]; omega) = packPair31Block[i.val] := by
          simp [List.getElem_take, List.getElem_drop, show 18 + (i.val - 18) = i.val by omega]
        simpa only [hidx, hget] using h
      · have h := check_pp_3.2 ⟨i.val - 27, by simp [hlen]; omega⟩
        have hidx : 373 + 187 + (i.val - 27) = 373 + 160 + i.val := by omega
        have hget : (packPair31Block.drop 27)[i.val - 27]'(by simp [hlen]; omega) = packPair31Block[i.val] := by
          simp [List.getElem_drop, show 27 + (i.val - 27) = i.val by omega]
        simpa only [hidx, hget] using h

set_option exponentiation.threshold 2048 in
private theorem check_h4_call0 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨373 + 138, by decide⟩) = some (.base .ECALL) := rfl
set_option exponentiation.threshold 2048 in
private theorem check_h4_call1 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨373 + 142, by decide⟩) = some (.base .ECALL) := rfl
set_option exponentiation.threshold 2048 in
private theorem check_h4_call2 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨373 + 146, by decide⟩) = some (.base .ECALL) := rfl
set_option exponentiation.threshold 2048 in
private theorem check_h4_call3 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨373 + 150, by decide⟩) = some (.base .ECALL) := rfl
set_option exponentiation.threshold 2048 in
private theorem check_h4_ret : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨373 + 159, by decide⟩) = some (.base (.JALR .x0 .x1 0#12)) := rfl
set_option exponentiation.threshold 2048 in
private theorem check_pp_ecall : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨373 + 195, by decide⟩) = some (.base .ECALL) := rfl
set_option exponentiation.threshold 2048 in
private theorem check_pp_ret : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨373 + 196, by decide⟩) = some (.base (.JALR .x0 .x1 0#12)) := rfl

theorem check_has_core_subroutines : HasCoreSubroutines CommitGolf.Artifact.checkCode 373 :=
  ⟨by decide, check_h4_init, check_h4_pre0, check_h4_call0, check_h4_inc0, check_h4_pre1, check_h4_call1,
   check_h4_inc1, check_h4_pre2, check_h4_call2, check_h4_inc2, check_h4_pre3, check_h4_call3,
   check_h4_epi, check_h4_ret, check_pp_blk, check_pp_ecall, check_pp_ret⟩

/-! ### Word-Level Memory & Compression-Input Helpers -/

theorem setMem_getReg (state : MachineState) (addr val : Word) (r : Reg) :
    (state.setMem addr val).getReg r = state.getReg r := by
  cases r <;> rfl

theorem setReg_getMem (state : MachineState) (r : Reg) (val addr : Word) :
    (state.setReg r val).getMem addr = state.getMem addr := by
  cases r <;> rfl

theorem setPC_getMem (state : MachineState) (pc' addr : Word) :
    (state.setPC pc').getMem addr = state.getMem addr := rfl

private theorem alignToDword_base_add (base i : Nat) (halign : base % 8 = 0)
    (hbound : base + i < 2 ^ 64) :
    alignToDword (BitVec.ofNat 64 base + BitVec.ofNat 64 i) =
      BitVec.ofNat 64 (base + 8 * (i / 8)) := by
  rw [← BitVec.ofNat_add]
  unfold alignToDword
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base + 8 * (i / 8) < 2 ^ 64)]
  have hnot : (~~~7#64).toNat = 2 ^ 64 - 8 := by decide
  rw [hnot]
  have h1 : (base + i) &&& (2 ^ 64 - 8) = ((base + i) / 8) * 8 := by
    have hsplit : (base + i) = ((base + i) / 8) * 8 + (base + i) % 8 := by omega
    have hlow : (base + i) &&& 7 = (base + i) % 8 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod (base + i) 3
    have hadd : ((base + i) &&& (2 ^ 64 - 8)) + ((base + i) &&& 7) = base + i := by
      have hbv : (BitVec.ofNat 64 (base + i) &&& ~~~7#64) + (BitVec.ofNat 64 (base + i) &&& 7#64) =
          BitVec.ofNat 64 (base + i) := by
        have hdisj : (BitVec.ofNat 64 (base + i) &&& ~~~7#64) &&& (BitVec.ofNat 64 (base + i) &&& 7#64) = 0 := by
          ext k; simp only [BitVec.getElem_and, BitVec.getElem_not]; cases (7#64)[k] <;> simp
        have hor : (BitVec.ofNat 64 (base + i) &&& ~~~7#64) ||| (BitVec.ofNat 64 (base + i) &&& 7#64) =
            BitVec.ofNat 64 (base + i) := by
          ext k; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]; cases (7#64)[k] <;> simp
        rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, hor]
      have hnat := congrArg BitVec.toNat hbv
      rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hbound, hnot, show (7#64).toNat = 7 by decide] at hnat
      have hle1 : ((base + i) &&& (2 ^ 64 - 8)) ≤ base + i := Nat.and_le_left
      have hle2 : ((base + i) &&& 7) ≤ 7 := Nat.and_le_right
      have hlt : ((base + i) &&& (2 ^ 64 - 8)) + ((base + i) &&& 7) < 2 ^ 64 := by
        have hmul : (base + i) &&& (2 ^ 64 - 8) ≤ 2 ^ 64 - 8 := Nat.and_le_right
        omega
      rw [Nat.mod_eq_of_lt hlt] at hnat
      exact hnat
    omega
  rw [h1]; omega

/-- Writing a 256-bit compression reply to aligned `base` writes exact `wordOf256 d j`
to `base + 8*j` (`j < 4`) and leaves ALL other 64-bit memory words untouched. -/
theorem writeBits_256_getMem (state : MachineState) (base : Nat) (halign : base % 8 = 0)
    (hbound : base + 32 ≤ 2 ^ 64) (d : Digest) :
    (∀ j < 4, (writeBits state (BitVec.ofNat 64 base) d).getMem (BitVec.ofNat 64 (base + 8 * j)) =
      wordOf256 d j) ∧
    (∀ addr : Word, (∀ j < 4, addr ≠ BitVec.ofNat 64 (base + 8 * j)) →
      (writeBits state (BitVec.ofNat 64 base) d).getMem addr = state.getMem addr) := by
  constructor
  · intro j hj
    have hw := read_digest_word (writeBits state (BitVec.ofNat 64 base) d) base j halign hj
    have hd := write_bits_digest state base 0 d (by omega) (by omega)
    simp only [Nat.add_zero, Nat.mul_zero] at hd
    rw [← hw, hd]
    have hd256 : d.extractLsb' 0 256 = d := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
    rw [hd256]; rfl
  · intro addr hout
    unfold writeBits
    rw [setPC_getMem]
    have hfold : ∀ (idxs : List Nat) (st : MachineState),
        (∀ i ∈ idxs, i < 32) →
        (idxs.foldl (fun cur i => cur.setByte (BitVec.ofNat 64 base + BitVec.ofNat 64 i)
          (BitVec.ofNat 8 (d.toNat / 2 ^ (8 * i)))) st).getMem addr = st.getMem addr := by
      intro idxs
      induction idxs with
      | nil => intro st _; rfl
      | cons i rest ih =>
        intro st hlt
        rw [List.foldl_cons, ih _ (fun k hk => hlt k (by simp [hk]))]
        have hi : i < 32 := hlt i (by simp)
        unfold MachineState.setByte
        have hne : addr ≠ alignToDword (BitVec.ofNat 64 base + BitVec.ofNat 64 i) := by
          rw [alignToDword_base_add base i halign (by omega)]
          exact hout (i / 8) (by omega)
        exact MachineState.getMem_setMem_ne hne
    exact hfold (List.range ((256 + 7) / 8)) state (fun i hi => by
      have := List.mem_range.mp hi; omega)

private theorem toNat_ofWords4' (w0 w1 w2 w3 : Word64) :
    (ofWords4 w0 w1 w2 w3).toNat =
      w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192 := by
  unfold ofWords4
  simp only [BitVec.toNat_append, Nat.shiftLeft_eq]
  have hor1 : (w3.toNat * 2 ^ 64 ||| w2.toNat) = w3.toNat * 2 ^ 64 + w2.toNat := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt w2.isLt]
  rw [hor1]
  have hor2 : ((w3.toNat * 2 ^ 64 + w2.toNat) * 2 ^ 64 ||| w1.toNat) =
      (w3.toNat * 2 ^ 64 + w2.toNat) * 2 ^ 64 + w1.toNat := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt w1.isLt]
  rw [hor2]
  have hor3 : (((w3.toNat * 2 ^ 64 + w2.toNat) * 2 ^ 64 + w1.toNat) * 2 ^ 64 ||| w0.toNat) =
      ((w3.toNat * 2 ^ 64 + w2.toNat) * 2 ^ 64 + w1.toNat) * 2 ^ 64 + w0.toNat := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt w0.isLt]
  rw [hor3]; ring

theorem hardenInput_ofWords4 (y : Digest) (tag : Nat) (htag : tag < 256) :
    ofWords4 0#64 0#64 0#64 (BitVec.ofNat 64 tag <<< 56) ++ y =
      hardenInput y (BitVec.ofNat 8 tag) := by
  have hhi : (ofWords4 0#64 0#64 0#64 (BitVec.ofNat 64 tag <<< 56)).toNat =
      (BitVec.ofNat 8 tag ++ 0#248).toNat := by
    rw [toNat_ofWords4']
    have h1 : tag < 2 ^ 64 := lt_trans htag (by norm_num)
    have h2 : tag * 2 ^ 56 < 2 ^ 64 := by
      have : 256 * 2 ^ 56 = 2 ^ 64 := by norm_num
      nlinarith
    have h0_64 : (0#64).toNat = 0 := rfl
    have h0_248 : (0#248).toNat = 0 := rfl
    rw [h0_64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt h2, BitVec.toNat_append, h0_248,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag, Nat.or_zero, Nat.shiftLeft_eq]
    ring
  unfold hardenInput
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.toNat_append, hhi]

private theorem toNat_shift_or_56 (a b : Word64) (ha : a.toNat < 2 ^ 56) :
    (a ||| (b <<< 56)).toNat = a.toNat + (b.toNat % 256) * 2 ^ 56 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hmod : b.toNat * 2 ^ 56 % 2 ^ 64 = (b.toNat % 256) * 2 ^ 56 := by
    rw [show (2 : Nat) ^ 64 = 256 * 2 ^ 56 by norm_num, Nat.mul_mod_mul_right]
  rw [hmod, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha,
    Nat.shiftLeft_eq, Nat.add_comm]

theorem packPair31_ofWords8 (L R : Digest) (tag : Nat)
    (hL : L.extractLsb' 248 8 = 0#8) (hR : R.extractLsb' 248 8 = 0#8) (htag : tag < 256) :
    let l0 := wordOf256 L 0; let l1 := wordOf256 L 1; let l2 := wordOf256 L 2; let l3 := wordOf256 L 3
    let r0 := wordOf256 R 0; let r1 := wordOf256 R 1; let r2 := wordOf256 R 2; let r3 := wordOf256 R 3
    ofWords8 l0 l1 l2 l3 r0 r1 r2 (r3 ||| (BitVec.ofNat 64 tag <<< 56)) =
      packPair31 L R (BitVec.ofNat 8 tag) := by
  intro l0 l1 l2 l3 r0 r1 r2 r3
  have hdecomp : ∀ d : Digest, d.toNat =
      (wordOf256 d 0).toNat + (wordOf256 d 1).toNat * 2 ^ 64 +
      (wordOf256 d 2).toNat * 2 ^ 128 + (wordOf256 d 3).toNat * 2 ^ 192 := by
    intro d
    have hd : d.toNat < 2 ^ 256 := d.isLt
    have hw0 : (wordOf256 d 0).toNat = d.toNat % 2 ^ 64 := by
      simp [wordOf256, BitVec.extractLsb']
    have hw1 : (wordOf256 d 1).toNat = (d.toNat / 2 ^ 64) % 2 ^ 64 := by
      simp [wordOf256, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    have hw2 : (wordOf256 d 2).toNat = (d.toNat / 2 ^ 128) % 2 ^ 64 := by
      simp [wordOf256, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    have hw3 : (wordOf256 d 3).toNat = d.toNat / 2 ^ 192 := by
      simp only [wordOf256, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      apply Nat.mod_eq_of_lt
      have : d.toNat < 2 ^ 64 * 2 ^ 192 := by
        have hpow : 2 ^ 64 * 2 ^ 192 = 2 ^ 256 := by norm_num
        rw [hpow]; exact hd
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    rw [hw0, hw1, hw2, hw3]
    have h1 := Nat.div_add_mod d.toNat (2 ^ 64)
    have h2 := Nat.div_add_mod (d.toNat / 2 ^ 64) (2 ^ 64)
    have h3 := Nat.div_add_mod (d.toNat / 2 ^ 128) (2 ^ 64)
    have hd128 : (d.toNat / 2 ^ 64) / 2 ^ 64 = d.toNat / 2 ^ 128 := by
      rw [Nat.div_div_eq_div_mul]; congr 1
    have hd192 : (d.toNat / 2 ^ 128) / 2 ^ 64 = d.toNat / 2 ^ 192 := by
      rw [Nat.div_div_eq_div_mul]; congr 1
    rw [hd128] at h2; rw [hd192] at h3
    calc d.toNat
        = 2 ^ 64 * (d.toNat / 2 ^ 64) + d.toNat % 2 ^ 64 := h1.symm
      _ = 2 ^ 64 * (2 ^ 64 * (d.toNat / 2 ^ 128) + (d.toNat / 2 ^ 64) % 2 ^ 64) +
            d.toNat % 2 ^ 64 := by congr 1; congr 1; exact h2.symm
      _ = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * (d.toNat / 2 ^ 192) + (d.toNat / 2 ^ 128) % 2 ^ 64) +
            (d.toNat / 2 ^ 64) % 2 ^ 64) + d.toNat % 2 ^ 64 := by
          congr 1; congr 1; congr 1; congr 1; exact h3.symm
      _ = _ := by ring
  have hlt248 : ∀ d : Digest, d.extractLsb' 248 8 = 0#8 → d.toNat < 2 ^ 248 := by
    intro d hd
    have h0 := congrArg BitVec.toNat hd
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at h0
    have hdiv_lt : d.toNat / 2 ^ 248 < 256 := by
      have : d.toNat < 2 ^ 248 * 256 := by
        have hpow : 2 ^ 248 * 256 = 2 ^ 256 := by norm_num
        rw [hpow]; exact d.isLt
      exact Nat.div_lt_of_lt_mul this
    rw [Nat.mod_eq_of_lt hdiv_lt] at h0
    have h1 := Nat.div_add_mod d.toNat (2 ^ 248)
    have h2 := Nat.mod_lt d.toNat (by positivity : 0 < 2 ^ 248)
    have h0' : d.toNat / 2 ^ 248 = 0 := h0
    rw [h0', Nat.mul_zero, Nat.zero_add] at h1
    linarith
  have hL248 := hlt248 L hL
  have hR248 := hlt248 R hR
  have hLdec := hdecomp L
  have hRdec := hdecomp R
  have hl3_lt : l3.toNat < 2 ^ 56 := by
    have hpow : 2 ^ 56 * 2 ^ 192 = 2 ^ 248 := by norm_num
    nlinarith
  have hr3_lt : r3.toNat < 2 ^ 56 := by
    have hpow : 2 ^ 56 * 2 ^ 192 = 2 ^ 248 := by norm_num
    nlinarith
  have _hL248' := hL248
  apply BitVec.eq_of_toNat_eq
  unfold ofWords8 packPair31
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (ofWords4 _ _ _ _).isLt, Nat.shiftLeft_eq]
  rw [toNat_ofWords4', toNat_ofWords4']
  rw [toNat_shift_or_56 r3 (BitVec.ofNat 64 tag) hr3_lt]
  have htag64 : (BitVec.ofNat 64 tag).toNat % 256 = tag := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans htag (by norm_num)), Nat.mod_eq_of_lt htag]
  rw [htag64]
  have hrhs_R : (R.extractLsb' 0 248).toNat = R.toNat := by
    simp only [BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hR248
  have hrhs_t : (BitVec.ofNat 8 tag).toNat = tag := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag]
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt L.isLt, Nat.shiftLeft_eq,
      BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (R.extractLsb' 0 248).isLt, Nat.shiftLeft_eq,
      hrhs_R, hrhs_t, hLdec, hRdec]
  ring

/-! ### Part 2: Universal Single-Step, Preservation, Memory-Word & Shared Subroutine Proofs -/

/-- Execute any single non-ECALL base instruction fetched via `packedGetDiv`. -/
theorem execute_single_base {count : Nat} (packed : Packed count) (data : List Byte)
    (idx : Nat) (ins : Instr) (hi : idx < count)
    (hdec : decodeInstruction (packedGetDiv 32 packed ⟨idx, hi⟩) = some (.base ins))
    (hnot : ins ≠ .ECALL ∧ ins ≠ .EBREAK ∧ (∀ c r, ins ≠ .CSRS c r) ∧
            (∀ r w, ins ≠ .LI r w) ∧ (∀ r s, ins ≠ .MV r s) ∧ ins ≠ .NOP)
    (hbound : 0x1000 + 4 * idx < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hmem : memoryArgumentsValid state ins = true) (fuel : Nat) (allowCoins : Bool) :
    execute ⟨decode 32 packed, data⟩ (fuel + 1) state allowCoins =
      (do let res ← execute ⟨decode 32 packed, data⟩ fuel (execInstrBr state ins) allowCoins
          return res.charge (instructionCycles (.base ins)) 0) := by
  have hfetch : fetch ⟨decode 32 packed, data⟩ state = some (.base ins) := by
    unfold fetch
    have hpcNat : state.pc.toNat = 0x1000 + 4 * idx := by
      rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
    have hcond : 0x1000 ≤ state.pc.toNat ∧ state.pc.toNat % 4 = 0 := by omega
    have hdiv : (state.pc.toNat - 0x1000) / 4 = idx := by omega
    simp only [hcond, and_self, ↓reduceIte, hdiv]
    have hget : (decode 32 packed)[idx]? = some (packed.get 32 ⟨idx, hi⟩) := by
      rw [List.getElem?_eq_getElem (by simpa using hi)]
      simp [decode]
    rw [hget, packed_get_eq_getDiv]
    exact hdec
  have hstep : ordinaryStep state (.base ins) = some (execInstrBr state ins) := by
    cases ins <;> simp_all [ordinaryStep]
  exact execute_ordinary_step ⟨decode 32 packed, data⟩ (.base ins) state _ fuel allowCoins hfetch hstep

/-- Execute one compression ECALL fetched via `packedGetDiv`, yielding `compQ`. -/
theorem execute_compress_ecall_packed {count : Nat} (packed : Packed count) (data : List Byte)
    (idx : Nat) (hi : idx < count)
    (hdec : decodeInstruction (packedGetDiv 32 packed ⟨idx, hi⟩) = some (.base .ECALL))
    (hbound : 0x1000 + 4 * idx < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (ht0 : state.getReg .x5 = 0) (hkind : state.getReg .x13 = 0) (hlen : state.getReg .x11 = 64)
    (hsrc_al : (state.getReg .x10).toNat % 8 = 0) (hdst_al : (state.getReg .x12).toNat % 8 = 0)
    (hsrc_rg : (state.getReg .x10).toNat + 64 ≤ MEMORY_BYTES)
    (hdst_rg : (state.getReg .x12).toNat + 32 ≤ MEMORY_BYTES)
    (fuel : Nat) (allowCoins : Bool) :
    execute ⟨decode 32 packed, data⟩ (fuel + 1) state allowCoins =
      (do let answer ← compQ (readBuffer state (state.getReg .x10).toNat 64)
          let result ← execute ⟨decode 32 packed, data⟩ fuel
            (writeBits state (state.getReg .x12) answer) allowCoins
          return result.charge 8 1) := by
  have hfetch : fetch ⟨decode 32 packed, data⟩ state = some (.base .ECALL) := by
    unfold fetch
    have hpcNat : state.pc.toNat = 0x1000 + 4 * idx := by
      rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
    have hcond : 0x1000 ≤ state.pc.toNat ∧ state.pc.toNat % 4 = 0 := by omega
    have hdiv : (state.pc.toNat - 0x1000) / 4 = idx := by omega
    simp only [hcond, and_self, ↓reduceIte, hdiv]
    have hget : (decode 32 packed)[idx]? = some (packed.get 32 ⟨idx, hi⟩) := by
      rw [List.getElem?_eq_getElem (by simpa using hi)]
      simp [decode]
    rw [hget, packed_get_eq_getDiv]
    exact hdec
  exact execute_compress_ecall ⟨decode 32 packed, data⟩ state fuel allowCoins
    hfetch ht0 hkind hlen hsrc_al hdst_al hsrc_rg hdst_rg

/-- Execute one HALT ECALL fetched via `packedGetDiv`. -/
theorem execute_halt_ecall_packed {count : Nat} (packed : Packed count) (data : List Byte)
    (idx : Nat) (hi : idx < count)
    (hdec : decodeInstruction (packedGetDiv 32 packed ⟨idx, hi⟩) = some (.base .ECALL))
    (hbound : 0x1000 + 4 * idx < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (ht0 : state.getReg .x5 = 1) (fuel : Nat) (allowCoins : Bool) :
    execute ⟨decode 32 packed, data⟩ (fuel + 1) state allowCoins =
      pure { exit := if state.getReg .x10 = 0 then .success else .failure,
             state := state, cycles := 1, oracleCalls := 0 } := by
  have hfetch : fetch ⟨decode 32 packed, data⟩ state = some (.base .ECALL) := by
    unfold fetch
    have hpcNat : state.pc.toNat = 0x1000 + 4 * idx := by
      rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
    have hcond : 0x1000 ≤ state.pc.toNat ∧ state.pc.toNat % 4 = 0 := by omega
    have hdiv : (state.pc.toNat - 0x1000) / 4 = idx := by omega
    simp only [hcond, and_self, ↓reduceIte, hdiv]
    have hget : (decode 32 packed)[idx]? = some (packed.get 32 ⟨idx, hi⟩) := by
      rw [List.getElem?_eq_getElem (by simpa using hi)]
      simp [decode]
    rw [hget, packed_get_eq_getDiv]
    exact hdec
  exact execute_halt_ecall ⟨decode 32 packed, data⟩ state fuel allowCoins hfetch ht0

/-- Execute one RANDOM ECALL (`t0 = 2, allowCoins = true`) fetched via `packedGetDiv`. -/
theorem execute_random_ecall_packed {count : Nat} (packed : Packed count) (data : List Byte)
    (idx : Nat) (hi : idx < count)
    (hdec : decodeInstruction (packedGetDiv 32 packed ⟨idx, hi⟩) = some (.base .ECALL))
    (hbound : 0x1000 + 4 * idx < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (ht0 : state.getReg .x5 = 2)
    (hvalid : randomArgumentsValid state = true) (fuel : Nat) :
    execute ⟨decode 32 packed, data⟩ (fuel + 1) state true =
      (do let bytes := (state.getReg .x11).toNat
          let answer ← liftM ($ᵗ BitVec (8 * bytes) : ProbComp (BitVec (8 * bytes)))
          let result ← execute ⟨decode 32 packed, data⟩ fuel
            (writeBits state (state.getReg .x10) answer) true
          return result.charge (1 + (bytes + 7) / 8) 0) := by
  have hfetch : fetch ⟨decode 32 packed, data⟩ state = some (.base .ECALL) := by
    unfold fetch
    have hpcNat : state.pc.toNat = 0x1000 + 4 * idx := by
      rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
    have hcond : 0x1000 ≤ state.pc.toNat ∧ state.pc.toNat % 4 = 0 := by omega
    have hdiv : (state.pc.toNat - 0x1000) / 4 = idx := by omega
    simp only [hcond, and_self, ↓reduceIte, hdiv]
    have hget : (decode 32 packed)[idx]? = some (packed.get 32 ⟨idx, hi⟩) := by
      rw [List.getElem?_eq_getElem (by simpa using hi)]
      simp [decode]
    rw [hget, packed_get_eq_getDiv]
    exact hdec
  rw [execute, hfetch]
  have h20 : (2 : Word) ≠ 0 := by decide
  have h21 : (2 : Word) ≠ 1 := by decide
  simp only [ht0, h20, h21, hvalid, Bool.true_and, ↓reduceIte, decide_true]

/-! ### Generic Register & Memory Preservation Over Linear Blocks -/

theorem getReg_x0 (s : MachineState) : s.getReg .x0 = 0#64 := rfl

theorem setPC_pc (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
theorem setReg_pc (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).pc = s.pc := by
  cases r <;> rfl
theorem setMem_pc (s : MachineState) (a v : Word) : (s.setMem a v).pc = s.pc := rfl
theorem writeBits_pc {bits : Nat} (s : MachineState) (a : Word) (v : BitVec bits) :
    (writeBits s a v).pc = s.pc + 4 := rfl
theorem pc_add_4 (n : Nat) : BitVec.ofNat 64 n + 4 = BitVec.ofNat 64 (n + 4) :=
  (BitVec.ofNat_add (n := 64) n 4).symm
theorem bv64_add_zero (x : Word) : x + 0 = x := by simp
theorem bv64_zero_add (x : Word) : 0 + x = x := by simp
theorem pc_sub_bound {subBase k : Nat} (h : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (hk : k ≤ 197) : 0x1000 + 4 * (subBase + k) < 2 ^ 64 := by omega
theorem pc_sub_bound2 {subBase k len : Nat} (h : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (hk : k + len ≤ 197) : 0x1000 + 4 * (subBase + k + len) < 2 ^ 64 := by omega
theorem scratch_io_toNat : (BitVec.ofNat 64 SCRATCH_IO).toNat = SCRATCH_IO := by decide
theorem scratch_io_al : SCRATCH_IO % 8 = 0 := by decide
theorem scratch_io_rg64 : SCRATCH_IO + 64 ≤ MEMORY_BYTES := by decide
theorem scratch_io_rg32 : SCRATCH_IO + 32 ≤ MEMORY_BYTES := by decide

theorem getReg_setReg_if (s : MachineState) (rd r : Reg) (v : Word) :
    (s.setReg rd v).getReg r = if r = rd then (if rd = .x0 then 0#64 else v) else s.getReg r := by
  cases rd <;> cases r <;> simp [MachineState.setReg, MachineState.getReg]

theorem pc_foldl_linear (blk : List Instr) (state : MachineState)
    (hlin : blk.all isLinearInstr = true) :
    (blk.foldl execInstrBr state).pc = state.pc + BitVec.ofNat 64 (4 * blk.length) := by
  induction blk generalizing state with
  | nil => simp
  | cons i r ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hlin
    rw [List.foldl_cons, ih _ hlin.2, pc_execInstrBr_of_linear _ _ hlin.1]
    simp only [List.length_cons, BitVec.add_assoc]
    change state.pc + (BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * r.length)) = _
    rw [← BitVec.ofNat_add]; congr 2; omega

/-- Destination register written by an instruction, if any. -/
def instrDestReg : Instr → Option Reg
  | .ADD rd .. | .SUB rd .. | .SLL rd .. | .SRL rd .. | .SRA rd ..
  | .AND rd .. | .OR rd .. | .XOR rd .. | .SLT rd .. | .SLTU rd ..
  | .ADDI rd .. | .ANDI rd .. | .ORI rd .. | .XORI rd .. | .SLTI rd .. | .SLTIU rd ..
  | .SLLI rd .. | .SRLI rd .. | .SRAI rd .. | .LUI rd .. | .AUIPC rd ..
  | .LD rd .. | .LW rd .. | .LWU rd .. | .LB rd .. | .LH rd .. | .LBU rd .. | .LHU rd ..
  | .JAL rd .. | .JALR rd .. | .MV rd .. | .LI rd ..
  | .SUBW rd .. | .SRLW rd .. | .SLLIW rd .. | .SRLIW rd .. | .ADDIW rd ..
  | .MUL rd .. | .MULH rd .. | .MULHSU rd .. | .MULHU rd ..
  | .DIV rd .. | .DIVU rd .. | .REM rd .. | .REMU rd .. => some rd
  | _ => none

theorem getReg_execInstrBr_of_ne (state : MachineState) (ins : Instr) (r : Reg)
    (hne : instrDestReg ins ≠ some r) :
    (execInstrBr state ins).getReg r = state.getReg r := by
  have hsetByte : ∀ (s : MachineState) a b, (s.setByte a b).getReg r = s.getReg r := fun s a b => by
    unfold MachineState.setByte; exact setMem_getReg _ _ _ _
  have hsetHalf : ∀ (s : MachineState) a b, (s.setHalfword a b).getReg r = s.getReg r := fun s a b => by
    unfold MachineState.setHalfword; exact setMem_getReg _ _ _ _
  have hsetW32 : ∀ (s : MachineState) a b, (s.setWord32 a b).getReg r = s.getReg r := fun s a b => by
    unfold MachineState.setWord32; exact setMem_getReg _ _ _ _
  have hwriteWords : ∀ (s : MachineState) a ws, (s.writeWords a ws).getReg r = s.getReg r := fun s a ws => by
    induction ws generalizing s a with
    | nil => rfl
    | cons w rest ih => exact (ih _ _).trans (setMem_getReg _ _ _ _)
  cases ins <;> simp only [instrDestReg, ne_eq, Option.some.injEq] at hne
  all_goals
    simp only [execInstrBr]
    first
    | (rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne])
    | (rw [MachineState.getReg_setPC, setMem_getReg])
    | (rw [MachineState.getReg_setPC, hsetByte])
    | (rw [MachineState.getReg_setPC, hsetHalf])
    | (rw [MachineState.getReg_setPC, hsetW32])
    | (split_ifs <;> rw [MachineState.getReg_setPC])
    | (rw [MachineState.getReg_setPC]; unfold MachineState.execCsrs; exact hwriteWords _ _ _)
    | (rw [MachineState.getReg_setPC])

theorem foldl_execInstrBr_getReg_preserved (blk : List Instr) (state : MachineState) (r : Reg)
    (hpres : blk.all (fun ins => decide (instrDestReg ins ≠ some r)) = true) :
    (blk.foldl execInstrBr state).getReg r = state.getReg r := by
  induction blk generalizing state with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpres
    rw [List.foldl_cons, ih _ hpres.2, getReg_execInstrBr_of_ne _ _ _ hpres.1]

theorem reg_not_in_block (blk : List Instr) (clobbered : List Reg)
    (hchk : blk.all (fun ins => match instrDestReg ins with | none => true | some rd => decide (rd ∈ clobbered)) = true)
    (r : Reg) (hr : r ∉ clobbered) :
    blk.all (fun ins => decide (instrDestReg ins ≠ some r)) = true := by
  rw [List.all_eq_true] at hchk ⊢
  intro ins hins
  have h1 := hchk ins hins
  cases h : instrDestReg ins with
  | none => simp
  | some rd =>
    rw [h, decide_eq_true_eq] at h1
    simp only [decide_eq_true_eq, ne_eq, Option.some.injEq]
    rintro rfl
    exact hr h1

/-- Whether an instruction writes to memory. -/
def instrIsMemWrite : Instr → Bool
  | .SD .. | .SW .. | .SH .. | .SB .. | .CSRS .. => true
  | _ => false

theorem getMem_execInstrBr_of_no_write (state : MachineState) (ins : Instr) (addr : Word)
    (hnowr : instrIsMemWrite ins = false) :
    (execInstrBr state ins).getMem addr = state.getMem addr := by
  cases ins <;> simp only [instrIsMemWrite] at hnowr
  all_goals
    first
    | exact absurd hnowr (by decide)
    | (simp only [execInstrBr]; first | rfl | (rw [setPC_getMem, setReg_getMem]) | (split_ifs <;> rfl))

/-- Check that a linear block never modifies `baseReg` and only writes memory via `SD baseReg _ off`
for `off ∈ offs` (with `off < 2048`). -/
def writesOnlySD (baseReg : Reg) (offs : List Nat) (blk : List Instr) : Bool :=
  blk.all fun ins =>
    decide (instrDestReg ins ≠ some baseReg) &&
    match ins with
    | .SD rs1 _ imm => decide (rs1 = baseReg ∧ imm.toNat < 2048 ∧ imm.toNat ∈ offs)
    | _ => !instrIsMemWrite ins

theorem signExtend12_of_lt_2048 (imm : BitVec 12) (hlt : imm.toNat < 2048) :
    signExtend12 imm = BitVec.ofNat 64 imm.toNat := by
  unfold signExtend12
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h12 : i < 12
  · simp only [h12, ↓reduceIte, BitVec.getLsbD_eq_getElem]
    rw [BitVec.getElem_eq_testBit_toNat]
  · simp only [h12, ↓reduceIte]
    have hmsb : imm.msb = false := by
      rw [BitVec.msb_eq_decide]
      exact decide_eq_false (by change ¬ 2048 ≤ imm.toNat; omega)
    have hltpow : imm.toNat < 2 ^ i := by
      have : 2048 ≤ 2 ^ i := by
        calc 2048 = 2 ^ 11 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hbit : imm.toNat.testBit i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hltpow]
      rfl
    rw [hmsb, hbit]

theorem foldl_execInstrBr_getMem_outside_sd (baseReg : Reg) (offs : List Nat)
    (blk : List Instr) (state : MachineState) (addr : Word)
    (hchk : writesOnlySD baseReg offs blk = true)
    (hout : ∀ off ∈ offs, addr ≠ state.getReg baseReg + BitVec.ofNat 64 off) :
    (blk.foldl execInstrBr state).getMem addr = state.getMem addr := by
  induction blk generalizing state with
  | nil => rfl
  | cons ins rest ih =>
    unfold writesOnlySD at hchk
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hnb, hwr⟩, hrest⟩ := hchk
    have hbase' : (execInstrBr state ins).getReg baseReg = state.getReg baseReg :=
      getReg_execInstrBr_of_ne state ins baseReg hnb
    rw [List.foldl_cons, ih _ hrest (fun off hoff => by rw [hbase']; exact hout off hoff)]
    cases ins with
    | SD rs1 rs2 imm =>
      simp only [decide_eq_true_eq] at hwr
      obtain ⟨rfl, hlt, hmem⟩ := hwr
      simp only [execInstrBr, setPC_getMem]
      rw [signExtend12_of_lt_2048 imm hlt]
      exact MachineState.getMem_setMem_ne (hout imm.toNat hmem)
    | _ =>
      simp only [Bool.not_eq_true'] at hwr
      exact getMem_execInstrBr_of_no_write state _ addr hwr

/-! ### Alignment, Buffer-Word, `mask248`, `reduce17`, and `leafTail56` Helpers -/

theorem accessValid_8_of_aligned (addr : Nat) (hal : addr % 8 = 0) (hlt : addr + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 addr) 8 = true := by
  unfold accessValid rangeValid
  have hlt64 : addr < 2 ^ 64 := lt_of_le_of_lt (by omega : addr ≤ MEMORY_BYTES) (by decide)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hlt, hal⟩

theorem accessValid_1_of_lt (addr : Nat) (hlt : addr + 1 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 addr) 1 = true := by
  unfold accessValid rangeValid
  have hlt64 : addr < 2 ^ 64 := lt_of_le_of_lt (by omega : addr ≤ MEMORY_BYTES) (by decide)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, Nat.mod_one, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨hlt, trivial⟩

theorem readBuffer_32_eq_ofWords4 (state : MachineState) (base : Nat) (hal : base % 8 = 0) :
    readBuffer state base 32 =
      ofWords4 (state.getMem (BitVec.ofNat 64 base))
               (state.getMem (BitVec.ofNat 64 (base + 8)))
               (state.getMem (BitVec.ofNat 64 (base + 16)))
               (state.getMem (BitVec.ofNat 64 (base + 24))) :=
  read_digest_words state base hal

theorem readBuffer_64_eq_ofWords8 (state : MachineState) (base : Nat) (hal : base % 8 = 0) :
    readBuffer state base 64 =
      ofWords8 (state.getMem (BitVec.ofNat 64 base))
               (state.getMem (BitVec.ofNat 64 (base + 8)))
               (state.getMem (BitVec.ofNat 64 (base + 16)))
               (state.getMem (BitVec.ofNat 64 (base + 24)))
               (state.getMem (BitVec.ofNat 64 (base + 32)))
               (state.getMem (BitVec.ofNat 64 (base + 40)))
               (state.getMem (BitVec.ofNat 64 (base + 48)))
               (state.getMem (BitVec.ofNat 64 (base + 56))) := by
  rw [read_compression_halves state base hal,
    read_digest_words state (base + 32) (by omega),
    read_digest_words state base hal]
  simp only [ofWords8, ofWords4, Nat.add_assoc]

theorem wordOf256_ofWords4 (w0 w1 w2 w3 : Word64) :
    wordOf256 (ofWords4 w0 w1 w2 w3) 0 = w0 ∧
    wordOf256 (ofWords4 w0 w1 w2 w3) 1 = w1 ∧
    wordOf256 (ofWords4 w0 w1 w2 w3) 2 = w2 ∧
    wordOf256 (ofWords4 w0 w1 w2 w3) 3 = w3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold wordOf256 ofWords4; exact BitVec.extractLsb'_append_eq_right
  · unfold wordOf256 ofWords4
    exact (BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 64)).trans BitVec.extractLsb'_append_eq_right
  · unfold wordOf256 ofWords4
    exact (BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 128)).trans
      ((BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 64)).trans BitVec.extractLsb'_append_eq_right)
  · unfold wordOf256 ofWords4
    exact (BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 192)).trans
      ((BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 128)).trans BitVec.extractLsb'_append_eq_left)

theorem ofWords4_wordOf256 (d : Digest) :
    ofWords4 (wordOf256 d 0) (wordOf256 d 1) (wordOf256 d 2) (wordOf256 d 3) = d := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  unfold ofWords4 wordOf256
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : k < 64
  · simp only [h1, ↓reduceIte, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add]
  · by_cases h2 : k < 128
    · have c1 : k - 64 < 64 := by omega
      simp only [h1, c1, ↓reduceIte, decide_true, Bool.true_and]
      exact congrArg d.getLsbD (by omega)
    · by_cases h3 : k < 192
      · have c1 : ¬ (k - 64 < 64) := by omega
        have c2 : k - 64 - 64 < 64 := by omega
        simp only [h1, c1, c2, ↓reduceIte, decide_true, Bool.true_and]
        exact congrArg d.getLsbD (by omega)
      · have c1 : ¬ (k - 64 < 64) := by omega
        have c2 : ¬ (k - 64 - 64 < 64) := by omega
        have c3 : k - 64 - 64 - 64 < 64 := by omega
        simp only [h1, c1, c2, c3, ↓reduceIte, decide_true, Bool.true_and]
        exact congrArg d.getLsbD (by omega)

theorem reduce17_wordOf256 (d : Digest) :
    wordOf256 (reduce17 d) 0 = wordOf256 d 0 ∧
    wordOf256 (reduce17 d) 1 = wordOf256 d 1 ∧
    wordOf256 (reduce17 d) 2 = wordOf256 d 2 ∧
    wordOf256 (reduce17 d) 3 =
      (((wordOf256 d 3) <<< 29) >>> 29) ||| ((rv64_remu (wordOf256 d 3 >>> 35) 67#64) <<< 35) := by
  rw [← reduce17Words_eq d]
  unfold reduce17Words
  have hw := wordOf256_ofWords4 (wordOf256 d 0) (wordOf256 d 1) (wordOf256 d 2)
    (((wordOf256 d 3 <<< 29) >>> 29) ||| (((wordOf256 d 3 >>> 35) % 67#64) <<< 35))
  have hrem : rv64_remu (wordOf256 d 3 >>> 35) 67#64 = (wordOf256 d 3 >>> 35) % 67#64 := rfl
  rw [hrem]
  exact hw

theorem memValid_foldl_of_preserved (blk : List Instr) (state : MachineState)
    (hmem : ∀ ins ∈ blk, match ins with
      | .LD _ rs1 imm =>
          blk.all (fun i => decide (instrDestReg i ≠ some rs1)) = true ∧
          accessValid (state.getReg rs1 + signExtend12 imm) 8 = true
      | .SD rs1 _ imm =>
          blk.all (fun i => decide (instrDestReg i ≠ some rs1)) = true ∧
          accessValid (state.getReg rs1 + signExtend12 imm) 8 = true
      | .LBU _ rs1 imm =>
          blk.all (fun i => decide (instrDestReg i ≠ some rs1)) = true ∧
          accessValid (state.getReg rs1 + signExtend12 imm) 1 = true
      | .SB rs1 _ imm =>
          blk.all (fun i => decide (instrDestReg i ≠ some rs1)) = true ∧
          accessValid (state.getReg rs1 + signExtend12 imm) 1 = true
      | _ => ∀ s, memoryArgumentsValid s ins = true) :
    ∀ (i : Nat) (hi : i < blk.length),
      memoryArgumentsValid ((blk.take i).foldl execInstrBr state) blk[i] = true := by
  intro i hi
  have htake : ∀ r, blk.all (fun ins => decide (instrDestReg ins ≠ some r)) = true →
      ((blk.take i).foldl execInstrBr state).getReg r = state.getReg r := fun r hall => by
    apply foldl_execInstrBr_getReg_preserved
    rw [List.all_eq_true] at hall ⊢
    intro x hx; exact hall x (List.mem_of_mem_take hx)
  have hspec := hmem blk[i] (List.getElem_mem hi)
  cases hins : blk[i] with
  | LD rd rs1 imm =>
    rw [hins] at hspec
    simp only [memoryArgumentsValid, memAccess, htake rs1 hspec.1]
    exact hspec.2
  | SD rs1 rs2 imm =>
    rw [hins] at hspec
    simp only [memoryArgumentsValid, memAccess, htake rs1 hspec.1]
    exact hspec.2
  | LBU rd rs1 imm =>
    rw [hins] at hspec
    simp only [memoryArgumentsValid, memAccess, htake rs1 hspec.1]
    exact hspec.2
  | SB rs1 rs2 imm =>
    rw [hins] at hspec
    simp only [memoryArgumentsValid, memAccess, htake rs1 hspec.1]
    exact hspec.2
  | _ =>
    rw [hins] at hspec
    exact hspec _

theorem charge_charge (e : Execution) (c1 o1 c2 o2 : Nat) :
    (e.charge c1 o1).charge c2 o2 = e.charge (c1 + c2) (o1 + o2) := by
  cases e; simp only [Execution.charge]; congr 1 <;> omega

theorem pure_charge_eq (e : Execution) (c1 o1 c2 o2 : Nat) (hc : c1 = c2) (ho : o1 = o2) :
    (pure (e.charge c1 o1) : OracleComp World Execution) = pure (e.charge c2 o2) := by
  subst hc; subst ho; rfl

/-! ### Exact Specification of `sub_harden4` (`27` steps, `58` cy, `4` calls) -/

private theorem io_off_ne {a b : Nat} (ha : a < 64) (hb : b < 64) (hne : a ≠ b) :
    BitVec.ofNat 64 (SCRATCH_IO + a) ≠ BitVec.ofNat 64 (SCRATCH_IO + b) := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  have h1 : SCRATCH_IO + a < 2 ^ 64 := by unfold SCRATCH_IO; omega
  have h2 : SCRATCH_IO + b < 2 ^ 64 := by unfold SCRATCH_IO; omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hn
  omega

private theorem io_add_eq (off : Nat) :
    BitVec.ofNat 64 SCRATCH_IO + BitVec.ofNat 64 off = BitVec.ofNat 64 (SCRATCH_IO + off) :=
  (BitVec.ofNat_add (n := 64) SCRATCH_IO off).symm

private theorem se12_0 : signExtend12 0#12 = 0 := by decide
private theorem se12_1 : signExtend12 1#12 = BitVec.ofNat 64 1 := by decide
private theorem se12_4 : signExtend12 4#12 = BitVec.ofNat 64 4 := by decide
private theorem se12_8 : signExtend12 8#12 = BitVec.ofNat 64 8 := by decide
private theorem se12_16 : signExtend12 16#12 = BitVec.ofNat 64 16 := by decide
private theorem se12_24 : signExtend12 24#12 = BitVec.ofNat 64 24 := by decide
private theorem se12_32 : signExtend12 32#12 = BitVec.ofNat 64 32 := by decide
private theorem se12_40 : signExtend12 40#12 = BitVec.ofNat 64 40 := by decide
private theorem se12_48 : signExtend12 48#12 = BitVec.ofNat 64 48 := by decide
private theorem se12_56 : signExtend12 56#12 = BitVec.ofNat 64 56 := by decide

theorem oracle_run_compQ_bind (oracle : Oracle) (x : BitVec 512) {α : Type}
    (k : Digest → OracleComp World α) :
    oracle.run (compQ x >>= k) =
      (fun r => (r.1, 1 + r.2)) <$> oracle.run (k (oracle.compression x)) :=
  (oracle_run_public_bind oracle (.inl x) k).trans (by
    simp only [Oracle.answer, map_eq_bind_pure_comp, Function.comp_def]
    apply bind_congr; intro ⟨_, _⟩; rfl)

theorem oracle_run_bind_pure_charge (oracle : Oracle) (m : OracleComp World Execution) (c o : Nat) :
    oracle.run (m >>= fun res => pure (res.charge c o)) =
      (fun r => (r.1.charge c o, r.2)) <$> oracle.run m := by
  rw [oracle_run_bind]
  simp only [oracle_run_pure, map_eq_bind_pure_comp, pure_bind, Function.comp_def]
  apply bind_congr; intro ⟨_, _⟩
  simp only [Nat.add_zero]

def Harden4Post (state s' : MachineState) (d : Digest) : Prop :=
  s'.pc = (state.getReg .x1) &&& ~~~1#64 ∧
  (∀ j < 4, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d j) ∧
  (∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → s'.getMem addr = state.getMem addr) ∧
  (∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] → s'.getReg r = state.getReg r)

/-- Compression writes the digest and advances PC without changing the call registers. -/
def CompressionABI (s : MachineState) : Prop :=
  s.getReg .x5 = 0#64 ∧ s.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO ∧
  s.getReg .x11 = 64#64 ∧ s.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO ∧ s.getReg .x13 = 0#64

theorem CompressionABI.transfer {s t : MachineState} (h : CompressionABI s)
    (hp : ∀ r ∈ [Reg.x5, .x10, .x11, .x12, .x13], t.getReg r = s.getReg r) :
    CompressionABI t := by
  unfold CompressionABI
  rw [hp .x5 (by decide), hp .x10 (by decide), hp .x11 (by decide),
      hp .x12 (by decide), hp .x13 (by decide)]
  exact h

def harden4IterNext (inc : Bool) (state : MachineState) (d : Digest) : MachineState :=
  (if inc then harden4Advance else []).foldl execInstrBr
    (writeBits (harden4PreEcallBlock.foldl execInstrBr state) (BitVec.ofNat 64 SCRATCH_IO) d)

def harden4Next (state : MachineState) (y1 y2 y3 y4 : Digest) : MachineState :=
  let s0 := harden4InitBlock.foldl execInstrBr state
  let s1 := harden4IterNext true s0 y1
  let s2 := harden4IterNext true s1 y2
  let s3 := harden4IterNext true s2 y3
  let s4 := harden4IterNext false s3 y4
  execInstrBr (harden4EpilogueBlock.foldl execInstrBr s4) (.JALR .x0 .x1 0#12)

/-- One straight-line compression, optionally advancing the tag for the next round. -/
private theorem sub_harden4_iter {count : Nat} (packed : Packed count) (data : List Byte)
    (base : Nat) (inc : Bool)
    (hpre : BlockMatches packed base harden4PreEcallBlock)
    (hi : base + 2 < count)
    (hcall : decodeInstruction (packedGetDiv 32 packed ⟨base + 2, hi⟩) = some (.base .ECALL))
    (hnext : BlockMatches packed (base + 3) (if inc then harden4Advance else []))
    (hbound : 0x1000 + 4 * (base + 4) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (tag : Nat) (htag : tag < 256)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tag)
    (habi : CompressionABI state)
    (hzeros : state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 32)) = 0#64 ∧
              state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 40)) = 0#64 ∧
              state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 48)) = 0#64) :
    (∀ d, (harden4IterNext inc state d).pc =
      BitVec.ofNat 64 (0x1000 + 4 * (base + (if inc then 4 else 3)))) ∧
    (∀ d, (harden4IterNext inc state d).getReg .x21 = BitVec.ofNat 64 SCRATCH_IO) ∧
    (∀ d, (harden4IterNext inc state d).getReg .x14 = BitVec.ofNat 64 (tag + (if inc then 1 else 0))) ∧
    (∀ d, CompressionABI (harden4IterNext inc state d)) ∧
    (∀ d j, j < 4 → (harden4IterNext inc state d).getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d j) ∧
    (∀ d, (harden4IterNext inc state d).getMem (BitVec.ofNat 64 (SCRATCH_IO + 32)) = 0#64 ∧
          (harden4IterNext inc state d).getMem (BitVec.ofNat 64 (SCRATCH_IO + 40)) = 0#64 ∧
          (harden4IterNext inc state d).getMem (BitVec.ofNat 64 (SCRATCH_IO + 48)) = 0#64) ∧
    (∀ d addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
      (harden4IterNext inc state d).getMem addr = state.getMem addr) ∧
    (∀ d r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] →
      (harden4IterNext inc state d).getReg r = state.getReg r) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ ((if inc then 4 else 3) + fuel) state allowCoins =
        (do let d ← compQ (hardenInput (readBuffer state SCRATCH_IO 32) (BitVec.ofNat 8 tag))
            let res ← execute ⟨decode 32 packed, data⟩ fuel (harden4IterNext inc state d) allowCoins
            return res.charge (if inc then 11 else 10) 1) := by
  let y := readBuffer state SCRATCH_IO 32
  let sPre := harden4PreEcallBlock.foldl execInstrBr state
  have hPre_x21 : sPre.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO :=
    (foldl_execInstrBr_getReg_preserved harden4PreEcallBlock state .x21 (by decide)).trans hx21
  have hPre_x14 : sPre.getReg .x14 = BitVec.ofNat 64 tag :=
    (foldl_execInstrBr_getReg_preserved harden4PreEcallBlock state .x14 (by decide)).trans hx14
  have hPre_regs : CompressionABI sPre := by
    apply habi.transfer
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact foldl_execInstrBr_getReg_preserved harden4PreEcallBlock state _ (by decide)
  have hPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 2)) := by
    rw [pc_foldl_linear harden4PreEcallBlock state (by decide), hpc, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by simp only [harden4PreEcallBlock, List.length_cons, List.length_nil]; omega)
  have hPre_mem_out : ∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) →
      sPre.getMem addr = state.getMem addr := fun addr hne =>
    foldl_execInstrBr_getMem_outside_sd .x21 [56] harden4PreEcallBlock state addr (by decide)
      (by intro off hoff; simp at hoff; subst hoff; rw [hx21, io_add_eq]; exact hne)
  have hPre_w7 : sPre.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) = BitVec.ofNat 64 tag <<< 56 := by
    have h56 : signExtend12 56#12 = BitVec.ofNat 64 56 := by decide
    simp only [sPre, harden4PreEcallBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq,
      ↓reduceIte, hx21, hx14, h56, io_add_eq, MachineState.getMem_setMem_eq]
    rfl
  have hPre_buf64 : readBuffer sPre SCRATCH_IO 64 = hardenInput y (BitVec.ofNat 8 tag) := by
    rw [read_compression_halves sPre SCRATCH_IO (by unfold SCRATCH_IO; omega)]
    have hlo : readBuffer sPre SCRATCH_IO 32 = y :=
      read_digest_congr sPre state SCRATCH_IO (by unfold SCRATCH_IO; omega) fun i hi =>
        hPre_mem_out _ (io_off_ne (by omega) (by decide) (by omega))
    have hhi : readBuffer sPre (SCRATCH_IO + 32) 32 =
        ofWords4 0#64 0#64 0#64 (BitVec.ofNat 64 tag <<< 56) := by
      rw [readBuffer_32_eq_ofWords4 sPre (SCRATCH_IO + 32) (by unfold SCRATCH_IO; omega)]
      rw [show SCRATCH_IO + 32 + 8 = SCRATCH_IO + 40 by omega,
          show SCRATCH_IO + 32 + 16 = SCRATCH_IO + 48 by omega,
          show SCRATCH_IO + 32 + 24 = SCRATCH_IO + 56 by omega]
      rw [hPre_mem_out _ (io_off_ne (by decide) (by decide) (by decide)),
          hPre_mem_out _ (io_off_ne (by decide) (by decide) (by decide)),
          hPre_mem_out _ (io_off_ne (by decide) (by decide) (by decide)),
          hzeros.1, hzeros.2.1, hzeros.2.2, hPre_w7]
    rw [hlo, hhi]
    exact hardenInput_ofWords4 y tag htag
  have hPre_valid : ∀ (i : Nat) (hi : i < harden4PreEcallBlock.length),
      memoryArgumentsValid ((harden4PreEcallBlock.take i).foldl execInstrBr state)
        harden4PreEcallBlock[i] = true := by
    intro i hi
    simp only [harden4PreEcallBlock, List.length_cons, List.length_nil] at hi
    interval_cases i
    · rfl
    · simp only [harden4PreEcallBlock, List.take, List.foldl, List.getElem_cons_succ,
        List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21,
        se12_56, io_add_eq]
      exact accessValid_8_of_aligned (SCRATCH_IO + 56) (by unfold SCRATCH_IO; omega)
        (by unfold SCRATCH_IO MEMORY_BYTES; omega)
  let post := if inc then harden4Advance else []
  have hpost_lin : post.all isLinearInstr = true := by cases inc <;> rfl
  have hpost_len : post.length = if inc then 1 else 0 := by cases inc <;> rfl
  have hpost_pc : ∀ d : Digest, (writeBits sPre (BitVec.ofNat 64 SCRATCH_IO) d).pc =
      BitVec.ofNat 64 (0x1000 + 4 * (base + 3)) := by
    intro d
    rw [writeBits_pc, hPre_pc, pc_add_4]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hmem : ∀ d a, (harden4IterNext inc state d).getMem a =
      (writeBits sPre (BitVec.ofNat 64 SCRATCH_IO) d).getMem a := fun d a =>
    foldl_execInstrBr_getMem_outside_sd .x21 [] post _ a (by cases inc <;> rfl) (by simp)
  have hreg : ∀ d r, r ≠ .x14 → (harden4IterNext inc state d).getReg r = sPre.getReg r := by
    intro d r hr
    unfold harden4IterNext
    rw [foldl_execInstrBr_getReg_preserved _ _ _ (by cases inc <;> simp [harden4Advance, instrDestReg, hr.symm]),
        writeBits_register]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    unfold harden4IterNext
    rw [pc_foldl_linear post _ hpost_lin, hpost_pc, ← BitVec.ofNat_add, hpost_len]
    exact congrArg (BitVec.ofNat 64) (by split <;> omega)
  · intro d; rw [hreg _ _ (by decide), hPre_x21]
  · intro d
    cases inc
    · simp only [harden4IterNext, Bool.false_eq_true, ↓reduceIte, List.foldl_nil,
        writeBits_register, Nat.add_zero]
      exact hPre_x14
    · simp only [harden4IterNext, ↓reduceIte, harden4Advance, List.foldl_cons, List.foldl_nil,
        execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        writeBits_register, se12_1]
      rw [hPre_x14, ← BitVec.ofNat_add]
  · intro d
    apply hPre_regs.transfer
    intro r hr
    exact hreg d r (by intro he; subst r; simp at hr)
  · intro d j hj; rw [hmem]
    exact (writeBits_256_getMem sPre SCRATCH_IO (by unfold SCRATCH_IO; omega)
      (by unfold SCRATCH_IO; omega) d).1 j hj
  · -- words 4..6 still zero
    intro d
    have hno : ∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
        addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) →
        (harden4IterNext inc state d).getMem addr = state.getMem addr := fun addr h03 h7 => by
      rw [hmem,
          (writeBits_256_getMem sPre SCRATCH_IO (by unfold SCRATCH_IO; omega)
            (by unfold SCRATCH_IO; omega) d).2 addr h03,
          hPre_mem_out addr h7]
    refine ⟨?_, ?_, ?_⟩
    · rw [hno _ (fun j hj => io_off_ne (by decide) (by omega) (by omega)) (io_off_ne (by decide) (by decide) (by decide))]
      exact hzeros.1
    · rw [hno _ (fun j hj => io_off_ne (by decide) (by omega) (by omega)) (io_off_ne (by decide) (by decide) (by decide))]
      exact hzeros.2.1
    · rw [hno _ (fun j hj => io_off_ne (by decide) (by omega) (by omega)) (io_off_ne (by decide) (by decide) (by decide))]
      exact hzeros.2.2
  · -- outside memory preserved
    intro d addr hout
    rw [hmem,
        (writeBits_256_getMem sPre SCRATCH_IO (by unfold SCRATCH_IO; omega)
          (by unfold SCRATCH_IO; omega) d).2 addr (fun j hj => hout j (by omega)),
        hPre_mem_out addr (hout 7 (by decide))]
  · -- callee-saved registers preserved
    intro d r hr
    rw [hreg d r (by intro he; subst r; exact hr (by decide))]
    exact foldl_execInstrBr_getReg_preserved harden4PreEcallBlock state r
      (reg_not_in_block _ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] (by decide) r hr)
  · intro fuel allowCoins
    rw [show (if inc then 4 else 3) + fuel =
        harden4PreEcallBlock.length + ((post.length + fuel) + 1) by
          rw [hpost_len, show harden4PreEcallBlock.length = 2 by rfl]; split <;> omega]
    rw [execute_linear_block packed data base harden4PreEcallBlock hpre (by decide)
      (by change 0x1000 + 4 * (base + 2) < _; omega) state hpc hPre_valid]
    rw [execute_compress_ecall_packed packed data (base + 2) hi hcall (by omega) sPre hPre_pc hPre_regs.1 hPre_regs.2.2.2.2 hPre_regs.2.2.1
      (by rw [hPre_regs.2.1, scratch_io_toNat]; exact scratch_io_al)
      (by rw [hPre_regs.2.2.2.1, scratch_io_toNat]; exact scratch_io_al)
      (by rw [hPre_regs.2.1, scratch_io_toNat]; exact scratch_io_rg64)
      (by rw [hPre_regs.2.2.2.1, scratch_io_toNat]; exact scratch_io_rg32)]
    rw [hPre_regs.2.1, hPre_regs.2.2.2.1, scratch_io_toNat, hPre_buf64]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro d
    rw [execute_linear_block packed data (base + 3) post hnext hpost_lin
      (by rw [hpost_len]; split <;> omega) _ (hpost_pc d) (by
        intro i hi
        rw [hpost_len] at hi
        have hi0 : i = 0 := by split at hi <;> omega
        subst i
        cases inc <;> simp at hi
        rfl)]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro res
    have hcy : blockCycles harden4PreEcallBlock = 2 := rfl
    have hpcy : blockCycles post = if inc then 1 else 0 := by cases inc <;> rfl
    cases inc <;> simp only [charge_charge, hcy, hpcy, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- Complete direct specification of `sub_harden4`: 27 steps, 58 cycles, 4 compression queries -> `harden4Next`. -/
theorem sub_harden4_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasCoreSubroutines packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 133)))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 67#64)
    (habi : CompressionABI state)
    (tagBase : Nat) (htag : tagBase + 3 < 256)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tagBase) :
    (∀ y1 y2 y3 y4, Harden4Post state (harden4Next state y1 y2 y3 y4) (reduce17 y4)) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (27 + fuel) state allowCoins =
        (do let y1 ← compQ (hardenInput (readBuffer state SCRATCH_IO 32) (BitVec.ofNat 8 tagBase))
            let y2 ← compQ (hardenInput y1 (BitVec.ofNat 8 (tagBase + 1)))
            let y3 ← compQ (hardenInput y2 (BitVec.ofNat 8 (tagBase + 2)))
            let y4 ← compQ (hardenInput y3 (BitVec.ofNat 8 (tagBase + 3)))
            let res ← execute ⟨decode 32 packed, data⟩ fuel (harden4Next state y1 y2 y3 y4) allowCoins
            return res.charge 58 4) := by
  let y0 := readBuffer state SCRATCH_IO 32
  -- Step 1: harden4InitBlock (3 steps, 3 cy)
  let s0 := harden4InitBlock.foldl execInstrBr state
  have hs0_pc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 136)) := by
    rw [pc_foldl_linear harden4InitBlock state (by decide), hpc, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by simp only [harden4InitBlock, List.length_cons, List.length_nil]; omega)
  have hs0_x21 : s0.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO :=
    (foldl_execInstrBr_getReg_preserved harden4InitBlock state .x21 (by decide)).trans hx21
  have hs0_x14 : s0.getReg .x14 = BitVec.ofNat 64 tagBase :=
    (foldl_execInstrBr_getReg_preserved harden4InitBlock state .x14 (by decide)).trans hx14
  have hs0_abi : CompressionABI s0 := by
    apply habi.transfer
    intro r _
    exact foldl_execInstrBr_getReg_preserved harden4InitBlock state r (by simp [harden4InitBlock, instrDestReg])
  have hs0_zeros : s0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 32)) = 0#64 ∧
      s0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 40)) = 0#64 ∧
      s0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 48)) = 0#64 := by
    have h45 : BitVec.ofNat 64 (SCRATCH_IO + 32) ≠ BitVec.ofNat 64 (SCRATCH_IO + 40) :=
      io_off_ne (by decide) (by decide) (by decide)
    have h46 : BitVec.ofNat 64 (SCRATCH_IO + 32) ≠ BitVec.ofNat 64 (SCRATCH_IO + 48) :=
      io_off_ne (by decide) (by decide) (by decide)
    have h56 : BitVec.ofNat 64 (SCRATCH_IO + 40) ≠ BitVec.ofNat 64 (SCRATCH_IO + 48) :=
      io_off_ne (by decide) (by decide) (by decide)
    simp only [s0, harden4InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      setPC_getMem, setReg_getMem, MachineState.getReg_setPC, setMem_getReg, hx21,
      se12_32, se12_40,
      se12_48, io_add_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne h46, setPC_getMem, MachineState.getMem_setMem_ne h45, setPC_getMem, MachineState.getMem_setMem_eq]; rfl
    · rw [MachineState.getMem_setMem_ne h56, setPC_getMem, MachineState.getMem_setMem_eq]; rfl
    · rw [MachineState.getMem_setMem_eq]; rfl
  have hs0_mem_out : ∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
      s0.getMem addr = state.getMem addr := fun addr hout =>
    foldl_execInstrBr_getMem_outside_sd .x21 [32, 40, 48] harden4InitBlock state addr (by decide)
      (fun off hoff => by
        rw [hx21, io_add_eq]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl
        · exact hout 4 (by decide)
        · exact hout 5 (by decide)
        · exact hout 6 (by decide))
  have hs0_reg : ∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] →
      s0.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved harden4InitBlock state r
      (reg_not_in_block harden4InitBlock [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] (by decide) r hr)
  have hs0_y0 : readBuffer s0 SCRATCH_IO 32 = y0 :=
    read_digest_congr s0 state SCRATCH_IO (by unfold SCRATCH_IO; omega) fun j hj =>
      foldl_execInstrBr_getMem_outside_sd .x21 [32, 40, 48] harden4InitBlock state _ (by decide)
        (fun off hoff => by
          rw [hx21, io_add_eq]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          rcases hoff with rfl | rfl | rfl
          · exact io_off_ne (by omega) (by decide) (by omega)
          · exact io_off_ne (by omega) (by decide) (by omega)
          · exact io_off_ne (by omega) (by decide) (by omega))
  have hs0_valid : ∀ (i : Nat) (hi : i < harden4InitBlock.length),
      memoryArgumentsValid ((harden4InitBlock.take i).foldl execInstrBr state)
        harden4InitBlock[i] = true := by
    intro i hi
    simp only [harden4InitBlock, List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp only [harden4InitBlock, List.take, List.foldl, List.getElem_cons_zero,
        memoryArgumentsValid, memAccess, hx21, se12_32, io_add_eq]
      exact accessValid_8_of_aligned (SCRATCH_IO + 32) (by unfold SCRATCH_IO; omega)
        (by unfold SCRATCH_IO MEMORY_BYTES; omega)
    · simp only [harden4InitBlock, List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
        memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC, setMem_getReg, hx21,
        se12_40, io_add_eq]
      exact accessValid_8_of_aligned (SCRATCH_IO + 40) (by unfold SCRATCH_IO; omega)
        (by unfold SCRATCH_IO MEMORY_BYTES; omega)
    · simp only [harden4InitBlock, List.take, List.foldl, List.getElem_cons_succ, List.getElem_cons_zero,
        memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC, setMem_getReg, hx21,
        se12_48, io_add_eq]
      exact accessValid_8_of_aligned (SCRATCH_IO + 48) (by unfold SCRATCH_IO; omega)
        (by unfold SCRATCH_IO MEMORY_BYTES; omega)
  -- Epilogue + RET helper (9 steps, 12 cy)
  have hepi : ∀ (s4 : MachineState) (y4 : Digest),
      s4.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 151)) →
      s4.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO →
      s4.getReg .x22 = 67#64 →
      (∀ j < 4, s4.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y4 j) →
      (∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
        s4.getMem addr = state.getMem addr) →
      (∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] →
        s4.getReg r = state.getReg r) →
      Harden4Post state (execInstrBr (harden4EpilogueBlock.foldl execInstrBr s4) (.JALR .x0 .x1 0#12)) (reduce17 y4) ∧
      ∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (9 + fuel) s4 allowCoins =
          (do let res ← execute ⟨decode 32 packed, data⟩ fuel
                (execInstrBr (harden4EpilogueBlock.foldl execInstrBr s4) (.JALR .x0 .x1 0#12)) allowCoins
              return res.charge 12 0) := by
    intro s4 y4 h4_pc h4_21 h4_22 h4_out h4_mem h4_reg
    let sE := harden4EpilogueBlock.foldl execInstrBr s4
    let sR := execInstrBr sE (.JALR .x0 .x1 0#12)
    have hE_valid : ∀ (i : Nat) (hi : i < harden4EpilogueBlock.length),
        memoryArgumentsValid ((harden4EpilogueBlock.take i).foldl execInstrBr s4)
          harden4EpilogueBlock[i] = true := by
      apply memValid_foldl_of_preserved
      intro ins hins
      simp only [harden4EpilogueBlock, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (intro s; rfl)
        | (refine ⟨by decide, ?_⟩
           simp only [h4_21, se12_24, io_add_eq]
           exact accessValid_8_of_aligned (SCRATCH_IO + 24) (by unfold SCRATCH_IO; omega)
             (by unfold SCRATCH_IO MEMORY_BYTES; omega))
    have hE_pc : sE.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 159)) := by
      rw [pc_foldl_linear harden4EpilogueBlock s4 (by decide), h4_pc, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by simp only [harden4EpilogueBlock, List.length_cons, List.length_nil]; omega)
    have hE_reg : ∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] →
        sE.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved harden4EpilogueBlock s4 r
        (reg_not_in_block harden4EpilogueBlock [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] (by decide) r hr)).trans (h4_reg r hr)
    have hR_pc : sR.pc = (state.getReg .x1) &&& ~~~1#64 := by
      simp only [sR, execInstrBr, setPC_pc, se12_0, bv64_add_zero, hE_reg .x1 (by decide)]
    have hR_reg : ∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] →
        sR.getReg r = state.getReg r := fun r hr => by
      simp only [sR, execInstrBr, MachineState.getReg_setPC]
      by_cases h0 : r = .x0
      · subst h0; rfl
      · rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h0)]; exact hE_reg r hr
    have hE_mem_ne3 : ∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 24) →
        sE.getMem addr = s4.getMem addr := fun addr hne =>
      foldl_execInstrBr_getMem_outside_sd .x21 [24] harden4EpilogueBlock s4 addr (by decide)
        (fun off hoff => by simp at hoff; subst hoff; rw [h4_21, io_add_eq]; exact hne)
    have hE_w3 : sE.getMem (BitVec.ofNat 64 (SCRATCH_IO + 24)) = wordOf256 (reduce17 y4) 3 := by
      have hw := (reduce17_wordOf256 y4).2.2.2
      rw [hw]
      simp only [sE, harden4EpilogueBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq,
        ↓reduceIte, h4_21, h4_22, se12_24,
        io_add_eq, h4_out 3 (by decide), MachineState.getMem_setMem_eq]
      rfl
    have hR_out : ∀ j < 4, sR.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) =
        wordOf256 (reduce17 y4) j := by
      intro j hj
      rw [show sR.getMem _ = sE.getMem _ from getMem_execInstrBr_of_no_write sE _ _ rfl]
      have hred := reduce17_wordOf256 y4
      interval_cases j
      · rw [hE_mem_ne3 _ (io_off_ne (by decide) (by decide) (by decide)), h4_out 0 (by decide), hred.1]
      · rw [hE_mem_ne3 _ (io_off_ne (by decide) (by decide) (by decide)), h4_out 1 (by decide), hred.2.1]
      · rw [hE_mem_ne3 _ (io_off_ne (by decide) (by decide) (by decide)), h4_out 2 (by decide), hred.2.2.1]
      · exact hE_w3
    have hR_mem : ∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
        sR.getMem addr = state.getMem addr := fun addr hout => by
      rw [show sR.getMem addr = sE.getMem addr from getMem_execInstrBr_of_no_write sE _ _ rfl,
          hE_mem_ne3 addr (hout 3 (by decide)), h4_mem addr hout]
    refine ⟨⟨hR_pc, hR_out, hR_mem, hR_reg⟩, fun fuel allowCoins => ?_⟩
    rw [show 9 + fuel = harden4EpilogueBlock.length + (fuel + 1) by
      change 9 + fuel = 8 + (fuel + 1); omega]
    rw [execute_linear_block packed data (subBase + 151) harden4EpilogueBlock hsub.hH4Epi (by decide)
      (pc_sub_bound2 hbound (by decide)) s4 h4_pc hE_valid]
    rw [execute_single_base packed data (subBase + 159) (.JALR .x0 .x1 0#12)
      (Nat.lt_of_lt_of_le (by omega : subBase + 159 < subBase + 197) hsub.hBound)
      hsub.hH4Ret (by simp) (pc_sub_bound hbound (by decide)) sE hE_pc rfl]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro res
    have hcy : blockCycles harden4EpilogueBlock = 11 := rfl
    simp only [charge_charge, hcy, instructionCycles]
  have hlast : BlockMatches packed (subBase + 148 + 3) [] :=
    ⟨by have := hsub.hBound; simp; omega, fun i => Fin.elim0 i⟩
  -- Chain Init + 4 straight-line rounds + Epilogue!
  obtain ⟨hf1_pc, hf1_21, hf1_14, hf1_abi, hf1_out, hf1_z, hf1_mem, hf1_reg, hf1_ex⟩ :=
    sub_harden4_iter packed data (subBase + 136) true hsub.hPre0 (by have := hsub.hBound; omega)
        (by convert hsub.hCall0 using 2)
        (by rw [show (if true = true then harden4Advance else []) = harden4Advance from rfl,
          show subBase + 136 + 3 = subBase + 139 by omega]; exact hsub.hInc0)
        (pc_sub_bound2 hbound (by decide)) s0 hs0_pc hs0_x21 tagBase (by omega)
      hs0_x14 hs0_abi hs0_zeros
  simp only [↓reduceIte] at hf1_pc hf1_14 hf1_ex
  rw [hs0_y0] at hf1_ex
  have hiter_chain : ∀ y1 y2 y3 y4,
      Harden4Post state (harden4Next state y1 y2 y3 y4) (reduce17 y4) ∧
      ∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (9 + fuel)
          (harden4IterNext false (harden4IterNext true (harden4IterNext true (harden4IterNext true s0 y1) y2) y3) y4) allowCoins =
          (do let res ← execute ⟨decode 32 packed, data⟩ fuel (harden4Next state y1 y2 y3 y4) allowCoins
              return res.charge 12 0) := by
    intro y1 y2 y3 y4
    obtain ⟨hf2_pc, hf2_21, hf2_14, hf2_abi, hf2_out, hf2_z, hf2_mem, hf2_reg, _⟩ :=
      sub_harden4_iter packed data (subBase + 140) true hsub.hPre1 (by have := hsub.hBound; omega)
        (by convert hsub.hCall1 using 2)
        (by rw [show (if true = true then harden4Advance else []) = harden4Advance from rfl,
          show subBase + 140 + 3 = subBase + 143 by omega]; exact hsub.hInc1)
        (pc_sub_bound2 hbound (by decide)) (harden4IterNext true s0 y1)
        (hf1_pc y1) (hf1_21 y1) (tagBase + 1) (by omega)
        (hf1_14 y1) (hf1_abi y1) (hf1_z y1)
    simp only [↓reduceIte] at hf2_pc hf2_14
    obtain ⟨hf3_pc, hf3_21, hf3_14, hf3_abi, hf3_out, hf3_z, hf3_mem, hf3_reg, _⟩ :=
      sub_harden4_iter packed data (subBase + 144) true hsub.hPre2 (by have := hsub.hBound; omega)
        (by convert hsub.hCall2 using 2)
        (by rw [show (if true = true then harden4Advance else []) = harden4Advance from rfl,
          show subBase + 144 + 3 = subBase + 147 by omega]; exact hsub.hInc2)
        (pc_sub_bound2 hbound (by decide)) (harden4IterNext true (harden4IterNext true s0 y1) y2)
        (hf2_pc y2) (hf2_21 y2) (tagBase + 2) (by omega)
        (hf2_14 y2) (hf2_abi y2) (hf2_z y2)
    simp only [↓reduceIte] at hf3_pc hf3_14
    obtain ⟨hf4_pc, hf4_21, _, _, hf4_out, _, hf4_mem, hf4_reg, _⟩ :=
      sub_harden4_iter packed data (subBase + 148) false hsub.hPre3 (by have := hsub.hBound; omega)
        (by convert hsub.hCall3 using 2) hlast (pc_sub_bound2 hbound (by decide))
        (harden4IterNext true (harden4IterNext true (harden4IterNext true s0 y1) y2) y3)
        (hf3_pc y3) (hf3_21 y3) (tagBase + 3) (by omega)
        (hf3_14 y3) (hf3_abi y3) (hf3_z y3)
    simp only [Bool.false_eq_true, ↓reduceIte] at hf4_pc
    have h4_mem : ∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
        (harden4IterNext false (harden4IterNext true (harden4IterNext true (harden4IterNext true s0 y1) y2) y3) y4).getMem addr =
          state.getMem addr := fun addr hout =>
      (hf4_mem y4 addr hout).trans ((hf3_mem y3 addr hout).trans
        ((hf2_mem y2 addr hout).trans ((hf1_mem y1 addr hout).trans (hs0_mem_out addr hout))))
    have h4_reg : ∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] →
        (harden4IterNext false (harden4IterNext true (harden4IterNext true (harden4IterNext true s0 y1) y2) y3) y4).getReg r =
          state.getReg r := fun r hr =>
      (hf4_reg y4 r hr).trans ((hf3_reg y3 r hr).trans
        ((hf2_reg y2 r hr).trans ((hf1_reg y1 r hr).trans (hs0_reg r hr))))
    exact hepi _ y4 (hf4_pc y4) (hf4_21 y4)
      ((h4_reg .x22 (by decide)).trans hx22) (hf4_out y4) h4_mem h4_reg
  refine ⟨fun y1 y2 y3 y4 => (hiter_chain y1 y2 y3 y4).1, fun fuel allowCoins => ?_⟩
  rw [show 27 + fuel = harden4InitBlock.length + (4 + (4 + (4 + (3 + (9 + fuel))))) by
    change 27 + fuel = 3 + (4 + (4 + (4 + (3 + (9 + fuel))))); omega]
  rw [execute_linear_block packed data (subBase + 133) harden4InitBlock hsub.hH4Init (by decide)
    (pc_sub_bound2 hbound (by decide)) state hpc hs0_valid]
  rw [hf1_ex]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y1
  have hy1_buf : readBuffer (harden4IterNext true s0 y1) SCRATCH_IO 32 = y1 := by
    rw [readBuffer_32_eq_ofWords4 _ _ (by unfold SCRATCH_IO; omega),
      show SCRATCH_IO = SCRATCH_IO + 8 * 0 by omega, hf1_out y1 0 (by decide),
      show SCRATCH_IO + 8 * 0 + 8 = SCRATCH_IO + 8 * 1 by omega, hf1_out y1 1 (by decide),
      show SCRATCH_IO + 8 * 0 + 16 = SCRATCH_IO + 8 * 2 by omega, hf1_out y1 2 (by decide),
      show SCRATCH_IO + 8 * 0 + 24 = SCRATCH_IO + 8 * 3 by omega, hf1_out y1 3 (by decide)]
    exact ofWords4_wordOf256 y1
  obtain ⟨hf2_pc, hf2_21, hf2_14, hf2_abi, hf2_out, hf2_z, _, _, hf2_ex⟩ :=
    sub_harden4_iter packed data (subBase + 140) true hsub.hPre1 (by have := hsub.hBound; omega)
        (by convert hsub.hCall1 using 2)
        (by rw [show (if true = true then harden4Advance else []) = harden4Advance from rfl,
          show subBase + 140 + 3 = subBase + 143 by omega]; exact hsub.hInc1)
        (pc_sub_bound2 hbound (by decide)) (harden4IterNext true s0 y1)
      (hf1_pc y1) (hf1_21 y1) (tagBase + 1) (by omega)
      (hf1_14 y1) (hf1_abi y1) (hf1_z y1)
  simp only [↓reduceIte] at hf2_pc hf2_14 hf2_ex
  rw [hy1_buf] at hf2_ex
  rw [hf2_ex]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y2
  have hy2_buf : readBuffer (harden4IterNext true (harden4IterNext true s0 y1) y2) SCRATCH_IO 32 = y2 := by
    rw [readBuffer_32_eq_ofWords4 _ _ (by unfold SCRATCH_IO; omega),
      show SCRATCH_IO = SCRATCH_IO + 8 * 0 by omega, hf2_out y2 0 (by decide),
      show SCRATCH_IO + 8 * 0 + 8 = SCRATCH_IO + 8 * 1 by omega, hf2_out y2 1 (by decide),
      show SCRATCH_IO + 8 * 0 + 16 = SCRATCH_IO + 8 * 2 by omega, hf2_out y2 2 (by decide),
      show SCRATCH_IO + 8 * 0 + 24 = SCRATCH_IO + 8 * 3 by omega, hf2_out y2 3 (by decide)]
    exact ofWords4_wordOf256 y2
  obtain ⟨hf3_pc, hf3_21, hf3_14, hf3_abi, hf3_out, hf3_z, _, _, hf3_ex⟩ :=
    sub_harden4_iter packed data (subBase + 144) true hsub.hPre2 (by have := hsub.hBound; omega)
        (by convert hsub.hCall2 using 2)
        (by rw [show (if true = true then harden4Advance else []) = harden4Advance from rfl,
          show subBase + 144 + 3 = subBase + 147 by omega]; exact hsub.hInc2)
        (pc_sub_bound2 hbound (by decide)) (harden4IterNext true (harden4IterNext true s0 y1) y2)
      (hf2_pc y2) (hf2_21 y2) (tagBase + 2) (by omega)
      (hf2_14 y2) (hf2_abi y2) (hf2_z y2)
  simp only [↓reduceIte] at hf3_pc hf3_14 hf3_ex
  rw [hy2_buf] at hf3_ex
  rw [hf3_ex]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y3
  have hy3_buf : readBuffer (harden4IterNext true (harden4IterNext true (harden4IterNext true s0 y1) y2) y3) SCRATCH_IO 32 = y3 := by
    rw [readBuffer_32_eq_ofWords4 _ _ (by unfold SCRATCH_IO; omega),
      show SCRATCH_IO = SCRATCH_IO + 8 * 0 by omega, hf3_out y3 0 (by decide),
      show SCRATCH_IO + 8 * 0 + 8 = SCRATCH_IO + 8 * 1 by omega, hf3_out y3 1 (by decide),
      show SCRATCH_IO + 8 * 0 + 16 = SCRATCH_IO + 8 * 2 by omega, hf3_out y3 2 (by decide),
      show SCRATCH_IO + 8 * 0 + 24 = SCRATCH_IO + 8 * 3 by omega, hf3_out y3 3 (by decide)]
    exact ofWords4_wordOf256 y3
  obtain ⟨_, _, _, _, _, _, _, _, hf4_ex⟩ :=
    sub_harden4_iter packed data (subBase + 148) false hsub.hPre3 (by have := hsub.hBound; omega)
        (by convert hsub.hCall3 using 2) hlast (pc_sub_bound2 hbound (by decide))
        (harden4IterNext true (harden4IterNext true (harden4IterNext true s0 y1) y2) y3)
      (hf3_pc y3) (hf3_21 y3) (tagBase + 3) (by omega)
      (hf3_14 y3) (hf3_abi y3) (hf3_z y3)
  simp only [Bool.false_eq_true, ↓reduceIte] at hf4_ex
  rw [hy3_buf] at hf4_ex
  rw [hf4_ex]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y4
  rw [(hiter_chain y1 y2 y3 y4).2 fuel allowCoins]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro res
  have hcy : blockCycles harden4InitBlock = 3 := rfl
  simp only [charge_charge, hcy]

theorem sub_harden4_map {count : Nat} {α : Type} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasCoreSubroutines packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 133)))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 67#64)
    (habi : CompressionABI state)
    (tagBase : Nat) (htag : tagBase + 3 < 256)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tagBase)
    (fuel : Nat) (allowCoins : Bool)
    (proj : Execution → α) (hproj : ∀ e c o, proj (e.charge c o) = proj e)
    (cont : Digest → OracleComp World α)
    (hcont : ∀ s' d, Harden4Post state s' d → proj <$> execute ⟨decode 32 packed, data⟩ fuel s' allowCoins = cont d) :
    proj <$> execute ⟨decode 32 packed, data⟩ (27 + fuel) state allowCoins =
      (harden4Q (readBuffer state SCRATCH_IO 32) tagBase >>= cont) := by
  obtain ⟨hpost, hex⟩ := sub_harden4_spec packed data subBase hsub hbound state hpc hx21 hx22 habi tagBase htag hx14
  rw [hex fuel allowCoins]
  unfold harden4Q
  simp only [map_bind, bind_assoc, pure_bind, map_pure, hproj]
  apply bind_congr; intro y1; apply bind_congr; intro y2; apply bind_congr; intro y3; apply bind_congr; intro y4
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using hcont _ _ (hpost y1 y2 y3 y4)

theorem sub_harden4_oracle {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasCoreSubroutines packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 133)))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 67#64)
    (habi : CompressionABI state)
    (tagBase : Nat) (htag : tagBase + 3 < 256)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tagBase) (oracle : Oracle) :
    ∃ s', Harden4Post state s' (harden4 oracle.compression (readBuffer state SCRATCH_IO 32) tagBase) ∧
      ∀ fuel allowCoins,
        oracle.run (execute ⟨decode 32 packed, data⟩ (27 + fuel) state allowCoins) =
          (fun r => (r.1.charge 58 4, 4 + r.2)) <$>
            oracle.run (execute ⟨decode 32 packed, data⟩ fuel s' allowCoins) := by
  obtain ⟨hpost, hex⟩ := sub_harden4_spec packed data subBase hsub hbound state hpc hx21 hx22 habi tagBase htag hx14
  let y0 := readBuffer state SCRATCH_IO 32
  let y1 := oracle.compression (hardenInput y0 (BitVec.ofNat 8 tagBase))
  let y2 := oracle.compression (hardenInput y1 (BitVec.ofNat 8 (tagBase + 1)))
  let y3 := oracle.compression (hardenInput y2 (BitVec.ofNat 8 (tagBase + 2)))
  let y4 := oracle.compression (hardenInput y3 (BitVec.ofNat 8 (tagBase + 3)))
  refine ⟨harden4Next state y1 y2 y3 y4, hpost y1 y2 y3 y4, fun fuel allowCoins => ?_⟩
  rw [hex fuel allowCoins]
  simp only [oracle_run_compQ_bind, oracle_run_bind_pure_charge, map_eq_bind_pure_comp,
    bind_assoc, pure_bind, Function.comp_def]
  apply bind_congr; intro ⟨_, _⟩
  apply congrArg pure; simp only [Prod.mk.injEq, true_and]; omega

/-! ### Exact Specification of `sub_pack_pair31` (`37` steps, `44` cy, `1` call) -/

def PackPair31Post (state s' : MachineState) (d : Digest) : Prop :=
  CompressionABI s' ∧
  s'.pc = (state.getReg .x1) &&& ~~~1#64 ∧
  (∀ j < 4, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d j) ∧
  (∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → s'.getMem addr = state.getMem addr) ∧
  (∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] → s'.getReg r = state.getReg r)

def packPair31Next (state : MachineState) (d : Digest) : MachineState :=
  execInstrBr (writeBits (packPair31Block.foldl execInstrBr state) (BitVec.ofNat 64 SCRATCH_IO) d)
    (.JALR .x0 .x1 0#12)

/-- Complete direct specification of `sub_pack_pair31`: 37 steps, 44 cycles, 1 compression query -> `packPair31Next`. -/
theorem sub_pack_pair31_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasCoreSubroutines packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 160)))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (Lptr Rptr tag : Nat)
    (hL_al : Lptr % 8 = 0) (hL_rg : Lptr + 32 ≤ MEMORY_BYTES)
    (hR_al : Rptr % 8 = 0) (hR_rg : Rptr + 32 ≤ MEMORY_BYTES)
    (hL_disj : ∀ j < 4, ∀ k < 8, BitVec.ofNat 64 (Lptr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (hR_disj : ∀ j < 4, ∀ k < 8, BitVec.ofNat 64 (Rptr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 Lptr)
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 Rptr)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tag) (htag : tag < 256)
    (hL_clean : (readBuffer state Lptr 32).extractLsb' 248 8 = 0#8)
    (hR_clean : (readBuffer state Rptr 32).extractLsb' 248 8 = 0#8) :
    (∀ d, PackPair31Post state (packPair31Next state d) d) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (37 + fuel) state allowCoins =
        (do let d ← compQ (packPair31 (readBuffer state Lptr 32) (readBuffer state Rptr 32) (BitVec.ofNat 8 tag))
            let res ← execute ⟨decode 32 packed, data⟩ fuel (packPair31Next state d) allowCoins
            return res.charge 44 1) := by
  let L := readBuffer state Lptr 32
  let R := readBuffer state Rptr 32
  have hL_w : ∀ j < 4, state.getMem (BitVec.ofNat 64 (Lptr + 8 * j)) = wordOf256 L j := fun j hj =>
    (read_digest_word state Lptr j hL_al hj).symm
  have hR_w : ∀ j < 4, state.getMem (BitVec.ofNat 64 (Rptr + 8 * j)) = wordOf256 R j := fun j hj =>
    (read_digest_word state Rptr j hR_al hj).symm
  let sBlk := packPair31Block.foldl execInstrBr state
  have hL_add : ∀ off : Nat, BitVec.ofNat 64 Lptr + BitVec.ofNat 64 off = BitVec.ofNat 64 (Lptr + off) :=
    fun off => (BitVec.ofNat_add (n := 64) Lptr off).symm
  have hR_add : ∀ off : Nat, BitVec.ofNat 64 Rptr + BitVec.ofNat 64 off = BitVec.ofNat 64 (Rptr + off) :=
    fun off => (BitVec.ofNat_add (n := 64) Rptr off).symm
  have hBlk_valid : ∀ (i : Nat) (hi : i < packPair31Block.length),
      memoryArgumentsValid ((packPair31Block.take i).foldl execInstrBr state)
        packPair31Block[i] = true := by
    apply memValid_foldl_of_preserved
    intro ins hins
    simp only [packPair31Block, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (intro s; rfl)
      | (refine ⟨by decide, ?_⟩
         simp only [hx15, hx16, hx21, se12_0, bv64_add_zero,
           se12_8, se12_16,
           se12_24, se12_32,
           se12_40, se12_48,
           se12_56, hL_add, hR_add, io_add_eq]
         exact accessValid_8_of_aligned _
           (by first | (unfold SCRATCH_IO; omega) | omega)
           (by first | (unfold SCRATCH_IO MEMORY_BYTES; omega) | omega))
  -- Split packPair31Block into 9 tiny chunks so symbolic evaluation is instantaneous.
  let b0 : List Instr := [.LD .x6 .x15 0#12, .SD .x21 .x6 0#12]
  let b1 : List Instr := [.LD .x6 .x15 8#12, .SD .x21 .x6 8#12]
  let b2 : List Instr := [.LD .x6 .x15 16#12, .SD .x21 .x6 16#12]
  let b3 : List Instr := [.LD .x6 .x15 24#12, .SD .x21 .x6 24#12]
  let b4 : List Instr := [.LD .x6 .x16 0#12, .SD .x21 .x6 32#12]
  let b5 : List Instr := [.LD .x6 .x16 8#12, .SD .x21 .x6 40#12]
  let b6 : List Instr := [.LD .x6 .x16 16#12, .SD .x21 .x6 48#12]
  let b7 : List Instr := [.LD .x28 .x16 24#12, .SLLI .x7 .x14 56#6, .OR .x6 .x28 .x7, .SD .x21 .x6 56#12]
  let b8 : List Instr := [.ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12,
    .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12,
    .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12, .ADDI .x29 .x0 0#12,
    .ADDI .x29 .x0 0#12,
    .ADDI .x5 .x0 0#12, .ADDI .x10 .x21 0#12, .ADDI .x11 .x0 64#12,
    .ADDI .x12 .x21 0#12, .ADDI .x13 .x0 0#12]
  have hsplit : packPair31Block = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 := rfl
  let s0 := b0.foldl execInstrBr state
  let s1 := b1.foldl execInstrBr s0
  let s2 := b2.foldl execInstrBr s1
  let s3 := b3.foldl execInstrBr s2
  let s4 := b4.foldl execInstrBr s3
  let s5 := b5.foldl execInstrBr s4
  let s6 := b6.foldl execInstrBr s5
  let s7 := b7.foldl execInstrBr s6
  let s8 := b8.foldl execInstrBr s7
  have hsBlk_eq : sBlk = s8 := by simp only [sBlk, hsplit, List.foldl_append, s0, s1, s2, s3, s4, s5, s6, s7, s8]
  -- Preserved regs across each stage
  have hpres_x15 : s0.getReg .x15 = BitVec.ofNat 64 Lptr ∧ s1.getReg .x15 = BitVec.ofNat 64 Lptr ∧
      s2.getReg .x15 = BitVec.ofNat 64 Lptr := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x15 (by decide)).trans hx15
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x15 (by decide)).trans h0
    have h2 := (foldl_execInstrBr_getReg_preserved b2 s1 .x15 (by decide)).trans h1
    exact ⟨h0, h1, h2⟩
  have hpres_x16 : s3.getReg .x16 = BitVec.ofNat 64 Rptr ∧ s4.getReg .x16 = BitVec.ofNat 64 Rptr ∧
      s5.getReg .x16 = BitVec.ofNat 64 Rptr ∧ s6.getReg .x16 = BitVec.ofNat 64 Rptr := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x16 (by decide)).trans hx16
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x16 (by decide)).trans h0
    have h2 := (foldl_execInstrBr_getReg_preserved b2 s1 .x16 (by decide)).trans h1
    have h3 := (foldl_execInstrBr_getReg_preserved b3 s2 .x16 (by decide)).trans h2
    have h4 := (foldl_execInstrBr_getReg_preserved b4 s3 .x16 (by decide)).trans h3
    have h5 := (foldl_execInstrBr_getReg_preserved b5 s4 .x16 (by decide)).trans h4
    have h6 := (foldl_execInstrBr_getReg_preserved b6 s5 .x16 (by decide)).trans h5
    exact ⟨h3, h4, h5, h6⟩
  have hpres_x21 : s0.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s1.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s2.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s3.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s4.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s5.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧ s6.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      s7.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x21 (by decide)).trans hx21
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x21 (by decide)).trans h0
    have h2 := (foldl_execInstrBr_getReg_preserved b2 s1 .x21 (by decide)).trans h1
    have h3 := (foldl_execInstrBr_getReg_preserved b3 s2 .x21 (by decide)).trans h2
    have h4 := (foldl_execInstrBr_getReg_preserved b4 s3 .x21 (by decide)).trans h3
    have h5 := (foldl_execInstrBr_getReg_preserved b5 s4 .x21 (by decide)).trans h4
    have h6 := (foldl_execInstrBr_getReg_preserved b6 s5 .x21 (by decide)).trans h5
    have h7 := (foldl_execInstrBr_getReg_preserved b7 s6 .x21 (by decide)).trans h6
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have hpres_x15_3 : s2.getReg .x15 = BitVec.ofNat 64 Lptr := hpres_x15.2.2
  have hpres_x14 : s6.getReg .x14 = BitVec.ofNat 64 tag := by
    have h0 := (foldl_execInstrBr_getReg_preserved b0 state .x14 (by decide)).trans hx14
    have h1 := (foldl_execInstrBr_getReg_preserved b1 s0 .x14 (by decide)).trans h0
    have h2 := (foldl_execInstrBr_getReg_preserved b2 s1 .x14 (by decide)).trans h1
    have h3 := (foldl_execInstrBr_getReg_preserved b3 s2 .x14 (by decide)).trans h2
    have h4 := (foldl_execInstrBr_getReg_preserved b4 s3 .x14 (by decide)).trans h3
    have h5 := (foldl_execInstrBr_getReg_preserved b5 s4 .x14 (by decide)).trans h4
    exact (foldl_execInstrBr_getReg_preserved b6 s5 .x14 (by decide)).trans h5
  -- Outside memory preserved at every stage
  have hmem_s0 : ∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 0) → s0.getMem addr = state.getMem addr :=
    fun a h => foldl_execInstrBr_getMem_outside_sd .x21 [0] b0 state a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hx21, io_add_eq]; exact h)
  have hmem_s1 : ∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8) → s1.getMem addr = s0.getMem addr :=
    fun a h => foldl_execInstrBr_getMem_outside_sd .x21 [8] b1 s0 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hpres_x21.1, io_add_eq]; exact h)
  have hmem_s2 : ∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 16) → s2.getMem addr = s1.getMem addr :=
    fun a h => foldl_execInstrBr_getMem_outside_sd .x21 [16] b2 s1 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hpres_x21.2.1, io_add_eq]; exact h)
  have hmem_s3 : ∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 24) → s3.getMem addr = s2.getMem addr :=
    fun a h => foldl_execInstrBr_getMem_outside_sd .x21 [24] b3 s2 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hpres_x21.2.2.1, io_add_eq]; exact h)
  have hmem_s4 : ∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 32) → s4.getMem addr = s3.getMem addr :=
    fun a h => foldl_execInstrBr_getMem_outside_sd .x21 [32] b4 s3 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hpres_x21.2.2.2.1, io_add_eq]; exact h)
  have hmem_s5 : ∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 40) → s5.getMem addr = s4.getMem addr :=
    fun a h => foldl_execInstrBr_getMem_outside_sd .x21 [40] b5 s4 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hpres_x21.2.2.2.2.1, io_add_eq]; exact h)
  have hmem_s6 : ∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 48) → s6.getMem addr = s5.getMem addr :=
    fun a h => foldl_execInstrBr_getMem_outside_sd .x21 [48] b6 s5 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hpres_x21.2.2.2.2.2.1, io_add_eq]; exact h)
  have hmem_s7 : ∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → s7.getMem addr = s6.getMem addr :=
    fun a h => foldl_execInstrBr_getMem_outside_sd .x21 [56] b7 s6 a (by decide)
      (by intro o ho; simp at ho; subst ho; rw [hpres_x21.2.2.2.2.2.2.1, io_add_eq]; exact h)
  have hmem_s8 : ∀ addr, s8.getMem addr = s7.getMem addr :=
    fun a => foldl_execInstrBr_getMem_outside_sd .x21 [] b8 s7 a (by decide) (by simp)
  -- Each written word 0..7
  have hw0 : s0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 0)) = wordOf256 L 0 := by
    simp only [s0, b0, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx15, hx21, se12_0, bv64_add_zero, Nat.add_zero, MachineState.getMem_setMem_eq]
    simpa only [Nat.mul_zero, Nat.add_zero] using hL_w 0 (by decide)
  have hw1 : s1.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8)) = wordOf256 L 1 := by
    simp only [s1, b1, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hpres_x15.1, hpres_x21.1, se12_8, hL_add, io_add_eq,
      MachineState.getMem_setMem_eq]
    rw [hmem_s0 _ (by simpa only [Nat.mul_zero] using hL_disj 1 (by decide) 0 (by decide))]
    exact hL_w 1 (by decide)
  have hw2 : s2.getMem (BitVec.ofNat 64 (SCRATCH_IO + 16)) = wordOf256 L 2 := by
    simp only [s2, b2, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hpres_x15.2.1, hpres_x21.2.1, se12_16, hL_add, io_add_eq,
      MachineState.getMem_setMem_eq]
    rw [hmem_s1 _ (hL_disj 2 (by decide) 1 (by decide)),
        hmem_s0 _ (by simpa only [Nat.mul_zero] using hL_disj 2 (by decide) 0 (by decide))]
    exact hL_w 2 (by decide)
  have hw3 : s3.getMem (BitVec.ofNat 64 (SCRATCH_IO + 24)) = wordOf256 L 3 := by
    simp only [s3, b3, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hpres_x15_3, hpres_x21.2.2.1, se12_24, hL_add, io_add_eq,
      MachineState.getMem_setMem_eq]
    rw [hmem_s2 _ (hL_disj 3 (by decide) 2 (by decide)), hmem_s1 _ (hL_disj 3 (by decide) 1 (by decide)),
        hmem_s0 _ (by simpa only [Nat.mul_zero] using hL_disj 3 (by decide) 0 (by decide))]
    exact hL_w 3 (by decide)
  have hw4 : s4.getMem (BitVec.ofNat 64 (SCRATCH_IO + 32)) = wordOf256 R 0 := by
    simp only [s4, b4, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hpres_x16.1, hpres_x21.2.2.2.1, se12_0, bv64_add_zero, se12_32, io_add_eq,
      MachineState.getMem_setMem_eq]
    rw [hmem_s3 _ (by simpa only [Nat.mul_zero, Nat.add_zero] using hR_disj 0 (by decide) 3 (by decide)),
        hmem_s2 _ (by simpa only [Nat.mul_zero, Nat.add_zero] using hR_disj 0 (by decide) 2 (by decide)),
        hmem_s1 _ (by simpa only [Nat.mul_zero, Nat.add_zero] using hR_disj 0 (by decide) 1 (by decide)),
        hmem_s0 _ (by simpa only [Nat.mul_zero, Nat.add_zero] using hR_disj 0 (by decide) 0 (by decide))]
    simpa only [Nat.mul_zero, Nat.add_zero] using hR_w 0 (by decide)
  have hw5 : s5.getMem (BitVec.ofNat 64 (SCRATCH_IO + 40)) = wordOf256 R 1 := by
    simp only [s5, b5, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hpres_x16.2.1, hpres_x21.2.2.2.2.1, se12_8, se12_40, hR_add, io_add_eq,
      MachineState.getMem_setMem_eq]
    rw [hmem_s4 _ (hR_disj 1 (by decide) 4 (by decide)), hmem_s3 _ (hR_disj 1 (by decide) 3 (by decide)),
        hmem_s2 _ (hR_disj 1 (by decide) 2 (by decide)), hmem_s1 _ (hR_disj 1 (by decide) 1 (by decide)),
        hmem_s0 _ (by simpa only [Nat.mul_zero] using hR_disj 1 (by decide) 0 (by decide))]
    exact hR_w 1 (by decide)
  have hw6 : s6.getMem (BitVec.ofNat 64 (SCRATCH_IO + 48)) = wordOf256 R 2 := by
    simp only [s6, b6, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hpres_x16.2.2.1, hpres_x21.2.2.2.2.2.1, se12_16, se12_48, hR_add, io_add_eq,
      MachineState.getMem_setMem_eq]
    rw [hmem_s5 _ (hR_disj 2 (by decide) 5 (by decide)), hmem_s4 _ (hR_disj 2 (by decide) 4 (by decide)),
        hmem_s3 _ (hR_disj 2 (by decide) 3 (by decide)),
        hmem_s2 _ (hR_disj 2 (by decide) 2 (by decide)), hmem_s1 _ (hR_disj 2 (by decide) 1 (by decide)),
        hmem_s0 _ (by simpa only [Nat.mul_zero] using hR_disj 2 (by decide) 0 (by decide))]
    exact hR_w 2 (by decide)
  have hR3_s6 : s6.getMem (BitVec.ofNat 64 (Rptr + 24)) = wordOf256 R 3 := by
    rw [hmem_s6 _ (hR_disj 3 (by decide) 6 (by decide)), hmem_s5 _ (hR_disj 3 (by decide) 5 (by decide)),
        hmem_s4 _ (hR_disj 3 (by decide) 4 (by decide)),
        hmem_s3 _ (hR_disj 3 (by decide) 3 (by decide)), hmem_s2 _ (hR_disj 3 (by decide) 2 (by decide)),
        hmem_s1 _ (hR_disj 3 (by decide) 1 (by decide)),
        hmem_s0 _ (by simpa only [Nat.mul_zero] using hR_disj 3 (by decide) 0 (by decide))]
    exact hR_w 3 (by decide)
  have hw7 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) =
      wordOf256 R 3 ||| (BitVec.ofNat 64 tag <<< 56) := by
    simp only [s7, b7, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem, setReg_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hpres_x16.2.2.2, hpres_x21.2.2.2.2.2.2.1, hpres_x14, se12_24, se12_56, hR_add,
      io_add_eq, hR3_s6, MachineState.getMem_setMem_eq]
    rfl
  have hsBlk_buf64 : readBuffer sBlk SCRATCH_IO 64 = packPair31 L R (BitVec.ofNat 8 tag) := by
    have h0 : s7.getMem (BitVec.ofNat 64 SCRATCH_IO) = wordOf256 L 0 := by
      rw [show SCRATCH_IO = SCRATCH_IO + 0 by omega,
          hmem_s7 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s6 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s5 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s4 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s3 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s2 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s1 _ (io_off_ne (by decide) (by decide) (by decide)), hw0]
    have h1 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8)) = wordOf256 L 1 := by
      rw [hmem_s7 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s6 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s5 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s4 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s3 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s2 _ (io_off_ne (by decide) (by decide) (by decide)), hw1]
    have h2 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 16)) = wordOf256 L 2 := by
      rw [hmem_s7 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s6 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s5 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s4 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s3 _ (io_off_ne (by decide) (by decide) (by decide)), hw2]
    have h3 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 24)) = wordOf256 L 3 := by
      rw [hmem_s7 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s6 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s5 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s4 _ (io_off_ne (by decide) (by decide) (by decide)), hw3]
    have h4 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 32)) = wordOf256 R 0 := by
      rw [hmem_s7 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s6 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s5 _ (io_off_ne (by decide) (by decide) (by decide)), hw4]
    have h5 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 40)) = wordOf256 R 1 := by
      rw [hmem_s7 _ (io_off_ne (by decide) (by decide) (by decide)),
          hmem_s6 _ (io_off_ne (by decide) (by decide) (by decide)), hw5]
    have h6 : s7.getMem (BitVec.ofNat 64 (SCRATCH_IO + 48)) = wordOf256 R 2 := by
      rw [hmem_s7 _ (io_off_ne (by decide) (by decide) (by decide)), hw6]
    rw [hsBlk_eq, readBuffer_64_eq_ofWords8 s8 SCRATCH_IO (by unfold SCRATCH_IO; omega)]
    rw [hmem_s8, hmem_s8, hmem_s8, hmem_s8, hmem_s8, hmem_s8, hmem_s8, hmem_s8,
        h0, h1, h2, h3, h4, h5, h6, hw7]
    exact packPair31_ofWords8 L R tag hL_clean hR_clean htag
  have hsBlk_regs : sBlk.getReg .x5 = 0#64 ∧ sBlk.getReg .x10 = BitVec.ofNat 64 SCRATCH_IO ∧
      sBlk.getReg .x11 = 64#64 ∧ sBlk.getReg .x12 = BitVec.ofNat 64 SCRATCH_IO ∧
      sBlk.getReg .x13 = 0#64 := by
    rw [hsBlk_eq]
    simp only [s8, b8, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      hpres_x21.2.2.2.2.2.2.2, se12_0, bv64_add_zero, BitVec.zero_add]
    repeat constructor
  have hsBlk_pc : sBlk.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 195)) := by
    rw [pc_foldl_linear packPair31Block state (by decide), hpc, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by simp only [packPair31Block, List.length_cons, List.length_nil]; omega)
  have hsBlk_mem_out : ∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
      sBlk.getMem addr = state.getMem addr := fun addr hout =>
    foldl_execInstrBr_getMem_outside_sd .x21 [0, 8, 16, 24, 32, 40, 48, 56] packPair31Block state addr
      (by decide) (fun off hoff => by
        rw [hx21, io_add_eq]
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
  have hsBlk_reg_pres : ∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] →
      sBlk.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved packPair31Block state r
      (reg_not_in_block packPair31Block [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] (by decide) r hr)
  refine ⟨fun d => ?_, fun fuel allowCoins => ?_⟩
  · let sE := writeBits sBlk (BitVec.ofNat 64 SCRATCH_IO) d
    let sR := execInstrBr sE (.JALR .x0 .x1 0#12)
    have hR_pc : sR.pc = (state.getReg .x1) &&& ~~~1#64 := by
      simp only [sR, execInstrBr, setPC_pc, se12_0, bv64_add_zero,
        sE, writeBits_register, hsBlk_reg_pres .x1 (by decide)]
    have hR_out : ∀ j < 4, sR.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d j := fun j hj => by
      rw [show sR.getMem _ = sE.getMem _ from getMem_execInstrBr_of_no_write sE _ _ rfl]
      exact (writeBits_256_getMem sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega)
        (by unfold SCRATCH_IO; omega) d).1 j hj
    have hR_mem : ∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
        sR.getMem addr = state.getMem addr := fun addr hout => by
      rw [show sR.getMem addr = sE.getMem addr from getMem_execInstrBr_of_no_write sE _ _ rfl,
          (writeBits_256_getMem sBlk SCRATCH_IO (by unfold SCRATCH_IO; omega)
            (by unfold SCRATCH_IO; omega) d).2 addr (fun j hj => hout j (by omega)),
          hsBlk_mem_out addr hout]
    have hR_reg : ∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] →
        sR.getReg r = state.getReg r := fun r hr => by
      simp only [sR, execInstrBr, MachineState.getReg_setPC]
      by_cases h0 : r = .x0
      · subst h0; rfl
      · rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h0), writeBits_register]
        exact hsBlk_reg_pres r hr
    have habi : CompressionABI sBlk := hsBlk_regs
    refine ⟨habi.transfer ?_, hR_pc, hR_out, hR_mem, hR_reg⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      (change (execInstrBr sE (.JALR .x0 .x1 0#12)).getReg _ = sBlk.getReg _;
       simp only [execInstrBr, MachineState.getReg_setPC];
       rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), writeBits_register])
  · rw [show 37 + fuel = packPair31Block.length + ((fuel + 1) + 1) by
      change 37 + fuel = 35 + ((fuel + 1) + 1); omega]
    rw [execute_linear_block packed data (subBase + 160) packPair31Block hsub.hPPBlk (by decide)
      (pc_sub_bound2 hbound (by decide)) state hpc hBlk_valid]
    rw [execute_compress_ecall_packed packed data (subBase + 195)
      (Nat.lt_of_lt_of_le (by omega : subBase + 195 < subBase + 197) hsub.hBound)
      hsub.hPPEcall (pc_sub_bound hbound (by decide)) sBlk hsBlk_pc hsBlk_regs.1 hsBlk_regs.2.2.2.2 hsBlk_regs.2.2.1
      (by rw [hsBlk_regs.2.1, scratch_io_toNat]; exact scratch_io_al)
      (by rw [hsBlk_regs.2.2.2.1, scratch_io_toNat]; exact scratch_io_al)
      (by rw [hsBlk_regs.2.1, scratch_io_toNat]; exact scratch_io_rg64)
      (by rw [hsBlk_regs.2.2.2.1, scratch_io_toNat]; exact scratch_io_rg32)]
    rw [hsBlk_regs.2.1, hsBlk_regs.2.2.2.1, scratch_io_toNat, hsBlk_buf64]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro d
    let sE := writeBits sBlk (BitVec.ofNat 64 SCRATCH_IO) d
    have hE_pc : sE.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 196)) := by
      rw [show sE.pc = sBlk.pc + 4 from writeBits_pc sBlk _ d, hsBlk_pc, pc_add_4]
      exact congrArg (BitVec.ofNat 64) (by omega)
    rw [execute_single_base packed data (subBase + 196) (.JALR .x0 .x1 0#12)
      (Nat.lt_of_lt_of_le (by omega : subBase + 196 < subBase + 197) hsub.hBound)
      hsub.hPPRet (by simp) (pc_sub_bound hbound (by decide)) sE hE_pc rfl]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro res
    have hcy : blockCycles packPair31Block = 35 := rfl
    simp only [charge_charge, hcy, instructionCycles]

theorem sub_pack_pair31_map {count : Nat} {α : Type} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasCoreSubroutines packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 160)))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (Lptr Rptr tag : Nat)
    (hL_al : Lptr % 8 = 0) (hL_rg : Lptr + 32 ≤ MEMORY_BYTES)
    (hR_al : Rptr % 8 = 0) (hR_rg : Rptr + 32 ≤ MEMORY_BYTES)
    (hL_disj : ∀ j < 4, ∀ k < 8, BitVec.ofNat 64 (Lptr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (hR_disj : ∀ j < 4, ∀ k < 8, BitVec.ofNat 64 (Rptr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 Lptr)
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 Rptr)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tag) (htag : tag < 256)
    (hL_clean : (readBuffer state Lptr 32).extractLsb' 248 8 = 0#8)
    (hR_clean : (readBuffer state Rptr 32).extractLsb' 248 8 = 0#8)
    (fuel : Nat) (allowCoins : Bool)
    (proj : Execution → α) (hproj : ∀ e c o, proj (e.charge c o) = proj e)
    (cont : Digest → OracleComp World α)
    (hcont : ∀ s' d, PackPair31Post state s' d → proj <$> execute ⟨decode 32 packed, data⟩ fuel s' allowCoins = cont d) :
    proj <$> execute ⟨decode 32 packed, data⟩ (37 + fuel) state allowCoins =
      (compQ (packPair31 (readBuffer state Lptr 32) (readBuffer state Rptr 32) (BitVec.ofNat 8 tag)) >>= cont) := by
  obtain ⟨hpost, hex⟩ := sub_pack_pair31_spec packed data subBase hsub hbound state hpc hx21
    Lptr Rptr tag hL_al hL_rg hR_al hR_rg hL_disj hR_disj hx15 hx16 hx14 htag hL_clean hR_clean
  rw [hex fuel allowCoins]
  simp only [map_bind, map_pure, hproj]
  apply bind_congr; intro d
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using hcont _ _ (hpost d)

theorem sub_pack_pair31_oracle {count : Nat} (packed : Packed count) (data : List Byte)
    (subBase : Nat) (hsub : HasCoreSubroutines packed subBase)
    (hbound : 0x1000 + 4 * (subBase + 197) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (subBase + 160)))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (Lptr Rptr tag : Nat)
    (hL_al : Lptr % 8 = 0) (hL_rg : Lptr + 32 ≤ MEMORY_BYTES)
    (hR_al : Rptr % 8 = 0) (hR_rg : Rptr + 32 ≤ MEMORY_BYTES)
    (hL_disj : ∀ j < 4, ∀ k < 8, BitVec.ofNat 64 (Lptr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (hR_disj : ∀ j < 4, ∀ k < 8, BitVec.ofNat 64 (Rptr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 Lptr)
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 Rptr)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tag) (htag : tag < 256)
    (hL_clean : (readBuffer state Lptr 32).extractLsb' 248 8 = 0#8)
    (hR_clean : (readBuffer state Rptr 32).extractLsb' 248 8 = 0#8) (oracle : Oracle) :
    let d := oracle.compression (packPair31 (readBuffer state Lptr 32) (readBuffer state Rptr 32) (BitVec.ofNat 8 tag))
    ∃ s', PackPair31Post state s' d ∧
      ∀ fuel allowCoins,
        oracle.run (execute ⟨decode 32 packed, data⟩ (37 + fuel) state allowCoins) =
          (fun r => (r.1.charge 44 1, 1 + r.2)) <$>
            oracle.run (execute ⟨decode 32 packed, data⟩ fuel s' allowCoins) := by
  obtain ⟨hpost, hex⟩ := sub_pack_pair31_spec packed data subBase hsub hbound state hpc hx21
    Lptr Rptr tag hL_al hL_rg hR_al hR_rg hL_disj hR_disj hx15 hx16 hx14 htag hL_clean hR_clean
  let d := oracle.compression (packPair31 (readBuffer state Lptr 32) (readBuffer state Rptr 32) (BitVec.ofNat 8 tag))
  refine ⟨packPair31Next state d, hpost d, fun fuel allowCoins => ?_⟩
  rw [hex fuel allowCoins]
  simp only [oracle_run_compQ_bind, oracle_run_bind_pure_charge, map_eq_bind_pure_comp,
    bind_assoc, pure_bind, Function.comp_def]
  rfl

/-! ### Part 3: 1600-Bit Permutation Helpers, Universal `reduceMod`, and `sub_harden5` (Design Beta-Clean) -/

/-- Byte `r < 8` of an aligned 64-bit word slice equals the corresponding byte slice of the full vector. -/
theorem extractByte_extractLsb' {w : Nat} (v : BitVec w) (j r : Nat) (hr : r < 8) :
    extractByte (v.extractLsb' (64 * j) 64) r = v.extractLsb' (8 * (8 * j + r)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  unfold extractByte
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, show r * 8 + k < 64 by omega]
  congr 1; omega

/-- If 25 consecutive 64-bit words at aligned `base` match `wordOf1600 st j`, then
`readBuffer state base 200 = st`. -/
theorem readBuffer_200_eq_of_words (state : MachineState) (base : Nat) (halign : base % 8 = 0)
    (st : PermState)
    (hw : ∀ j < 25, state.getMem (BitVec.ofNat 64 (base + 8 * j)) = wordOf1600 st j) :
    readBuffer state base 200 = st := by
  have hslice := read_serialized_slice state st base 0 200 (fun i hi => by
    have hj : i / 8 < 25 := by omega
    have hr : i % 8 < 8 := Nat.mod_lt i (by decide)
    have hbase : base + i = 8 * (base / 8 + i / 8) + i % 8 := by omega
    have hal : 8 * (base / 8 + i / 8) + 8 * (i % 8 / 8) = base + 8 * (i / 8) := by
      rw [Nat.div_eq_of_lt hr]; omega
    rw [hbase, aligned_byte state (base / 8 + i / 8) (i % 8) (by omega), hal,
      Nat.mod_eq_of_lt hr, hw (i / 8) hj, wordOf1600, extractByte_extractLsb' st (i / 8) (i % 8) hr]
    congr 1; omega)
  have h1600 : st.extractLsb' 0 (8 * 200) = st := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk, Nat.zero_add]; rfl
  simpa only [Nat.mul_zero, h1600] using hslice

/-- Writing a 1600-bit permutation reply to aligned `base` writes exact `wordOf1600 st j`
to `base + 8*j` (`j < 25`) and leaves ALL other 64-bit memory words untouched. -/
theorem writeBits_1600_getMem (state : MachineState) (base : Nat) (halign : base % 8 = 0)
    (hbound : base + 200 ≤ 2 ^ 64) (st : PermState) :
    (∀ j < 25, (writeBits state (BitVec.ofNat 64 base) st).getMem (BitVec.ofNat 64 (base + 8 * j)) =
      wordOf1600 st j) ∧
    (∀ addr : Word, (∀ j < 25, addr ≠ BitVec.ofNat 64 (base + 8 * j)) →
      (writeBits state (BitVec.ofNat 64 base) st).getMem addr = state.getMem addr) := by
  constructor
  · intro j hj
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hr : k / 8 < 8 := by omega
    have hb : k % 8 < 8 := Nat.mod_lt k (by decide)
    have hbyte := write_bits_byte state (BitVec.ofNat 64 base) st (8 * j + k / 8)
      (by unfold PERMUTATION_WIDTH; omega) (by decide)
    have haddr : BitVec.ofNat 64 base + BitVec.ofNat 64 (8 * j + k / 8) =
        BitVec.ofNat 64 (8 * (base / 8 + j) + k / 8) := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    rw [haddr, aligned_byte _ (base / 8 + j) (k / 8) (by omega)] at hbyte
    have hal : 8 * (base / 8 + j) + 8 * (k / 8 / 8) = base + 8 * j := by
      rw [Nat.div_eq_of_lt hr]; omega
    rw [hal, Nat.mod_eq_of_lt hr] at hbyte
    have hbit := congrArg (fun b : Byte => b.getLsbD (k % 8)) hbyte
    unfold extractByte at hbit
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and] at hbit
    have hk_eq : k / 8 * 8 + k % 8 = k := by omega
    rw [hk_eq] at hbit
    simp only [wordOf1600, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
    rw [hbit]
    congr 1; omega
  · intro addr hout
    unfold writeBits
    rw [setPC_getMem]
    have hfold : ∀ (idxs : List Nat) (st0 : MachineState),
        (∀ i ∈ idxs, i < 200) →
        (idxs.foldl (fun cur i => cur.setByte (BitVec.ofNat 64 base + BitVec.ofNat 64 i)
          (BitVec.ofNat 8 (st.toNat / 2 ^ (8 * i)))) st0).getMem addr = st0.getMem addr := by
      intro idxs
      induction idxs with
      | nil => intro st0 _; rfl
      | cons i rest ih =>
        intro st0 hlt
        rw [List.foldl_cons, ih _ (fun k hk => hlt k (by simp [hk]))]
        have hi : i < 200 := hlt i (by simp)
        unfold MachineState.setByte
        have hne : addr ≠ alignToDword (BitVec.ofNat 64 base + BitVec.ofNat 64 i) := by
          rw [alignToDword_base_add base i halign (by omega)]
          exact hout (i / 8) (by omega)
        exact MachineState.getMem_setMem_ne hne
    exact hfold (List.range ((PERMUTATION_WIDTH + 7) / 8)) state (fun i hi => by
      have := List.mem_range.mp hi; unfold PERMUTATION_WIDTH at this; omega)

/-- Execute one forward permutation ECALL fetched via `packedGetDiv`, yielding `permQ`. -/
theorem execute_perm_ecall_packed {count : Nat} (packed : Packed count) (data : List Byte)
    (idx : Nat) (hi : idx < count)
    (hdec : decodeInstruction (packedGetDiv 32 packed ⟨idx, hi⟩) = some (.base .ECALL))
    (hbound : 0x1000 + 4 * idx < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (ht0 : state.getReg .x5 = 0) (hkind : state.getReg .x13 = 1) (hlen : state.getReg .x11 = 200)
    (hsrc_al : (state.getReg .x10).toNat % 8 = 0) (hdst_al : (state.getReg .x12).toNat % 8 = 0)
    (hsrc_rg : (state.getReg .x10).toNat + 200 ≤ MEMORY_BYTES)
    (hdst_rg : (state.getReg .x12).toNat + 200 ≤ MEMORY_BYTES)
    (fuel : Nat) (allowCoins : Bool) :
    execute ⟨decode 32 packed, data⟩ (fuel + 1) state allowCoins =
      (do let answer ← permQ (readBuffer state (state.getReg .x10).toNat 200)
          let result ← execute ⟨decode 32 packed, data⟩ fuel
            (writeBits state (state.getReg .x12) answer) allowCoins
          return result.charge 8 1) := by
  have hfetch : fetch ⟨decode 32 packed, data⟩ state = some (.base .ECALL) := by
    unfold fetch
    have hpcNat : state.pc.toNat = 0x1000 + 4 * idx := by
      rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
    have hcond : 0x1000 ≤ state.pc.toNat ∧ state.pc.toNat % 4 = 0 := by omega
    have hdiv : (state.pc.toNat - 0x1000) / 4 = idx := by omega
    simp only [hcond, and_self, ↓reduceIte, hdiv]
    have hget : (decode 32 packed)[idx]? = some (packed.get 32 ⟨idx, hi⟩) := by
      rw [List.getElem?_eq_getElem (by simpa using hi)]
      simp [decode]
    rw [hget, packed_get_eq_getDiv]
    exact hdec
  exact execute_perm_ecall ⟨decode 32 packed, data⟩ state fuel allowCoins
    hfetch ht0 hkind hlen hsrc_al hdst_al hsrc_rg hdst_rg

theorem oracle_run_permQ_bind (oracle : Oracle) (x : PermState) {α : Type}
    (k : PermState → OracleComp World α) :
    oracle.run (permQ x >>= k) =
      (fun r => (r.1, 1 + r.2)) <$> oracle.run (k (oracle.permutation x)) :=
  (oracle_run_public_bind oracle (.inr (.inl x)) k).trans (by
    simp only [Oracle.answer, map_eq_bind_pure_comp, Function.comp_def]
    apply bind_congr; intro ⟨_, _⟩; rfl)

/-! ### Sponge Input Word Decompositions (`leafPermIn0`, `leafPermIn1`, `cap4Input`, `leafCall0Input`) -/

theorem wordOf1600_leafPermIn0 (entry : Entry) (j : Nat) (hj : j < 25) :
    wordOf1600 (leafPermIn0 entry) j =
      if j < 8 then 0#64
      else if j = 8 then 1#64
      else entry.extractLsb' (64 * (j - 9)) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  show (BitVec.extractLsb' (64 * j) 64 (entry.extractLsb' 0 1024 ++ (1#64 ++ 0#512))).getLsbD k = _
  rw [BitVec.getLsbD_extractLsb']
  simp only [hk, decide_true, Bool.true_and]
  by_cases h8 : j < 8
  · rw [if_pos h8, BitVec.getLsbD_append, if_pos (by omega), BitVec.getLsbD_append, if_pos (by omega)]
    simp [BitVec.getLsbD_zero]
  · rw [if_neg h8]
    by_cases heq8 : j = 8
    · subst heq8
      rw [if_pos rfl, BitVec.getLsbD_append, if_pos (by omega), BitVec.getLsbD_append, if_neg (by omega)]
      rw [show 64 * 8 + k - 512 = k by omega]
    · rw [if_neg heq8, BitVec.getLsbD_append, if_neg (by omega), BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
      simp only [hk, show 64 * j + k - 576 < 1024 by omega, decide_true, Bool.true_and, Nat.zero_add]
      rw [show 64 * j + k - 576 = 64 * (j - 9) + k by omega]

theorem wordOf1600_leafPermIn1 (s1 : PermState) (entry : Entry) (j : Nat) (hj : j < 25) :
    wordOf1600 (leafPermIn1 s1 entry) j =
      if j < 9 then wordOf1600 s1 j
      else entry.extractLsb' (64 * (16 + (j - 9))) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  show (BitVec.extractLsb' (64 * j) 64 (entry.extractLsb' 1024 1024 ++ s1.extractLsb' 0 576)).getLsbD k = _
  rw [BitVec.getLsbD_extractLsb']
  simp only [hk, decide_true, Bool.true_and]
  by_cases h9 : j < 9
  · rw [if_pos h9, BitVec.getLsbD_append, if_pos (by omega), BitVec.getLsbD_extractLsb']
    unfold wordOf1600
    rw [BitVec.getLsbD_extractLsb']
    simp only [hk, show 64 * j + k < 576 by omega, decide_true, Bool.true_and, Nat.zero_add]
  · rw [if_neg h9, BitVec.getLsbD_append, if_neg (by omega), BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [hk, show 64 * j + k - 576 < 1024 by omega, decide_true, Bool.true_and]
    rw [show 1024 + (64 * j + k - 576) = 64 * (16 + (j - 9)) + k by omega]

theorem wordOf256_out256 (s : PermState) (j : Nat) (hj : j < 4) :
    wordOf256 (out256 s) j = wordOf1600 s j := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  unfold wordOf256 out256 wordOf1600
  have h256 : 64 * j + k < 256 := by omega
  simp [hk, h256]

theorem wordOf1600_cap4Input (l : Nat) (c0 c1 c2 c3 : Digest) (j : Nat) (hj : j < 25) :
    wordOf1600 (cap4Input l c0 c1 c2 c3) j =
      if j < 8 then 0#64
      else if j = 8 then BitVec.ofNat 64 (0x10 + l)
      else if j < 13 then wordOf256 c0 (j - 9)
      else if j < 17 then wordOf256 c1 (j - 13)
      else if j < 21 then wordOf256 c2 (j - 17)
      else wordOf256 c3 (j - 21) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  show (BitVec.extractLsb' (64 * j) 64 (((((c3 ++ c2) ++ c1) ++ c0) ++ (BitVec.ofNat 64 (0x10 + l) ++ 0#512)))).getLsbD k = _
  rw [BitVec.getLsbD_extractLsb']
  simp only [hk, decide_true, Bool.true_and]
  by_cases h8 : j < 8
  · rw [if_pos h8, BitVec.getLsbD_append, if_pos (by omega), BitVec.getLsbD_append, if_pos (by omega)]
    simp [BitVec.getLsbD_zero]
  · rw [if_neg h8]
    by_cases heq8 : j = 8
    · subst heq8
      rw [if_pos rfl, BitVec.getLsbD_append, if_pos (by omega), BitVec.getLsbD_append, if_neg (by omega)]
      rw [show 64 * 8 + k - 512 = k by omega]
    · rw [if_neg heq8, BitVec.getLsbD_append, if_neg (by omega)]
      by_cases h13 : j < 13
      · rw [if_pos h13, BitVec.getLsbD_append, if_pos (by omega)]
        unfold wordOf256; rw [BitVec.getLsbD_extractLsb']; simp only [hk, decide_true, Bool.true_and]
        rw [show 64 * j + k - 576 = 64 * (j - 9) + k by omega]
      · rw [if_neg h13, BitVec.getLsbD_append, if_neg (by omega)]
        by_cases h17 : j < 17
        · rw [if_pos h17, BitVec.getLsbD_append, if_pos (by omega)]
          unfold wordOf256; rw [BitVec.getLsbD_extractLsb']; simp only [hk, decide_true, Bool.true_and]
          rw [show 64 * j + k - 576 - 256 = 64 * (j - 13) + k by omega]
        · rw [if_neg h17, BitVec.getLsbD_append, if_neg (by omega)]
          by_cases h21 : j < 21
          · rw [if_pos h21, BitVec.getLsbD_append, if_pos (by omega)]
            unfold wordOf256; rw [BitVec.getLsbD_extractLsb']; simp only [hk, decide_true, Bool.true_and]
            rw [show 64 * j + k - 576 - 256 - 256 = 64 * (j - 17) + k by omega]
          · rw [if_neg h21, BitVec.getLsbD_append, if_neg (by omega)]
            unfold wordOf256; rw [BitVec.getLsbD_extractLsb']; simp only [hk, decide_true, Bool.true_and]
            rw [show 64 * j + k - 576 - 256 - 256 - 256 = 64 * (j - 21) + k by omega]

theorem leafCall0Input_ofWords8 (eh : Digest) (salt : Salt) (idx : Index) :
    ofWords8 (wordOf256 eh 0) (wordOf256 eh 1) (wordOf256 eh 2) (wordOf256 eh 3)
      (salt.extractLsb' 0 64) ((0#11) ++ salt.extractLsb' 64 53) (BitVec.ofNat 64 idx.val) 0#64 =
      leafCall0Input eh salt idx := by
  unfold ofWords8 leafCall0Input
  rw [ofWords4_wordOf256]

/-! ### Universal `reduceMod` Word Lemmas (`21`, `67`, `47`) -/

theorem reduceMod_wordOf256 {M : Nat} (hM : 0 < M) (hMlt : M ≤ 128) (d : Digest) :
    wordOf256 (reduceMod M hM d) 0 = wordOf256 d 0 ∧
    wordOf256 (reduceMod M hM d) 1 = wordOf256 d 1 ∧
    wordOf256 (reduceMod M hM d) 2 = wordOf256 d 2 ∧
    wordOf256 (reduceMod M hM d) 3 =
      (((wordOf256 d 3) <<< 29) >>> 29) ||| ((rv64_remu (wordOf256 d 3 >>> 35) (BitVec.ofNat 64 M)) <<< 35) := by
  rw [← reduceModWords_eq hM hMlt d]
  unfold reduceModWords
  have hw := wordOf256_ofWords4 (wordOf256 d 0) (wordOf256 d 1) (wordOf256 d 2)
    (((wordOf256 d 3 <<< 29) >>> 29) ||| (((wordOf256 d 3 >>> 35) % (BitVec.ofNat 64 M)) <<< 35))
  have hrem : rv64_remu (wordOf256 d 3 >>> 35) (BitVec.ofNat 64 M) =
      (wordOf256 d 3 >>> 35) % (BitVec.ofNat 64 M) := by
    unfold rv64_remu
    have hne : BitVec.ofNat 64 M ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
    simp [hne]
  rw [hrem]
  exact hw

theorem reduce21_wordOf256 (d : Digest) :
    wordOf256 (reduce21 d) 0 = wordOf256 d 0 ∧
    wordOf256 (reduce21 d) 1 = wordOf256 d 1 ∧
    wordOf256 (reduce21 d) 2 = wordOf256 d 2 ∧
    wordOf256 (reduce21 d) 3 =
      (((wordOf256 d 3) <<< 29) >>> 29) ||| ((rv64_remu (wordOf256 d 3 >>> 35) 21#64) <<< 35) :=
  reduceMod_wordOf256 (by decide) (by decide) d

theorem reduce47_wordOf256 (d : Digest) :
    wordOf256 (reduce47 d) 0 = wordOf256 d 0 ∧
    wordOf256 (reduce47 d) 1 = wordOf256 d 1 ∧
    wordOf256 (reduce47 d) 2 = wordOf256 d 2 ∧
    wordOf256 (reduce47 d) 3 =
      (((wordOf256 d 3) <<< 29) >>> 29) ||| ((rv64_remu (wordOf256 d 3 >>> 35) 47#64) <<< 35) :=
  reduceMod_wordOf256 (by decide) (by decide) d

/-- Single-instruction 64-bit `REMU w3 (M * 2^35)` equals `wordOf256 (reduceMod M d) 3`. -/
theorem reduceMod_word3_remu {M : Nat} (hM : 0 < M) (hMlt : M ≤ 128) (d : Digest) :
    rv64_remu (wordOf256 d 3) (BitVec.ofNat 64 (M * 2 ^ 35)) = wordOf256 (reduceMod M hM d) 3 := by
  have hw := (reduceMod_wordOf256 hM hMlt d).2.2.2
  rw [hw]
  have hKlt : M * 2 ^ 35 < 2 ^ 64 := by
    have : 128 * 2 ^ 35 < 2 ^ 64 := by decide
    nlinarith
  have hKne : BitVec.ofNat 64 (M * 2 ^ 35) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt hKlt] at this
    have : 0 < M * 2 ^ 35 := Nat.mul_pos hM (by decide)
    omega
  have hMne : BitVec.ofNat 64 M ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
  apply BitVec.eq_of_toNat_eq
  set w := wordOf256 d 3
  have hlow_nat : ((w <<< 29) >>> 29).toNat = w.toNat % 2 ^ 35 := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    have hpow : 2 ^ 64 = 2 ^ 35 * 2 ^ 29 := by decide
    rw [hpow, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 29)]
  have hMbeq : (BitVec.ofNat 64 M == 0#64) = false := beq_false_of_ne hMne
  have hKbeq : (BitVec.ofNat 64 (M * 2 ^ 35) == 0#64) = false := beq_false_of_ne hKne
  have htop_nat : (rv64_remu (w >>> 35) (BitVec.ofNat 64 M)).toNat = (w.toNat / 2 ^ 35) % M := by
    simp only [rv64_remu, hMbeq, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_umod, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : M < 2 ^ 64)]
  have hsh_nat : ((rv64_remu (w >>> 35) (BitVec.ofNat 64 M)) <<< 35).toNat =
      ((w.toNat / 2 ^ 35) % M) * 2 ^ 35 := by
    rw [BitVec.toNat_shiftLeft, htop_nat, Nat.shiftLeft_eq]
    have hlt1 : ((w.toNat / 2 ^ 35) % M) * 2 ^ 35 < M * 2 ^ 35 :=
      Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hM) (by decide)
    exact Nat.mod_eq_of_lt (lt_trans hlt1 hKlt)
  have hdisj : ((w <<< 29) >>> 29).toNat ||| ((rv64_remu (w >>> 35) (BitVec.ofNat 64 M)) <<< 35).toNat =
      (w.toNat % 2 ^ 35) + 2 ^ 35 * ((w.toNat / 2 ^ 35) % M) := by
    rw [hlow_nat, hsh_nat, Nat.or_comm]
    have h1 : ((w.toNat / 2 ^ 35) % M) * 2 ^ 35 ||| w.toNat % 2 ^ 35 =
        ((w.toNat / 2 ^ 35) % M) * 2 ^ 35 + w.toNat % 2 ^ 35 := by
      rw [← Nat.shiftLeft_eq]
      exact (Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt w.toNat (by decide : 0 < 2 ^ 35)) ((w.toNat / 2 ^ 35) % M)).symm
    rw [h1]; ring
  rw [BitVec.toNat_or, hdisj]
  simp only [rv64_remu, hKbeq, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_umod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hKlt]
  rw [Nat.mul_comm M (2 ^ 35), Nat.mod_mul]

/-! ### `sub_harden5` (`ck_harden5` at `1000..1023`, 5 compression calls + `reduce47`) -/

def harden5InitBlock : List Instr :=
  [.SD .x21 .x0 32#12, .SD .x21 .x0 40#12, .SD .x21 .x0 48#12,
   .ADDI .x10 .x21 0#12, .ADDI .x11 .x0 64#12, .ADDI .x12 .x21 0#12,
   .ADDI .x13 .x0 0#12, .ADDI .x5 .x0 0#12, .ADDI .x15 .x14 5#12]

def harden5PreEcallBlock : List Instr :=
  [.SLLI .x6 .x14 56#6, .SD .x21 .x6 56#12]

def harden5EpilogueBlock : List Instr :=
  [.ADDI .x15 .x0 47#12, .LD .x6 .x21 24#12, .SRLI .x7 .x6 35#6, .REMU .x7 .x7 .x15,
   .SLLI .x7 .x7 35#6, .SLLI .x6 .x6 29#6, .SRLI .x6 .x6 29#6, .OR .x6 .x6 .x7,
   .SD .x21 .x6 24#12]

structure HasHarden5Subroutine {count : Nat} (packed : Packed count) (h5Base : Nat) : Prop where
  hBound : h5Base + 24 ≤ count
  hInit : BlockMatches packed h5Base harden5InitBlock
  hPre : BlockMatches packed (h5Base + 9) harden5PreEcallBlock
  hCall : decodeInstruction (packedGetDiv 32 packed ⟨h5Base + 11, by omega⟩) = some (.base .ECALL)
  hInc : decodeInstruction (packedGetDiv 32 packed ⟨h5Base + 12, by omega⟩) = some (.base (.ADDI .x14 .x14 1#12))
  hLoop : decodeInstruction (packedGetDiv 32 packed ⟨h5Base + 13, by omega⟩) = some (.base (.BLTU .x14 .x15 (BitVec.ofNat 13 (8192 - 16))))
  hEpi : BlockMatches packed (h5Base + 14) harden5EpilogueBlock
  hRet : decodeInstruction (packedGetDiv 32 packed ⟨h5Base + 23, by omega⟩) = some (.base (.JALR .x0 .x1 0#12))

set_option exponentiation.threshold 2048 in
private theorem check_h5_init : BlockMatches CommitGolf.Artifact.checkCode 1000 harden5InitBlock :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem check_h5_pre : BlockMatches CommitGolf.Artifact.checkCode 1009 harden5PreEcallBlock :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩
set_option exponentiation.threshold 2048 in
private theorem check_h5_epi : BlockMatches CommitGolf.Artifact.checkCode 1014 harden5EpilogueBlock :=
  ⟨by decide, fun i => by fin_cases i <;> rfl⟩

set_option exponentiation.threshold 2048 in
private theorem check_h5_call : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1011, by decide⟩) = some (.base .ECALL) := rfl
set_option exponentiation.threshold 2048 in
private theorem check_h5_inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1012, by decide⟩) = some (.base (.ADDI .x14 .x14 1#12)) := rfl
set_option exponentiation.threshold 2048 in
private theorem check_h5_loop : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1013, by decide⟩) = some (.base (.BLTU .x14 .x15 (BitVec.ofNat 13 (8192 - 16)))) := rfl
set_option exponentiation.threshold 2048 in
private theorem check_h5_ret : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1023, by decide⟩) = some (.base (.JALR .x0 .x1 0#12)) := rfl

theorem check_has_harden5_subroutine : HasHarden5Subroutine CommitGolf.Artifact.checkCode 1000 :=
  ⟨by decide, check_h5_init, check_h5_pre, check_h5_call, check_h5_inc, check_h5_loop, check_h5_epi, check_h5_ret⟩

private theorem se13_neg16 : signExtend13 (BitVec.ofNat 13 (8192 - 16)) = BitVec.ofNat 64 (2 ^ 64 - 16) := by
  decide

def harden5StepState (s : MachineState) (d : Digest) : MachineState :=
  let sPre := harden5PreEcallBlock.foldl execInstrBr s
  let sE := writeBits sPre (BitVec.ofNat 64 SCRATCH_IO) d
  execInstrBr (execInstrBr sE (.ADDI .x14 .x14 1#12)) (.BLTU .x14 .x15 (BitVec.ofNat 13 (8192 - 16)))

def harden5Next (state : MachineState) (y1 y2 y3 y4 y5 : Digest) : MachineState :=
  let s0 := harden5InitBlock.foldl execInstrBr state
  let s5 := harden5StepState (harden5StepState (harden5StepState (harden5StepState (harden5StepState s0 y1) y2) y3) y4) y5
  execInstrBr (harden5EpilogueBlock.foldl execInstrBr s5) (.JALR .x0 .x1 0#12)

private theorem bltu_getReg (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BLTU r1 r2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split_ifs <;> rfl

private theorem bltu_getMem (s : MachineState) (r1 r2 : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BLTU r1 r2 imm)).getMem a = s.getMem a := by
  dsimp only [execInstrBr]; split_ifs <;> rfl

private theorem scratch_io_addr_ne {a b : Nat} (ha : a < 1024) (hb : b < 1024) (hne : a ≠ b) :
    BitVec.ofNat 64 (SCRATCH_IO + a) ≠ BitVec.ofNat 64 (SCRATCH_IO + b) := by
  intro h
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, SCRATCH_IO] at hnat
  omega

private theorem h5_pre_props (state : MachineState) (h5Base tag : Nat) (htag : tag < 256)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (h5Base + 9)))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tag)
    (hZero : ∀ j ∈ [4, 5, 6], state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) :
    let sPre := harden5PreEcallBlock.foldl execInstrBr state
    (∀ (i : Nat) (hi : i < harden5PreEcallBlock.length),
      memoryArgumentsValid ((harden5PreEcallBlock.take i).foldl execInstrBr state) harden5PreEcallBlock[i] = true) ∧
    sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * (h5Base + 11)) ∧
    (∀ r, r ≠ .x6 → sPre.getReg r = state.getReg r) ∧
    (∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) → sPre.getMem addr = state.getMem addr) ∧
    readBuffer sPre SCRATCH_IO 64 = hardenInput (readBuffer state SCRATCH_IO 32) (BitVec.ofNat 8 tag) := by
  intro sPre
  have hPre_val : ∀ (i : Nat) (hi : i < harden5PreEcallBlock.length),
      memoryArgumentsValid ((harden5PreEcallBlock.take i).foldl execInstrBr state) harden5PreEcallBlock[i] = true := by
    intro i hi
    simp only [harden5PreEcallBlock, List.length_cons, List.length_nil] at hi
    interval_cases i
    · rfl
    · simp only [List.take, List.foldl_cons, List.foldl_nil, harden5PreEcallBlock, List.getElem_cons_succ,
        List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21, se12_56]
      rw [← BitVec.ofNat_add]
      exact accessValid_8_of_aligned (SCRATCH_IO + 56) (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO MEMORY_BYTES; omega)
  have hsPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * (h5Base + 11)) := by
    rw [pc_foldl_linear _ _ (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have hsPre_reg_pres : ∀ r, r ≠ .x6 → sPre.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved harden5PreEcallBlock state r
      (reg_not_in_block harden5PreEcallBlock [.x6] (by decide) r (by simpa using hr))
  have hsPre_mem_out : ∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) →
      sPre.getMem addr = state.getMem addr := fun addr hne => by
    simp only [sPre, harden5PreEcallBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      setPC_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq,
      ↓reduceIte, hx21, se12_56]
    rw [← BitVec.ofNat_add]
    exact MachineState.getMem_setMem_ne hne
  have hsPre_mem_56 : sPre.getMem (BitVec.ofNat 64 (SCRATCH_IO + 56)) = BitVec.ofNat 64 tag <<< 56 := by
    simp only [sPre, harden5PreEcallBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      setPC_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx21, se12_56]
    rw [← BitVec.ofNat_add, MachineState.getMem_setMem_eq, hx14]; rfl
  have hsPre_in : readBuffer sPre SCRATCH_IO 64 =
      hardenInput (readBuffer state SCRATCH_IO 32) (BitVec.ofNat 8 tag) := by
    rw [readBuffer_64_eq_ofWords8 sPre SCRATCH_IO scratch_io_al]
    have hne : ∀ k < 7, BitVec.ofNat 64 (SCRATCH_IO + 8 * k) ≠ BitVec.ofNat 64 (SCRATCH_IO + 56) :=
      fun k hk => scratch_io_addr_ne (by omega) (by omega) (by omega)
    have hm0 := hsPre_mem_out _ (hne 0 (by decide))
    have hm1 := hsPre_mem_out _ (hne 1 (by decide))
    have hm2 := hsPre_mem_out _ (hne 2 (by decide))
    have hm3 := hsPre_mem_out _ (hne 3 (by decide))
    have hm4 := (hsPre_mem_out _ (hne 4 (by decide))).trans (hZero 4 (by decide))
    have hm5 := (hsPre_mem_out _ (hne 5 (by decide))).trans (hZero 5 (by decide))
    have hm6 := (hsPre_mem_out _ (hne 6 (by decide))).trans (hZero 6 (by decide))
    simp only [Nat.mul_zero, Nat.add_zero] at hm0
    rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hsPre_mem_56]
    unfold ofWords8
    rw [← readBuffer_32_eq_ofWords4 state SCRATCH_IO scratch_io_al]
    exact hardenInput_ofWords4 (readBuffer state SCRATCH_IO 32) tag htag
  exact ⟨hPre_val, hsPre_pc, hsPre_reg_pres, hsPre_mem_out, hsPre_in⟩

private theorem h5_post_from_sE (h5Base : Nat) (hbound : 0x1000 + 4 * (h5Base + 24) < 2 ^ 64)
    (state sE : MachineState) (d : Digest)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (habi : CompressionABI state)
    (tag endTag : Nat) (htag : tag < endTag) (hend : endTag < 256)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tag)
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 endTag)
    (hsE_pc : sE.pc = BitVec.ofNat 64 (0x1000 + 4 * (h5Base + 12)))
    (hsE_reg : ∀ r, r ≠ .x6 → sE.getReg r = state.getReg r)
    (hsE_mem_lo : ∀ j < 4, sE.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d j)
    (hsE_mem_hi : ∀ j ∈ [4, 5, 6], sE.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64)
    (hsE_mem_out : ∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
      sE.getMem addr = state.getMem addr) :
    let sB := execInstrBr (execInstrBr sE (.ADDI .x14 .x14 1#12)) (.BLTU .x14 .x15 (BitVec.ofNat 13 (8192 - 16)))
    sB.pc = BitVec.ofNat 64 (0x1000 + 4 * (if tag + 1 < endTag then h5Base + 9 else h5Base + 14)) ∧
    sB.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
    CompressionABI sB ∧
    sB.getReg .x14 = BitVec.ofNat 64 (tag + 1) ∧
    sB.getReg .x15 = BitVec.ofNat 64 endTag ∧
    (∀ r, r ∉ [.x6, .x14] → sB.getReg r = state.getReg r) ∧
    (∀ j < 4, sB.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d j) ∧
    (∀ j ∈ [4, 5, 6], sB.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) ∧
    (∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
      sB.getMem addr = state.getMem addr) := by
  intro sB
  let sI := execInstrBr sE (.ADDI .x14 .x14 1#12)
  have hsI_pc : sI.pc = BitVec.ofNat 64 (0x1000 + 4 * (h5Base + 13)) := by
    simp only [sI, execInstrBr, setPC_pc, hsE_pc, pc_add_4]; congr 1
  have hsI_x14 : sI.getReg .x14 = BitVec.ofNat 64 (tag + 1) := by
    simp only [sI, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, ↓reduceIte,
      hsE_reg .x14 (by decide), hx14, se12_1, ← BitVec.ofNat_add]; rfl
  have hsI_x15 : sI.getReg .x15 = BitVec.ofNat 64 endTag := by
    simp only [sI, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq,
      ↓reduceIte, hsE_reg .x15 (by decide), hx15]
  have hsI_mem : ∀ a, sI.getMem a = sE.getMem a := fun a => by
    simp only [sI, execInstrBr, setPC_getMem, setReg_getMem]
  have hsB_mem : ∀ a, sB.getMem a = sE.getMem a := fun a =>
    (bltu_getMem sI .x14 .x15 _ a).trans (hsI_mem a)
  have hbltu : BitVec.ult (sI.getReg .x14) (sI.getReg .x15) = decide (tag + 1 < endTag) := by
    rw [hsI_x14, hsI_x15]
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tag + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : endTag < 2 ^ 64)]
  have hreg_out : ∀ r, r ∉ [Reg.x6, .x14] → sB.getReg r = state.getReg r := fun r hr => by
    have hne6 : r ≠ .x6 := fun h => hr (by simp [h])
    have hne14 : r ≠ .x14 := fun h => hr (by simp [h])
    rw [bltu_getReg]
    simp only [sI, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, hne14,
      ↓reduceIte, hsE_reg r hne6]
  refine ⟨?_, ?_, ?_, ?_, ?_, hreg_out, ?_, ?_, ?_⟩
  · change (execInstrBr sI (.BLTU .x14 .x15 (BitVec.ofNat 13 (8192 - 16)))).pc = _
    simp only [execInstrBr, hbltu, hsI_pc, se13_neg16, pc_add_4]
    by_cases hlt : tag + 1 < endTag
    · simp only [hlt, decide_true, ↓reduceIte, setPC_pc, ← BitVec.ofNat_add]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      have hwrap : (0x1000 + 4 * (h5Base + 13) + (2 ^ 64 - 16)) =
          2 ^ 64 + (0x1000 + 4 * (h5Base + 9)) := by omega
      rw [hwrap, Nat.add_mod_left]
    · simp only [hlt, decide_false, ↓reduceIte, setPC_pc]; congr 1
  · rw [hreg_out .x21 (by decide), hx21]
  · exact habi.transfer (fun r hr => hreg_out r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide))
  · exact (bltu_getReg sI .x14 .x15 _ .x14).trans hsI_x14
  · exact (bltu_getReg sI .x14 .x15 _ .x15).trans hsI_x15
  · intro j hj; exact (hsB_mem _).trans (hsE_mem_lo j hj)
  · intro j hj; exact (hsB_mem _).trans (hsE_mem_hi j hj)
  · intro addr hout; exact (hsB_mem _).trans (hsE_mem_out addr hout)

private theorem sub_h5_iter_post (h5Base : Nat) (hbound : 0x1000 + 4 * (h5Base + 24) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (h5Base + 9)))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (habi : CompressionABI state)
    (tag endTag : Nat) (htag : tag < endTag) (hend : endTag < 256)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tag)
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 endTag)
    (hZero : ∀ j ∈ [4, 5, 6], state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) (d : Digest) :
    (harden5StepState state d).pc = BitVec.ofNat 64 (0x1000 + 4 * (if tag + 1 < endTag then h5Base + 9 else h5Base + 14)) ∧
    (harden5StepState state d).getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
    CompressionABI (harden5StepState state d) ∧
    (harden5StepState state d).getReg .x14 = BitVec.ofNat 64 (tag + 1) ∧
    (harden5StepState state d).getReg .x15 = BitVec.ofNat 64 endTag ∧
    (∀ r, r ∉ [.x6, .x14] → (harden5StepState state d).getReg r = state.getReg r) ∧
    (∀ j < 4, (harden5StepState state d).getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d j) ∧
    (∀ j ∈ [4, 5, 6], (harden5StepState state d).getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) ∧
    (∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
      (harden5StepState state d).getMem addr = state.getMem addr) := by
  obtain ⟨_, hsPre_pc, hsPre_reg_pres, hsPre_mem_out, _⟩ :=
    h5_pre_props state h5Base tag (by omega) hpc hx21 hx14 hZero
  set sPre := harden5PreEcallBlock.foldl execInstrBr state
  have hw := writeBits_256_getMem sPre SCRATCH_IO scratch_io_al (by unfold SCRATCH_IO; omega) d
  exact h5_post_from_sE h5Base hbound state (writeBits sPre (BitVec.ofNat 64 SCRATCH_IO) d) d
    hx21 habi tag endTag htag hend hx14 hx15
    (by rw [writeBits_pc, hsPre_pc, pc_add_4]; congr 1)
    (fun r hr => (writeBits_register sPre _ d r).trans (hsPre_reg_pres r hr))
    hw.1
    (fun j hj => by
      have hj_rng : j = 4 ∨ j = 5 ∨ j = 6 := by simpa using hj
      rw [hw.2 _ (fun k hk => scratch_io_addr_ne (by omega) (by omega) (by omega))]
      exact (hsPre_mem_out _ (scratch_io_addr_ne (by omega) (by omega) (by omega))).trans (hZero j hj))
    (fun addr hout => (hw.2 addr (fun k hk => hout k (by omega))).trans (hsPre_mem_out addr (hout 7 (by decide))))

private theorem sub_h5_iter_exec {count : Nat} (packed : Packed count) (data : List Byte)
    (h5Base : Nat) (h5 : HasHarden5Subroutine packed h5Base)
    (hbound : 0x1000 + 4 * (h5Base + 24) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (h5Base + 9)))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (habi : CompressionABI state)
    (tag : Nat) (htag : tag < 256)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tag)
    (hZero : ∀ j ∈ [4, 5, 6], state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64)
    (fuel : Nat) (allowCoins : Bool) :
    execute ⟨decode 32 packed, data⟩ (5 + fuel) state allowCoins =
      (do let d ← compQ (hardenInput (readBuffer state SCRATCH_IO 32) (BitVec.ofNat 8 tag))
          let result ← execute ⟨decode 32 packed, data⟩ fuel (harden5StepState state d) allowCoins
          return result.charge 12 1) := by
  obtain ⟨hPre_val, hsPre_pc, hsPre_reg_pres, _, hsPre_in⟩ :=
    h5_pre_props state h5Base tag htag hpc hx21 hx14 hZero
  set sPre := harden5PreEcallBlock.foldl execInstrBr state
  have h5eq : 5 + fuel = harden5PreEcallBlock.length + (3 + fuel) := by
    show 5 + fuel = 2 + (3 + fuel); omega
  rw [h5eq, execute_linear_block packed data (h5Base + 9) harden5PreEcallBlock h5.hPre (by decide)
    (by omega) state hpc hPre_val]
  have habiPre : CompressionABI sPre := habi.transfer (fun r hr => hsPre_reg_pres r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide))
  have h3eq : 3 + fuel = (2 + fuel) + 1 := by omega
  rw [h3eq, execute_compress_ecall_packed packed data (h5Base + 11) (by have := h5.hBound; omega)
    h5.hCall (by omega) sPre hsPre_pc habiPre.1 habiPre.2.2.2.2 habiPre.2.2.1
    (by rw [habiPre.2.1, scratch_io_toNat]; exact scratch_io_al)
    (by rw [habiPre.2.2.2.1, scratch_io_toNat]; exact scratch_io_al)
    (by rw [habiPre.2.1, scratch_io_toNat]; exact scratch_io_rg64)
    (by rw [habiPre.2.2.2.1, scratch_io_toNat]; exact scratch_io_rg32) (2 + fuel) allowCoins]
  rw [habiPre.2.1, scratch_io_toNat, habiPre.2.2.2.1, hsPre_in]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro d
  set sE := writeBits sPre (BitVec.ofNat 64 SCRATCH_IO) d
  have hsE_pc : sE.pc = BitVec.ofNat 64 (0x1000 + 4 * (h5Base + 12)) := by
    rw [writeBits_pc, hsPre_pc, pc_add_4]; congr 1
  have h2eq : 2 + fuel = (1 + fuel) + 1 := by omega
  rw [h2eq, execute_single_base packed data (h5Base + 12) (.ADDI .x14 .x14 1#12)
    (by have := h5.hBound; omega) h5.hInc (by simp) (by omega) sE hsE_pc rfl]
  set sI := execInstrBr sE (.ADDI .x14 .x14 1#12)
  have hsI_pc : sI.pc = BitVec.ofNat 64 (0x1000 + 4 * (h5Base + 13)) := by
    simp only [sI, execInstrBr, setPC_pc, hsE_pc, pc_add_4]; congr 1
  simp only [bind_assoc, pure_bind]
  rw [show 1 + fuel = fuel + 1 by omega, execute_single_base packed data (h5Base + 13)
    (.BLTU .x14 .x15 (BitVec.ofNat 13 (8192 - 16)))
    (by have := h5.hBound; omega) h5.hLoop (by simp) (by omega) sI hsI_pc rfl]
  simp only [bind_assoc, pure_bind]
  have hsEq : execInstrBr sI (.BLTU .x14 .x15 (BitVec.ofNat 13 (8192 - 16))) = harden5StepState state d := rfl
  rw [hsEq]
  apply bind_congr; intro res
  have hcy : blockCycles harden5PreEcallBlock = 2 := rfl
  simp only [charge_charge, hcy, instructionCycles]

private theorem sub_h5_iter {count : Nat} (packed : Packed count) (data : List Byte)
    (h5Base : Nat) (h5 : HasHarden5Subroutine packed h5Base)
    (hbound : 0x1000 + 4 * (h5Base + 24) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * (h5Base + 9)))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (habi : CompressionABI state)
    (tag endTag : Nat) (htag : tag < endTag) (hend : endTag < 256)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tag)
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 endTag)
    (hZero : ∀ j ∈ [4, 5, 6], state.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) :
    (∀ d,
      (harden5StepState state d).pc = BitVec.ofNat 64 (0x1000 + 4 * (if tag + 1 < endTag then h5Base + 9 else h5Base + 14)) ∧
      (harden5StepState state d).getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      CompressionABI (harden5StepState state d) ∧
      (harden5StepState state d).getReg .x14 = BitVec.ofNat 64 (tag + 1) ∧
      (harden5StepState state d).getReg .x15 = BitVec.ofNat 64 endTag ∧
      (∀ r, r ∉ [.x6, .x14] → (harden5StepState state d).getReg r = state.getReg r) ∧
      (∀ j < 4, (harden5StepState state d).getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d j) ∧
      (∀ j ∈ [4, 5, 6], (harden5StepState state d).getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64) ∧
      (∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
        (harden5StepState state d).getMem addr = state.getMem addr)) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (5 + fuel) state allowCoins =
        (do let d ← compQ (hardenInput (readBuffer state SCRATCH_IO 32) (BitVec.ofNat 8 tag))
            let result ← execute ⟨decode 32 packed, data⟩ fuel (harden5StepState state d) allowCoins
            return result.charge 12 1) :=
  ⟨sub_h5_iter_post h5Base hbound state hpc hx21 habi tag endTag htag hend hx14 hx15 hZero,
   sub_h5_iter_exec packed data h5Base h5 hbound state hpc hx21 habi tag (by omega) hx14 hZero⟩

attribute [local irreducible] harden5StepState

private theorem sub_h5_epilogue_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (h5Base : Nat) (h5 : HasHarden5Subroutine packed h5Base)
    (hbound : 0x1000 + 4 * (h5Base + 24) < 2 ^ 64)
    (state s5 : MachineState) (y5 : Digest)
    (h5pc : s5.pc = BitVec.ofNat 64 (0x1000 + 4 * (h5Base + 14)))
    (h5x21 : s5.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (h5reg : ∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] → s5.getReg r = state.getReg r)
    (h5mem : ∀ j < 4, s5.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y5 j)
    (h5out : ∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → s5.getMem addr = state.getMem addr) :
    Harden4Post state (execInstrBr (harden5EpilogueBlock.foldl execInstrBr s5) (.JALR .x0 .x1 0#12)) (reduce47 y5) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (10 + fuel) s5 allowCoins =
        (execute ⟨decode 32 packed, data⟩ fuel
          (execInstrBr (harden5EpilogueBlock.foldl execInstrBr s5) (.JALR .x0 .x1 0#12)) allowCoins >>=
          fun res => pure (res.charge 13 0)) := by
  let sEpi := harden5EpilogueBlock.foldl execInstrBr s5
  have hEpi_val : ∀ (i : Nat) (hi : i < harden5EpilogueBlock.length),
      memoryArgumentsValid ((harden5EpilogueBlock.take i).foldl execInstrBr s5) harden5EpilogueBlock[i] = true := by
    intro i hi
    simp only [harden5EpilogueBlock, List.length_cons, List.length_nil] at hi
    interval_cases i
    · rfl
    · simp only [List.take, List.foldl_cons, List.foldl_nil, harden5EpilogueBlock, List.getElem_cons_succ,
        List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, reduceCtorEq, ↓reduceIte, h5x21, se12_24]
      rw [← BitVec.ofNat_add]; exact accessValid_8_of_aligned (SCRATCH_IO + 24) (by decide) (by decide)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [List.take, List.foldl_cons, List.foldl_nil, harden5EpilogueBlock, List.getElem_cons_succ,
        List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, reduceCtorEq, ↓reduceIte, h5x21, se12_24]
      rw [← BitVec.ofNat_add]; exact accessValid_8_of_aligned (SCRATCH_IO + 24) (by decide) (by decide)
  have hEpi_pc : sEpi.pc = BitVec.ofNat 64 (0x1000 + 4 * (h5Base + 23)) := by
    rw [pc_foldl_linear _ _ (by decide), h5pc, ← BitVec.ofNat_add]; rfl
  have hEpi_reg : ∀ r, r ∉ [Reg.x6, .x7, .x15] → sEpi.getReg r = s5.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved harden5EpilogueBlock s5 r
      (reg_not_in_block harden5EpilogueBlock [.x6, .x7, .x15] (by decide) r hr)
  have hEpi_mem_out : ∀ addr, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 24) → sEpi.getMem addr = s5.getMem addr :=
    fun addr hne => foldl_execInstrBr_getMem_outside_sd .x21 [24] harden5EpilogueBlock s5 addr (by decide)
      (fun off hoff => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; subst hoff
        rw [h5x21, ← BitVec.ofNat_add]; exact hne)
  have hEpi_mem_24 : sEpi.getMem (BitVec.ofNat 64 (SCRATCH_IO + 24)) = wordOf256 (reduce47 y5) 3 := by
    have hred := (reduce47_wordOf256 y5).2.2.2
    rw [hred]
    have hld := h5mem 3 (by decide)
    let eA : List Instr := [.ADDI .x15 .x0 47#12, .LD .x6 .x21 24#12]
    let eB : List Instr := [.SRLI .x7 .x6 35#6, .REMU .x7 .x7 .x15, .SLLI .x7 .x7 35#6,
      .SLLI .x6 .x6 29#6, .SRLI .x6 .x6 29#6, .OR .x6 .x6 .x7]
    let sA := eA.foldl execInstrBr s5
    let sB := eB.foldl execInstrBr sA
    have hsEpi_eq : sEpi = execInstrBr sB (.SD .x21 .x6 24#12) := rfl
    have hA_x15 : sA.getReg .x15 = 47#64 := by
      simp only [sA, eA, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have hA_x6 : sA.getReg .x6 = wordOf256 y5 3 := by
      simp only [sA, eA, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
        setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h5x21, se12_24,
        ← BitVec.ofNat_add, hld]
    have hA_x21 : sA.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := by
      simp only [sA, eA, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, reduceCtorEq, ↓reduceIte, h5x21]
    have hB_x21 : sB.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO :=
      (foldl_execInstrBr_getReg_preserved eB sA .x21 (by decide)).trans hA_x21
    have hB_x6 : sB.getReg .x6 =
        (((wordOf256 y5 3) <<< 29) >>> 29) ||| ((rv64_remu (wordOf256 y5 3 >>> 35) 47#64) <<< 35) := by
      simp only [sB, eB, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_if, reduceCtorEq, ↓reduceIte, hA_x6, hA_x15]; rfl
    rw [hsEpi_eq]
    simp only [execInstrBr, setPC_getMem, hB_x21, hB_x6, se12_24, ← BitVec.ofNat_add,
      MachineState.getMem_setMem_eq]
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change (execInstrBr sEpi (.JALR .x0 .x1 0#12)).pc = _
      simp only [execInstrBr, setPC_pc, hEpi_reg .x1 (by decide), h5reg .x1 (by decide), se12_0, bv64_add_zero]
    · intro j hj
      simp only [execInstrBr, setPC_getMem, setReg_getMem]
      have hred := reduce47_wordOf256 y5
      interval_cases j
      · rw [hEpi_mem_out _ (by decide), h5mem 0 (by decide), hred.1]
      · rw [hEpi_mem_out _ (by decide), h5mem 1 (by decide), hred.2.1]
      · rw [hEpi_mem_out _ (by decide), h5mem 2 (by decide), hred.2.2.1]
      · exact hEpi_mem_24
    · intro addr hout
      simp only [execInstrBr, setPC_getMem, setReg_getMem]
      rw [hEpi_mem_out addr (hout 3 (by decide))]
      exact h5out addr hout
    · intro r hr
      simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_if]
      split_ifs with h0
      · subst h0; exact (getReg_x0 state).symm
      · rw [hEpi_reg r (by intro h; exact hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;> decide))]
        exact h5reg r hr
  · intro fuel allowCoins
    have h10eq : 10 + fuel = harden5EpilogueBlock.length + (fuel + 1) := by
      show 10 + fuel = 9 + (fuel + 1); omega
    rw [h10eq, execute_linear_block packed data (h5Base + 14) harden5EpilogueBlock h5.hEpi (by decide)
      (by omega) s5 h5pc hEpi_val]
    rw [execute_single_base packed data (h5Base + 23) (.JALR .x0 .x1 0#12)
      (by have := h5.hBound; omega) h5.hRet (by simp) (by omega) sEpi hEpi_pc rfl]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro res
    have hcy : blockCycles harden5EpilogueBlock = 12 := rfl
    simp only [charge_charge, hcy, instructionCycles]

/-- Exact CPS specification of `ck_harden5` (`44` steps, `82` cycles, `5` compression calls -> `harden5Q`). -/
theorem sub_harden5_spec {count : Nat} (packed : Packed count) (data : List Byte)
    (h5Base : Nat) (h5 : HasHarden5Subroutine packed h5Base)
    (hbound : 0x1000 + 4 * (h5Base + 24) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * h5Base))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (tagBase : Nat) (htag : tagBase + 5 < 256)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tagBase) :
    (∀ y1 y2 y3 y4 y5, Harden4Post state (harden5Next state y1 y2 y3 y4 y5) (reduce47 y5)) ∧
    ∀ fuel allowCoins,
      execute ⟨decode 32 packed, data⟩ (44 + fuel) state allowCoins =
        (do let y1 ← compQ (hardenInput (readBuffer state SCRATCH_IO 32) (BitVec.ofNat 8 tagBase))
            let y2 ← compQ (hardenInput y1 (BitVec.ofNat 8 (tagBase + 1)))
            let y3 ← compQ (hardenInput y2 (BitVec.ofNat 8 (tagBase + 2)))
            let y4 ← compQ (hardenInput y3 (BitVec.ofNat 8 (tagBase + 3)))
            let y5 ← compQ (hardenInput y4 (BitVec.ofNat 8 (tagBase + 4)))
            let result ← execute ⟨decode 32 packed, data⟩ fuel (harden5Next state y1 y2 y3 y4 y5) allowCoins
            return result.charge 82 5) := by
  let s0 := harden5InitBlock.foldl execInstrBr state
  have hI_val : ∀ (i : Nat) (hi : i < harden5InitBlock.length),
      memoryArgumentsValid ((harden5InitBlock.take i).foldl execInstrBr state) harden5InitBlock[i] = true := by
    intro i hi
    simp only [harden5InitBlock, List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp only [List.take, List.foldl_nil, harden5InitBlock, List.getElem_cons_zero,
        memoryArgumentsValid, memAccess, hx21, se12_32]
      rw [← BitVec.ofNat_add]; exact accessValid_8_of_aligned (SCRATCH_IO + 32) (by decide) (by decide)
    · simp only [List.take, List.foldl_cons, List.foldl_nil, harden5InitBlock, List.getElem_cons_succ,
        List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC,
        setMem_getReg, hx21, se12_40]
      rw [← BitVec.ofNat_add]; exact accessValid_8_of_aligned (SCRATCH_IO + 40) (by decide) (by decide)
    · simp only [List.take, List.foldl_cons, List.foldl_nil, harden5InitBlock, List.getElem_cons_succ,
        List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg_setPC,
        setMem_getReg, hx21, se12_48]
      rw [← BitVec.ofNat_add]; exact accessValid_8_of_aligned (SCRATCH_IO + 48) (by decide) (by decide)
    all_goals rfl
  have hs0_pc : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * (h5Base + 9)) := by
    rw [pc_foldl_linear _ _ (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have hs0_reg_pres : ∀ r, r ∉ [Reg.x5, .x10, .x11, .x12, .x13, .x15] → s0.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved harden5InitBlock state r
      (reg_not_in_block harden5InitBlock [.x5, .x10, .x11, .x12, .x13, .x15] (by decide) r hr)
  have hs0_x21 : s0.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := (hs0_reg_pres .x21 (by decide)).trans hx21
  have hs0_x14 : s0.getReg .x14 = BitVec.ofNat 64 tagBase := (hs0_reg_pres .x14 (by decide)).trans hx14
  have hs0_abi : CompressionABI s0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [s0, harden5InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, getReg_x0,
        reduceCtorEq, ↓reduceIte, hx21, se12_0, bv64_add_zero]
      try rfl
  have hs0_x15 : s0.getReg .x15 = BitVec.ofNat 64 (tagBase + 5) := by
    simp only [s0, harden5InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx14,
      show signExtend12 5#12 = BitVec.ofNat 64 5 by decide, ← BitVec.ofNat_add]
  have hs0_mem_out : ∀ addr, (∀ j ∈ [4, 5, 6], addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) →
      s0.getMem addr = state.getMem addr := fun addr hout =>
    foldl_execInstrBr_getMem_outside_sd .x21 [32, 40, 48] harden5InitBlock state addr (by decide)
      (fun off hoff => by
        rw [hx21, ← BitVec.ofNat_add]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl
        · exact hout 4 (by decide)
        · exact hout 5 (by decide)
        · exact hout 6 (by decide))
  have hs0_zero : ∀ j ∈ [4, 5, 6], s0.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = 0#64 := by
    let bZ : List Instr := [.SD .x21 .x0 32#12, .SD .x21 .x0 40#12, .SD .x21 .x0 48#12]
    let bR : List Instr := [.ADDI .x10 .x21 0#12, .ADDI .x11 .x0 64#12, .ADDI .x12 .x21 0#12,
      .ADDI .x13 .x0 0#12, .ADDI .x5 .x0 0#12, .ADDI .x15 .x14 5#12]
    let sZ := bZ.foldl execInstrBr state
    have hs0_eq : s0 = bR.foldl execInstrBr sZ := rfl
    have hR_mem : ∀ a, s0.getMem a = sZ.getMem a := fun a => by
      rw [hs0_eq]; exact foldl_execInstrBr_getMem_outside_sd .x0 [] bR sZ a (by decide) (by simp)
    intro j hj
    rw [hR_mem]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · simp only [sZ, bZ, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
        MachineState.getReg_setPC, setMem_getReg, getReg_x0, hx21, se12_32, se12_40, se12_48, ← BitVec.ofNat_add]
      rw [MachineState.getMem_setMem_ne (by decide), setPC_getMem,
          MachineState.getMem_setMem_ne (by decide), setPC_getMem]
      exact MachineState.getMem_setMem_eq
    · simp only [sZ, bZ, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
        MachineState.getReg_setPC, setMem_getReg, getReg_x0, hx21, se12_32, se12_40, se12_48, ← BitVec.ofNat_add]
      rw [MachineState.getMem_setMem_ne (by decide), setPC_getMem]
      exact MachineState.getMem_setMem_eq
    · simp only [sZ, bZ, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
        MachineState.getReg_setPC, setMem_getReg, getReg_x0, hx21, se12_32, se12_40, se12_48, ← BitVec.ofNat_add]
      exact MachineState.getMem_setMem_eq
  have hs0_buf : readBuffer s0 SCRATCH_IO 32 = readBuffer state SCRATCH_IO 32 :=
    read_digest_congr s0 state SCRATCH_IO scratch_io_al fun j hj =>
      hs0_mem_out _ fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl <;> (interval_cases j <;> decide)
  have hrb_eq : ∀ (st : MachineState) (d : Digest),
      (∀ j < 4, st.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d j) →
      readBuffer st SCRATCH_IO 32 = d := fun st d hw => by
    rw [readBuffer_32_eq_ofWords4 st SCRATCH_IO scratch_io_al]
    have h0 := hw 0 (by decide); simp only [Nat.mul_zero, Nat.add_zero] at h0
    rw [h0, hw 1 (by decide), hw 2 (by decide), hw 3 (by decide)]
    exact ofWords4_wordOf256 d
  have hit0 := sub_h5_iter packed data h5Base h5 hbound s0 hs0_pc hs0_x21 hs0_abi tagBase (tagBase + 5) (by omega) htag hs0_x14 hs0_x15 hs0_zero
  have hchain : ∀ y1 y2 y3 y4 y5,
      let s5 := harden5StepState (harden5StepState (harden5StepState (harden5StepState (harden5StepState s0 y1) y2) y3) y4) y5
      s5.pc = BitVec.ofNat 64 (0x1000 + 4 * (h5Base + 14)) ∧
      s5.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      (∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] → s5.getReg r = state.getReg r) ∧
      (∀ j < 4, s5.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 y5 j) ∧
      (∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → s5.getMem addr = state.getMem addr) := by
    intro y1 y2 y3 y4 y5
    obtain ⟨pc1, x21_1, abi1, x14_1, x15_1, reg1, mem1, z1, out1⟩ := hit0.1 y1
    simp only [show tagBase + 1 < tagBase + 5 by omega, ↓reduceIte] at pc1
    have hit1 := sub_h5_iter packed data h5Base h5 hbound _ pc1 x21_1 abi1 (tagBase + 1) (tagBase + 5) (by omega) htag x14_1 x15_1 z1
    obtain ⟨pc2, x21_2, abi2, x14_2, x15_2, reg2, mem2, z2, out2⟩ := hit1.1 y2
    simp only [show tagBase + 1 + 1 < tagBase + 5 by omega, ↓reduceIte] at pc2
    have hit2 := sub_h5_iter packed data h5Base h5 hbound _ pc2 x21_2 abi2 (tagBase + 2) (tagBase + 5) (by omega) htag x14_2 x15_2 z2
    obtain ⟨pc3, x21_3, abi3, x14_3, x15_3, reg3, mem3, z3, out3⟩ := hit2.1 y3
    simp only [show tagBase + 2 + 1 < tagBase + 5 by omega, ↓reduceIte] at pc3
    have hit3 := sub_h5_iter packed data h5Base h5 hbound _ pc3 x21_3 abi3 (tagBase + 3) (tagBase + 5) (by omega) htag x14_3 x15_3 z3
    obtain ⟨pc4, x21_4, abi4, x14_4, x15_4, reg4, mem4, z4, out4⟩ := hit3.1 y4
    simp only [show tagBase + 3 + 1 < tagBase + 5 by omega, ↓reduceIte] at pc4
    have hit4 := sub_h5_iter packed data h5Base h5 hbound _ pc4 x21_4 abi4 (tagBase + 4) (tagBase + 5) (by omega) htag x14_4 x15_4 z4
    obtain ⟨pc5, x21_5, _, _, _, reg5, mem5, _, out5⟩ := hit4.1 y5
    simp only [show ¬ (tagBase + 4 + 1 < tagBase + 5) by omega, ↓reduceIte] at pc5
    refine ⟨pc5, x21_5, fun r hr => ?_, mem5, fun addr hout => ?_⟩
    · have h614 : r ∉ [Reg.x6, .x14] := fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> decide)
      have h0r : r ∉ [Reg.x5, .x10, .x11, .x12, .x13, .x15] := fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      rw [reg5 r h614, reg4 r h614, reg3 r h614, reg2 r h614, reg1 r h614, hs0_reg_pres r h0r]
    · rw [out5 addr hout, out4 addr hout, out3 addr hout, out2 addr hout, out1 addr hout]
      exact hs0_mem_out addr fun j hj => hout j (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> decide)
  have hEpi : ∀ y1 y2 y3 y4 y5,
      Harden4Post state (harden5Next state y1 y2 y3 y4 y5) (reduce47 y5) ∧
      ∀ fuel allowCoins,
        execute ⟨decode 32 packed, data⟩ (10 + fuel)
          (harden5StepState (harden5StepState (harden5StepState (harden5StepState (harden5StepState s0 y1) y2) y3) y4) y5)
          allowCoins =
          (execute ⟨decode 32 packed, data⟩ fuel (harden5Next state y1 y2 y3 y4 y5) allowCoins >>=
            fun res => pure (res.charge 13 0)) := fun y1 y2 y3 y4 y5 => by
    obtain ⟨h5pc, h5x21, h5reg, h5mem, h5out⟩ := hchain y1 y2 y3 y4 y5
    exact sub_h5_epilogue_spec packed data h5Base h5 hbound state _ y5 h5pc h5x21 h5reg h5mem h5out
  refine ⟨fun y1 y2 y3 y4 y5 => (hEpi y1 y2 y3 y4 y5).1, fun fuel allowCoins => ?_⟩
  have h44 : 44 + fuel = harden5InitBlock.length + (5 + (5 + (5 + (5 + (5 + (10 + fuel)))))) := by
    show 44 + fuel = 9 + _; omega
  rw [h44, execute_linear_block packed data h5Base harden5InitBlock h5.hInit (by decide)
    (by omega) state hpc hI_val]
  rw [hit0.2, hs0_buf]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y1
  obtain ⟨pc1, x21_1, abi1, x14_1, x15_1, _, mem1, z1, _⟩ := hit0.1 y1
  simp only [show tagBase + 1 < tagBase + 5 by omega, ↓reduceIte] at pc1
  have hit1 := sub_h5_iter packed data h5Base h5 hbound _ pc1 x21_1 abi1 (tagBase + 1) (tagBase + 5) (by omega) htag x14_1 x15_1 z1
  rw [hit1.2, hrb_eq _ y1 mem1]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y2
  obtain ⟨pc2, x21_2, abi2, x14_2, x15_2, _, mem2, z2, _⟩ := hit1.1 y2
  simp only [show tagBase + 1 + 1 < tagBase + 5 by omega, ↓reduceIte] at pc2
  have hit2 := sub_h5_iter packed data h5Base h5 hbound _ pc2 x21_2 abi2 (tagBase + 2) (tagBase + 5) (by omega) htag x14_2 x15_2 z2
  rw [hit2.2, hrb_eq _ y2 mem2]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y3
  obtain ⟨pc3, x21_3, abi3, x14_3, x15_3, _, mem3, z3, _⟩ := hit2.1 y3
  simp only [show tagBase + 2 + 1 < tagBase + 5 by omega, ↓reduceIte] at pc3
  have hit3 := sub_h5_iter packed data h5Base h5 hbound _ pc3 x21_3 abi3 (tagBase + 3) (tagBase + 5) (by omega) htag x14_3 x15_3 z3
  rw [hit3.2, hrb_eq _ y3 mem3]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y4
  obtain ⟨pc4, x21_4, abi4, x14_4, x15_4, _, mem4, z4, _⟩ := hit3.1 y4
  simp only [show tagBase + 3 + 1 < tagBase + 5 by omega, ↓reduceIte] at pc4
  have hit4 := sub_h5_iter packed data h5Base h5 hbound _ pc4 x21_4 abi4 (tagBase + 4) (tagBase + 5) (by omega) htag x14_4 x15_4 z4
  rw [hit4.2, hrb_eq _ y4 mem4]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro y5
  rw [(hEpi y1 y2 y3 y4 y5).2 fuel allowCoins]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro res
  have hcy : blockCycles harden5InitBlock = 9 := rfl
  simp only [charge_charge, hcy]

theorem sub_harden5_map {count : Nat} {α : Type} (packed : Packed count) (data : List Byte)
    (h5Base : Nat) (h5 : HasHarden5Subroutine packed h5Base)
    (hbound : 0x1000 + 4 * (h5Base + 24) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * h5Base))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (tagBase : Nat) (htag : tagBase + 5 < 256)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tagBase)
    (fuel : Nat) (allowCoins : Bool)
    (proj : Execution → α) (hproj : ∀ e c o, proj (e.charge c o) = proj e)
    (cont : Digest → OracleComp World α)
    (hcont : ∀ s' d, Harden4Post state s' d → proj <$> execute ⟨decode 32 packed, data⟩ fuel s' allowCoins = cont d) :
    proj <$> execute ⟨decode 32 packed, data⟩ (44 + fuel) state allowCoins =
      (harden5Q (readBuffer state SCRATCH_IO 32) tagBase >>= cont) := by
  obtain ⟨hpost, hex⟩ := sub_harden5_spec packed data h5Base h5 hbound state hpc hx21 tagBase htag hx14
  rw [hex fuel allowCoins]
  unfold harden5Q
  simp only [map_bind, bind_assoc, pure_bind, map_pure, hproj]
  apply bind_congr; intro y1; apply bind_congr; intro y2; apply bind_congr; intro y3
  apply bind_congr; intro y4; apply bind_congr; intro y5
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using hcont _ _ (hpost y1 y2 y3 y4 y5)

theorem sub_harden5_oracle {count : Nat} (packed : Packed count) (data : List Byte)
    (h5Base : Nat) (h5 : HasHarden5Subroutine packed h5Base)
    (hbound : 0x1000 + 4 * (h5Base + 24) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * h5Base))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (tagBase : Nat) (htag : tagBase + 5 < 256)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 tagBase) (oracle : Oracle) :
    ∃ s', Harden4Post state s' (harden5 oracle.compression (readBuffer state SCRATCH_IO 32) tagBase) ∧
      ∀ fuel allowCoins,
        oracle.run (execute ⟨decode 32 packed, data⟩ (44 + fuel) state allowCoins) =
          (fun r => (r.1.charge 82 5, 5 + r.2)) <$>
            oracle.run (execute ⟨decode 32 packed, data⟩ fuel s' allowCoins) := by
  obtain ⟨hpost, hex⟩ := sub_harden5_spec packed data h5Base h5 hbound state hpc hx21 tagBase htag hx14
  let y0 := readBuffer state SCRATCH_IO 32
  let y1 := oracle.compression (hardenInput y0 (BitVec.ofNat 8 tagBase))
  let y2 := oracle.compression (hardenInput y1 (BitVec.ofNat 8 (tagBase + 1)))
  let y3 := oracle.compression (hardenInput y2 (BitVec.ofNat 8 (tagBase + 2)))
  let y4 := oracle.compression (hardenInput y3 (BitVec.ofNat 8 (tagBase + 3)))
  let y5 := oracle.compression (hardenInput y4 (BitVec.ofNat 8 (tagBase + 4)))
  refine ⟨harden5Next state y1 y2 y3 y4 y5, hpost y1 y2 y3 y4 y5, fun fuel allowCoins => ?_⟩
  rw [hex fuel allowCoins]
  simp only [oracle_run_compQ_bind, oracle_run_bind_pure_charge, map_eq_bind_pure_comp,
    bind_assoc, pure_bind, Function.comp_def]
  apply bind_congr; intro ⟨_, _⟩
  apply congrArg pure; simp only [Prod.mk.injEq, true_and]; omega

end CommitGolfCandidate
