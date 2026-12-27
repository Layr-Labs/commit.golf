import CommitGolfCandidate.LeafSubroutineProof

/-! Decoded linear blocks and control instructions for `check` (`0..360`).
Shared subroutines (`361..557`) are decoded in `SubroutineProofs` (`check_has_core_subroutines`)
and `LeafSubroutineProof` (`check_has_leaf_subroutine`). -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64

private theorem check_block_matches (base : Nat) (blk : List Instr)
    (h : base + blk.length ≤ 767)
    (hall : ∀ i : Fin blk.length,
      decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨base + i.val, by omega⟩) =
        some (.base blk[i.val])) :
    BlockMatches CommitGolf.Artifact.checkCode base blk := ⟨h, hall⟩

def checkBlk_0_5 : List Instr := [
  .ADDI .x26 .x11 0x000#12,
  .ADDI .x24 .x13 0x000#12,
  .ADDI .x18 .x14 0x000#12,
  .ADDI .x25 .x15 0x000#12,
  .ADDI .x27 .x16 0x000#12,
  .ADDI .x23 .x17 0x000#12
]

def checkBlk_8_9 : List Instr := [
  .ADDI .x5 .x0 0x001#12,
  .ADDI .x10 .x0 0x000#12
]

def checkBlk_11_16 : List Instr := [
  .ADDI .x19 .x0 0x002#12,
  .SLLI .x19 .x19 0x0b#6,
  .SLLI .x19 .x19 0x0b#6,
  .ADDI .x19 .x19 0x002#12,
  .SLLI .x19 .x19 0x0b#6,
  .ADDI .x20 .x0 0x000#12
]

def checkBlk_17_22 : List Instr := [
  .SLLI .x6 .x20 0x03#6,
  .ADD .x7 .x24 .x6,
  .LD .x10 .x7 0x000#12,
  .ADD .x7 .x19 .x6,
  .SD .x7 .x10 0x000#12,
  .ADDI .x20 .x20 0x001#12
]

def checkBlk_24_27 : List Instr := [
  .ADDI .x20 .x0 0x000#12,
  .ADDI .x22 .x27 0x000#12,
  .ADDI .x29 .x0 0x000#12,
  .ADDI .x31 .x0 0x000#12
]

def checkBlk_30_31 : List Instr := [
  .ADDI .x10 .x0 0x000#12,
  .ADDI .x11 .x0 0x000#12
]

def checkBlk_33_36 : List Instr := [
  .SLLI .x6 .x10 0x03#6,
  .ADD .x6 .x19 .x6,
  .LD .x12 .x6 0x000#12,
  .ANDI .x7 .x12 0x001#12
]

def checkBlk_40_41 : List Instr := [
  .LD .x14 .x6 0x008#12,
  .ADDI .x15 .x12 0x001#12
]

def checkBlk_47_48 : List Instr := [
  .ADDI .x29 .x29 0x001#12,
  .ADDI .x10 .x10 0x001#12
]

def checkBlk_50_51 : List Instr := [
  .ADDI .x31 .x31 0x001#12,
  .ADDI .x10 .x10 0x001#12
]

def checkBlk_52_56 : List Instr := [
  .SRLI .x12 .x12 0x01#6,
  .SLLI .x6 .x11 0x03#6,
  .ADD .x6 .x19 .x6,
  .SD .x6 .x12 0x000#12,
  .ADDI .x11 .x11 0x001#12
]

def checkBlk_58_59 : List Instr := [
  .ADDI .x22 .x11 0x000#12,
  .ADDI .x20 .x20 0x001#12
]

def checkBlk_61_82 : List Instr := [
  .ADDI .x10 .x29 0x00a#12,
  .ADDI .x6 .x0 0x00b#12,
  .DIVU .x30 .x10 .x6,
  .REMU .x11 .x10 .x6,
  .SLTIU .x11 .x11 9#12,
  .ADDI .x6 .x0 0x00e#12,
  .MUL .x10 .x27 .x6,
  .ADDI .x6 .x0 0x01c#12,
  .MUL .x7 .x29 .x6,
  .ADD .x10 .x10 .x7,
  .ADDI .x6 .x0 0x005#12,
  .MUL .x7 .x30 .x6,
  .SUB .x7 .x7 .x11,
  .ADD .x10 .x10 .x7,
  .ADD .x11 .x29 .x30,
  .ADD .x11 .x11 .x27,
  .MUL .x11 .x11 .x6,
  .ADDI .x11 .x11 0x007#12,
  .SRLI .x11 .x11 0x03#6,
  .ADD .x10 .x10 .x11,
  .ADDI .x6 .x0 0x01f#12,
  .MUL .x6 .x31 .x6,
  .ADD .x10 .x10 .x6
]

def checkBlk_84_100 : List Instr := [
  .ADDI .x6 .x0 0x00e#12,
  .MUL .x6 .x27 .x6,
  .ADD .x9 .x25 .x6,
  .ADDI .x6 .x0 0x01c#12,
  .MUL .x6 .x29 .x6,
  .ADD .x21 .x9 .x6,
  .ADD .x22 .x21 .x7,
  .ADDI .x23 .x0 0x002#12,
  .SLLI .x23 .x23 0x0b#6,
  .ADDI .x23 .x23 0x180#12,
  .SLLI .x23 .x23 0x0b#6,
  .SLLI .x23 .x23 0x0b#6,
  .ADD .x12 .x29 .x30,
  .ADD .x12 .x12 .x27,
  .ADDI .x10 .x0 0x000#12,
  .ADDI .x11 .x0 0x000#12,
  .ADDI .x20 .x0 0x000#12,
  .ADDI .x13 .x0 0x005#12
]

def checkBlk_103_107 : List Instr := [
  .LBU .x6 .x22 0x000#12,
  .ADDI .x22 .x22 0x001#12,
  .SLL .x6 .x6 .x11,
  .OR .x10 .x10 .x6,
  .ADDI .x11 .x11 0x008#12
]

def checkBlk_108_113 : List Instr := [
  .ANDI .x6 .x10 0x01f#12,
  .ADD .x7 .x23 .x20,
  .SB .x7 .x6 0x000#12,
  .SRLI .x10 .x10 0x05#6,
  .ADDI .x11 .x11 0xffb#12,
  .ADDI .x20 .x20 0x001#12
]

def checkBlk_116_121 : List Instr := [
  .ADD .x23 .x23 .x27,
  .ADDI .x28 .x0 0x002#12,
  .SLLI .x28 .x28 0x0b#6,
  .ADDI .x28 .x28 0x100#12,
  .SLLI .x28 .x28 0x0b#6,
  .SLLI .x28 .x28 0x0b#6,
  .ADDI .x20 .x0 0x000#12
]

def checkBlk_123_126 : List Instr := [
  .SLLI .x6 .x20 0x05#6,
  .ADD .x10 .x28 .x6,
  .ADDI .x11 .x0 0x000#12,
  .ADDI .x12 .x0 0x01c#12
]

def checkBlk_127_131 : List Instr := [
  .LBU .x6 .x9 0x000#12,
  .SB .x10 .x6 0x000#12,
  .ADDI .x9 .x9 0x001#12,
  .ADDI .x10 .x10 0x001#12,
  .ADDI .x11 .x11 0x001#12
]

def checkBlk_133_139 : List Instr := [
  .ADD .x7 .x23 .x20,
  .LBU .x6 .x7 0x000#12,
  .SB .x10 .x6 0x000#12,
  .SB .x10 .x0 0x001#12,
  .SB .x10 .x0 0x002#12,
  .SB .x10 .x0 0x003#12,
  .ADDI .x20 .x20 0x001#12
]

def checkBlk_141_142 : List Instr := [
  .ADDI .x9 .x0 0x011#12,
  .ADDI .x20 .x0 0x000#12
]

def checkBlk_144_159 : List Instr := [
  .LBU .x10 .x21 0x000#12,
  .LBU .x6 .x21 0x001#12,
  .SLLI .x6 .x6 0x08#6,
  .OR .x10 .x10 .x6,
  .LBU .x6 .x21 0x002#12,
  .SLLI .x6 .x6 0x10#6,
  .OR .x10 .x10 .x6,
  .LBU .x6 .x21 0x003#12,
  .SLLI .x6 .x6 0x18#6,
  .OR .x10 .x10 .x6,
  .ADD .x7 .x29 .x20,
  .ADD .x7 .x23 .x7,
  .LBU .x6 .x7 0x000#12,
  .ADDI .x13 .x0 11#12,
  .MUL .x11 .x20 .x13,
  .ADDI .x12 .x11 10#12
]

def checkBlk_161_163 : List Instr := [
  .LBU .x7 .x21 4#12,
  .SLLI .x6 .x6 8#6,
  .OR .x6 .x6 .x7
]

def checkBlk_164_167 : List Instr := [
  .SLLI .x6 .x6 32#6,
  .OR .x10 .x10 .x6,
  .ADDI .x21 .x21 5#12,
  .ADDI .x12 .x0 0#12
]

def checkBlk_171_179 : List Instr := [
  .REMU .x6 .x10 .x9,
  .DIVU .x10 .x10 .x9,
  .SLLI .x6 .x6 0x25#6,
  .SLLI .x7 .x14 0x05#6,
  .ADD .x7 .x28 .x7,
  .LD .x15 .x7 0x018#12,
  .OR .x15 .x15 .x6,
  .SD .x7 .x15 0x018#12,
  .ADDI .x12 .x12 0x001#12
]

def checkBlk_184_189 : List Instr := [
  .ADDI .x30 .x0 0x002#12,
  .SLLI .x30 .x30 0x0b#6,
  .ADDI .x30 .x30 0x1c0#12,
  .SLLI .x30 .x30 0x0b#6,
  .SLLI .x30 .x30 0x0b#6,
  .ADDI .x20 .x0 0x000#12
]

def checkBlk_191_194 : List Instr := [
  .SLLI .x6 .x20 0x05#6,
  .ADD .x10 .x30 .x6,
  .ADDI .x11 .x0 0x000#12,
  .ADDI .x12 .x0 0x01f#12
]

def checkBlk_195_199 : List Instr := [
  .LBU .x6 .x22 0x000#12,
  .SB .x10 .x6 0x000#12,
  .ADDI .x22 .x22 0x001#12,
  .ADDI .x10 .x10 0x001#12,
  .ADDI .x11 .x11 0x001#12
]

def checkBlk_201_202 : List Instr := [
  .SB .x10 .x0 0x000#12,
  .ADDI .x20 .x20 0x001#12
]

def checkBlk_204_216 : List Instr := [
  .ADDI .x21 .x0 0x002#12,
  .SLLI .x21 .x21 0x0b#6,
  .SLLI .x21 .x21 0x0b#6,
  .SLLI .x21 .x21 0x0b#6,
  .ADDI .x22 .x0 0x043#12,
  .ADDI .x23 .x0 0x002#12,
  .SLLI .x23 .x23 0x0b#6,
  .ADDI .x23 .x23 0x040#12,
  .SLLI .x23 .x23 0x0b#6,
  .SLLI .x23 .x23 0x0b#6,
  .ADDI .x8 .x18 0x000#12,
  .ADDI .x9 .x25 0x000#12,
  .ADDI .x25 .x0 0x002#12,
  .SLLI .x25 .x25 0x0b#6,
  .ADDI .x25 .x25 0x180#12,
  .SLLI .x25 .x25 0x0b#6,
  .SLLI .x25 .x25 0x0b#6,
  .ADDI .x20 .x0 0x000#12
]

def checkBlk_218_225 : List Instr := [
  .SLLI .x6 .x20 0x03#6,
  .ADD .x7 .x24 .x6,
  .LD .x17 .x7 0x000#12,
  .ADD .x7 .x19 .x6,
  .SD .x7 .x17 0x000#12,
  .ADDI .x15 .x0 0x000#12,
  .ADDI .x10 .x0 0x000#12,
  .ADDI .x11 .x0 0x008#12
]

def checkBlk_226_231 : List Instr := [
  .LBU .x6 .x9 0x000#12,
  .SLLI .x7 .x10 0x03#6,
  .SLL .x6 .x6 .x7,
  .OR .x15 .x15 .x6,
  .ADDI .x9 .x9 0x001#12,
  .ADDI .x10 .x10 0x001#12
]

def checkBlk_233_235 : List Instr := [
  .ADDI .x16 .x0 0x000#12,
  .ADDI .x10 .x0 0x000#12,
  .ADDI .x11 .x0 0x006#12
]

def checkBlk_236_241 : List Instr := [
  .LBU .x6 .x9 0x000#12,
  .SLLI .x7 .x10 0x03#6,
  .SLL .x6 .x6 .x7,
  .OR .x16 .x16 .x6,
  .ADDI .x9 .x9 0x001#12,
  .ADDI .x10 .x10 0x001#12
]

def checkBlk_salt5 : List Instr := [
  .ADD .x6 .x25 .x20,
  .LBU .x6 .x6 0x000#12,
  .SLLI .x6 .x6 0x30#6,
  .OR .x16 .x16 .x6
]

def checkBlk_244_255 : List Instr := [
  .SLLI .x6 .x20 0x05#6,
  .ADD .x7 .x23 .x6,
  .LD .x6 .x21 0x000#12,
  .SD .x7 .x6 0x000#12,
  .LD .x6 .x21 0x008#12,
  .SD .x7 .x6 0x008#12,
  .LD .x6 .x21 0x010#12,
  .SD .x7 .x6 0x010#12,
  .LD .x6 .x21 0x018#12,
  .SD .x7 .x6 0x018#12,
  .ADDI .x8 .x8 0x100#12,
  .ADDI .x20 .x20 0x001#12
]

def checkBlk_257_267 : List Instr := [
  .ADDI .x24 .x0 0x002#12,
  .SLLI .x24 .x24 0x0b#6,
  .ADDI .x24 .x24 0x100#12,
  .SLLI .x24 .x24 0x0b#6,
  .SLLI .x24 .x24 0x0b#6,
  .ADDI .x25 .x0 0x002#12,
  .SLLI .x25 .x25 0x0b#6,
  .ADDI .x25 .x25 0x1c0#12,
  .SLLI .x25 .x25 0x0b#6,
  .SLLI .x25 .x25 0x0b#6,
  .ADDI .x20 .x0 0x000#12
]

def checkBlk_270_271 : List Instr := [
  .ADDI .x8 .x0 0x000#12,
  .ADDI .x9 .x0 0x000#12
]

def checkBlk_273_279 : List Instr := [
  .SLLI .x6 .x8 0x03#6,
  .ADD .x6 .x19 .x6,
  .LD .x12 .x6 0x000#12,
  .SRLI .x18 .x12 0x01#6,
  .SLLI .x7 .x8 0x05#6,
  .ADD .x7 .x23 .x7,
  .ANDI .x10 .x12 0x001#12
]

def checkBlk_283_284 : List Instr := [
  .LD .x11 .x6 0x008#12,
  .ADDI .x13 .x12 0x001#12
]

def checkBlk_286_288 : List Instr := [
  .ADDI .x15 .x7 0x000#12,
  .ADDI .x16 .x7 0x020#12,
  .ADDI .x8 .x8 0x002#12
]

def checkBlk_292_293 : List Instr := [
  .ADDI .x11 .x24 0x000#12,
  .ADDI .x24 .x24 0x020#12
]

def checkBlk_295_296 : List Instr := [
  .ADDI .x11 .x25 0x000#12,
  .ADDI .x25 .x25 0x020#12
]

def checkBlk_299_301 : List Instr := [
  .ADDI .x15 .x7 0x000#12,
  .ADDI .x16 .x11 0x000#12,
  .ADDI .x8 .x8 0x001#12
]

def checkBlk_303_305 : List Instr := [
  .ADDI .x15 .x11 0x000#12,
  .ADDI .x16 .x7 0x000#12,
  .ADDI .x8 .x8 0x001#12
]

def checkBlk_306_307 : List Instr := [
  .ADDI .x10 .x20 0x001#12,
  .ADDI .x11 .x0 0x011#12
]

def checkBlk_311_313 : List Instr := [
  .ADDI .x14 .x20 0x001#12,
  .SLLI .x14 .x14 0x02#6,
  .ADDI .x14 .x14 0x020#12
]

def checkBlk_318_319 : List Instr := [
  .ADDI .x10 .x20 0x001#12,
  .ADDI .x11 .x0 0x018#12
]

def checkBlk_321_324 : List Instr := [
  .LD .x6 .x21 0x018#12,
  .SLLI .x6 .x6 0x08#6,
  .SRLI .x6 .x6 0x08#6,
  .SD .x21 .x6 0x018#12
]

def checkBlk_325_338 : List Instr := [
  .SLLI .x6 .x9 0x03#6,
  .ADD .x6 .x19 .x6,
  .SD .x6 .x18 0x000#12,
  .SLLI .x6 .x9 0x05#6,
  .ADD .x7 .x23 .x6,
  .LD .x6 .x21 0x000#12,
  .SD .x7 .x6 0x000#12,
  .LD .x6 .x21 0x008#12,
  .SD .x7 .x6 0x008#12,
  .LD .x6 .x21 0x010#12,
  .SD .x7 .x6 0x010#12,
  .LD .x6 .x21 0x018#12,
  .SD .x7 .x6 0x018#12,
  .ADDI .x9 .x9 0x001#12
]

def checkBlk_340_341 : List Instr := [
  .ADDI .x27 .x9 0x000#12,
  .ADDI .x20 .x20 0x001#12
]

def checkBlk_343_344 : List Instr := [
  .LD .x6 .x23 0x000#12,
  .LD .x7 .x26 0x000#12
]

def checkBlk_346_347 : List Instr := [
  .LD .x6 .x23 0x008#12,
  .LD .x7 .x26 0x008#12
]

def checkBlk_349_350 : List Instr := [
  .LD .x6 .x23 0x010#12,
  .LD .x7 .x26 0x010#12
]

def checkBlk_352_353 : List Instr := [
  .LD .x6 .x23 0x018#12,
  .LD .x7 .x26 0x018#12
]

def checkBlk_355_356 : List Instr := [
  .ADDI .x5 .x0 0x001#12,
  .ADDI .x10 .x0 0x000#12
]

def checkBlk_358_359 : List Instr := [
  .ADDI .x5 .x0 0x001#12,
  .ADDI .x10 .x0 0x001#12
]

section CheckDecode
set_option exponentiation.threshold 2048
set_option maxRecDepth 8000

theorem cbm_0_5 : BlockMatches CommitGolf.Artifact.checkCode 0 checkBlk_0_5 :=
  check_block_matches 0 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_8_9 : BlockMatches CommitGolf.Artifact.checkCode 8 checkBlk_8_9 :=
  check_block_matches 8 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_11_16 : BlockMatches CommitGolf.Artifact.checkCode 11 checkBlk_11_16 :=
  check_block_matches 11 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_17_22 : BlockMatches CommitGolf.Artifact.checkCode 17 checkBlk_17_22 :=
  check_block_matches 17 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_24_27 : BlockMatches CommitGolf.Artifact.checkCode 24 checkBlk_24_27 :=
  check_block_matches 24 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_30_31 : BlockMatches CommitGolf.Artifact.checkCode 30 checkBlk_30_31 :=
  check_block_matches 30 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_33_36 : BlockMatches CommitGolf.Artifact.checkCode 33 checkBlk_33_36 :=
  check_block_matches 33 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_40_41 : BlockMatches CommitGolf.Artifact.checkCode 40 checkBlk_40_41 :=
  check_block_matches 40 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_47_48 : BlockMatches CommitGolf.Artifact.checkCode 47 checkBlk_47_48 :=
  check_block_matches 47 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_50_51 : BlockMatches CommitGolf.Artifact.checkCode 50 checkBlk_50_51 :=
  check_block_matches 50 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_52_56 : BlockMatches CommitGolf.Artifact.checkCode 52 checkBlk_52_56 :=
  check_block_matches 52 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_58_59 : BlockMatches CommitGolf.Artifact.checkCode 58 checkBlk_58_59 :=
  check_block_matches 58 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_84_100 : BlockMatches CommitGolf.Artifact.checkCode 85 checkBlk_84_100 :=
  check_block_matches 85 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_103_107 : BlockMatches CommitGolf.Artifact.checkCode 105 checkBlk_103_107 :=
  check_block_matches 105 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_108_113 : BlockMatches CommitGolf.Artifact.checkCode 110 checkBlk_108_113 :=
  check_block_matches 110 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_116_121 : BlockMatches CommitGolf.Artifact.checkCode 118 checkBlk_116_121 :=
  check_block_matches 118 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_123_126 : BlockMatches CommitGolf.Artifact.checkCode 126 checkBlk_123_126 :=
  check_block_matches 126 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_127_131 : BlockMatches CommitGolf.Artifact.checkCode 130 checkBlk_127_131 :=
  check_block_matches 130 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_133_139 : BlockMatches CommitGolf.Artifact.checkCode 136 checkBlk_133_139 :=
  check_block_matches 136 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_141_142 : BlockMatches CommitGolf.Artifact.checkCode 144 checkBlk_141_142 :=
  check_block_matches 144 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_144_159 : BlockMatches CommitGolf.Artifact.checkCode 147 checkBlk_144_159 :=
  check_block_matches 147 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_161_163 : BlockMatches CommitGolf.Artifact.checkCode 164 checkBlk_161_163 :=
  check_block_matches 164 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_164_167 : BlockMatches CommitGolf.Artifact.checkCode 167 checkBlk_164_167 :=
  check_block_matches 167 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cdm_160 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨163, by decide⟩) = some (.base (.BLTU .x29 .x12 16#13)) := rfl
theorem cbm_171_179 : BlockMatches CommitGolf.Artifact.checkCode 174 checkBlk_171_179 :=
  check_block_matches 174 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_184_189 : BlockMatches CommitGolf.Artifact.checkCode 187 checkBlk_184_189 :=
  check_block_matches 187 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_191_194 : BlockMatches CommitGolf.Artifact.checkCode 194 checkBlk_191_194 :=
  check_block_matches 194 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_195_199 : BlockMatches CommitGolf.Artifact.checkCode 198 checkBlk_195_199 :=
  check_block_matches 198 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_201_202 : BlockMatches CommitGolf.Artifact.checkCode 204 checkBlk_201_202 :=
  check_block_matches 204 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_204_216 : BlockMatches CommitGolf.Artifact.checkCode 207 checkBlk_204_216 :=
  check_block_matches 207 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_218_225 : BlockMatches CommitGolf.Artifact.checkCode 226 checkBlk_218_225 :=
  check_block_matches 226 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_226_231 : BlockMatches CommitGolf.Artifact.checkCode 234 checkBlk_226_231 :=
  check_block_matches 234 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_233_235 : BlockMatches CommitGolf.Artifact.checkCode 241 checkBlk_233_235 :=
  check_block_matches 241 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_236_241 : BlockMatches CommitGolf.Artifact.checkCode 244 checkBlk_236_241 :=
  check_block_matches 244 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_salt5 : BlockMatches CommitGolf.Artifact.checkCode 251 checkBlk_salt5 :=
  check_block_matches 251 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_244_255 : BlockMatches CommitGolf.Artifact.checkCode 256 checkBlk_244_255 :=
  check_block_matches 256 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_257_267 : BlockMatches CommitGolf.Artifact.checkCode 269 checkBlk_257_267 :=
  check_block_matches 269 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_270_271 : BlockMatches CommitGolf.Artifact.checkCode 282 checkBlk_270_271 :=
  check_block_matches 282 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_273_279 : BlockMatches CommitGolf.Artifact.checkCode 285 checkBlk_273_279 :=
  check_block_matches 285 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_283_284 : BlockMatches CommitGolf.Artifact.checkCode 295 checkBlk_283_284 :=
  check_block_matches 295 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_286_288 : BlockMatches CommitGolf.Artifact.checkCode 298 checkBlk_286_288 :=
  check_block_matches 298 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_292_293 : BlockMatches CommitGolf.Artifact.checkCode 304 checkBlk_292_293 :=
  check_block_matches 304 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_295_296 : BlockMatches CommitGolf.Artifact.checkCode 307 checkBlk_295_296 :=
  check_block_matches 307 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_299_301 : BlockMatches CommitGolf.Artifact.checkCode 311 checkBlk_299_301 :=
  check_block_matches 311 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_303_305 : BlockMatches CommitGolf.Artifact.checkCode 315 checkBlk_303_305 :=
  check_block_matches 315 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_306_307 : BlockMatches CommitGolf.Artifact.checkCode 318 checkBlk_306_307 :=
  check_block_matches 318 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_311_313 : BlockMatches CommitGolf.Artifact.checkCode 323 checkBlk_311_313 :=
  check_block_matches 323 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_318_319 : BlockMatches CommitGolf.Artifact.checkCode 330 checkBlk_318_319 :=
  check_block_matches 330 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_321_324 : BlockMatches CommitGolf.Artifact.checkCode 333 checkBlk_321_324 :=
  check_block_matches 333 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_325_338 : BlockMatches CommitGolf.Artifact.checkCode 337 checkBlk_325_338 :=
  check_block_matches 337 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_340_341 : BlockMatches CommitGolf.Artifact.checkCode 352 checkBlk_340_341 :=
  check_block_matches 352 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_343_344 : BlockMatches CommitGolf.Artifact.checkCode 355 checkBlk_343_344 :=
  check_block_matches 355 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_346_347 : BlockMatches CommitGolf.Artifact.checkCode 358 checkBlk_346_347 :=
  check_block_matches 358 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_349_350 : BlockMatches CommitGolf.Artifact.checkCode 361 checkBlk_349_350 :=
  check_block_matches 361 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_352_353 : BlockMatches CommitGolf.Artifact.checkCode 364 checkBlk_352_353 :=
  check_block_matches 364 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_355_356 : BlockMatches CommitGolf.Artifact.checkCode 367 checkBlk_355_356 :=
  check_block_matches 367 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_358_359 : BlockMatches CommitGolf.Artifact.checkCode 370 checkBlk_358_359 :=
  check_block_matches 370 _ (by decide) (fun i => by fin_cases i <;> rfl)

theorem cdm_6 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨6, by decide⟩) = some (.base (.BNE .x27 .x0 0x0014#13)) := rfl
theorem cdm_7 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨7, by decide⟩) = some (.base (.BNE .x23 .x0 0x05ac#13)) := rfl
theorem cdm_10 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨10, by decide⟩) = some (.base (.ECALL)) := rfl
theorem cdm_23 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨23, by decide⟩) = some (.base (.BLTU .x20 .x27 0x1fe8#13)) := rfl
theorem cdm_28 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨28, by decide⟩) = some (.base (.ADDI .x6 .x0 0x018#12)) := rfl
theorem cdm_29 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨29, by decide⟩) = some (.base (.BGEU .x20 .x6 0x0080#13)) := rfl
theorem cdm_32 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨32, by decide⟩) = some (.base (.BGEU .x10 .x22 0x0068#13)) := rfl
theorem cdm_37 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨37, by decide⟩) = some (.base (.BNE .x7 .x0 0x0020#13)) := rfl
theorem cdm_38 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨38, by decide⟩) = some (.base (.ADDI .x13 .x10 0x001#12)) := rfl
theorem cdm_39 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨39, by decide⟩) = some (.base (.BGEU .x13 .x22 0x0018#13)) := rfl
theorem cdm_42 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨42, by decide⟩) = some (.base (.BNE .x14 .x15 0x000c#13)) := rfl
theorem cdm_43 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨43, by decide⟩) = some (.base (.ADDI .x10 .x10 0x002#12)) := rfl
theorem cdm_44 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨44, by decide⟩) = some (.base (.JAL .x0 0x000020#21)) := rfl
theorem cdm_45 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨45, by decide⟩) = some (.base (.ADDI .x14 .x0 0x011#12)) := rfl
theorem cdm_46 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨46, by decide⟩) = some (.base (.BGEU .x20 .x14 0x0010#13)) := rfl
theorem cdm_49 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨49, by decide⟩) = some (.base (.JAL .x0 0x00000c#21)) := rfl
theorem cdm_57 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨57, by decide⟩) = some (.base (.JAL .x0 0x1fff9c#21)) := rfl
theorem cdm_60 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨60, by decide⟩) = some (.base (.JAL .x0 0x1fff80#21)) := rfl
theorem cdm_83 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨84, by decide⟩) = some (.base (.BNE .x10 .x23 0x0478#13)) := rfl
theorem cdm_101 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨103, by decide⟩) = some (.base (.BGEU .x20 .x12 0x0038#13)) := rfl
theorem cdm_102 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨104, by decide⟩) = some (.base (.BGEU .x11 .x13 0x0018#13)) := rfl
theorem cdm_114 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨116, by decide⟩) = some (.base (.JAL .x0 0x1fffcc#21)) := rfl
theorem cdm_115 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨117, by decide⟩) = some (.base (.BNE .x10 .x0 0x03f4#13)) := rfl
theorem cdm_122 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨125, by decide⟩) = some (.base (.BGEU .x20 .x29 0x004c#13)) := rfl
theorem cdm_132 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨135, by decide⟩) = some (.base (.BLTU .x11 .x12 0x1fec#13)) := rfl
theorem cdm_140 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨143, by decide⟩) = some (.base (.JAL .x0 0x1fffb8#21)) := rfl
theorem cdm_143 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨146, by decide⟩) = some (.base (.BGEU .x20 .x30 0x00a4#13)) := rfl
theorem cdm_168 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨171, by decide⟩) = some (.base (.BGEU .x12 .x13 0x0034#13)) := rfl
theorem cdm_169 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨172, by decide⟩) = some (.base (.ADD .x14 .x11 .x12)) := rfl
theorem cdm_170 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨173, by decide⟩) = some (.base (.BGEU .x14 .x29 0x002c#13)) := rfl
theorem cdm_180 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨183, by decide⟩) = some (.base (.JAL .x0 0x1fffd0#21)) := rfl
theorem cdm_181 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨184, by decide⟩) = some (.base (.BNE .x10 .x0 0x02e8#13)) := rfl
theorem cdm_182 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨185, by decide⟩) = some (.base (.ADDI .x20 .x20 0x001#12)) := rfl
theorem cdm_183 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨186, by decide⟩) = some (.base (.JAL .x0 0x1fff60#21)) := rfl
theorem cdm_190 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨193, by decide⟩) = some (.base (.BGEU .x20 .x31 0x0038#13)) := rfl
theorem cdm_200 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨203, by decide⟩) = some (.base (.BLTU .x11 .x12 0x1fec#13)) := rfl
theorem cdm_203 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨206, by decide⟩) = some (.base (.JAL .x0 0x1fffcc#21)) := rfl
theorem cdm_217 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨225, by decide⟩) = some (.base (.BGEU .x20 .x27 0x00b0#13)) := rfl
theorem cdm_232 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨240, by decide⟩) = some (.base (.BLTU .x10 .x11 0x1fe8#13)) := rfl
theorem cdm_242 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨250, by decide⟩) = some (.base (.BLTU .x10 .x11 0x1fe8#13)) := rfl
theorem cdm_243 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨255, by decide⟩) = some (.base (.JAL .x1 0x0001d8#21)) := rfl
theorem cdm_256 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨268, by decide⟩) = some (.base (.JAL .x0 0x1fff54#21)) := rfl
theorem cdm_268 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨280, by decide⟩) = some (.base (.ADDI .x6 .x0 0x018#12)) := rfl
theorem cdm_269 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨281, by decide⟩) = some (.base (.BGEU .x20 .x6 0x0128#13)) := rfl
theorem cdm_272 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨284, by decide⟩) = some (.base (.BGEU .x8 .x27 0x0110#13)) := rfl
theorem cdm_280 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨292, by decide⟩) = some (.base (.BNE .x10 .x0 0x0028#13)) := rfl
theorem cdm_281 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨293, by decide⟩) = some (.base (.ADDI .x10 .x8 0x001#12)) := rfl
theorem cdm_282 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨294, by decide⟩) = some (.base (.BGEU .x10 .x27 0x0020#13)) := rfl
theorem cdm_285 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨297, by decide⟩) = some (.base (.BNE .x11 .x13 0x0014#13)) := rfl
theorem cdm_289 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨301, by decide⟩) = some (.base (.JAL .x0 0x000044#21)) := rfl
theorem cdm_290 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨302, by decide⟩) = some (.base (.ADDI .x10 .x0 0x011#12)) := rfl
theorem cdm_291 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨303, by decide⟩) = some (.base (.BGEU .x20 .x10 0x0010#13)) := rfl
theorem cdm_294 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨306, by decide⟩) = some (.base (.JAL .x0 0x00000c#21)) := rfl
theorem cdm_297 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨309, by decide⟩) = some (.base (.ANDI .x10 .x12 0x001#12)) := rfl
theorem cdm_298 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨310, by decide⟩) = some (.base (.BNE .x10 .x0 0x0014#13)) := rfl
theorem cdm_302 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨314, by decide⟩) = some (.base (.JAL .x0 0x000010#21)) := rfl
theorem cdm_308 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨320, by decide⟩) = some (.base (.BGEU .x10 .x11 0x0020#13)) := rfl
theorem cdm_309 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨321, by decide⟩) = some (.base (.ADDI .x14 .x20 0x010#12)) := rfl
theorem cdm_310 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨322, by decide⟩) = some (.base (.JAL .x1 0x00034c#21)) := rfl
theorem cdm_314 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨326, by decide⟩) = some (.base (.JAL .x1 0x0002d0#21)) := rfl
theorem cdm_315 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨327, by decide⟩) = some (.base (.JAL .x0 0x000028#21)) := rfl
theorem cdm_316 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨328, by decide⟩) = some (.base (.ADDI .x14 .x20 0x060#12)) := rfl
theorem cdm_317 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨329, by decide⟩) = some (.base (.JAL .x1 0x000330#21)) := rfl
theorem cdm_320 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨332, by decide⟩) = some (.base (.BGEU .x10 .x11 0x0014#13)) := rfl
theorem cdm_339 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨351, by decide⟩) = some (.base (.JAL .x0 0x1ffef4#21)) := rfl
theorem cdm_342 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨354, by decide⟩) = some (.base (.JAL .x0 0x1ffed8#21)) := rfl
theorem cdm_345 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨357, by decide⟩) = some (.base (.BNE .x6 .x7 0x0034#13)) := rfl
theorem cdm_348 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨360, by decide⟩) = some (.base (.BNE .x6 .x7 0x0028#13)) := rfl
theorem cdm_351 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨363, by decide⟩) = some (.base (.BNE .x6 .x7 0x001c#13)) := rfl
theorem cdm_354 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨366, by decide⟩) = some (.base (.BNE .x6 .x7 0x0010#13)) := rfl
theorem cdm_357 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨369, by decide⟩) = some (.base (.ECALL)) := rfl
theorem cdm_360 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨372, by decide⟩) = some (.base (.ECALL)) := rfl

-- D1 check image: word 61 jump out, word 211 (x22 := 67), out-of-line block 570..766
theorem cd1dm_61 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨61, by decide⟩) = some (.base (.JAL .x0 2036#21)) := rfl
theorem cd1dm_211 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨211, by decide⟩) = some (.base (.ADDI .x22 .x0 67#12)) := rfl
def cd1Blk_570 : List Instr :=
  [.ADDI .x6 .x0 15#12,
   .DIVU .x30 .x29 .x6,
   .REMU .x11 .x29 .x6,
   .ADDI .x6 .x0 14#12,
   .MUL .x10 .x27 .x6,
   .ADDI .x6 .x0 28#12,
   .MUL .x7 .x29 .x6,
   .ADD .x10 .x10 .x7,
   .ADDI .x6 .x0 11#12,
   .MUL .x7 .x30 .x6,
   .ADD .x7 .x7 .x11,
   .ADD .x10 .x10 .x7,
   .ADDI .x6 .x0 5#12,
   .MUL .x11 .x27 .x6,
   .ADDI .x11 .x11 7#12,
   .SRLI .x11 .x11 3#6,
   .ADD .x10 .x10 .x11,
   .ADD .x11 .x29 .x30,
   .ADDI .x6 .x0 3#12,
   .MUL .x11 .x11 .x6,
   .ADDI .x11 .x11 7#12,
   .SRLI .x11 .x11 3#6,
   .ADD .x10 .x10 .x11,
   .ADDI .x6 .x0 31#12,
   .MUL .x6 .x31 .x6,
   .ADD .x10 .x10 .x6]
theorem cd1bm_570 : BlockMatches CommitGolf.Artifact.checkCode 570 cd1Blk_570 :=
  check_block_matches 570 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_596 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨596, by decide⟩) = some (.base (.BNE .x10 .x23 7288#13)) := rfl  -- bne x10,x23,-904  ; -> w370
def cd1Blk_597 : List Instr :=
  [.ADDI .x6 .x0 14#12,
   .MUL .x6 .x27 .x6,
   .ADD .x9 .x25 .x6,
   .ADDI .x6 .x0 28#12,
   .MUL .x6 .x29 .x6,
   .ADD .x21 .x9 .x6,
   .ADD .x22 .x21 .x7,
   .ADDI .x23 .x0 2#12,
   .SLLI .x23 .x23 11#6,
   .ADDI .x23 .x23 384#12,
   .SLLI .x23 .x23 11#6,
   .SLLI .x23 .x23 11#6,
   .ADDI .x12 .x27 0#12,
   .ADDI .x10 .x0 0#12,
   .ADDI .x11 .x0 0#12,
   .ADDI .x20 .x0 0#12,
   .ADDI .x13 .x0 5#12]
theorem cd1bm_597 : BlockMatches CommitGolf.Artifact.checkCode 597 cd1Blk_597 :=
  check_block_matches 597 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_614 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨614, by decide⟩) = some (.base (.BGEU .x20 .x12 56#13)) := rfl  -- bgeu x20,x12,+56  ; -> w628
theorem cd1dm_615 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨615, by decide⟩) = some (.base (.BGEU .x11 .x13 24#13)) := rfl  -- bgeu x11,x13,+24  ; -> w621
def cd1Blk_616 : List Instr :=
  [.LBU .x6 .x22 0#12,
   .ADDI .x22 .x22 1#12,
   .SLL .x6 .x6 .x11,
   .OR .x10 .x10 .x6,
   .ADDI .x11 .x11 8#12,
   .ANDI .x6 .x10 31#12,
   .ADD .x7 .x23 .x20,
   .SB .x7 .x6 0#12,
   .SRLI .x10 .x10 5#6,
   .ADDI .x11 .x11 4091#12,
   .ADDI .x20 .x20 1#12]
theorem cd1bm_616 : BlockMatches CommitGolf.Artifact.checkCode 616 cd1Blk_616 :=
  check_block_matches 616 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_627 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨627, by decide⟩) = some (.base (.JAL .x0 2097100#21)) := rfl  -- jal x0,-52  ; -> w614
theorem cd1dm_628 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨628, by decide⟩) = some (.base (.BNE .x10 .x0 7160#13)) := rfl  -- bne x10,x0,-1032  ; -> w370
def cd1Blk_629 : List Instr :=
  [.ADD .x12 .x29 .x30,
   .ADD .x12 .x12 .x27,
   .ADDI .x10 .x0 0#12,
   .ADDI .x11 .x0 0#12,
   .ADDI .x13 .x0 3#12]
theorem cd1bm_629 : BlockMatches CommitGolf.Artifact.checkCode 629 cd1Blk_629 :=
  check_block_matches 629 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_634 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨634, by decide⟩) = some (.base (.BGEU .x20 .x12 56#13)) := rfl  -- bgeu x20,x12,+56  ; -> w648
theorem cd1dm_635 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨635, by decide⟩) = some (.base (.BGEU .x11 .x13 24#13)) := rfl  -- bgeu x11,x13,+24  ; -> w641
def cd1Blk_636 : List Instr :=
  [.LBU .x6 .x22 0#12,
   .ADDI .x22 .x22 1#12,
   .SLL .x6 .x6 .x11,
   .OR .x10 .x10 .x6,
   .ADDI .x11 .x11 8#12,
   .ANDI .x6 .x10 7#12,
   .ADD .x7 .x23 .x20,
   .SB .x7 .x6 0#12,
   .SRLI .x10 .x10 3#6,
   .ADDI .x11 .x11 4093#12,
   .ADDI .x20 .x20 1#12]
theorem cd1bm_636 : BlockMatches CommitGolf.Artifact.checkCode 636 cd1Blk_636 :=
  check_block_matches 636 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_647 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨647, by decide⟩) = some (.base (.JAL .x0 2097100#21)) := rfl  -- jal x0,-52  ; -> w634
theorem cd1dm_648 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨648, by decide⟩) = some (.base (.BNE .x10 .x0 7080#13)) := rfl  -- bne x10,x0,-1112  ; -> w370
def cd1Blk_649 : List Instr :=
  [.ADD .x23 .x23 .x27,
   .ADDI .x28 .x0 2#12,
   .SLLI .x28 .x28 11#6,
   .ADDI .x28 .x28 256#12,
   .SLLI .x28 .x28 11#6,
   .SLLI .x28 .x28 11#6,
   .ADDI .x20 .x0 0#12]
theorem cd1bm_649 : BlockMatches CommitGolf.Artifact.checkCode 649 cd1Blk_649 :=
  check_block_matches 649 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_656 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨656, by decide⟩) = some (.base (.BGEU .x20 .x29 76#13)) := rfl  -- bgeu x20,x29,+76  ; -> w675
def cd1Blk_657 : List Instr :=
  [.SLLI .x6 .x20 5#6,
   .ADD .x10 .x28 .x6,
   .ADDI .x11 .x0 0#12,
   .ADDI .x12 .x0 28#12,
   .LBU .x6 .x9 0#12,
   .SB .x10 .x6 0#12,
   .ADDI .x9 .x9 1#12,
   .ADDI .x10 .x10 1#12,
   .ADDI .x11 .x11 1#12]
theorem cd1bm_657 : BlockMatches CommitGolf.Artifact.checkCode 657 cd1Blk_657 :=
  check_block_matches 657 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_666 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨666, by decide⟩) = some (.base (.BLTU .x11 .x12 8172#13)) := rfl  -- bltu x11,x12,-20  ; -> w661
def cd1Blk_667 : List Instr :=
  [.ADD .x7 .x23 .x20,
   .LBU .x6 .x7 0#12,
   .SB .x10 .x6 0#12,
   .SB .x10 .x0 1#12,
   .SB .x10 .x0 2#12,
   .SB .x10 .x0 3#12,
   .ADDI .x20 .x20 1#12]
theorem cd1bm_667 : BlockMatches CommitGolf.Artifact.checkCode 667 cd1Blk_667 :=
  check_block_matches 667 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_674 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨674, by decide⟩) = some (.base (.JAL .x0 2097080#21)) := rfl  -- jal x0,-72  ; -> w656
def cd1Blk_675 : List Instr :=
  [.ADDI .x9 .x0 67#12,
   .ADDI .x16 .x0 321#12,
   .SLLI .x16 .x16 11#6,
   .ADDI .x16 .x16 1832#12,
   .SLLI .x16 .x16 11#6,
   .ADDI .x16 .x16 1587#12,
   .ADDI .x20 .x0 0#12]
theorem cd1bm_675 : BlockMatches CommitGolf.Artifact.checkCode 675 cd1Blk_675 :=
  check_block_matches 675 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_682 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨682, by decide⟩) = some (.base (.BGEU .x20 .x30 280#13)) := rfl  -- bgeu x20,x30,+280  ; -> w752
def cd1Blk_683 : List Instr :=
  [.ADDI .x10 .x0 0#12,
   .ADDI .x12 .x0 0#12,
   .ADDI .x13 .x0 8#12,
   .LBU .x6 .x21 0#12,
   .SLLI .x7 .x12 3#6,
   .SLL .x6 .x6 .x7,
   .OR .x10 .x10 .x6,
   .ADDI .x21 .x21 1#12,
   .ADDI .x12 .x12 1#12]
theorem cd1bm_683 : BlockMatches CommitGolf.Artifact.checkCode 683 cd1Blk_683 :=
  check_block_matches 683 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_692 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨692, by decide⟩) = some (.base (.BLTU .x12 .x13 8168#13)) := rfl  -- bltu x12,x13,-24  ; -> w686
def cd1Blk_693 : List Instr :=
  [.ADDI .x11 .x0 0#12,
   .ADDI .x12 .x0 0#12,
   .ADDI .x13 .x0 3#12,
   .LBU .x6 .x21 0#12,
   .SLLI .x7 .x12 3#6,
   .SLL .x6 .x6 .x7,
   .OR .x11 .x11 .x6,
   .ADDI .x21 .x21 1#12,
   .ADDI .x12 .x12 1#12]
theorem cd1bm_693 : BlockMatches CommitGolf.Artifact.checkCode 693 cd1Blk_693 :=
  check_block_matches 693 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_702 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨702, by decide⟩) = some (.base (.BLTU .x12 .x13 8168#13)) := rfl  -- bltu x12,x13,-24  ; -> w696
def cd1Blk_703 : List Instr :=
  [.ADD .x7 .x29 .x20,
   .ADD .x7 .x23 .x7,
   .LBU .x6 .x7 0#12,
   .SLLI .x6 .x6 24#6,
   .OR .x11 .x11 .x6,
   .SLLI .x6 .x11 32#6,
   .SRLI .x7 .x10 32#6,
   .OR .x6 .x6 .x7,
   .DIVU .x14 .x6 .x16,
   .REMU .x6 .x6 .x16,
   .SLLI .x6 .x6 32#6,
   .SLLI .x7 .x10 32#6,
   .SRLI .x7 .x7 32#6,
   .OR .x6 .x6 .x7,
   .DIVU .x7 .x6 .x16,
   .REMU .x10 .x6 .x16,
   .SLLI .x14 .x14 32#6,
   .ADD .x15 .x14 .x7,
   .ADDI .x13 .x0 15#12,
   .MUL .x11 .x20 .x13,
   .ADDI .x12 .x0 0#12,
   .ADDI .x13 .x0 5#12,
   .ADD .x14 .x11 .x12,
   .REMU .x6 .x10 .x9,
   .DIVU .x10 .x10 .x9,
   .SLLI .x6 .x6 35#6,
   .SLLI .x7 .x14 5#6,
   .ADD .x7 .x28 .x7,
   .LD .x17 .x7 24#12,
   .OR .x17 .x17 .x6,
   .SD .x7 .x17 24#12,
   .ADDI .x12 .x12 1#12]
theorem cd1bm_703 : BlockMatches CommitGolf.Artifact.checkCode 703 cd1Blk_703 :=
  check_block_matches 703 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_735 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨735, by decide⟩) = some (.base (.BLTU .x12 .x13 8152#13)) := rfl  -- bltu x12,x13,-40  ; -> w725
def cd1Blk_736 : List Instr :=
  [.ADDI .x10 .x15 0#12,
   .ADDI .x13 .x0 15#12,
   .ADD .x14 .x11 .x12,
   .REMU .x6 .x10 .x9,
   .DIVU .x10 .x10 .x9,
   .SLLI .x6 .x6 35#6,
   .SLLI .x7 .x14 5#6,
   .ADD .x7 .x28 .x7,
   .LD .x17 .x7 24#12,
   .OR .x17 .x17 .x6,
   .SD .x7 .x17 24#12,
   .ADDI .x12 .x12 1#12]
theorem cd1bm_736 : BlockMatches CommitGolf.Artifact.checkCode 736 cd1Blk_736 :=
  check_block_matches 736 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_748 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨748, by decide⟩) = some (.base (.BLTU .x12 .x13 8152#13)) := rfl  -- bltu x12,x13,-40  ; -> w738
theorem cd1dm_749 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨749, by decide⟩) = some (.base (.BNE .x10 .x0 6676#13)) := rfl  -- bne x10,x0,-1516  ; -> w370
def cd1Blk_750 : List Instr :=
  [.ADDI .x20 .x20 1#12]
theorem cd1bm_750 : BlockMatches CommitGolf.Artifact.checkCode 750 cd1Blk_750 :=
  check_block_matches 750 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_751 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨751, by decide⟩) = some (.base (.JAL .x0 2096876#21)) := rfl  -- jal x0,-276  ; -> w682
def cd1Blk_752 : List Instr :=
  [.ADDI .x13 .x0 15#12,
   .MUL .x14 .x20 .x13]
theorem cd1bm_752 : BlockMatches CommitGolf.Artifact.checkCode 752 cd1Blk_752 :=
  check_block_matches 752 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_754 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨754, by decide⟩) = some (.base (.BGEU .x14 .x29 48#13)) := rfl  -- bgeu x14,x29,+48  ; -> w766
def cd1Blk_755 : List Instr :=
  [.LBU .x6 .x21 0#12,
   .ADDI .x21 .x21 1#12]
theorem cd1bm_755 : BlockMatches CommitGolf.Artifact.checkCode 755 cd1Blk_755 :=
  check_block_matches 755 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_757 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨757, by decide⟩) = some (.base (.BGEU .x6 .x9 6644#13)) := rfl  -- bgeu x6,x9,-1548  ; -> w370
def cd1Blk_758 : List Instr :=
  [.SLLI .x6 .x6 35#6,
   .SLLI .x7 .x14 5#6,
   .ADD .x7 .x28 .x7,
   .LD .x17 .x7 24#12,
   .OR .x17 .x17 .x6,
   .SD .x7 .x17 24#12,
   .ADDI .x14 .x14 1#12]
theorem cd1bm_758 : BlockMatches CommitGolf.Artifact.checkCode 758 cd1Blk_758 :=
  check_block_matches 758 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1dm_765 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨765, by decide⟩) = some (.base (.JAL .x0 2097108#21)) := rfl  -- jal x0,-44  ; -> w754
theorem cd1dm_766 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨766, by decide⟩) = some (.base (.JAL .x0 2094836#21)) := rfl  -- jal x0,-2316  ; -> w187

def cd1Blk_641 : List Instr := [
  .ANDI .x6 .x10 0x007#12,
  .ADD .x7 .x23 .x20,
  .SB .x7 .x6 0x000#12,
  .SRLI .x10 .x10 0x03#6,
  .ADDI .x11 .x11 0xffd#12,
  .ADDI .x20 .x20 0x001#12
]
theorem cd1bm_616a : BlockMatches CommitGolf.Artifact.checkCode 616 checkBlk_103_107 :=
  check_block_matches 616 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1bm_621 : BlockMatches CommitGolf.Artifact.checkCode 621 checkBlk_108_113 :=
  check_block_matches 621 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1bm_636a : BlockMatches CommitGolf.Artifact.checkCode 636 checkBlk_103_107 :=
  check_block_matches 636 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1bm_641 : BlockMatches CommitGolf.Artifact.checkCode 641 cd1Blk_641 :=
  check_block_matches 641 _ (by decide) (fun i => by fin_cases i <;> rfl)

theorem cd1bm_657a : BlockMatches CommitGolf.Artifact.checkCode 657 checkBlk_123_126 :=
  check_block_matches 657 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1bm_661 : BlockMatches CommitGolf.Artifact.checkCode 661 checkBlk_127_131 :=
  check_block_matches 661 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1bm_667a : BlockMatches CommitGolf.Artifact.checkCode 667 checkBlk_133_139 :=
  check_block_matches 667 _ (by decide) (fun i => by fin_cases i <;> rfl)

def cd1DigitBlk : List Instr := [
  .ADD .x14 .x11 .x12,
  .REMU .x6 .x10 .x9,
  .DIVU .x10 .x10 .x9,
  .SLLI .x6 .x6 0x23#6,
  .SLLI .x7 .x14 0x05#6,
  .ADD .x7 .x28 .x7,
  .LD .x17 .x7 0x018#12,
  .OR .x17 .x17 .x6,
  .SD .x7 .x17 0x018#12,
  .ADDI .x12 .x12 0x001#12
]
theorem cd1bm_725 : BlockMatches CommitGolf.Artifact.checkCode 725 cd1DigitBlk :=
  check_block_matches 725 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1bm_738 : BlockMatches CommitGolf.Artifact.checkCode 738 cd1DigitBlk :=
  check_block_matches 738 _ (by decide) (fun i => by fin_cases i <;> rfl)

def cd1Blk_683i : List Instr := [.ADDI .x10 .x0 0#12, .ADDI .x12 .x0 0#12, .ADDI .x13 .x0 8#12]
def cd1RdBlk10 : List Instr := [
  .LBU .x6 .x21 0#12,
  .SLLI .x7 .x12 3#6,
  .SLL .x6 .x6 .x7,
  .OR .x10 .x10 .x6,
  .ADDI .x21 .x21 1#12,
  .ADDI .x12 .x12 1#12
]
def cd1Blk_693i : List Instr := [.ADDI .x11 .x0 0#12, .ADDI .x12 .x0 0#12, .ADDI .x13 .x0 3#12]
def cd1RdBlk11 : List Instr := [
  .LBU .x6 .x21 0#12,
  .SLLI .x7 .x12 3#6,
  .SLL .x6 .x6 .x7,
  .OR .x11 .x11 .x6,
  .ADDI .x21 .x21 1#12,
  .ADDI .x12 .x12 1#12
]
def cd1Blk_703a : List Instr :=
  [.ADD .x7 .x29 .x20,
   .ADD .x7 .x23 .x7,
   .LBU .x6 .x7 0#12,
   .SLLI .x6 .x6 24#6,
   .OR .x11 .x11 .x6,
   .SLLI .x6 .x11 32#6,
   .SRLI .x7 .x10 32#6,
   .OR .x6 .x6 .x7,
   .DIVU .x14 .x6 .x16,
   .REMU .x6 .x6 .x16,
   .SLLI .x6 .x6 32#6,
   .SLLI .x7 .x10 32#6,
   .SRLI .x7 .x7 32#6,
   .OR .x6 .x6 .x7,
   .DIVU .x7 .x6 .x16,
   .REMU .x10 .x6 .x16,
   .SLLI .x14 .x14 32#6,
   .ADD .x15 .x14 .x7,
   .ADDI .x13 .x0 15#12,
   .MUL .x11 .x20 .x13,
   .ADDI .x12 .x0 0#12,
   .ADDI .x13 .x0 5#12]
def cd1Blk_736a : List Instr := [.ADDI .x10 .x15 0#12, .ADDI .x13 .x0 15#12]
theorem cd1bm_683i : BlockMatches CommitGolf.Artifact.checkCode 683 cd1Blk_683i :=
  check_block_matches 683 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1bm_686 : BlockMatches CommitGolf.Artifact.checkCode 686 cd1RdBlk10 :=
  check_block_matches 686 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1bm_693i : BlockMatches CommitGolf.Artifact.checkCode 693 cd1Blk_693i :=
  check_block_matches 693 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1bm_696 : BlockMatches CommitGolf.Artifact.checkCode 696 cd1RdBlk11 :=
  check_block_matches 696 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1bm_703a : BlockMatches CommitGolf.Artifact.checkCode 703 cd1Blk_703a :=
  check_block_matches 703 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cd1bm_736a : BlockMatches CommitGolf.Artifact.checkCode 736 cd1Blk_736a :=
  check_block_matches 736 _ (by decide) (fun i => by fin_cases i <;> rfl)

end CheckDecode

end CommitGolfCandidate
