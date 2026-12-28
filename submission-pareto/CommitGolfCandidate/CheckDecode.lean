import CommitGolfCandidate.LeafSubroutineProof

/-! Decoded linear blocks and control instructions for `check` (`0..360`).
Shared subroutines (`361..557`) are decoded in `SubroutineProofs` (`check_has_core_subroutines`)
and `LeafSubroutineProof` (`check_has_leaf_subroutine`). -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64

private theorem check_block_matches (base : Nat) (blk : List Instr)
    (h : base + blk.length ≤ 1099)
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
  .ADDI .x12 .x0 0x020#12
]

def checkBlk_195_199 : List Instr := [
  .LBU .x6 .x22 0x000#12,
  .SB .x10 .x6 0x000#12,
  .ADDI .x22 .x22 0x001#12,
  .ADDI .x10 .x10 0x001#12,
  .ADDI .x11 .x11 0x001#12
]

def checkBlk_201_202 : List Instr := [
  .ADDI .x6 .x0 0x000#12,
  .ADDI .x20 .x20 0x001#12
]

def checkBlk_204_216 : List Instr := [
  .ADDI .x21 .x0 0x002#12,
  .SLLI .x21 .x21 0x0b#6,
  .SLLI .x21 .x21 0x0b#6,
  .SLLI .x21 .x21 0x0b#6,
  .ADDI .x22 .x0 0x015#12,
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
  .SLLI .x14 .x14 0x03#6,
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
theorem cdm_28 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨28, by decide⟩) = some (.base (.ADDI .x6 .x0 0x10#12)) := rfl
theorem cdm_29 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨29, by decide⟩) = some (.base (.BGEU .x20 .x6 0x894#13)) := rfl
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
theorem cdm_60 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨60, by decide⟩) = some (.base (.JAL .x0 0x7f8#21)) := rfl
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
theorem cdm_217 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨225, by decide⟩) = some (.base (.BGEU .x20 .x27 0xc08#13)) := rfl
theorem cdm_232 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨240, by decide⟩) = some (.base (.BLTU .x10 .x11 0x1fe8#13)) := rfl
theorem cdm_242 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨250, by decide⟩) = some (.base (.BLTU .x10 .x11 0x1fe8#13)) := rfl
theorem cdm_243 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨255, by decide⟩) = some (.base (.JAL .x1 0xa88#21)) := rfl
theorem cdm_256 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨268, by decide⟩) = some (.base (.JAL .x0 0x1fff54#21)) := rfl
theorem cdm_268 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨280, by decide⟩) = some (.base (.ADDI .x6 .x0 0x10#12)) := rfl
theorem cdm_269 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨281, by decide⟩) = some (.base (.BGEU .x20 .x6 0xb9c#13)) := rfl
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
theorem cdm_314 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨326, by decide⟩) = some (.base (.JAL .x1 0xa7c#21)) := rfl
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


/-! ### Beta-Clean Out-of-Line Blocks (`570..928`, `995..1098`) -/

def cd1Blk_641 : List Instr := [
  .ANDI .x6 .x10 0x007#12, .ADD .x7 .x23 .x20, .SB .x7 .x6 0x000#12,
  .SRLI .x10 .x10 0x03#6, .ADDI .x11 .x11 0xffd#12, .ADDI .x20 .x20 0x001#12
]
def cd1DigitBlk : List Instr := [
  .ADD .x14 .x11 .x12, .REMU .x6 .x10 .x9, .DIVU .x10 .x10 .x9,
  .SLLI .x6 .x6 0x23#6, .SLLI .x7 .x14 0x05#6, .ADD .x7 .x28 .x7,
  .LD .x17 .x7 0x18#12, .OR .x17 .x17 .x6, .SD .x7 .x17 0x18#12, .ADDI .x12 .x12 0x001#12
]
def cd1RdBlk10 : List Instr := [
  .LBU .x6 .x21 0x0#12, .SLLI .x7 .x12 0x3#6, .SLL .x6 .x6 .x7,
  .OR .x10 .x10 .x6, .ADDI .x21 .x21 0x1#12, .ADDI .x12 .x12 0x1#12
]
def cd1RdBlk11 : List Instr := [
  .LBU .x6 .x21 0x0#12, .SLLI .x7 .x12 0x3#6, .SLL .x6 .x6 .x7,
  .OR .x11 .x11 .x6, .ADDI .x21 .x21 0x1#12, .ADDI .x12 .x12 0x1#12
]
def cd1TailBody : List Instr := [
  .SLLI .x6 .x6 0x23#6, .SLLI .x7 .x14 0x5#6, .ADD .x7 .x28 .x7,
  .LD .x17 .x7 0x18#12, .OR .x17 .x17 .x6, .SD .x7 .x17 0x18#12, .ADDI .x14 .x14 0x1#12
]
def cd1Blk_683i : List Instr := [.ADDI .x10 .x0 0x0#12, .ADDI .x12 .x0 0x0#12, .ADDI .x13 .x0 0x8#12]
def cd1Blk_693i : List Instr := [.ADDI .x11 .x0 0x0#12, .ADDI .x12 .x0 0x0#12, .ADDI .x13 .x0 0x3#12]
def cd1Blk_736a : List Instr := [.ADDI .x10 .x15 0x0#12, .ADDI .x13 .x0 0xf#12]
-- ck_h_hook (word 570)
def ckb_570_570 : List Instr := [.ADDI .x6 .x0 0x1#12]
theorem ckbm_570_570 : BlockMatches CommitGolf.Artifact.checkCode 570 ckb_570_570 :=
  check_block_matches 570 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_571 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨571, by decide⟩) = some (.base (.BNE .x20 .x6 0xc#13)) := rfl
def ckb_572_572 : List Instr := [.ADDI .x8 .x29 0x0#12]
theorem ckbm_572_572 : BlockMatches CommitGolf.Artifact.checkCode 572 ckb_572_572 :=
  check_block_matches 572 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_573 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨573, by decide⟩) = some (.base (.JAL .x0 0x1ff77c#21)) := rfl
-- ck_h_chk12 (word 574)
def ckb_574_574 : List Instr := [.ADDI .x6 .x0 0xc#12]
theorem ckbm_574_574 : BlockMatches CommitGolf.Artifact.checkCode 574 ckb_574_574 :=
  check_block_matches 574 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_575 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨575, by decide⟩) = some (.base (.BNE .x20 .x6 0x1774#13)) := rfl
def ckb_576_576 : List Instr := [.ADDI .x28 .x29 0x0#12]
theorem ckbm_576_576 : BlockMatches CommitGolf.Artifact.checkCode 576 ckb_576_576 :=
  check_block_matches 576 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_577 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨577, by decide⟩) = some (.base (.JAL .x0 0x1ff76c#21)) := rfl
-- ck_cap4_cnt (word 578)
def ckb_578_578 : List Instr := [.ADDI .x20 .x0 0x0#12]
theorem ckbm_578_578 : BlockMatches CommitGolf.Artifact.checkCode 578 ckb_578_578 :=
  check_block_matches 578 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_c4_outer (word 579)
def ckb_579_579 : List Instr := [.ADDI .x6 .x0 0x4#12]
theorem ckbm_579_579 : BlockMatches CommitGolf.Artifact.checkCode 579 ckb_579_579 :=
  check_block_matches 579 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_580 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨580, by decide⟩) = some (.base (.BGEU .x20 .x6 0x84#13)) := rfl
def ckb_581_582 : List Instr := [.ADDI .x10 .x0 0x0#12, .ADDI .x11 .x0 0x0#12]
theorem ckbm_581_582 : BlockMatches CommitGolf.Artifact.checkCode 581 ckb_581_582 :=
  check_block_matches 581 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_c4_grp (word 583)
theorem ckd_583 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨583, by decide⟩) = some (.base (.BGEU .x10 .x22 0x6c#13)) := rfl
def ckb_584_589 : List Instr := [.SLLI .x6 .x10 0x3#6, .ADD .x6 .x19 .x6, .LD .x12 .x6 0x0#12, .SRLI .x12 .x12 0x2#6, .SLLI .x15 .x12 0x2#6, .ADDI .x16 .x0 0x0#12]
theorem ckbm_584_589 : BlockMatches CommitGolf.Artifact.checkCode 584 ckb_584_589 :=
  check_block_matches 584 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_c4_c (word 590)
def ckb_590_590 : List Instr := [.ADD .x14 .x15 .x16]
theorem ckbm_590_590 : BlockMatches CommitGolf.Artifact.checkCode 590 ckb_590_590 :=
  check_block_matches 590 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_591 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨591, by decide⟩) = some (.base (.BGEU .x10 .x22 0x1c#13)) := rfl
def ckb_592_594 : List Instr := [.SLLI .x6 .x10 0x3#6, .ADD .x6 .x19 .x6, .LD .x7 .x6 0x0#12]
theorem ckbm_592_594 : BlockMatches CommitGolf.Artifact.checkCode 592 ckb_592_594 :=
  check_block_matches 592 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_595 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨595, by decide⟩) = some (.base (.BNE .x7 .x14 0xc#13)) := rfl
def ckb_596_596 : List Instr := [.ADDI .x10 .x10 0x1#12]
theorem ckbm_596_596 : BlockMatches CommitGolf.Artifact.checkCode 596 ckb_596_596 :=
  check_block_matches 596 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_597 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨597, by decide⟩) = some (.base (.JAL .x0 0x14#21)) := rfl
-- ck_c4_sib (word 598)
theorem ckd_598 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨598, by decide⟩) = some (.base (.BNE .x20 .x0 0xc#13)) := rfl
def ckb_599_599 : List Instr := [.ADDI .x29 .x29 0x1#12]
theorem ckbm_599_599 : BlockMatches CommitGolf.Artifact.checkCode 599 ckb_599_599 :=
  check_block_matches 599 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_600 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨600, by decide⟩) = some (.base (.JAL .x0 0x8#21)) := rfl
-- ck_c4_sib_hi (word 601)
def ckb_601_601 : List Instr := [.ADDI .x31 .x31 0x1#12]
theorem ckbm_601_601 : BlockMatches CommitGolf.Artifact.checkCode 601 ckb_601_601 :=
  check_block_matches 601 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_c4_c_next (word 602)
def ckb_602_603 : List Instr := [.ADDI .x16 .x16 0x1#12, .ADDI .x6 .x0 0x4#12]
theorem ckbm_602_603 : BlockMatches CommitGolf.Artifact.checkCode 602 ckb_602_603 :=
  check_block_matches 602 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_604 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨604, by decide⟩) = some (.base (.BLTU .x16 .x6 0x1fc8#13)) := rfl
def ckb_605_608 : List Instr := [.SLLI .x6 .x11 0x3#6, .ADD .x6 .x19 .x6, .SD .x6 .x12 0x0#12, .ADDI .x11 .x11 0x1#12]
theorem ckbm_605_608 : BlockMatches CommitGolf.Artifact.checkCode 605 ckb_605_608 :=
  check_block_matches 605 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_609 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨609, by decide⟩) = some (.base (.JAL .x0 0x1fff98#21)) := rfl
-- ck_c4_end_lvl (word 610)
def ckb_610_611 : List Instr := [.ADDI .x22 .x11 0x0#12, .ADDI .x20 .x20 0x1#12]
theorem ckbm_610_611 : BlockMatches CommitGolf.Artifact.checkCode 610 ckb_610_611 :=
  check_block_matches 610 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_612 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨612, by decide⟩) = some (.base (.JAL .x0 0x1fff7c#21)) := rfl
-- ck_parse (word 613)
def ckb_613_624 : List Instr := [.ADDI .x1 .x0 0x1#12, .SLLI .x1 .x1 0x22#6, .SD .x1 .x8 0x0#12, .SD .x1 .x28 0x8#12, .ADDI .x6 .x0 0x9#12, .DIVU .x14 .x8 .x6, .REMU .x15 .x8 .x6, .ADDI .x6 .x0 0x5#12, .MUL .x14 .x14 .x6, .ADD .x14 .x14 .x15, .SUB .x12 .x28 .x8, .ADDI .x6 .x0 0xf#12]
theorem ckbm_613_624 : BlockMatches CommitGolf.Artifact.checkCode 613 ckb_613_624 :=
  check_block_matches 613 _ (by decide) (fun i => by fin_cases i <;> rfl)
def ckb_625_636 : List Instr := [.DIVU .x30 .x12 .x6, .REMU .x11 .x12 .x6, .ADDI .x6 .x0 0xb#12, .MUL .x7 .x30 .x6, .ADD .x7 .x7 .x11, .SUB .x12 .x29 .x28, .ADDI .x6 .x0 0xa#12, .DIVU .x15 .x12 .x6, .REMU .x16 .x12 .x6, .ADDI .x6 .x0 0x7#12, .MUL .x15 .x15 .x6, .ADD .x15 .x15 .x16]
theorem ckbm_625_636 : BlockMatches CommitGolf.Artifact.checkCode 625 ckb_625_636 :=
  check_block_matches 625 _ (by decide) (fun i => by fin_cases i <;> rfl)
def ckb_637_648 : List Instr := [.ADDI .x6 .x0 0xe#12, .MUL .x10 .x27 .x6, .ADDI .x6 .x0 0x1c#12, .MUL .x11 .x29 .x6, .ADD .x10 .x10 .x11, .ADD .x10 .x10 .x14, .ADD .x10 .x10 .x7, .ADD .x10 .x10 .x15, .ADDI .x6 .x0 0x5#12, .MUL .x11 .x27 .x6, .ADDI .x11 .x11 0x7#12, .SRLI .x11 .x11 0x3#6]
theorem ckbm_637_648 : BlockMatches CommitGolf.Artifact.checkCode 637 ckb_637_648 :=
  check_block_matches 637 _ (by decide) (fun i => by fin_cases i <;> rfl)
def ckb_649_657 : List Instr := [.ADD .x10 .x10 .x11, .ADD .x11 .x29 .x30, .ADDI .x6 .x0 0x3#12, .MUL .x11 .x11 .x6, .ADDI .x11 .x11 0x7#12, .SRLI .x11 .x11 0x3#6, .ADD .x10 .x10 .x11, .SLLI .x6 .x31 0x5#6, .ADD .x10 .x10 .x6]
theorem ckbm_649_657 : BlockMatches CommitGolf.Artifact.checkCode 649 ckb_649_657 :=
  check_block_matches 649 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_658 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨658, by decide⟩) = some (.base (.BNE .x10 .x23 0x1b80#13)) := rfl
def ckb_659_670 : List Instr := [.ADDI .x6 .x0 0xe#12, .MUL .x6 .x27 .x6, .ADD .x9 .x25 .x6, .ADDI .x6 .x0 0x1c#12, .MUL .x6 .x29 .x6, .ADD .x21 .x9 .x6, .ADD .x22 .x21 .x14, .ADD .x22 .x22 .x7, .ADD .x22 .x22 .x15, .ADDI .x23 .x0 0x2#12, .SLLI .x23 .x23 0xb#6, .ADDI .x23 .x23 0x180#12]
theorem ckbm_659_670 : BlockMatches CommitGolf.Artifact.checkCode 659 ckb_659_670 :=
  check_block_matches 659 _ (by decide) (fun i => by fin_cases i <;> rfl)
def ckb_671_676 : List Instr := [.SLLI .x23 .x23 0xb#6, .SLLI .x23 .x23 0xb#6, .ADDI .x20 .x0 0x0#12, .ADDI .x10 .x0 0x0#12, .ADDI .x11 .x0 0x0#12, .ADDI .x13 .x0 0x5#12]
theorem ckbm_671_676 : BlockMatches CommitGolf.Artifact.checkCode 671 ckb_671_676 :=
  check_block_matches 671 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_u5_loop (word 677)
theorem ckd_677 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨677, by decide⟩) = some (.base (.BGEU .x20 .x27 0x38#13)) := rfl
theorem ckd_678 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨678, by decide⟩) = some (.base (.BGEU .x11 .x13 0x18#13)) := rfl
def ckb_679_683 : List Instr := [.LBU .x6 .x22 0x0#12, .ADDI .x22 .x22 0x1#12, .SLL .x6 .x6 .x11, .OR .x10 .x10 .x6, .ADDI .x11 .x11 0x8#12]
theorem ckbm_679_683 : BlockMatches CommitGolf.Artifact.checkCode 679 ckb_679_683 :=
  check_block_matches 679 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_u5_ext (word 684)
def ckb_684_689 : List Instr := [.ANDI .x6 .x10 0x1f#12, .ADD .x7 .x23 .x20, .SB .x7 .x6 0x0#12, .SRLI .x10 .x10 0x5#6, .ADDI .x11 .x11 0xffb#12, .ADDI .x20 .x20 0x1#12]
theorem ckbm_684_689 : BlockMatches CommitGolf.Artifact.checkCode 684 ckb_684_689 :=
  check_block_matches 684 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_690 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨690, by decide⟩) = some (.base (.JAL .x0 0x1fffcc#21)) := rfl
-- ck_u5_done (word 691)
theorem ckd_691 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨691, by decide⟩) = some (.base (.BNE .x10 .x0 0x1afc#13)) := rfl
def ckb_692_696 : List Instr := [.ADD .x12 .x29 .x30, .ADD .x12 .x12 .x27, .ADDI .x10 .x0 0x0#12, .ADDI .x11 .x0 0x0#12, .ADDI .x13 .x0 0x3#12]
theorem ckbm_692_696 : BlockMatches CommitGolf.Artifact.checkCode 692 ckb_692_696 :=
  check_block_matches 692 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_u3_loop (word 697)
theorem ckd_697 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨697, by decide⟩) = some (.base (.BGEU .x20 .x12 0x38#13)) := rfl
theorem ckd_698 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨698, by decide⟩) = some (.base (.BGEU .x11 .x13 0x18#13)) := rfl
def ckb_699_703 : List Instr := [.LBU .x6 .x22 0x0#12, .ADDI .x22 .x22 0x1#12, .SLL .x6 .x6 .x11, .OR .x10 .x10 .x6, .ADDI .x11 .x11 0x8#12]
theorem ckbm_699_703 : BlockMatches CommitGolf.Artifact.checkCode 699 ckb_699_703 :=
  check_block_matches 699 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_u3_ext (word 704)
def ckb_704_709 : List Instr := [.ANDI .x6 .x10 0x7#12, .ADD .x7 .x23 .x20, .SB .x7 .x6 0x0#12, .SRLI .x10 .x10 0x3#6, .ADDI .x11 .x11 0xffd#12, .ADDI .x20 .x20 0x1#12]
theorem ckbm_704_709 : BlockMatches CommitGolf.Artifact.checkCode 704 ckb_704_709 :=
  check_block_matches 704 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_710 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨710, by decide⟩) = some (.base (.JAL .x0 0x1fffcc#21)) := rfl
-- ck_u3_done (word 711)
theorem ckd_711 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨711, by decide⟩) = some (.base (.BNE .x10 .x0 0x1aac#13)) := rfl
def ckb_712_718 : List Instr := [.ADD .x23 .x23 .x27, .ADDI .x28 .x0 0x2#12, .SLLI .x28 .x28 0xb#6, .ADDI .x28 .x28 0x100#12, .SLLI .x28 .x28 0xb#6, .SLLI .x28 .x28 0xb#6, .ADDI .x20 .x0 0x0#12]
theorem ckbm_712_718 : BlockMatches CommitGolf.Artifact.checkCode 712 ckb_712_718 :=
  check_block_matches 712 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_low28_loop (word 719)
theorem ckd_719 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨719, by decide⟩) = some (.base (.BGEU .x20 .x29 0x4c#13)) := rfl
def ckb_720_723 : List Instr := [.SLLI .x6 .x20 0x5#6, .ADD .x10 .x28 .x6, .ADDI .x11 .x0 0x0#12, .ADDI .x12 .x0 0x1c#12]
theorem ckbm_720_723 : BlockMatches CommitGolf.Artifact.checkCode 720 ckb_720_723 :=
  check_block_matches 720 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_low28_b (word 724)
def ckb_724_728 : List Instr := [.LBU .x6 .x9 0x0#12, .SB .x10 .x6 0x0#12, .ADDI .x9 .x9 0x1#12, .ADDI .x10 .x10 0x1#12, .ADDI .x11 .x11 0x1#12]
theorem ckbm_724_728 : BlockMatches CommitGolf.Artifact.checkCode 724 ckb_724_728 :=
  check_block_matches 724 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_729 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨729, by decide⟩) = some (.base (.BLTU .x11 .x12 0x1fec#13)) := rfl
def ckb_730_736 : List Instr := [.ADD .x7 .x23 .x20, .LBU .x6 .x7 0x0#12, .SB .x10 .x6 0x0#12, .SB .x10 .x0 0x1#12, .SB .x10 .x0 0x2#12, .SB .x10 .x0 0x3#12, .ADDI .x20 .x20 0x1#12]
theorem ckbm_730_736 : BlockMatches CommitGolf.Artifact.checkCode 730 ckb_730_736 :=
  check_block_matches 730 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_737 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨737, by decide⟩) = some (.base (.JAL .x0 0x1fffb8#21)) := rfl
-- ck_top21_start (word 738)
def ckb_738_742 : List Instr := [.LD .x8 .x1 0x0#12, .ADDI .x9 .x0 0x15#12, .ADDI .x6 .x0 0x9#12, .DIVU .x16 .x8 .x6, .ADDI .x20 .x0 0x0#12]
theorem ckbm_738_742 : BlockMatches CommitGolf.Artifact.checkCode 738 ckb_738_742 :=
  check_block_matches 738 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_t21_chunk (word 743)
theorem ckd_743 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨743, by decide⟩) = some (.base (.BGEU .x20 .x16 0x70#13)) := rfl
def ckb_744_746 : List Instr := [.ADDI .x10 .x0 0x0#12, .ADDI .x12 .x0 0x0#12, .ADDI .x13 .x0 0x5#12]
theorem ckbm_744_746 : BlockMatches CommitGolf.Artifact.checkCode 744 ckb_744_746 :=
  check_block_matches 744 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_t21_rd (word 747)
def ckb_747_752 : List Instr := [.LBU .x6 .x21 0x0#12, .SLLI .x7 .x12 0x3#6, .SLL .x6 .x6 .x7, .OR .x10 .x10 .x6, .ADDI .x21 .x21 0x1#12, .ADDI .x12 .x12 0x1#12]
theorem ckbm_747_752 : BlockMatches CommitGolf.Artifact.checkCode 747 ckb_747_752 :=
  check_block_matches 747 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_753 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨753, by decide⟩) = some (.base (.BLTU .x12 .x13 0x1fe8#13)) := rfl
def ckb_754_756 : List Instr := [.ADDI .x13 .x0 0x9#12, .MUL .x11 .x20 .x13, .ADDI .x12 .x0 0x0#12]
theorem ckbm_754_756 : BlockMatches CommitGolf.Artifact.checkCode 754 ckb_754_756 :=
  check_block_matches 754 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_t21_dig (word 757)
def ckb_757_766 : List Instr := [.ADD .x14 .x11 .x12, .REMU .x6 .x10 .x9, .DIVU .x10 .x10 .x9, .SLLI .x6 .x6 0x23#6, .SLLI .x7 .x14 0x5#6, .ADD .x7 .x28 .x7, .LD .x17 .x7 0x18#12, .OR .x17 .x17 .x6, .SD .x7 .x17 0x18#12, .ADDI .x12 .x12 0x1#12]
theorem ckbm_757_766 : BlockMatches CommitGolf.Artifact.checkCode 757 ckb_757_766 :=
  check_block_matches 757 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_767 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨767, by decide⟩) = some (.base (.BLTU .x12 .x13 0x1fd8#13)) := rfl
theorem ckd_768 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨768, by decide⟩) = some (.base (.BNE .x10 .x0 0x19c8#13)) := rfl
def ckb_769_769 : List Instr := [.ADDI .x20 .x20 0x1#12]
theorem ckbm_769_769 : BlockMatches CommitGolf.Artifact.checkCode 769 ckb_769_769 :=
  check_block_matches 769 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_770 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨770, by decide⟩) = some (.base (.JAL .x0 0x1fff94#21)) := rfl
-- ck_t21_tail_init (word 771)
def ckb_771_772 : List Instr := [.ADDI .x13 .x0 0x9#12, .MUL .x14 .x20 .x13]
theorem ckbm_771_772 : BlockMatches CommitGolf.Artifact.checkCode 771 ckb_771_772 :=
  check_block_matches 771 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_t21_tail (word 773)
theorem ckd_773 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨773, by decide⟩) = some (.base (.BGEU .x14 .x8 0x30#13)) := rfl
def ckb_774_775 : List Instr := [.LBU .x6 .x21 0x0#12, .ADDI .x21 .x21 0x1#12]
theorem ckbm_774_775 : BlockMatches CommitGolf.Artifact.checkCode 774 ckb_774_775 :=
  check_block_matches 774 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_776 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨776, by decide⟩) = some (.base (.BGEU .x6 .x9 0x19a8#13)) := rfl
def ckb_777_783 : List Instr := [.SLLI .x6 .x6 0x23#6, .SLLI .x7 .x14 0x5#6, .ADD .x7 .x28 .x7, .LD .x17 .x7 0x18#12, .OR .x17 .x17 .x6, .SD .x7 .x17 0x18#12, .ADDI .x14 .x14 0x1#12]
theorem ckbm_777_783 : BlockMatches CommitGolf.Artifact.checkCode 777 ckb_777_783 :=
  check_block_matches 777 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_784 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨784, by decide⟩) = some (.base (.JAL .x0 0x1fffd4#21)) := rfl
-- ck_top67_start (word 785)
def ckb_785_791 : List Instr := [.ADDI .x9 .x0 0x43#12, .ADDI .x16 .x0 0x141#12, .SLLI .x16 .x16 0xb#6, .ADDI .x16 .x16 0x728#12, .SLLI .x16 .x16 0xb#6, .ADDI .x16 .x16 0x633#12, .ADDI .x20 .x0 0x0#12]
theorem ckbm_785_791 : BlockMatches CommitGolf.Artifact.checkCode 785 ckb_785_791 :=
  check_block_matches 785 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_t67_chunk (word 792)
theorem ckd_792 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨792, by decide⟩) = some (.base (.BGEU .x20 .x30 0x11c#13)) := rfl
def ckb_793_795 : List Instr := [.ADDI .x10 .x0 0x0#12, .ADDI .x12 .x0 0x0#12, .ADDI .x13 .x0 0x8#12]
theorem ckbm_793_795 : BlockMatches CommitGolf.Artifact.checkCode 793 ckb_793_795 :=
  check_block_matches 793 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_t67_rd8 (word 796)
def ckb_796_801 : List Instr := [.LBU .x6 .x21 0x0#12, .SLLI .x7 .x12 0x3#6, .SLL .x6 .x6 .x7, .OR .x10 .x10 .x6, .ADDI .x21 .x21 0x1#12, .ADDI .x12 .x12 0x1#12]
theorem ckbm_796_801 : BlockMatches CommitGolf.Artifact.checkCode 796 ckb_796_801 :=
  check_block_matches 796 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_802 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨802, by decide⟩) = some (.base (.BLTU .x12 .x13 0x1fe8#13)) := rfl
def ckb_803_805 : List Instr := [.ADDI .x11 .x0 0x0#12, .ADDI .x12 .x0 0x0#12, .ADDI .x13 .x0 0x3#12]
theorem ckbm_803_805 : BlockMatches CommitGolf.Artifact.checkCode 803 ckb_803_805 :=
  check_block_matches 803 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_t67_rd3 (word 806)
def ckb_806_811 : List Instr := [.LBU .x6 .x21 0x0#12, .SLLI .x7 .x12 0x3#6, .SLL .x6 .x6 .x7, .OR .x11 .x11 .x6, .ADDI .x21 .x21 0x1#12, .ADDI .x12 .x12 0x1#12]
theorem ckbm_806_811 : BlockMatches CommitGolf.Artifact.checkCode 806 ckb_806_811 :=
  check_block_matches 806 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_812 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨812, by decide⟩) = some (.base (.BLTU .x12 .x13 0x1fe8#13)) := rfl
def ckb_813_824 : List Instr := [.ADD .x7 .x29 .x20, .ADD .x7 .x23 .x7, .LBU .x6 .x7 0x0#12, .SLLI .x6 .x6 0x18#6, .OR .x11 .x11 .x6, .SLLI .x6 .x11 0x20#6, .SRLI .x7 .x10 0x20#6, .OR .x6 .x6 .x7, .DIVU .x14 .x6 .x16, .REMU .x6 .x6 .x16, .SLLI .x6 .x6 0x20#6, .SLLI .x7 .x10 0x20#6]
theorem ckbm_813_824 : BlockMatches CommitGolf.Artifact.checkCode 813 ckb_813_824 :=
  check_block_matches 813 _ (by decide) (fun i => by fin_cases i <;> rfl)
def ckb_825_835 : List Instr := [.SRLI .x7 .x7 0x20#6, .OR .x6 .x6 .x7, .DIVU .x7 .x6 .x16, .REMU .x10 .x6 .x16, .SLLI .x14 .x14 0x20#6, .ADD .x15 .x14 .x7, .ADDI .x13 .x0 0xf#12, .MUL .x11 .x20 .x13, .ADD .x11 .x11 .x8, .ADDI .x12 .x0 0x0#12, .ADDI .x13 .x0 0x5#12]
theorem ckbm_825_835 : BlockMatches CommitGolf.Artifact.checkCode 825 ckb_825_835 :=
  check_block_matches 825 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_t67_d5 (word 836)
def ckb_836_845 : List Instr := [.ADD .x14 .x11 .x12, .REMU .x6 .x10 .x9, .DIVU .x10 .x10 .x9, .SLLI .x6 .x6 0x23#6, .SLLI .x7 .x14 0x5#6, .ADD .x7 .x28 .x7, .LD .x17 .x7 0x18#12, .OR .x17 .x17 .x6, .SD .x7 .x17 0x18#12, .ADDI .x12 .x12 0x1#12]
theorem ckbm_836_845 : BlockMatches CommitGolf.Artifact.checkCode 836 ckb_836_845 :=
  check_block_matches 836 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_846 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨846, by decide⟩) = some (.base (.BLTU .x12 .x13 0x1fd8#13)) := rfl
def ckb_847_848 : List Instr := [.ADDI .x10 .x15 0x0#12, .ADDI .x13 .x0 0xf#12]
theorem ckbm_847_848 : BlockMatches CommitGolf.Artifact.checkCode 847 ckb_847_848 :=
  check_block_matches 847 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_t67_d10 (word 849)
def ckb_849_858 : List Instr := [.ADD .x14 .x11 .x12, .REMU .x6 .x10 .x9, .DIVU .x10 .x10 .x9, .SLLI .x6 .x6 0x23#6, .SLLI .x7 .x14 0x5#6, .ADD .x7 .x28 .x7, .LD .x17 .x7 0x18#12, .OR .x17 .x17 .x6, .SD .x7 .x17 0x18#12, .ADDI .x12 .x12 0x1#12]
theorem ckbm_849_858 : BlockMatches CommitGolf.Artifact.checkCode 849 ckb_849_858 :=
  check_block_matches 849 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_859 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨859, by decide⟩) = some (.base (.BLTU .x12 .x13 0x1fd8#13)) := rfl
theorem ckd_860 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨860, by decide⟩) = some (.base (.BNE .x10 .x0 0x1858#13)) := rfl
def ckb_861_861 : List Instr := [.ADDI .x20 .x20 0x1#12]
theorem ckbm_861_861 : BlockMatches CommitGolf.Artifact.checkCode 861 ckb_861_861 :=
  check_block_matches 861 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_862 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨862, by decide⟩) = some (.base (.JAL .x0 0x1ffee8#21)) := rfl
-- ck_t67_tail_init (word 863)
def ckb_863_866 : List Instr := [.LD .x15 .x1 0x8#12, .ADDI .x13 .x0 0xf#12, .MUL .x14 .x20 .x13, .ADD .x14 .x14 .x8]
theorem ckbm_863_866 : BlockMatches CommitGolf.Artifact.checkCode 863 ckb_863_866 :=
  check_block_matches 863 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_t67_tail (word 867)
theorem ckd_867 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨867, by decide⟩) = some (.base (.BGEU .x14 .x15 0x30#13)) := rfl
def ckb_868_869 : List Instr := [.LBU .x6 .x21 0x0#12, .ADDI .x21 .x21 0x1#12]
theorem ckbm_868_869 : BlockMatches CommitGolf.Artifact.checkCode 868 ckb_868_869 :=
  check_block_matches 868 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_870 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨870, by decide⟩) = some (.base (.BGEU .x6 .x9 0x1830#13)) := rfl
def ckb_871_877 : List Instr := [.SLLI .x6 .x6 0x23#6, .SLLI .x7 .x14 0x5#6, .ADD .x7 .x28 .x7, .LD .x17 .x7 0x18#12, .OR .x17 .x17 .x6, .SD .x7 .x17 0x18#12, .ADDI .x14 .x14 0x1#12]
theorem ckbm_871_877 : BlockMatches CommitGolf.Artifact.checkCode 871 ckb_871_877 :=
  check_block_matches 871 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_878 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨878, by decide⟩) = some (.base (.JAL .x0 0x1fffd4#21)) := rfl
-- ck_top47_start (word 879)
def ckb_879_884 : List Instr := [.LD .x8 .x1 0x8#12, .ADDI .x9 .x0 0x2f#12, .SUB .x7 .x29 .x8, .ADDI .x6 .x0 0xa#12, .DIVU .x16 .x7 .x6, .ADDI .x20 .x0 0x0#12]
theorem ckbm_879_884 : BlockMatches CommitGolf.Artifact.checkCode 879 ckb_879_884 :=
  check_block_matches 879 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_t47_chunk (word 885)
theorem ckd_885 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨885, by decide⟩) = some (.base (.BGEU .x20 .x16 0x74#13)) := rfl
def ckb_886_888 : List Instr := [.ADDI .x10 .x0 0x0#12, .ADDI .x12 .x0 0x0#12, .ADDI .x13 .x0 0x7#12]
theorem ckbm_886_888 : BlockMatches CommitGolf.Artifact.checkCode 886 ckb_886_888 :=
  check_block_matches 886 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_t47_rd (word 889)
def ckb_889_894 : List Instr := [.LBU .x6 .x21 0x0#12, .SLLI .x7 .x12 0x3#6, .SLL .x6 .x6 .x7, .OR .x10 .x10 .x6, .ADDI .x21 .x21 0x1#12, .ADDI .x12 .x12 0x1#12]
theorem ckbm_889_894 : BlockMatches CommitGolf.Artifact.checkCode 889 ckb_889_894 :=
  check_block_matches 889 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_895 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨895, by decide⟩) = some (.base (.BLTU .x12 .x13 0x1fe8#13)) := rfl
def ckb_896_899 : List Instr := [.ADDI .x13 .x0 0xa#12, .MUL .x11 .x20 .x13, .ADD .x11 .x11 .x8, .ADDI .x12 .x0 0x0#12]
theorem ckbm_896_899 : BlockMatches CommitGolf.Artifact.checkCode 896 ckb_896_899 :=
  check_block_matches 896 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_t47_dig (word 900)
def ckb_900_909 : List Instr := [.ADD .x14 .x11 .x12, .REMU .x6 .x10 .x9, .DIVU .x10 .x10 .x9, .SLLI .x6 .x6 0x23#6, .SLLI .x7 .x14 0x5#6, .ADD .x7 .x28 .x7, .LD .x17 .x7 0x18#12, .OR .x17 .x17 .x6, .SD .x7 .x17 0x18#12, .ADDI .x12 .x12 0x1#12]
theorem ckbm_900_909 : BlockMatches CommitGolf.Artifact.checkCode 900 ckb_900_909 :=
  check_block_matches 900 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_910 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨910, by decide⟩) = some (.base (.BLTU .x12 .x13 0x1fd8#13)) := rfl
theorem ckd_911 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨911, by decide⟩) = some (.base (.BNE .x10 .x0 0x178c#13)) := rfl
def ckb_912_912 : List Instr := [.ADDI .x20 .x20 0x1#12]
theorem ckbm_912_912 : BlockMatches CommitGolf.Artifact.checkCode 912 ckb_912_912 :=
  check_block_matches 912 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_913 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨913, by decide⟩) = some (.base (.JAL .x0 0x1fff90#21)) := rfl
-- ck_t47_tail_init (word 914)
def ckb_914_916 : List Instr := [.ADDI .x13 .x0 0xa#12, .MUL .x14 .x20 .x13, .ADD .x14 .x14 .x8]
theorem ckbm_914_916 : BlockMatches CommitGolf.Artifact.checkCode 914 ckb_914_916 :=
  check_block_matches 914 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_t47_tail (word 917)
theorem ckd_917 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨917, by decide⟩) = some (.base (.BGEU .x14 .x29 0x1498#13)) := rfl
def ckb_918_919 : List Instr := [.LBU .x6 .x21 0x0#12, .ADDI .x21 .x21 0x1#12]
theorem ckbm_918_919 : BlockMatches CommitGolf.Artifact.checkCode 918 ckb_918_919 :=
  check_block_matches 918 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_920 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨920, by decide⟩) = some (.base (.BGEU .x6 .x9 0x1768#13)) := rfl
def ckb_921_927 : List Instr := [.SLLI .x6 .x6 0x23#6, .SLLI .x7 .x14 0x5#6, .ADD .x7 .x28 .x7, .LD .x17 .x7 0x18#12, .OR .x17 .x17 .x6, .SD .x7 .x17 0x18#12, .ADDI .x14 .x14 0x1#12]
theorem ckbm_921_927 : BlockMatches CommitGolf.Artifact.checkCode 921 ckb_921_927 :=
  check_block_matches 921 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_928 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨928, by decide⟩) = some (.base (.JAL .x0 0x1fffd4#21)) := rfl
-- ck_after_leaves (word 995)
def ckb_995_995 : List Instr := [.ADDI .x22 .x0 0x43#12]
theorem ckbm_995_995 : BlockMatches CommitGolf.Artifact.checkCode 995 ckb_995_995 :=
  check_block_matches 995 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_996 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨996, by decide⟩) = some (.base (.JAL .x0 0x1ff4a4#21)) := rfl
-- ck_harden_dispatch (word 997)
def ckb_997_997 : List Instr := [.ADDI .x6 .x0 0xb#12]
theorem ckbm_997_997 : BlockMatches CommitGolf.Artifact.checkCode 997 ckb_997_997 :=
  check_block_matches 997 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_998 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨998, by decide⟩) = some (.base (.BGEU .x20 .x6 0x8#13)) := rfl
theorem ckd_999 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨999, by decide⟩) = some (.base (.JAL .x0 0x1ff84c#21)) := rfl
-- ck_cap4_hash (word 1024)
def ckb_1024_1024 : List Instr := [.ADDI .x20 .x0 0x0#12]
theorem ckbm_1024_1024 : BlockMatches CommitGolf.Artifact.checkCode 1024 ckb_1024_1024 :=
  check_block_matches 1024 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_ch_outer (word 1025)
def ckb_1025_1025 : List Instr := [.ADDI .x6 .x0 0x4#12]
theorem ckbm_1025_1025 : BlockMatches CommitGolf.Artifact.checkCode 1025 ckb_1025_1025 :=
  check_block_matches 1025 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_1026 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1026, by decide⟩) = some (.base (.BGEU .x20 .x6 0x1584#13)) := rfl
def ckb_1027_1028 : List Instr := [.ADDI .x8 .x0 0x0#12, .ADDI .x9 .x0 0x0#12]
theorem ckbm_1027_1028 : BlockMatches CommitGolf.Artifact.checkCode 1027 ckb_1027_1028 :=
  check_block_matches 1027 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_ch_grp (word 1029)
theorem ckd_1029 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1029, by decide⟩) = some (.base (.BGEU .x8 .x27 0x10c#13)) := rfl
def ckb_1030_1041 : List Instr := [.SLLI .x6 .x8 0x3#6, .ADD .x6 .x19 .x6, .LD .x12 .x6 0x0#12, .SRLI .x18 .x12 0x2#6, .SLLI .x15 .x18 0x2#6, .SD .x21 .x0 0x0#12, .SD .x21 .x0 0x8#12, .SD .x21 .x0 0x10#12, .SD .x21 .x0 0x18#12, .SD .x21 .x0 0x20#12, .SD .x21 .x0 0x28#12, .SD .x21 .x0 0x30#12]
theorem ckbm_1030_1041 : BlockMatches CommitGolf.Artifact.checkCode 1030 ckb_1030_1041 :=
  check_block_matches 1030 _ (by decide) (fun i => by fin_cases i <;> rfl)
def ckb_1042_1045 : List Instr := [.SD .x21 .x0 0x38#12, .ADDI .x6 .x20 0x10#12, .SD .x21 .x6 0x40#12, .ADDI .x16 .x0 0x0#12]
theorem ckbm_1042_1045 : BlockMatches CommitGolf.Artifact.checkCode 1042 ckb_1042_1045 :=
  check_block_matches 1042 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_ch_c (word 1046)
def ckb_1046_1046 : List Instr := [.ADD .x14 .x15 .x16]
theorem ckbm_1046_1046 : BlockMatches CommitGolf.Artifact.checkCode 1046 ckb_1046_1046 :=
  check_block_matches 1046 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_1047 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1047, by decide⟩) = some (.base (.BGEU .x8 .x27 0x24#13)) := rfl
def ckb_1048_1050 : List Instr := [.SLLI .x6 .x8 0x3#6, .ADD .x6 .x19 .x6, .LD .x7 .x6 0x0#12]
theorem ckbm_1048_1050 : BlockMatches CommitGolf.Artifact.checkCode 1048 ckb_1048_1050 :=
  check_block_matches 1048 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_1051 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1051, by decide⟩) = some (.base (.BNE .x7 .x14 0x14#13)) := rfl
def ckb_1052_1054 : List Instr := [.SLLI .x11 .x8 0x5#6, .ADD .x11 .x23 .x11, .ADDI .x8 .x8 0x1#12]
theorem ckbm_1052_1054 : BlockMatches CommitGolf.Artifact.checkCode 1052 ckb_1052_1054 :=
  check_block_matches 1052 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_1055 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1055, by decide⟩) = some (.base (.JAL .x0 0x1c#21)) := rfl
-- ck_ch_sib (word 1056)
theorem ckd_1056 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1056, by decide⟩) = some (.base (.BNE .x20 .x0 0x10#13)) := rfl
def ckb_1057_1058 : List Instr := [.ADDI .x11 .x24 0x0#12, .ADDI .x24 .x24 0x20#12]
theorem ckbm_1057_1058 : BlockMatches CommitGolf.Artifact.checkCode 1057 ckb_1057_1058 :=
  check_block_matches 1057 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_1059 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1059, by decide⟩) = some (.base (.JAL .x0 0xc#21)) := rfl
-- ck_ch_sib_hi (word 1060)
def ckb_1060_1061 : List Instr := [.ADDI .x11 .x25 0x0#12, .ADDI .x25 .x25 0x20#12]
theorem ckbm_1060_1061 : BlockMatches CommitGolf.Artifact.checkCode 1060 ckb_1060_1061 :=
  check_block_matches 1060 _ (by decide) (fun i => by fin_cases i <;> rfl)
-- ck_ch_cp (word 1062)
def ckb_1062_1073 : List Instr := [.SLLI .x17 .x16 0x5#6, .ADD .x17 .x21 .x17, .LD .x6 .x11 0x0#12, .SD .x17 .x6 0x48#12, .LD .x6 .x11 0x8#12, .SD .x17 .x6 0x50#12, .LD .x6 .x11 0x10#12, .SD .x17 .x6 0x58#12, .LD .x6 .x11 0x18#12, .SD .x17 .x6 0x60#12, .ADDI .x16 .x16 0x1#12, .ADDI .x6 .x0 0x4#12]
theorem ckbm_1062_1073 : BlockMatches CommitGolf.Artifact.checkCode 1062 ckb_1062_1073 :=
  check_block_matches 1062 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_1074 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1074, by decide⟩) = some (.base (.BLTU .x16 .x6 0x1f90#13)) := rfl
def ckb_1075_1079 : List Instr := [.ADDI .x5 .x0 0x0#12, .ADDI .x10 .x21 0x0#12, .ADDI .x11 .x0 0xc8#12, .ADDI .x12 .x21 0x0#12, .ADDI .x13 .x0 0x1#12]
theorem ckbm_1075_1079 : BlockMatches CommitGolf.Artifact.checkCode 1075 ckb_1075_1079 :=
  check_block_matches 1075 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_1080 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1080, by decide⟩) = some (.base (.ECALL)) := rfl
def ckb_1081_1092 : List Instr := [.SLLI .x6 .x9 0x3#6, .ADD .x6 .x19 .x6, .SD .x6 .x18 0x0#12, .SLLI .x6 .x9 0x5#6, .ADD .x7 .x23 .x6, .LD .x6 .x21 0x0#12, .SD .x7 .x6 0x0#12, .LD .x6 .x21 0x8#12, .SD .x7 .x6 0x8#12, .LD .x6 .x21 0x10#12, .SD .x7 .x6 0x10#12, .LD .x6 .x21 0x18#12]
theorem ckbm_1081_1092 : BlockMatches CommitGolf.Artifact.checkCode 1081 ckb_1081_1092 :=
  check_block_matches 1081 _ (by decide) (fun i => by fin_cases i <;> rfl)
def ckb_1093_1094 : List Instr := [.SD .x7 .x6 0x18#12, .ADDI .x9 .x9 0x1#12]
theorem ckbm_1093_1094 : BlockMatches CommitGolf.Artifact.checkCode 1093 ckb_1093_1094 :=
  check_block_matches 1093 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_1095 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1095, by decide⟩) = some (.base (.JAL .x0 0x1ffef8#21)) := rfl
-- ck_ch_end_lvl (word 1096)
def ckb_1096_1097 : List Instr := [.ADDI .x27 .x9 0x0#12, .ADDI .x20 .x20 0x1#12]
theorem ckbm_1096_1097 : BlockMatches CommitGolf.Artifact.checkCode 1096 ckb_1096_1097 :=
  check_block_matches 1096 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckd_1098 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨1098, by decide⟩) = some (.base (.JAL .x0 0x1ffedc#21)) := rfl

-- Reusable block matches for CheckParse loops
theorem ckbm_u5_refill : BlockMatches CommitGolf.Artifact.checkCode 679 checkBlk_103_107 :=
  check_block_matches 679 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_u5_ext : BlockMatches CommitGolf.Artifact.checkCode 684 checkBlk_108_113 :=
  check_block_matches 684 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_u3_refill : BlockMatches CommitGolf.Artifact.checkCode 699 checkBlk_103_107 :=
  check_block_matches 699 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_u3_ext : BlockMatches CommitGolf.Artifact.checkCode 704 cd1Blk_641 :=
  check_block_matches 704 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_low28_pre : BlockMatches CommitGolf.Artifact.checkCode 720 checkBlk_123_126 :=
  check_block_matches 720 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_low28_b : BlockMatches CommitGolf.Artifact.checkCode 724 checkBlk_127_131 :=
  check_block_matches 724 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_low28_post : BlockMatches CommitGolf.Artifact.checkCode 730 checkBlk_133_139 :=
  check_block_matches 730 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_t21_rd : BlockMatches CommitGolf.Artifact.checkCode 747 cd1RdBlk10 :=
  check_block_matches 747 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_t21_dig : BlockMatches CommitGolf.Artifact.checkCode 757 cd1DigitBlk :=
  check_block_matches 757 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_t21_tail_body : BlockMatches CommitGolf.Artifact.checkCode 777 cd1TailBody :=
  check_block_matches 777 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_t67_rd8i : BlockMatches CommitGolf.Artifact.checkCode 793 cd1Blk_683i :=
  check_block_matches 793 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_t67_rd8 : BlockMatches CommitGolf.Artifact.checkCode 796 cd1RdBlk10 :=
  check_block_matches 796 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_t67_rd3i : BlockMatches CommitGolf.Artifact.checkCode 803 cd1Blk_693i :=
  check_block_matches 803 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_t67_rd3 : BlockMatches CommitGolf.Artifact.checkCode 806 cd1RdBlk11 :=
  check_block_matches 806 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_t67_d5 : BlockMatches CommitGolf.Artifact.checkCode 836 cd1DigitBlk :=
  check_block_matches 836 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_t67_d10i : BlockMatches CommitGolf.Artifact.checkCode 847 cd1Blk_736a :=
  check_block_matches 847 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_t67_d10 : BlockMatches CommitGolf.Artifact.checkCode 849 cd1DigitBlk :=
  check_block_matches 849 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_t67_tail_body : BlockMatches CommitGolf.Artifact.checkCode 871 cd1TailBody :=
  check_block_matches 871 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_t47_rd : BlockMatches CommitGolf.Artifact.checkCode 889 cd1RdBlk10 :=
  check_block_matches 889 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_t47_dig : BlockMatches CommitGolf.Artifact.checkCode 900 cd1DigitBlk :=
  check_block_matches 900 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ckbm_t47_tail_body : BlockMatches CommitGolf.Artifact.checkCode 921 cd1TailBody :=
  check_block_matches 921 _ (by decide) (fun i => by fin_cases i <;> rfl)

end CheckDecode
end CommitGolfCandidate
