import CommitGolfCandidate.LeafSubroutineProof

/-! Decoded linear blocks and control instructions for `check` (`0..358`).
Shared subroutines (`359..587`) are decoded in `SubroutineProofs` (`check_has_core_subroutines`)
and `LeafSubroutineProof` (`check_has_leaf_subroutine`). -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64

private theorem check_block_matches (base : Nat) (blk : List Instr)
    (h : base + blk.length ≤ 588)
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

def checkBlk_61_79 : List Instr := [
  .ADDI .x10 .x29 0x00a#12,
  .ADDI .x6 .x0 0x00b#12,
  .DIVU .x30 .x10 .x6,
  .ADDI .x6 .x0 0x00f#12,
  .MUL .x10 .x27 .x6,
  .ADDI .x6 .x0 0x01c#12,
  .MUL .x7 .x29 .x6,
  .ADD .x10 .x10 .x7,
  .ADDI .x6 .x0 0x005#12,
  .MUL .x7 .x30 .x6,
  .ADD .x10 .x10 .x7,
  .ADD .x11 .x29 .x30,
  .MUL .x11 .x11 .x6,
  .ADDI .x11 .x11 0x007#12,
  .SRLI .x11 .x11 0x03#6,
  .ADD .x10 .x10 .x11,
  .ADDI .x6 .x0 0x01f#12,
  .MUL .x7 .x31 .x6,
  .ADD .x10 .x10 .x7
]

def checkBlk_81_99 : List Instr := [
  .ADDI .x6 .x0 0x00f#12,
  .MUL .x6 .x27 .x6,
  .ADD .x9 .x25 .x6,
  .ADDI .x6 .x0 0x01c#12,
  .MUL .x6 .x29 .x6,
  .ADD .x21 .x9 .x6,
  .ADDI .x6 .x0 0x005#12,
  .MUL .x6 .x30 .x6,
  .ADD .x22 .x21 .x6,
  .ADDI .x23 .x0 0x002#12,
  .SLLI .x23 .x23 0x0b#6,
  .ADDI .x23 .x23 0x180#12,
  .SLLI .x23 .x23 0x0b#6,
  .SLLI .x23 .x23 0x0b#6,
  .ADD .x12 .x29 .x30,
  .ADDI .x10 .x0 0x000#12,
  .ADDI .x11 .x0 0x000#12,
  .ADDI .x20 .x0 0x000#12,
  .ADDI .x13 .x0 0x005#12
]

def checkBlk_102_106 : List Instr := [
  .LBU .x6 .x22 0x000#12,
  .ADDI .x22 .x22 0x001#12,
  .SLL .x6 .x6 .x11,
  .OR .x10 .x10 .x6,
  .ADDI .x11 .x11 0x008#12
]

def checkBlk_107_112 : List Instr := [
  .ANDI .x6 .x10 0x01f#12,
  .ADD .x7 .x23 .x20,
  .SB .x7 .x6 0x000#12,
  .SRLI .x10 .x10 0x05#6,
  .ADDI .x11 .x11 0xffb#12,
  .ADDI .x20 .x20 0x001#12
]

def checkBlk_115_120 : List Instr := [
  .ADDI .x28 .x0 0x002#12,
  .SLLI .x28 .x28 0x0b#6,
  .ADDI .x28 .x28 0x100#12,
  .SLLI .x28 .x28 0x0b#6,
  .SLLI .x28 .x28 0x0b#6,
  .ADDI .x20 .x0 0x000#12
]

def checkBlk_122_125 : List Instr := [
  .SLLI .x6 .x20 0x05#6,
  .ADD .x10 .x28 .x6,
  .ADDI .x11 .x0 0x000#12,
  .ADDI .x12 .x0 0x01c#12
]

def checkBlk_126_130 : List Instr := [
  .LBU .x6 .x9 0x000#12,
  .SB .x10 .x6 0x000#12,
  .ADDI .x9 .x9 0x001#12,
  .ADDI .x10 .x10 0x001#12,
  .ADDI .x11 .x11 0x001#12
]

def checkBlk_132_138 : List Instr := [
  .ADD .x7 .x23 .x20,
  .LBU .x6 .x7 0x000#12,
  .SB .x10 .x6 0x000#12,
  .SB .x10 .x0 0x001#12,
  .SB .x10 .x0 0x002#12,
  .SB .x10 .x0 0x003#12,
  .ADDI .x20 .x20 0x001#12
]

def checkBlk_140_141 : List Instr := [
  .ADDI .x9 .x0 0x011#12,
  .ADDI .x20 .x0 0x000#12
]

def checkBlk_143_165 : List Instr := [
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
  .LBU .x6 .x21 0x004#12,
  .SLLI .x6 .x6 0x20#6,
  .OR .x10 .x10 .x6,
  .ADDI .x21 .x21 0x005#12,
  .ADD .x7 .x29 .x20,
  .ADD .x7 .x23 .x7,
  .LBU .x6 .x7 0x000#12,
  .SLLI .x6 .x6 0x28#6,
  .OR .x10 .x10 .x6,
  .ADDI .x6 .x0 0x00b#12,
  .MUL .x11 .x20 .x6,
  .ADDI .x12 .x0 0x000#12,
  .ADDI .x13 .x0 0x00b#12
]

def checkBlk_169_177 : List Instr := [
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

def checkBlk_182_187 : List Instr := [
  .ADDI .x30 .x0 0x002#12,
  .SLLI .x30 .x30 0x0b#6,
  .ADDI .x30 .x30 0x1c0#12,
  .SLLI .x30 .x30 0x0b#6,
  .SLLI .x30 .x30 0x0b#6,
  .ADDI .x20 .x0 0x000#12
]

def checkBlk_189_192 : List Instr := [
  .SLLI .x6 .x20 0x05#6,
  .ADD .x10 .x30 .x6,
  .ADDI .x11 .x0 0x000#12,
  .ADDI .x12 .x0 0x01f#12
]

def checkBlk_193_197 : List Instr := [
  .LBU .x6 .x22 0x000#12,
  .SB .x10 .x6 0x000#12,
  .ADDI .x22 .x22 0x001#12,
  .ADDI .x10 .x10 0x001#12,
  .ADDI .x11 .x11 0x001#12
]

def checkBlk_199_200 : List Instr := [
  .SB .x10 .x0 0x000#12,
  .ADDI .x20 .x20 0x001#12
]

def checkBlk_202_214 : List Instr := [
  .ADDI .x21 .x0 0x002#12,
  .SLLI .x21 .x21 0x0b#6,
  .SLLI .x21 .x21 0x0b#6,
  .SLLI .x21 .x21 0x0b#6,
  .ADDI .x22 .x0 0x011#12,
  .ADDI .x23 .x0 0x002#12,
  .SLLI .x23 .x23 0x0b#6,
  .ADDI .x23 .x23 0x040#12,
  .SLLI .x23 .x23 0x0b#6,
  .SLLI .x23 .x23 0x0b#6,
  .ADDI .x8 .x18 0x000#12,
  .ADDI .x9 .x25 0x000#12,
  .ADDI .x20 .x0 0x000#12
]

def checkBlk_216_223 : List Instr := [
  .SLLI .x6 .x20 0x03#6,
  .ADD .x7 .x24 .x6,
  .LD .x17 .x7 0x000#12,
  .ADD .x7 .x19 .x6,
  .SD .x7 .x17 0x000#12,
  .ADDI .x15 .x0 0x000#12,
  .ADDI .x10 .x0 0x000#12,
  .ADDI .x11 .x0 0x008#12
]

def checkBlk_224_229 : List Instr := [
  .LBU .x6 .x9 0x000#12,
  .SLLI .x7 .x10 0x03#6,
  .SLL .x6 .x6 .x7,
  .OR .x15 .x15 .x6,
  .ADDI .x9 .x9 0x001#12,
  .ADDI .x10 .x10 0x001#12
]

def checkBlk_231_233 : List Instr := [
  .ADDI .x16 .x0 0x000#12,
  .ADDI .x10 .x0 0x000#12,
  .ADDI .x11 .x0 0x007#12
]

def checkBlk_234_239 : List Instr := [
  .LBU .x6 .x9 0x000#12,
  .SLLI .x7 .x10 0x03#6,
  .SLL .x6 .x6 .x7,
  .OR .x16 .x16 .x6,
  .ADDI .x9 .x9 0x001#12,
  .ADDI .x10 .x10 0x001#12
]

def checkBlk_242_253 : List Instr := [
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

def checkBlk_255_265 : List Instr := [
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

def checkBlk_268_269 : List Instr := [
  .ADDI .x8 .x0 0x000#12,
  .ADDI .x9 .x0 0x000#12
]

def checkBlk_271_277 : List Instr := [
  .SLLI .x6 .x8 0x03#6,
  .ADD .x6 .x19 .x6,
  .LD .x12 .x6 0x000#12,
  .SRLI .x18 .x12 0x01#6,
  .SLLI .x7 .x8 0x05#6,
  .ADD .x7 .x23 .x7,
  .ANDI .x10 .x12 0x001#12
]

def checkBlk_281_282 : List Instr := [
  .LD .x11 .x6 0x008#12,
  .ADDI .x13 .x12 0x001#12
]

def checkBlk_284_286 : List Instr := [
  .ADDI .x15 .x7 0x000#12,
  .ADDI .x16 .x7 0x020#12,
  .ADDI .x8 .x8 0x002#12
]

def checkBlk_290_291 : List Instr := [
  .ADDI .x11 .x24 0x000#12,
  .ADDI .x24 .x24 0x020#12
]

def checkBlk_293_294 : List Instr := [
  .ADDI .x11 .x25 0x000#12,
  .ADDI .x25 .x25 0x020#12
]

def checkBlk_297_299 : List Instr := [
  .ADDI .x15 .x7 0x000#12,
  .ADDI .x16 .x11 0x000#12,
  .ADDI .x8 .x8 0x001#12
]

def checkBlk_301_303 : List Instr := [
  .ADDI .x15 .x11 0x000#12,
  .ADDI .x16 .x7 0x000#12,
  .ADDI .x8 .x8 0x001#12
]

def checkBlk_304_305 : List Instr := [
  .ADDI .x10 .x20 0x001#12,
  .ADDI .x11 .x0 0x011#12
]

def checkBlk_309_311 : List Instr := [
  .ADDI .x14 .x20 0x001#12,
  .SLLI .x14 .x14 0x02#6,
  .ADDI .x14 .x14 0x020#12
]

def checkBlk_316_317 : List Instr := [
  .ADDI .x10 .x20 0x001#12,
  .ADDI .x11 .x0 0x018#12
]

def checkBlk_319_322 : List Instr := [
  .LD .x6 .x21 0x018#12,
  .SLLI .x6 .x6 0x08#6,
  .SRLI .x6 .x6 0x08#6,
  .SD .x21 .x6 0x018#12
]

def checkBlk_323_336 : List Instr := [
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

def checkBlk_338_339 : List Instr := [
  .ADDI .x27 .x9 0x000#12,
  .ADDI .x20 .x20 0x001#12
]

def checkBlk_341_342 : List Instr := [
  .LD .x6 .x23 0x000#12,
  .LD .x7 .x26 0x000#12
]

def checkBlk_344_345 : List Instr := [
  .LD .x6 .x23 0x008#12,
  .LD .x7 .x26 0x008#12
]

def checkBlk_347_348 : List Instr := [
  .LD .x6 .x23 0x010#12,
  .LD .x7 .x26 0x010#12
]

def checkBlk_350_351 : List Instr := [
  .LD .x6 .x23 0x018#12,
  .LD .x7 .x26 0x018#12
]

def checkBlk_353_354 : List Instr := [
  .ADDI .x5 .x0 0x001#12,
  .ADDI .x10 .x0 0x000#12
]

def checkBlk_356_357 : List Instr := [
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
theorem cbm_61_79 : BlockMatches CommitGolf.Artifact.checkCode 61 checkBlk_61_79 :=
  check_block_matches 61 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_81_99 : BlockMatches CommitGolf.Artifact.checkCode 81 checkBlk_81_99 :=
  check_block_matches 81 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_102_106 : BlockMatches CommitGolf.Artifact.checkCode 102 checkBlk_102_106 :=
  check_block_matches 102 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_107_112 : BlockMatches CommitGolf.Artifact.checkCode 107 checkBlk_107_112 :=
  check_block_matches 107 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_115_120 : BlockMatches CommitGolf.Artifact.checkCode 115 checkBlk_115_120 :=
  check_block_matches 115 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_122_125 : BlockMatches CommitGolf.Artifact.checkCode 122 checkBlk_122_125 :=
  check_block_matches 122 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_126_130 : BlockMatches CommitGolf.Artifact.checkCode 126 checkBlk_126_130 :=
  check_block_matches 126 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_132_138 : BlockMatches CommitGolf.Artifact.checkCode 132 checkBlk_132_138 :=
  check_block_matches 132 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_140_141 : BlockMatches CommitGolf.Artifact.checkCode 140 checkBlk_140_141 :=
  check_block_matches 140 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_143_165 : BlockMatches CommitGolf.Artifact.checkCode 143 checkBlk_143_165 :=
  check_block_matches 143 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_169_177 : BlockMatches CommitGolf.Artifact.checkCode 169 checkBlk_169_177 :=
  check_block_matches 169 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_182_187 : BlockMatches CommitGolf.Artifact.checkCode 182 checkBlk_182_187 :=
  check_block_matches 182 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_189_192 : BlockMatches CommitGolf.Artifact.checkCode 189 checkBlk_189_192 :=
  check_block_matches 189 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_193_197 : BlockMatches CommitGolf.Artifact.checkCode 193 checkBlk_193_197 :=
  check_block_matches 193 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_199_200 : BlockMatches CommitGolf.Artifact.checkCode 199 checkBlk_199_200 :=
  check_block_matches 199 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_202_214 : BlockMatches CommitGolf.Artifact.checkCode 202 checkBlk_202_214 :=
  check_block_matches 202 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_216_223 : BlockMatches CommitGolf.Artifact.checkCode 216 checkBlk_216_223 :=
  check_block_matches 216 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_224_229 : BlockMatches CommitGolf.Artifact.checkCode 224 checkBlk_224_229 :=
  check_block_matches 224 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_231_233 : BlockMatches CommitGolf.Artifact.checkCode 231 checkBlk_231_233 :=
  check_block_matches 231 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_234_239 : BlockMatches CommitGolf.Artifact.checkCode 234 checkBlk_234_239 :=
  check_block_matches 234 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_242_253 : BlockMatches CommitGolf.Artifact.checkCode 242 checkBlk_242_253 :=
  check_block_matches 242 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_255_265 : BlockMatches CommitGolf.Artifact.checkCode 255 checkBlk_255_265 :=
  check_block_matches 255 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_268_269 : BlockMatches CommitGolf.Artifact.checkCode 268 checkBlk_268_269 :=
  check_block_matches 268 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_271_277 : BlockMatches CommitGolf.Artifact.checkCode 271 checkBlk_271_277 :=
  check_block_matches 271 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_281_282 : BlockMatches CommitGolf.Artifact.checkCode 281 checkBlk_281_282 :=
  check_block_matches 281 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_284_286 : BlockMatches CommitGolf.Artifact.checkCode 284 checkBlk_284_286 :=
  check_block_matches 284 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_290_291 : BlockMatches CommitGolf.Artifact.checkCode 290 checkBlk_290_291 :=
  check_block_matches 290 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_293_294 : BlockMatches CommitGolf.Artifact.checkCode 293 checkBlk_293_294 :=
  check_block_matches 293 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_297_299 : BlockMatches CommitGolf.Artifact.checkCode 297 checkBlk_297_299 :=
  check_block_matches 297 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_301_303 : BlockMatches CommitGolf.Artifact.checkCode 301 checkBlk_301_303 :=
  check_block_matches 301 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_304_305 : BlockMatches CommitGolf.Artifact.checkCode 304 checkBlk_304_305 :=
  check_block_matches 304 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_309_311 : BlockMatches CommitGolf.Artifact.checkCode 309 checkBlk_309_311 :=
  check_block_matches 309 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_316_317 : BlockMatches CommitGolf.Artifact.checkCode 316 checkBlk_316_317 :=
  check_block_matches 316 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_319_322 : BlockMatches CommitGolf.Artifact.checkCode 319 checkBlk_319_322 :=
  check_block_matches 319 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_323_336 : BlockMatches CommitGolf.Artifact.checkCode 323 checkBlk_323_336 :=
  check_block_matches 323 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_338_339 : BlockMatches CommitGolf.Artifact.checkCode 338 checkBlk_338_339 :=
  check_block_matches 338 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_341_342 : BlockMatches CommitGolf.Artifact.checkCode 341 checkBlk_341_342 :=
  check_block_matches 341 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_344_345 : BlockMatches CommitGolf.Artifact.checkCode 344 checkBlk_344_345 :=
  check_block_matches 344 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_347_348 : BlockMatches CommitGolf.Artifact.checkCode 347 checkBlk_347_348 :=
  check_block_matches 347 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_350_351 : BlockMatches CommitGolf.Artifact.checkCode 350 checkBlk_350_351 :=
  check_block_matches 350 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_353_354 : BlockMatches CommitGolf.Artifact.checkCode 353 checkBlk_353_354 :=
  check_block_matches 353 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem cbm_356_357 : BlockMatches CommitGolf.Artifact.checkCode 356 checkBlk_356_357 :=
  check_block_matches 356 _ (by decide) (fun i => by fin_cases i <;> rfl)

theorem cdm_6 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨6, by decide⟩) = some (.base (.BNE .x27 .x0 0x0014#13)) := rfl
theorem cdm_7 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨7, by decide⟩) = some (.base (.BNE .x23 .x0 0x0574#13)) := rfl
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
theorem cdm_80 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨80, by decide⟩) = some (.base (.BNE .x10 .x23 0x0450#13)) := rfl
theorem cdm_100 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨100, by decide⟩) = some (.base (.BGEU .x20 .x12 0x0038#13)) := rfl
theorem cdm_101 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨101, by decide⟩) = some (.base (.BGEU .x11 .x13 0x0018#13)) := rfl
theorem cdm_113 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨113, by decide⟩) = some (.base (.JAL .x0 0x1fffcc#21)) := rfl
theorem cdm_114 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨114, by decide⟩) = some (.base (.BNE .x10 .x0 0x03c8#13)) := rfl
theorem cdm_121 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨121, by decide⟩) = some (.base (.BGEU .x20 .x29 0x004c#13)) := rfl
theorem cdm_131 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨131, by decide⟩) = some (.base (.BLTU .x11 .x12 0x1fec#13)) := rfl
theorem cdm_139 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨139, by decide⟩) = some (.base (.JAL .x0 0x1fffb8#21)) := rfl
theorem cdm_142 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨142, by decide⟩) = some (.base (.BGEU .x20 .x30 0x00a0#13)) := rfl
theorem cdm_166 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨166, by decide⟩) = some (.base (.BGEU .x12 .x13 0x0034#13)) := rfl
theorem cdm_167 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨167, by decide⟩) = some (.base (.ADD .x14 .x11 .x12)) := rfl
theorem cdm_168 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨168, by decide⟩) = some (.base (.BGEU .x14 .x29 0x002c#13)) := rfl
theorem cdm_178 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨178, by decide⟩) = some (.base (.JAL .x0 0x1fffd0#21)) := rfl
theorem cdm_179 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨179, by decide⟩) = some (.base (.BNE .x10 .x0 0x02c4#13)) := rfl
theorem cdm_180 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨180, by decide⟩) = some (.base (.ADDI .x20 .x20 0x001#12)) := rfl
theorem cdm_181 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨181, by decide⟩) = some (.base (.JAL .x0 0x1fff64#21)) := rfl
theorem cdm_188 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨188, by decide⟩) = some (.base (.BGEU .x20 .x31 0x0038#13)) := rfl
theorem cdm_198 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨198, by decide⟩) = some (.base (.BLTU .x11 .x12 0x1fec#13)) := rfl
theorem cdm_201 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨201, by decide⟩) = some (.base (.JAL .x0 0x1fffcc#21)) := rfl
theorem cdm_215 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨215, by decide⟩) = some (.base (.BGEU .x20 .x27 0x00a0#13)) := rfl
theorem cdm_230 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨230, by decide⟩) = some (.base (.BLTU .x10 .x11 0x1fe8#13)) := rfl
theorem cdm_240 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨240, by decide⟩) = some (.base (.BLTU .x10 .x11 0x1fe8#13)) := rfl
theorem cdm_241 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨241, by decide⟩) = some (.base (.JAL .x1 0x0001d8#21)) := rfl
theorem cdm_254 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨254, by decide⟩) = some (.base (.JAL .x0 0x1fff64#21)) := rfl
theorem cdm_266 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨266, by decide⟩) = some (.base (.ADDI .x6 .x0 0x018#12)) := rfl
theorem cdm_267 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨267, by decide⟩) = some (.base (.BGEU .x20 .x6 0x0128#13)) := rfl
theorem cdm_270 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨270, by decide⟩) = some (.base (.BGEU .x8 .x27 0x0110#13)) := rfl
theorem cdm_278 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨278, by decide⟩) = some (.base (.BNE .x10 .x0 0x0028#13)) := rfl
theorem cdm_279 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨279, by decide⟩) = some (.base (.ADDI .x10 .x8 0x001#12)) := rfl
theorem cdm_280 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨280, by decide⟩) = some (.base (.BGEU .x10 .x27 0x0020#13)) := rfl
theorem cdm_283 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨283, by decide⟩) = some (.base (.BNE .x11 .x13 0x0014#13)) := rfl
theorem cdm_287 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨287, by decide⟩) = some (.base (.JAL .x0 0x000044#21)) := rfl
theorem cdm_288 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨288, by decide⟩) = some (.base (.ADDI .x10 .x0 0x011#12)) := rfl
theorem cdm_289 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨289, by decide⟩) = some (.base (.BGEU .x20 .x10 0x0010#13)) := rfl
theorem cdm_292 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨292, by decide⟩) = some (.base (.JAL .x0 0x00000c#21)) := rfl
theorem cdm_295 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨295, by decide⟩) = some (.base (.ANDI .x10 .x12 0x001#12)) := rfl
theorem cdm_296 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨296, by decide⟩) = some (.base (.BNE .x10 .x0 0x0014#13)) := rfl
theorem cdm_300 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨300, by decide⟩) = some (.base (.JAL .x0 0x000010#21)) := rfl
theorem cdm_306 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨306, by decide⟩) = some (.base (.BGEU .x10 .x11 0x0020#13)) := rfl
theorem cdm_307 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨307, by decide⟩) = some (.base (.ADDI .x14 .x20 0x010#12)) := rfl
theorem cdm_308 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨308, by decide⟩) = some (.base (.JAL .x1 0x0003cc#21)) := rfl
theorem cdm_312 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨312, by decide⟩) = some (.base (.JAL .x1 0x00035c#21)) := rfl
theorem cdm_313 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨313, by decide⟩) = some (.base (.JAL .x0 0x000028#21)) := rfl
theorem cdm_314 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨314, by decide⟩) = some (.base (.ADDI .x14 .x20 0x060#12)) := rfl
theorem cdm_315 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨315, by decide⟩) = some (.base (.JAL .x1 0x0003b0#21)) := rfl
theorem cdm_318 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨318, by decide⟩) = some (.base (.BGEU .x10 .x11 0x0014#13)) := rfl
theorem cdm_337 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨337, by decide⟩) = some (.base (.JAL .x0 0x1ffef4#21)) := rfl
theorem cdm_340 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨340, by decide⟩) = some (.base (.JAL .x0 0x1ffed8#21)) := rfl
theorem cdm_343 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨343, by decide⟩) = some (.base (.BNE .x6 .x7 0x0034#13)) := rfl
theorem cdm_346 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨346, by decide⟩) = some (.base (.BNE .x6 .x7 0x0028#13)) := rfl
theorem cdm_349 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨349, by decide⟩) = some (.base (.BNE .x6 .x7 0x001c#13)) := rfl
theorem cdm_352 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨352, by decide⟩) = some (.base (.BNE .x6 .x7 0x0010#13)) := rfl
theorem cdm_355 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨355, by decide⟩) = some (.base (.ECALL)) := rfl
theorem cdm_358 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨358, by decide⟩) = some (.base (.ECALL)) := rfl

end CheckDecode

end CommitGolfCandidate
