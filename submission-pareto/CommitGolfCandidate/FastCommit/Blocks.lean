import CommitGolfCandidate.FastCommit.Seg

/-! Instruction blocks and exact decoding theorems for the 298-word Design Beta-Clean commit image. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64

theorem fc_block_matches (base : Nat) (blk : List Instr)
    (h : base + blk.length ≤ 298)
    (hall : ∀ i : Fin blk.length,
      decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨base + i.val, by omega⟩) =
        some (.base blk[i.val])) :
    BlockMatches CommitGolf.Artifact.commitCode base blk :=
  ⟨h, hall⟩

def fcB_pro0 : List Instr :=
  [.ADDI .x8 .x10 0x0#12,
   .ADDI .x18 .x0 0x500#12,
   .SLLI .x18 .x18 0xb#6,
   .ADDI .x18 .x18 0x2#12,
   .SLLI .x18 .x18 0xb#6,
   .ADDI .x18 .x18 0x20#12,
   .ADDI .x5 .x0 0x2#12,
   .ADDI .x10 .x18 0x0#12,
   .ADDI .x11 .x0 0x1#12,
   .SLLI .x11 .x11 0x1c#6]

set_option exponentiation.threshold 2048 in
theorem fc_bm_pro0 : BlockMatches CommitGolf.Artifact.commitCode 0 fcB_pro0 :=
  fc_block_matches 0 fcB_pro0 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_setup1 : List Instr :=
  [.ADDI .x5 .x0 0x0#12,
   .ADDI .x8 .x0 0x1#12,
   .SLLI .x8 .x8 0xc#6,
   .ADDI .x18 .x0 0x500#12,
   .SLLI .x18 .x18 0xb#6,
   .ADDI .x18 .x18 0x2#12,
   .SLLI .x18 .x18 0xb#6,
   .ADDI .x18 .x18 0x20#12,
   .ADDI .x23 .x0 0x480#12,
   .SLLI .x23 .x23 0xb#6,
   .ADDI .x23 .x23 0x2#12,
   .SLLI .x23 .x23 0xb#6,
   .ADDI .x23 .x23 0x20#12,
   .ADDI .x21 .x0 0x1#12,
   .SLLI .x21 .x21 0x22#6,
   .ADDI .x22 .x0 0x15#12,
   .SLLI .x22 .x22 0x23#6]

set_option exponentiation.threshold 2048 in
theorem fc_bm_setup1 : BlockMatches CommitGolf.Artifact.commitCode 11 fcB_setup1 :=
  fc_block_matches 11 fcB_setup1 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_setup2 : List Instr :=
  [.ADDI .x19 .x0 0xfff#12,
   .SRLI .x19 .x19 0xb#6,
   .ADDI .x20 .x0 0x0#12,
   .ADDI .x24 .x0 0x1#12,
   .SLLI .x24 .x24 0x20#6,
   .ADD .x24 .x24 .x8,
   .ADDI .x1 .x0 0x1#12,
   .ADDI .x2 .x0 0xc8#12,
   .ADDI .x3 .x0 0x40#12,
   .ADDI .x14 .x0 0x20#12,
   .ADDI .x15 .x0 0x21#12,
   .ADDI .x16 .x0 0x22#12,
   .ADDI .x17 .x0 0x23#12,
   .ADDI .x25 .x0 0x24#12,
   .ADDI .x26 .x0 0x25#12,
   .ADDI .x27 .x0 0x26#12,
   .ADDI .x28 .x0 0x27#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_setup2 : BlockMatches CommitGolf.Artifact.commitCode 28 fcB_setup2 :=
  fc_block_matches 28 fcB_setup2 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_leaf_p1 : List Instr :=
  [.SD .x8 .x0 0xfb8#12,
   .SD .x8 .x0 0xfc0#12,
   .SD .x8 .x0 0xfc8#12,
   .SD .x8 .x0 0xfd0#12,
   .SD .x8 .x0 0xfd8#12,
   .SD .x8 .x0 0xfe0#12,
   .SD .x8 .x0 0xfe8#12,
   .SD .x8 .x0 0xff0#12,
   .SD .x8 .x1 0xff8#12,
   .ADDI .x10 .x8 0xfb8#12,
   .ADDI .x12 .x8 0xfb8#12,
   .ADDI .x11 .x2 0x0#12,
   .ADDI .x13 .x1 0x0#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_leaf_p1 : BlockMatches CommitGolf.Artifact.commitCode 45 fcB_leaf_p1 :=
  fc_block_matches 45 fcB_leaf_p1 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_leaf_cp : List Instr :=
  [.LD .x6 .x8 0xfb8#12,
   .SD .x8 .x6 0x38#12,
   .LD .x6 .x8 0xfc0#12,
   .SD .x8 .x6 0x40#12,
   .LD .x6 .x8 0xfc8#12,
   .SD .x8 .x6 0x48#12,
   .LD .x6 .x8 0xfd0#12,
   .SD .x8 .x6 0x50#12,
   .LD .x6 .x8 0xfd8#12,
   .SD .x8 .x6 0x58#12,
   .LD .x6 .x8 0xfe0#12,
   .SD .x8 .x6 0x60#12,
   .LD .x6 .x8 0xfe8#12,
   .SD .x8 .x6 0x68#12,
   .LD .x6 .x8 0xff0#12,
   .SD .x8 .x6 0x70#12,
   .LD .x6 .x8 0xff8#12,
   .SD .x8 .x6 0x78#12,
   .ADDI .x10 .x8 0x38#12,
   .ADDI .x12 .x8 0x38#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_leaf_cp : BlockMatches CommitGolf.Artifact.commitCode 59 fcB_leaf_cp :=
  fc_block_matches 59 fcB_leaf_cp (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_leaf_c0 : List Instr :=
  [.LD .x6 .x18 0x0#12,
   .LD .x7 .x18 0x8#12,
   .AND .x7 .x7 .x19,
   .SD .x8 .x6 0x58#12,
   .SD .x8 .x7 0x60#12,
   .SD .x8 .x20 0x68#12,
   .SD .x8 .x0 0x70#12,
   .ADDI .x11 .x3 0x0#12,
   .ADDI .x13 .x0 0x0#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_leaf_c0 : BlockMatches CommitGolf.Artifact.commitCode 80 fcB_leaf_c0 :=
  fc_block_matches 80 fcB_leaf_c0 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_leaf_h0 : List Instr :=
  [.SD .x8 .x0 0x58#12,
   .SD .x8 .x0 0x60#12,
   .SD .x8 .x0 0x68#12,
   .SB .x8 .x14 0x77#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_leaf_h0 : BlockMatches CommitGolf.Artifact.commitCode 90 fcB_leaf_h0 :=
  fc_block_matches 90 fcB_leaf_h0 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_leaf_h1 : List Instr :=
  [.SB .x8 .x15 0x77#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_leaf_h1 : BlockMatches CommitGolf.Artifact.commitCode 95 fcB_leaf_h1 :=
  fc_block_matches 95 fcB_leaf_h1 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_leaf_h2 : List Instr :=
  [.SB .x8 .x16 0x77#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_leaf_h2 : BlockMatches CommitGolf.Artifact.commitCode 97 fcB_leaf_h2 :=
  fc_block_matches 97 fcB_leaf_h2 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_leaf_h3 : List Instr :=
  [.SB .x8 .x17 0x77#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_leaf_h3 : BlockMatches CommitGolf.Artifact.commitCode 99 fcB_leaf_h3 :=
  fc_block_matches 99 fcB_leaf_h3 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_leaf_h4 : List Instr :=
  [.SB .x8 .x25 0x77#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_leaf_h4 : BlockMatches CommitGolf.Artifact.commitCode 101 fcB_leaf_h4 :=
  fc_block_matches 101 fcB_leaf_h4 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_leaf_h5 : List Instr :=
  [.SB .x8 .x26 0x77#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_leaf_h5 : BlockMatches CommitGolf.Artifact.commitCode 103 fcB_leaf_h5 :=
  fc_block_matches 103 fcB_leaf_h5 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_leaf_h6 : List Instr :=
  [.SB .x8 .x27 0x77#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_leaf_h6 : BlockMatches CommitGolf.Artifact.commitCode 105 fcB_leaf_h6 :=
  fc_block_matches 105 fcB_leaf_h6 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_leaf_h7 : List Instr :=
  [.SB .x8 .x28 0x77#12,
   .ADDI .x12 .x23 0x0#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_leaf_h7 : BlockMatches CommitGolf.Artifact.commitCode 107 fcB_leaf_h7 :=
  fc_block_matches 107 fcB_leaf_h7 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_leaf_tail : List Instr :=
  [.LD .x6 .x23 0x18#12,
   .REMU .x6 .x6 .x22,
   .SD .x23 .x6 0x18#12,
   .ADDI .x8 .x8 0x100#12,
   .ADDI .x18 .x18 0x10#12,
   .ADDI .x23 .x23 0x20#12,
   .ADDI .x20 .x20 0x1#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_leaf_tail : BlockMatches CommitGolf.Artifact.commitCode 110 fcB_leaf_tail :=
  fc_block_matches 110 fcB_leaf_tail (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h5_init : List Instr :=
  [.ADDI .x9 .x0 0x400#12,
   .SLLI .x9 .x9 0xb#6,
   .ADDI .x9 .x9 0x2#12,
   .SLLI .x9 .x9 0xb#6,
   .ADDI .x9 .x9 0x20#12,
   .ADDI .x22 .x0 0x43#12,
   .SLLI .x22 .x22 0x23#6,
   .ADDI .x24 .x0 0x1#12,
   .ADDI .x25 .x0 0xc#12,
   .ADDI .x19 .x0 0x1#12,
   .SLLI .x19 .x19 0x17#6]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h5_init : BlockMatches CommitGolf.Artifact.commitCode 118 fcB_h5_init :=
  fc_block_matches 118 fcB_h5_init (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h5_lvl : List Instr :=
  [.SLLI .x6 .x19 0x6#6,
   .ADD .x8 .x9 .x6,
   .SLLI .x6 .x19 0x5#6,
   .ADD .x12 .x9 .x6,
   .ADDI .x27 .x8 0xfe0#12,
   .ADDI .x20 .x24 0xf#12,
   .SLLI .x14 .x24 0x3#6,
   .ADDI .x14 .x14 0x20#12,
   .ADDI .x15 .x14 0x1#12,
   .ADDI .x16 .x14 0x2#12,
   .ADDI .x17 .x14 0x3#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h5_lvl : BlockMatches CommitGolf.Artifact.commitCode 129 fcB_h5_lvl :=
  fc_block_matches 129 fcB_h5_lvl (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h5_pack : List Instr :=
  [.SB .x8 .x20 0x3f#12,
   .ADDI .x10 .x8 0x0#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h5_pack : BlockMatches CommitGolf.Artifact.commitCode 140 fcB_h5_pack :=
  fc_block_matches 140 fcB_h5_pack (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h5_post : List Instr :=
  [.SB .x8 .x0 0x3f#12,
   .ADDI .x10 .x12 0x0#12,
   .SB .x12 .x14 0x3f#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h5_post : BlockMatches CommitGolf.Artifact.commitCode 143 fcB_h5_post :=
  fc_block_matches 143 fcB_h5_post (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h5_h1 : List Instr :=
  [.SB .x12 .x15 0x3f#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h5_h1 : BlockMatches CommitGolf.Artifact.commitCode 147 fcB_h5_h1 :=
  fc_block_matches 147 fcB_h5_h1 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h5_h2 : List Instr :=
  [.SB .x12 .x16 0x3f#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h5_h2 : BlockMatches CommitGolf.Artifact.commitCode 149 fcB_h5_h2 :=
  fc_block_matches 149 fcB_h5_h2 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h5_h3 : List Instr :=
  [.SB .x12 .x17 0x3f#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h5_h3 : BlockMatches CommitGolf.Artifact.commitCode 151 fcB_h5_h3 :=
  fc_block_matches 151 fcB_h5_h3 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h5_red : List Instr :=
  [.LD .x6 .x12 0x18#12,
   .REMU .x6 .x6 .x22,
   .SD .x12 .x6 0x18#12,
   .ADDI .x12 .x12 0x20#12,
   .ADDI .x8 .x8 0x40#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h5_red : BlockMatches CommitGolf.Artifact.commitCode 153 fcB_h5_red :=
  fc_block_matches 153 fcB_h5_red (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h5_copy : List Instr :=
  [.LD .x6 .x21 0x0#12,
   .SD .x27 .x6 0x0#12,
   .LD .x6 .x21 0x8#12,
   .SD .x27 .x6 0x8#12,
   .LD .x6 .x21 0x10#12,
   .SD .x27 .x6 0x10#12,
   .LD .x6 .x21 0x18#12,
   .SD .x27 .x6 0x18#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h5_copy : BlockMatches CommitGolf.Artifact.commitCode 162 fcB_h5_copy :=
  fc_block_matches 162 fcB_h5_copy (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h5_step : List Instr :=
  [.ADDI .x24 .x24 0x1#12,
   .SRLI .x19 .x19 0x1#6]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h5_step : BlockMatches CommitGolf.Artifact.commitCode 170 fcB_h5_step :=
  fc_block_matches 170 fcB_h5_step (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h6_init : List Instr :=
  [.ADDI .x22 .x0 0x2f#12,
   .SLLI .x22 .x22 0x23#6,
   .ADDI .x25 .x0 0x11#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h6_init : BlockMatches CommitGolf.Artifact.commitCode 173 fcB_h6_init :=
  fc_block_matches 173 fcB_h6_init (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h6_lvl : List Instr :=
  [.SLLI .x6 .x19 0x6#6,
   .ADD .x8 .x9 .x6,
   .SLLI .x6 .x19 0x5#6,
   .ADD .x12 .x9 .x6,
   .ADDI .x27 .x8 0xfe0#12,
   .ADDI .x20 .x24 0xf#12,
   .SLLI .x14 .x24 0x3#6,
   .ADDI .x14 .x14 0x20#12,
   .ADDI .x15 .x14 0x1#12,
   .ADDI .x16 .x14 0x2#12,
   .ADDI .x17 .x14 0x3#12,
   .ADDI .x28 .x14 0x4#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h6_lvl : BlockMatches CommitGolf.Artifact.commitCode 176 fcB_h6_lvl :=
  fc_block_matches 176 fcB_h6_lvl (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h6_pack : List Instr :=
  [.SB .x8 .x20 0x3f#12,
   .ADDI .x10 .x8 0x0#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h6_pack : BlockMatches CommitGolf.Artifact.commitCode 188 fcB_h6_pack :=
  fc_block_matches 188 fcB_h6_pack (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h6_post : List Instr :=
  [.SB .x8 .x0 0x3f#12,
   .ADDI .x10 .x12 0x0#12,
   .SB .x12 .x14 0x3f#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h6_post : BlockMatches CommitGolf.Artifact.commitCode 191 fcB_h6_post :=
  fc_block_matches 191 fcB_h6_post (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h6_h1 : List Instr :=
  [.SB .x12 .x15 0x3f#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h6_h1 : BlockMatches CommitGolf.Artifact.commitCode 195 fcB_h6_h1 :=
  fc_block_matches 195 fcB_h6_h1 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h6_h2 : List Instr :=
  [.SB .x12 .x16 0x3f#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h6_h2 : BlockMatches CommitGolf.Artifact.commitCode 197 fcB_h6_h2 :=
  fc_block_matches 197 fcB_h6_h2 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h6_h3 : List Instr :=
  [.SB .x12 .x17 0x3f#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h6_h3 : BlockMatches CommitGolf.Artifact.commitCode 199 fcB_h6_h3 :=
  fc_block_matches 199 fcB_h6_h3 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h6_h4 : List Instr :=
  [.SB .x12 .x28 0x3f#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h6_h4 : BlockMatches CommitGolf.Artifact.commitCode 201 fcB_h6_h4 :=
  fc_block_matches 201 fcB_h6_h4 (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h6_red : List Instr :=
  [.LD .x6 .x12 0x18#12,
   .REMU .x6 .x6 .x22,
   .SD .x12 .x6 0x18#12,
   .ADDI .x12 .x12 0x20#12,
   .ADDI .x8 .x8 0x40#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h6_red : BlockMatches CommitGolf.Artifact.commitCode 203 fcB_h6_red :=
  fc_block_matches 203 fcB_h6_red (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h6_copy : List Instr :=
  [.LD .x6 .x21 0x0#12,
   .SD .x27 .x6 0x0#12,
   .LD .x6 .x21 0x8#12,
   .SD .x27 .x6 0x8#12,
   .LD .x6 .x21 0x10#12,
   .SD .x27 .x6 0x10#12,
   .LD .x6 .x21 0x18#12,
   .SD .x27 .x6 0x18#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h6_copy : BlockMatches CommitGolf.Artifact.commitCode 212 fcB_h6_copy :=
  fc_block_matches 212 fcB_h6_copy (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_h6_step : List Instr :=
  [.ADDI .x24 .x24 0x1#12,
   .SRLI .x19 .x19 0x1#6]

set_option exponentiation.threshold 2048 in
theorem fc_bm_h6_step : BlockMatches CommitGolf.Artifact.commitCode 220 fcB_h6_step :=
  fc_block_matches 220 fcB_h6_step (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_cap_init : List Instr :=
  [.ADDI .x11 .x0 0xc8#12,
   .ADDI .x13 .x0 0x1#12,
   .ADDI .x10 .x21 0x0#12,
   .ADDI .x12 .x21 0x0#12,
   .ADDI .x19 .x0 0x40#12,
   .ADDI .x20 .x0 0x10#12,
   .ADDI .x25 .x0 0x13#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_cap_init : BlockMatches CommitGolf.Artifact.commitCode 223 fcB_cap_init :=
  fc_block_matches 223 fcB_cap_init (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_cap_lvl : List Instr :=
  [.SLLI .x6 .x19 0x7#6,
   .ADD .x8 .x9 .x6,
   .SLLI .x6 .x19 0x5#6,
   .ADD .x14 .x9 .x6,
   .ADD .x27 .x14 .x6]

set_option exponentiation.threshold 2048 in
theorem fc_bm_cap_lvl : BlockMatches CommitGolf.Artifact.commitCode 230 fcB_cap_lvl :=
  fc_block_matches 230 fcB_cap_lvl (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_cap_zero : List Instr :=
  [.SD .x21 .x0 0x0#12,
   .SD .x21 .x0 0x8#12,
   .SD .x21 .x0 0x10#12,
   .SD .x21 .x0 0x18#12,
   .SD .x21 .x0 0x20#12,
   .SD .x21 .x0 0x28#12,
   .SD .x21 .x0 0x30#12,
   .SD .x21 .x0 0x38#12,
   .SD .x21 .x20 0x40#12,
   .ADDI .x15 .x0 0x0#12,
   .ADDI .x16 .x0 0x80#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_cap_zero : BlockMatches CommitGolf.Artifact.commitCode 235 fcB_cap_zero :=
  fc_block_matches 235 fcB_cap_zero (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_cap_cp : List Instr :=
  [.ADD .x6 .x8 .x15,
   .LD .x7 .x6 0x0#12,
   .ADD .x6 .x21 .x15,
   .SD .x6 .x7 0x48#12,
   .ADDI .x15 .x15 0x8#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_cap_cp : BlockMatches CommitGolf.Artifact.commitCode 246 fcB_cap_cp :=
  fc_block_matches 246 fcB_cap_cp (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_cap_out : List Instr :=
  [.LD .x6 .x21 0x0#12,
   .SD .x14 .x6 0x0#12,
   .LD .x6 .x21 0x8#12,
   .SD .x14 .x6 0x8#12,
   .LD .x6 .x21 0x10#12,
   .SD .x14 .x6 0x10#12,
   .LD .x6 .x21 0x18#12,
   .SD .x14 .x6 0x18#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_cap_out : BlockMatches CommitGolf.Artifact.commitCode 253 fcB_cap_out :=
  fc_block_matches 253 fcB_cap_out (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_cap_adv : List Instr :=
  [.ADDI .x14 .x14 0x20#12,
   .ADDI .x8 .x8 0x80#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_cap_adv : BlockMatches CommitGolf.Artifact.commitCode 261 fcB_cap_adv :=
  fc_block_matches 261 fcB_cap_adv (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_cap_step : List Instr :=
  [.ADDI .x20 .x20 0x1#12,
   .SRLI .x19 .x19 0x2#6]

set_option exponentiation.threshold 2048 in
theorem fc_bm_cap_step : BlockMatches CommitGolf.Artifact.commitCode 264 fcB_cap_step :=
  fc_block_matches 264 fcB_cap_step (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_root_zero : List Instr :=
  [.ADDI .x8 .x9 0x80#12,
   .ADDI .x14 .x9 0xfe0#12,
   .SD .x21 .x0 0x0#12,
   .SD .x21 .x0 0x8#12,
   .SD .x21 .x0 0x10#12,
   .SD .x21 .x0 0x18#12,
   .SD .x21 .x0 0x20#12,
   .SD .x21 .x0 0x28#12,
   .SD .x21 .x0 0x30#12,
   .SD .x21 .x0 0x38#12,
   .SD .x21 .x20 0x40#12,
   .ADDI .x15 .x0 0x0#12,
   .ADDI .x16 .x0 0x80#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_root_zero : BlockMatches CommitGolf.Artifact.commitCode 267 fcB_root_zero :=
  fc_block_matches 267 fcB_root_zero (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_root_cp : List Instr :=
  [.ADD .x6 .x8 .x15,
   .LD .x7 .x6 0x0#12,
   .ADD .x6 .x21 .x15,
   .SD .x6 .x7 0x48#12,
   .ADDI .x15 .x15 0x8#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_root_cp : BlockMatches CommitGolf.Artifact.commitCode 280 fcB_root_cp :=
  fc_block_matches 280 fcB_root_cp (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_root_out : List Instr :=
  [.LD .x6 .x21 0x0#12,
   .SD .x14 .x6 0x0#12,
   .LD .x6 .x21 0x8#12,
   .SD .x14 .x6 0x8#12,
   .LD .x6 .x21 0x10#12,
   .SD .x14 .x6 0x10#12,
   .LD .x6 .x21 0x18#12,
   .SD .x14 .x6 0x18#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_root_out : BlockMatches CommitGolf.Artifact.commitCode 287 fcB_root_out :=
  fc_block_matches 287 fcB_root_out (by decide) (fun i => by fin_cases i <;> rfl)

def fcB_root_haltprep : List Instr :=
  [.ADDI .x5 .x0 0x1#12,
   .ADDI .x10 .x0 0x0#12]

set_option exponentiation.threshold 2048 in
theorem fc_bm_root_haltprep : BlockMatches CommitGolf.Artifact.commitCode 295 fcB_root_haltprep :=
  fc_block_matches 295 fcB_root_haltprep (by decide) (fun i => by fin_cases i <;> rfl)

set_option exponentiation.threshold 2048 in
theorem fc_dec_10 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨10, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_58 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨58, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_79 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨79, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_89 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨89, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_94 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨94, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_96 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨96, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_98 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨98, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_100 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨100, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_102 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨102, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_104 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨104, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_106 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨106, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_109 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨109, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_117 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨117, by decide⟩) = some (.base (.BNE .x8 .x24 0x1ee0#13)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_142 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨142, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_146 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨146, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_148 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨148, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_150 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨150, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_152 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨152, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_158 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨158, by decide⟩) = some (.base (.BLTU .x12 .x27 0x1fb8#13)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_159 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨159, by decide⟩) = some (.base (.BNE .x12 .x27 0xc#13)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_160 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨160, by decide⟩) = some (.base (.ADDI .x12 .x21 0x0#12)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_161 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨161, by decide⟩) = some (.base (.JAL .x0 0x1fffac#21)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_172 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨172, by decide⟩) = some (.base (.BLTU .x24 .x25 0x1f54#13)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_190 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨190, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_194 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨194, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_196 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨196, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_198 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨198, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_200 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨200, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_202 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨202, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_208 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨208, by decide⟩) = some (.base (.BLTU .x12 .x27 0x1fb0#13)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_209 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨209, by decide⟩) = some (.base (.BNE .x12 .x27 0xc#13)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_210 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨210, by decide⟩) = some (.base (.ADDI .x12 .x21 0x0#12)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_211 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨211, by decide⟩) = some (.base (.JAL .x0 0x1fffa4#21)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_222 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨222, by decide⟩) = some (.base (.BLTU .x24 .x25 0x1f48#13)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_251 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨251, by decide⟩) = some (.base (.BLTU .x15 .x16 0x1fec#13)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_252 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨252, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_263 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨263, by decide⟩) = some (.base (.BLTU .x14 .x27 0x1f90#13)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_266 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨266, by decide⟩) = some (.base (.BLTU .x20 .x25 0x1f70#13)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_285 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨285, by decide⟩) = some (.base (.BLTU .x15 .x16 0x1fec#13)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_286 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨286, by decide⟩) = some (.base (.ECALL)) := rfl

set_option exponentiation.threshold 2048 in
theorem fc_dec_297 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨297, by decide⟩) = some (.base (.ECALL)) := rfl

end CommitGolfCandidate
