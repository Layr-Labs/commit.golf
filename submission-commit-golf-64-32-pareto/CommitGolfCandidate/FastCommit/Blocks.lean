import CommitGolfCandidate.FastCommit.Seg

/-! Lane A, fast S1U1 commit image (1031 words): instruction blocks and decoding facts.
Words 0..39 as generated for lane A; words 146..229 rewritten for the word-aligned pack (A2);
word 40 jumps to the leaf loop unrolled x8 at words 230..1030 (A3), words 41..145 are unreachable.
Owner: A0. Fully proved (`rfl`/`decide` against `CommitGolf.Artifact.commitCode`).

Word map: 0..9 prologue, 10 RANDOM, 11..39 setup, 40 JAL to 230, 230 + 99 i .. 328 + 99 i leaf body copy
`i < 8` (12 calls), 1022..1029 leaf group step and loop, 1030 JAL to 146,
146..154 hardened init, 155..165 level setup, 166..183 node body (5 calls), 184..187 level exit /
re-entry, 188..198 copy + level advance, 199..205 cap init/level setup, 206..212 cap node, 213..216 cap
loop, 217..228 root, 229 HALT. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64

theorem fc_block_matches (base : Nat) (blk : List Instr)
    (h : base + blk.length ≤ 1031)
    (hall : ∀ i : Fin blk.length,
      decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨base + i.val, by omega⟩) =
        some (.base blk[i.val])) :
    BlockMatches CommitGolf.Artifact.commitCode base blk :=
  ⟨h, hall⟩

/-- Words 0..9 (10 insns): prologue: x8 := a0 (message), x18 := salt base, RANDOM arguments. -/
def fcB_pro0 : List Instr :=
  [.ADDI .x8 .x10 0x0#12, .ADDI .x18 .x0 0x500#12, .SLLI .x18 .x18 0xb#6, .ADDI .x18 .x18 0x2#12,
   .SLLI .x18 .x18 0xb#6, .ADDI .x18 .x18 0x20#12, .ADDI .x5 .x0 0x2#12, .ADDI .x10 .x18 0x0#12,
   .ADDI .x11 .x0 0x1#12, .SLLI .x11 .x11 0x1c#6]

/-- Words 11..39 (29 insns): after RANDOM: ABI x5/x11/x13, x23 leaf heap, x21 H, x22 K, x19 mask53, x20/x24 index, x25 = 1<<56, tag registers. -/
def fcB_setup : List Instr :=
  [.ADDI .x5 .x0 0x0#12, .ADDI .x11 .x0 0x40#12, .ADDI .x13 .x0 0x0#12, .ADDI .x23 .x0 0x480#12,
   .SLLI .x23 .x23 0xb#6, .ADDI .x23 .x23 0x2#12, .SLLI .x23 .x23 0xb#6, .ADDI .x23 .x23 0x20#12,
   .ADDI .x21 .x0 0x1#12, .SLLI .x21 .x21 0x22#6, .ADDI .x22 .x0 0x11#12, .SLLI .x22 .x22 0x25#6,
   .ADDI .x19 .x0 0xfff#12, .SRLI .x19 .x19 0xb#6, .ADDI .x20 .x0 0x0#12, .ADDI .x24 .x0 0x0#12,
   .ADDI .x25 .x0 0x1#12, .SLLI .x25 .x25 0x38#6, .ADDI .x1 .x0 0x1#12, .ADDI .x2 .x0 0x2#12,
   .ADDI .x3 .x0 0x3#12, .ADDI .x4 .x0 0x4#12, .ADDI .x6 .x0 0x5#12, .ADDI .x7 .x0 0x6#12,
   .ADDI .x9 .x0 0x7#12, .ADDI .x14 .x0 0x20#12, .ADDI .x15 .x0 0x21#12, .ADDI .x16 .x0 0x22#12,
   .ADDI .x17 .x0 0x23#12]

/-- Words `99 i + 230..99 i + 241` (12 insns), leaf copy `i`: leaf call 0 (tag 0): save words 5..7, write salt lo / salt hi|idx lo / idx hi, a0 = M, a2 = M+8. -/
def fcB_l1pre (i : Nat) : List Instr :=
  [.LD .x26 .x8 (BitVec.ofNat 12 (256 * i + 40)), .LD .x27 .x8 (BitVec.ofNat 12 (256 * i + 48)), .LD .x28 .x8 (BitVec.ofNat 12 (256 * i + 56)), .LD .x29 .x18 (BitVec.ofNat 12 (16 * i + 0)),
   .SD .x8 .x29 (BitVec.ofNat 12 (256 * i + 40)), .LD .x29 .x18 (BitVec.ofNat 12 (16 * i + 8)), .AND .x29 .x29 .x19, .OR .x29 .x29 .x20,
   .SD .x8 .x29 (BitVec.ofNat 12 (256 * i + 48)), .SD .x8 .x24 (BitVec.ofNat 12 (256 * i + 56)), .ADDI .x10 .x8 (BitVec.ofNat 12 (256 * i + 0)), .ADDI .x12 .x8 (BitVec.ofNat 12 (256 * i + 8))]

/-- Words `99 i + 243..99 i + 245` (3 insns), leaf copy `i`: leaf call 0: restore words 5..7. -/
def fcB_l1post (i : Nat) : List Instr :=
  [.SD .x8 .x26 (BitVec.ofNat 12 (256 * i + 40)), .SD .x8 .x27 (BitVec.ofNat 12 (256 * i + 48)), .SD .x8 .x28 (BitVec.ofNat 12 (256 * i + 56))]

/-- Words `99 i + 246..99 i + 251` (6 insns), leaf copy `i`: leaf call 1: save word 8, word 8 := m26 with tag 1 in byte 7, a0 = M+8, a2 = M+32. -/
def fcB_l2pre (i : Nat) : List Instr :=
  [.LD .x26 .x8 (BitVec.ofNat 12 (256 * i + 208)), .LD .x29 .x8 (BitVec.ofNat 12 (256 * i + 64)), .SD .x8 .x26 (BitVec.ofNat 12 (256 * i + 64)), .SB .x8 .x1 (BitVec.ofNat 12 (256 * i + 71)),
   .ADDI .x10 .x8 (BitVec.ofNat 12 (256 * i + 8)), .ADDI .x12 .x8 (BitVec.ofNat 12 (256 * i + 32))]

/-- Words `99 i + 253..99 i + 253` (1 insns), leaf copy `i`: leaf call 1: restore word 8. -/
def fcB_l2post (i : Nat) : List Instr :=
  [.SD .x8 .x29 (BitVec.ofNat 12 (256 * i + 64))]

/-- Words `99 i + 309..99 i + 313` (5 insns), leaf copy `i`: leaf call 7: word 26 := m31 >> 16 with tag 7, a0 = M+152, a2 = H. -/
def fcB_l8pre (i : Nat) : List Instr :=
  [.SRLI .x30 .x27 0x10#6, .SD .x8 .x30 (BitVec.ofNat 12 (256 * i + 208)), .SB .x8 .x9 (BitVec.ofNat 12 (256 * i + 215)), .ADDI .x10 .x8 (BitVec.ofNat 12 (256 * i + 152)),
   .ADDI .x12 .x21 0x0#12]

/-- Words `99 i + 315..99 i + 316` (2 insns), leaf copy `i`: leaf harden: a0 := H, H[63] := 32. -/
def fcB_h0 (i : Nat) : List Instr :=
  [.ADDI .x10 .x21 0x0#12, .SB .x21 .x14 0x3f#12]

/-- Words `99 i + 318..99 i + 318` (1 insns), leaf copy `i`: leaf harden: H[63] := 33. -/
def fcB_h1 (i : Nat) : List Instr :=
  [.SB .x21 .x15 0x3f#12]

/-- Words `99 i + 320..99 i + 320` (1 insns), leaf copy `i`: leaf harden: H[63] := 34. -/
def fcB_h2 (i : Nat) : List Instr :=
  [.SB .x21 .x16 0x3f#12]

/-- Words `99 i + 322..99 i + 323` (2 insns), leaf copy `i`: leaf harden: H[63] := 35, a2 := leaf heap slot. -/
def fcB_h3 (i : Nat) : List Instr :=
  [.SB .x21 .x17 0x3f#12, .ADDI .x12 .x23 (BitVec.ofNat 12 (32 * i + 0))]

/-- Words `99 i + 325..99 i + 328` (4 insns), leaf copy `i`: leaf: word 3 of the slot := word3 remu K; x20 += 1<<56. -/
def fcB_lred (i : Nat) : List Instr :=
  [.LD .x30 .x23 (BitVec.ofNat 12 (32 * i + 24)), .REMU .x30 .x30 .x22, .SD .x23 .x30 (BitVec.ofNat 12 (32 * i + 24)), .ADD .x20 .x20 .x25]

/-- Words 1022..1025 (4 insns): leaf group step: M += 2048, salt += 128, slot += 256. -/
def fcB_gadv : List Instr :=
  [.ADDI .x8 .x8 0x400#12, .ADDI .x8 .x8 0x400#12, .ADDI .x18 .x18 0x80#12, .ADDI .x23 .x23 0x100#12]

/-- Words 1027..1028 (2 insns): outer leaf loop: x24 += 1, x30 := x24 >> 16. -/
def fcB_louter : List Instr :=
  [.ADDI .x24 .x24 0x1#12, .SRLI .x30 .x24 0x10#6]

/-- Words 146..154 (9 insns): hardened phase init: x9 := TD, x24 := 1, x25 := 17, x19 := 2^23. -/
def fcB_hinit : List Instr :=
  [.ADDI .x9 .x0 0x400#12, .SLLI .x9 .x9 0xb#6, .ADDI .x9 .x9 0x2#12, .SLLI .x9 .x9 0xb#6,
   .ADDI .x9 .x9 0x20#12, .ADDI .x24 .x0 0x1#12, .ADDI .x25 .x0 0x11#12, .ADDI .x19 .x0 0x1#12,
   .SLLI .x19 .x19 0x17#6]

/-- Words 155..165 (11 insns): hardened level setup: P, out slot, END, pack tag, harden tags. -/
def fcB_hlevel : List Instr :=
  [.SLLI .x6 .x19 0x6#6, .ADD .x8 .x9 .x6, .SLLI .x6 .x19 0x5#6, .ADD .x12 .x9 .x6,
   .ADDI .x27 .x8 0xfe0#12, .ADDI .x20 .x24 0xf#12, .SLLI .x14 .x24 0x2#6,
   .ADDI .x14 .x14 0x20#12, .ADDI .x15 .x14 0x1#12, .ADDI .x16 .x14 0x2#12, .ADDI .x17 .x14 0x3#12]

/-- Words 166..167 (2 insns): node: pack tag into byte 63 of the children pair (top byte of R), a0 := P. -/
def fcB_npack : List Instr :=
  [.SB .x8 .x20 0x3f#12, .ADDI .x10 .x8 0x0#12]

/-- Words 169..171 (3 insns): node: restore byte 63 of P, a0 := out, out[63] := tag0. -/
def fcB_npost : List Instr :=
  [.SB .x8 .x0 0x3f#12, .ADDI .x10 .x12 0x0#12, .SB .x12 .x14 0x3f#12]

/-- Words 173..173 (1 insns): node harden: out[63] := tag1. -/
def fcB_nh1 : List Instr :=
  [.SB .x12 .x15 0x3f#12]

/-- Words 175..175 (1 insns): node harden: out[63] := tag2. -/
def fcB_nh2 : List Instr :=
  [.SB .x12 .x16 0x3f#12]

/-- Words 177..177 (1 insns): node harden: out[63] := tag3. -/
def fcB_nh3 : List Instr :=
  [.SB .x12 .x17 0x3f#12]

/-- Words 179..183 (5 insns): node: word 3 of out := remu K; out += 32; P += 64. -/
def fcB_nred : List Instr :=
  [.LD .x6 .x12 0x18#12, .REMU .x6 .x6 .x22, .SD .x12 .x6 0x18#12, .ADDI .x12 .x12 0x20#12,
   .ADDI .x8 .x8 0x40#12]

/-- Words 186..186 (1 insns): level exit: a2 := H (re-enter the node body for the last node). -/
def fcB_nlast : List Instr :=
  [.ADDI .x12 .x21 0x0#12]

/-- Words 188..195 (8 insns): copy H[0..32) to the last slot of the level. -/
def fcB_hcopy : List Instr :=
  [.LD .x6 .x21 0x0#12, .SD .x27 .x6 0x0#12, .LD .x6 .x21 0x8#12, .SD .x27 .x6 0x8#12,
   .LD .x6 .x21 0x10#12, .SD .x27 .x6 0x10#12, .LD .x6 .x21 0x18#12, .SD .x27 .x6 0x18#12]

/-- Words 196..197 (2 insns): hardened level advance: h += 1, n >>= 1. -/
def fcB_hnext : List Instr :=
  [.ADDI .x24 .x24 0x1#12, .SRLI .x19 .x19 0x1#6]

/-- Words 199..199 (1 insns): cap phase init: x25 := 24. -/
def fcB_cinit : List Instr :=
  [.ADDI .x25 .x0 0x18#12]

/-- Words 200..205 (6 insns): cap level setup: P, out slot, END, cap tag. -/
def fcB_clevel : List Instr :=
  [.SLLI .x6 .x19 0x6#6, .ADD .x8 .x9 .x6, .SLLI .x6 .x19 0x5#6, .ADD .x12 .x9 .x6,
   .ADDI .x27 .x8 0x0#12, .ADDI .x20 .x24 0x5f#12]

/-- Words 206..207 (2 insns): cap node: pack tag into byte 63 of P (same as npack). -/
def fcB_cpack : List Instr :=
  [.SB .x8 .x20 0x3f#12, .ADDI .x10 .x8 0x0#12]

/-- Words 209..212 (4 insns): cap node: restore byte 63 of P, mask248 (out[31] := 0), out += 32, P += 64. -/
def fcB_cpost : List Instr :=
  [.SB .x8 .x0 0x3f#12, .SB .x12 .x0 0x1f#12, .ADDI .x12 .x12 0x20#12, .ADDI .x8 .x8 0x40#12]

/-- Words 214..215 (2 insns): cap level advance: h += 1, n >>= 1. -/
def fcB_cnext : List Instr :=
  [.ADDI .x24 .x24 0x1#12, .SRLI .x19 .x19 0x1#6]

/-- Words 217..224 (8 insns): root: P := TD+64, tag 0x77, a2 := commitment buffer, tag byte 63 of P, a0 := P. -/
def fcB_root : List Instr :=
  [.ADDI .x8 .x9 0x40#12, .ADDI .x20 .x0 0x77#12, .ADDI .x12 .x0 0x400#12, .SLLI .x12 .x12 0xb#6,
   .ADDI .x12 .x12 0x2#12, .SLLI .x12 .x12 0xb#6, .SB .x8 .x20 0x3f#12, .ADDI .x10 .x8 0x0#12]

/-- Words 226..228 (3 insns): root: restore byte 63 of P, x5 := 1, x10 := 0 (HALT arguments). -/
def fcB_rpost : List Instr :=
  [.SB .x8 .x0 0x3f#12, .ADDI .x5 .x0 0x1#12, .ADDI .x10 .x0 0x0#12]

/-! ### Parameterised leaf mid block (`k = 3..7`, leaf call `k-1`) -/

/-- Register holding `m(23+k)` (the previous tail word) when mid block `k` starts. -/
def fcPrevReg (k : Nat) : Reg := if k % 2 = 1 then .x26 else .x27
/-- Register that mid block `k` loads with `m(24+k)`. -/
def fcCurReg (k : Nat) : Reg := if k % 2 = 1 then .x27 else .x26
/-- Register holding the tag `k-1` of mid block `k`. -/
def fcTagReg (k : Nat) : Reg :=
  match k with
  | 3 => .x2 | 4 => .x3 | 5 => .x4 | 6 => .x6 | _ => .x7
/-- First word of mid block `k`. -/
def fcMidBase (i k : Nat) : Nat := 99 * i + 254 + 11 * (k - 3)
/-- Mid block `k`, words `fcMidBase k .. +8`: load `m(24+k)` (word `24+k`), save word `3k+2`,
tail := `prev >>> 8(10-k) ||| cur <<< 8(k-2)`, store it at word `3k+2` with tag `k-1` in byte 7,
`a0 := M + 8(3k-5)`, `a2 := M + 8(3k-2)`. The ECALL is word `fcMidBase k + 9`, the restore
`fcMidPost k` is word `fcMidBase k + 10`. -/
def fcMidPre (i k : Nat) : List Instr :=
  [.LD (fcCurReg k) .x8 (BitVec.ofNat 12 (256 * i + 8 * (24 + k))),
   .LD .x29 .x8 (BitVec.ofNat 12 (256 * i + 8 * (3 * k + 2))),
   .SRLI .x30 (fcPrevReg k) (BitVec.ofNat 6 (8 * (10 - k))), .SLLI .x31 (fcCurReg k) (BitVec.ofNat 6 (8 * (k - 2))),
   .OR .x30 .x30 .x31, .SD .x8 .x30 (BitVec.ofNat 12 (256 * i + 8 * (3 * k + 2))),
   .SB .x8 (fcTagReg k) (BitVec.ofNat 12 (256 * i + (8 * (3 * k + 2) + 7))),
   .ADDI .x10 .x8 (BitVec.ofNat 12 (256 * i + 8 * (3 * k - 5))),
   .ADDI .x12 .x8 (BitVec.ofNat 12 (256 * i + 8 * (3 * k - 2)))]
/-- Restore of mid block `k` (word `fcMidBase i k + 10`). -/
def fcMidPost (i k : Nat) : List Instr := [.SD .x8 .x29 (BitVec.ofNat 12 (256 * i + 8 * (3 * k + 2)))]

section FastCommitDecode
set_option exponentiation.threshold 2048
set_option maxRecDepth 8000
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

theorem fc_bm_pro0 : BlockMatches CommitGolf.Artifact.commitCode 0 fcB_pro0 :=
  fc_block_matches 0 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_setup : BlockMatches CommitGolf.Artifact.commitCode 11 fcB_setup :=
  fc_block_matches 11 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_l1pre (i : Nat) (hi : i < 8) :
    BlockMatches CommitGolf.Artifact.commitCode (99 * i + 230) (fcB_l1pre i) := by
  interval_cases i <;> exact fc_block_matches _ _ (by decide) (fun j => by fin_cases j <;> rfl)
theorem fc_bm_l1post (i : Nat) (hi : i < 8) :
    BlockMatches CommitGolf.Artifact.commitCode (99 * i + 243) (fcB_l1post i) := by
  interval_cases i <;> exact fc_block_matches _ _ (by decide) (fun j => by fin_cases j <;> rfl)
theorem fc_bm_l2pre (i : Nat) (hi : i < 8) :
    BlockMatches CommitGolf.Artifact.commitCode (99 * i + 246) (fcB_l2pre i) := by
  interval_cases i <;> exact fc_block_matches _ _ (by decide) (fun j => by fin_cases j <;> rfl)
theorem fc_bm_l2post (i : Nat) (hi : i < 8) :
    BlockMatches CommitGolf.Artifact.commitCode (99 * i + 253) (fcB_l2post i) := by
  interval_cases i <;> exact fc_block_matches _ _ (by decide) (fun j => by fin_cases j <;> rfl)
theorem fc_bm_l8pre (i : Nat) (hi : i < 8) :
    BlockMatches CommitGolf.Artifact.commitCode (99 * i + 309) (fcB_l8pre i) := by
  interval_cases i <;> exact fc_block_matches _ _ (by decide) (fun j => by fin_cases j <;> rfl)
theorem fc_bm_h0 (i : Nat) (hi : i < 8) :
    BlockMatches CommitGolf.Artifact.commitCode (99 * i + 315) (fcB_h0 i) := by
  interval_cases i <;> exact fc_block_matches _ _ (by decide) (fun j => by fin_cases j <;> rfl)
theorem fc_bm_h1 (i : Nat) (hi : i < 8) :
    BlockMatches CommitGolf.Artifact.commitCode (99 * i + 318) (fcB_h1 i) := by
  interval_cases i <;> exact fc_block_matches _ _ (by decide) (fun j => by fin_cases j <;> rfl)
theorem fc_bm_h2 (i : Nat) (hi : i < 8) :
    BlockMatches CommitGolf.Artifact.commitCode (99 * i + 320) (fcB_h2 i) := by
  interval_cases i <;> exact fc_block_matches _ _ (by decide) (fun j => by fin_cases j <;> rfl)
theorem fc_bm_h3 (i : Nat) (hi : i < 8) :
    BlockMatches CommitGolf.Artifact.commitCode (99 * i + 322) (fcB_h3 i) := by
  interval_cases i <;> exact fc_block_matches _ _ (by decide) (fun j => by fin_cases j <;> rfl)
theorem fc_bm_lred (i : Nat) (hi : i < 8) :
    BlockMatches CommitGolf.Artifact.commitCode (99 * i + 325) (fcB_lred i) := by
  interval_cases i <;> exact fc_block_matches _ _ (by decide) (fun j => by fin_cases j <;> rfl)
theorem fc_bm_gadv : BlockMatches CommitGolf.Artifact.commitCode 1022 fcB_gadv :=
  fc_block_matches 1022 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_louter : BlockMatches CommitGolf.Artifact.commitCode 1027 fcB_louter :=
  fc_block_matches 1027 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_hinit : BlockMatches CommitGolf.Artifact.commitCode 146 fcB_hinit :=
  fc_block_matches 146 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_hlevel : BlockMatches CommitGolf.Artifact.commitCode 155 fcB_hlevel :=
  fc_block_matches 155 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_npack : BlockMatches CommitGolf.Artifact.commitCode 166 fcB_npack :=
  fc_block_matches 166 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_npost : BlockMatches CommitGolf.Artifact.commitCode 169 fcB_npost :=
  fc_block_matches 169 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_nh1 : BlockMatches CommitGolf.Artifact.commitCode 173 fcB_nh1 :=
  fc_block_matches 173 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_nh2 : BlockMatches CommitGolf.Artifact.commitCode 175 fcB_nh2 :=
  fc_block_matches 175 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_nh3 : BlockMatches CommitGolf.Artifact.commitCode 177 fcB_nh3 :=
  fc_block_matches 177 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_nred : BlockMatches CommitGolf.Artifact.commitCode 179 fcB_nred :=
  fc_block_matches 179 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_nlast : BlockMatches CommitGolf.Artifact.commitCode 186 fcB_nlast :=
  fc_block_matches 186 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_hcopy : BlockMatches CommitGolf.Artifact.commitCode 188 fcB_hcopy :=
  fc_block_matches 188 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_hnext : BlockMatches CommitGolf.Artifact.commitCode 196 fcB_hnext :=
  fc_block_matches 196 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_cinit : BlockMatches CommitGolf.Artifact.commitCode 199 fcB_cinit :=
  fc_block_matches 199 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_clevel : BlockMatches CommitGolf.Artifact.commitCode 200 fcB_clevel :=
  fc_block_matches 200 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_cpack : BlockMatches CommitGolf.Artifact.commitCode 206 fcB_cpack :=
  fc_block_matches 206 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_cpost : BlockMatches CommitGolf.Artifact.commitCode 209 fcB_cpost :=
  fc_block_matches 209 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_cnext : BlockMatches CommitGolf.Artifact.commitCode 214 fcB_cnext :=
  fc_block_matches 214 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_root : BlockMatches CommitGolf.Artifact.commitCode 217 fcB_root :=
  fc_block_matches 217 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_rpost : BlockMatches CommitGolf.Artifact.commitCode 226 fcB_rpost :=
  fc_block_matches 226 _ (by decide) (fun i => by fin_cases i <;> rfl)

theorem fc_bm_midPre (i k : Nat) (hi : i < 8) (hk : 3 ≤ k ∧ k ≤ 7) :
    BlockMatches CommitGolf.Artifact.commitCode (fcMidBase i k) (fcMidPre i k) := by
  obtain ⟨h1, h2⟩ := hk
  interval_cases i <;> interval_cases k <;>
    exact fc_block_matches _ _ (by decide) (fun j => by fin_cases j <;> rfl)

theorem fc_bm_midPost (i k : Nat) (hi : i < 8) (hk : 3 ≤ k ∧ k ≤ 7) :
    BlockMatches CommitGolf.Artifact.commitCode (fcMidBase i k + 10) (fcMidPost i k) := by
  obtain ⟨h1, h2⟩ := hk
  interval_cases i <;> interval_cases k <;>
    exact fc_block_matches _ _ (by decide) (fun j => by fin_cases j <;> rfl)

theorem fc_dec_10 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨10, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_52 (i : Nat) (hi : i < 8) :
    decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨99 * i + 242, by omega⟩) =
    some (.base (.ECALL)) := by
  interval_cases i <;>
    (show decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨_, by decide⟩) = _; rfl)
theorem fc_dec_62 (i : Nat) (hi : i < 8) :
    decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨99 * i + 252, by omega⟩) =
    some (.base (.ECALL)) := by
  interval_cases i <;>
    (show decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨_, by decide⟩) = _; rfl)
theorem fc_dec_73 (i : Nat) (hi : i < 8) :
    decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨99 * i + 263, by omega⟩) =
    some (.base (.ECALL)) := by
  interval_cases i <;>
    (show decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨_, by decide⟩) = _; rfl)
theorem fc_dec_84 (i : Nat) (hi : i < 8) :
    decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨99 * i + 274, by omega⟩) =
    some (.base (.ECALL)) := by
  interval_cases i <;>
    (show decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨_, by decide⟩) = _; rfl)
theorem fc_dec_95 (i : Nat) (hi : i < 8) :
    decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨99 * i + 285, by omega⟩) =
    some (.base (.ECALL)) := by
  interval_cases i <;>
    (show decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨_, by decide⟩) = _; rfl)
theorem fc_dec_106 (i : Nat) (hi : i < 8) :
    decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨99 * i + 296, by omega⟩) =
    some (.base (.ECALL)) := by
  interval_cases i <;>
    (show decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨_, by decide⟩) = _; rfl)
theorem fc_dec_117 (i : Nat) (hi : i < 8) :
    decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨99 * i + 307, by omega⟩) =
    some (.base (.ECALL)) := by
  interval_cases i <;>
    (show decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨_, by decide⟩) = _; rfl)
theorem fc_dec_124 (i : Nat) (hi : i < 8) :
    decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨99 * i + 314, by omega⟩) =
    some (.base (.ECALL)) := by
  interval_cases i <;>
    (show decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨_, by decide⟩) = _; rfl)
theorem fc_dec_127 (i : Nat) (hi : i < 8) :
    decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨99 * i + 317, by omega⟩) =
    some (.base (.ECALL)) := by
  interval_cases i <;>
    (show decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨_, by decide⟩) = _; rfl)
theorem fc_dec_129 (i : Nat) (hi : i < 8) :
    decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨99 * i + 319, by omega⟩) =
    some (.base (.ECALL)) := by
  interval_cases i <;>
    (show decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨_, by decide⟩) = _; rfl)
theorem fc_dec_131 (i : Nat) (hi : i < 8) :
    decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨99 * i + 321, by omega⟩) =
    some (.base (.ECALL)) := by
  interval_cases i <;>
    (show decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨_, by decide⟩) = _; rfl)
theorem fc_dec_134 (i : Nat) (hi : i < 8) :
    decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨99 * i + 324, by omega⟩) =
    some (.base (.ECALL)) := by
  interval_cases i <;>
    (show decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨_, by decide⟩) = _; rfl)
theorem fc_dec_40 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨40, by decide⟩) =
    some (.base (.JAL .x0 0x2f8#21)) := rfl
theorem fc_dec_1026 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨1026, by decide⟩) =
    some (.base (.BNE .x20 .x0 0x1390#13)) := rfl
theorem fc_dec_1029 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨1029, by decide⟩) =
    some (.base (.BEQ .x30 .x0 0x1384#13)) := rfl
theorem fc_dec_1030 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨1030, by decide⟩) =
    some (.base (.JAL .x0 0x1ff230#21)) := rfl
theorem fc_dec_168 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨168, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_172 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨172, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_174 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨174, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_176 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨176, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_178 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨178, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_184 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨184, by decide⟩) =
    some (.base (.BLTU .x12 .x27 0x1fb8#13)) := rfl
theorem fc_dec_185 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨185, by decide⟩) =
    some (.base (.BNE .x12 .x27 0xc#13)) := rfl
theorem fc_dec_187 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨187, by decide⟩) =
    some (.base (.JAL .x0 0x1fffac#21)) := rfl
theorem fc_dec_198 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨198, by decide⟩) =
    some (.base (.BLTU .x24 .x25 0x1f54#13)) := rfl
theorem fc_dec_208 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨208, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_213 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨213, by decide⟩) =
    some (.base (.BLTU .x12 .x27 0x1fe4#13)) := rfl
theorem fc_dec_216 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨216, by decide⟩) =
    some (.base (.BLTU .x24 .x25 0x1fc0#13)) := rfl
theorem fc_dec_225 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨225, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_229 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨229, by decide⟩) =
    some (.base (.ECALL)) := rfl

theorem fc_dec_midEcall (i k : Nat) (hi : i < 8) (hk : 3 ≤ k ∧ k ≤ 7) :
    decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨fcMidBase i k + 9, by
      unfold fcMidBase; omega⟩) = some (.base .ECALL) := by
  obtain ⟨h1, h2⟩ := hk
  interval_cases i <;> interval_cases k <;>
    (show decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨_, by decide⟩) = _; rfl)

end FastCommitDecode

/-! ### Block lengths, linearity and cycle counts (for `CommitSeg.linear`) -/

theorem fcB_pro0_facts : fcB_pro0.length = 10 ∧ fcB_pro0.all isLinearInstr = true ∧ blockCycles fcB_pro0 = 10 := by decide
theorem fcB_setup_facts : fcB_setup.length = 29 ∧ fcB_setup.all isLinearInstr = true ∧ blockCycles fcB_setup = 29 := by decide
theorem fcB_l1pre_facts (i : Nat) : (fcB_l1pre i).length = 12 ∧ (fcB_l1pre i).all isLinearInstr = true ∧
    blockCycles (fcB_l1pre i) = 12 := by
  simp [fcB_l1pre, isLinearInstr, blockCycles, instructionCycles]
theorem fcB_l1post_facts (i : Nat) : (fcB_l1post i).length = 3 ∧ (fcB_l1post i).all isLinearInstr = true ∧
    blockCycles (fcB_l1post i) = 3 := by
  simp [fcB_l1post, isLinearInstr, blockCycles, instructionCycles]
theorem fcB_l2pre_facts (i : Nat) : (fcB_l2pre i).length = 6 ∧ (fcB_l2pre i).all isLinearInstr = true ∧
    blockCycles (fcB_l2pre i) = 6 := by
  simp [fcB_l2pre, isLinearInstr, blockCycles, instructionCycles]
theorem fcB_l2post_facts (i : Nat) : (fcB_l2post i).length = 1 ∧ (fcB_l2post i).all isLinearInstr = true ∧
    blockCycles (fcB_l2post i) = 1 := by
  simp [fcB_l2post, isLinearInstr, blockCycles, instructionCycles]
theorem fcB_l8pre_facts (i : Nat) : (fcB_l8pre i).length = 5 ∧ (fcB_l8pre i).all isLinearInstr = true ∧
    blockCycles (fcB_l8pre i) = 5 := by
  simp [fcB_l8pre, isLinearInstr, blockCycles, instructionCycles]
theorem fcB_h0_facts (i : Nat) : (fcB_h0 i).length = 2 ∧ (fcB_h0 i).all isLinearInstr = true ∧
    blockCycles (fcB_h0 i) = 2 := by
  simp [fcB_h0, isLinearInstr, blockCycles, instructionCycles]
theorem fcB_h1_facts (i : Nat) : (fcB_h1 i).length = 1 ∧ (fcB_h1 i).all isLinearInstr = true ∧
    blockCycles (fcB_h1 i) = 1 := by
  simp [fcB_h1, isLinearInstr, blockCycles, instructionCycles]
theorem fcB_h2_facts (i : Nat) : (fcB_h2 i).length = 1 ∧ (fcB_h2 i).all isLinearInstr = true ∧
    blockCycles (fcB_h2 i) = 1 := by
  simp [fcB_h2, isLinearInstr, blockCycles, instructionCycles]
theorem fcB_h3_facts (i : Nat) : (fcB_h3 i).length = 2 ∧ (fcB_h3 i).all isLinearInstr = true ∧
    blockCycles (fcB_h3 i) = 2 := by
  simp [fcB_h3, isLinearInstr, blockCycles, instructionCycles]
theorem fcB_lred_facts (i : Nat) : (fcB_lred i).length = 4 ∧ (fcB_lred i).all isLinearInstr = true ∧
    blockCycles (fcB_lred i) = 7 := by
  simp [fcB_lred, isLinearInstr, blockCycles, instructionCycles]
theorem fcB_gadv_facts : fcB_gadv.length = 4 ∧ fcB_gadv.all isLinearInstr = true ∧ blockCycles fcB_gadv = 4 := by decide
theorem fcB_louter_facts : fcB_louter.length = 2 ∧ fcB_louter.all isLinearInstr = true ∧ blockCycles fcB_louter = 2 := by decide
theorem fcB_hinit_facts : fcB_hinit.length = 9 ∧ fcB_hinit.all isLinearInstr = true ∧ blockCycles fcB_hinit = 9 := by decide
theorem fcB_hlevel_facts : fcB_hlevel.length = 11 ∧ fcB_hlevel.all isLinearInstr = true ∧ blockCycles fcB_hlevel = 11 := by decide
theorem fcB_npack_facts : fcB_npack.length = 2 ∧ fcB_npack.all isLinearInstr = true ∧ blockCycles fcB_npack = 2 := by decide
theorem fcB_npost_facts : fcB_npost.length = 3 ∧ fcB_npost.all isLinearInstr = true ∧ blockCycles fcB_npost = 3 := by decide
theorem fcB_nh1_facts : fcB_nh1.length = 1 ∧ fcB_nh1.all isLinearInstr = true ∧ blockCycles fcB_nh1 = 1 := by decide
theorem fcB_nh2_facts : fcB_nh2.length = 1 ∧ fcB_nh2.all isLinearInstr = true ∧ blockCycles fcB_nh2 = 1 := by decide
theorem fcB_nh3_facts : fcB_nh3.length = 1 ∧ fcB_nh3.all isLinearInstr = true ∧ blockCycles fcB_nh3 = 1 := by decide
theorem fcB_nred_facts : fcB_nred.length = 5 ∧ fcB_nred.all isLinearInstr = true ∧ blockCycles fcB_nred = 8 := by decide
theorem fcB_nlast_facts : fcB_nlast.length = 1 ∧ fcB_nlast.all isLinearInstr = true ∧ blockCycles fcB_nlast = 1 := by decide
theorem fcB_hcopy_facts : fcB_hcopy.length = 8 ∧ fcB_hcopy.all isLinearInstr = true ∧ blockCycles fcB_hcopy = 8 := by decide
theorem fcB_hnext_facts : fcB_hnext.length = 2 ∧ fcB_hnext.all isLinearInstr = true ∧ blockCycles fcB_hnext = 2 := by decide
theorem fcB_cinit_facts : fcB_cinit.length = 1 ∧ fcB_cinit.all isLinearInstr = true ∧ blockCycles fcB_cinit = 1 := by decide
theorem fcB_clevel_facts : fcB_clevel.length = 6 ∧ fcB_clevel.all isLinearInstr = true ∧ blockCycles fcB_clevel = 6 := by decide
theorem fcB_cpack_facts : fcB_cpack.length = 2 ∧ fcB_cpack.all isLinearInstr = true ∧ blockCycles fcB_cpack = 2 := by decide
theorem fcB_cpost_facts : fcB_cpost.length = 4 ∧ fcB_cpost.all isLinearInstr = true ∧ blockCycles fcB_cpost = 4 := by decide
theorem fcB_cnext_facts : fcB_cnext.length = 2 ∧ fcB_cnext.all isLinearInstr = true ∧ blockCycles fcB_cnext = 2 := by decide
theorem fcB_root_facts : fcB_root.length = 8 ∧ fcB_root.all isLinearInstr = true ∧ blockCycles fcB_root = 8 := by decide
theorem fcB_rpost_facts : fcB_rpost.length = 3 ∧ fcB_rpost.all isLinearInstr = true ∧ blockCycles fcB_rpost = 3 := by decide

theorem fcMidPre_facts (i k : Nat) : (fcMidPre i k).length = 9 ∧ (fcMidPre i k).all isLinearInstr = true ∧
    blockCycles (fcMidPre i k) = 9 := by
  simp [fcMidPre, isLinearInstr, blockCycles, instructionCycles]
theorem fcMidPost_facts (i k : Nat) : (fcMidPost i k).length = 1 ∧ (fcMidPost i k).all isLinearInstr = true ∧
    blockCycles (fcMidPost i k) = 1 := by
  simp [fcMidPost, isLinearInstr, blockCycles, instructionCycles]

end CommitGolfCandidate
