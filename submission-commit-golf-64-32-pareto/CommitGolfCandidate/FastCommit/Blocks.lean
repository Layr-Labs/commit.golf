import CommitGolfCandidate.FastCommit.Seg

/-! Lane A, fast S1U1 commit image (230 words): instruction blocks and decoding facts.
Words 0..145 as generated for lane A; words 146..229 rewritten for the word-aligned pack (A2).
Owner: A0. Fully proved (`rfl`/`decide` against `CommitGolf.Artifact.commitCode`).

Word map: 0..9 prologue, 10 RANDOM, 11..39 setup, 40..138 leaf body (12 calls), 139..145 leaf loop,
146..154 hardened init, 155..165 level setup, 166..183 node body (5 calls), 184..187 level exit /
re-entry, 188..198 copy + level advance, 199..205 cap init/level setup, 206..212 cap node, 213..216 cap
loop, 217..228 root, 229 HALT. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64

theorem fc_block_matches (base : Nat) (blk : List Instr)
    (h : base + blk.length ≤ 230)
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

/-- Words 40..51 (12 insns): leaf call 0 (tag 0): save words 5..7, write salt lo / salt hi|idx lo / idx hi, a0 = M, a2 = M+8. -/
def fcB_l1pre : List Instr :=
  [.LD .x26 .x8 0x28#12, .LD .x27 .x8 0x30#12, .LD .x28 .x8 0x38#12, .LD .x29 .x18 0x0#12,
   .SD .x8 .x29 0x28#12, .LD .x29 .x18 0x8#12, .AND .x29 .x29 .x19, .OR .x29 .x29 .x20,
   .SD .x8 .x29 0x30#12, .SD .x8 .x24 0x38#12, .ADDI .x10 .x8 0x0#12, .ADDI .x12 .x8 0x8#12]

/-- Words 53..55 (3 insns): leaf call 0: restore words 5..7. -/
def fcB_l1post : List Instr :=
  [.SD .x8 .x26 0x28#12, .SD .x8 .x27 0x30#12, .SD .x8 .x28 0x38#12]

/-- Words 56..61 (6 insns): leaf call 1: save word 8, word 8 := m26 with tag 1 in byte 7, a0 = M+8, a2 = M+32. -/
def fcB_l2pre : List Instr :=
  [.LD .x26 .x8 0xd0#12, .LD .x29 .x8 0x40#12, .SD .x8 .x26 0x40#12, .SB .x8 .x1 0x47#12,
   .ADDI .x10 .x8 0x8#12, .ADDI .x12 .x8 0x20#12]

/-- Words 63..63 (1 insns): leaf call 1: restore word 8. -/
def fcB_l2post : List Instr :=
  [.SD .x8 .x29 0x40#12]

/-- Words 64..72 (9 insns): leaf call 2 (mid block k = 3). -/
def fcB_mid3pre : List Instr :=
  [.LD .x27 .x8 0xd8#12, .LD .x29 .x8 0x58#12, .SRLI .x30 .x26 0x38#6, .SLLI .x31 .x27 0x8#6,
   .OR .x30 .x30 .x31, .SD .x8 .x30 0x58#12, .SB .x8 .x2 0x5f#12, .ADDI .x10 .x8 0x20#12,
   .ADDI .x12 .x8 0x38#12]

/-- Words 75..83 (9 insns): leaf call 3 (mid block k = 4). -/
def fcB_mid4pre : List Instr :=
  [.LD .x26 .x8 0xe0#12, .LD .x29 .x8 0x70#12, .SRLI .x30 .x27 0x30#6, .SLLI .x31 .x26 0x10#6,
   .OR .x30 .x30 .x31, .SD .x8 .x30 0x70#12, .SB .x8 .x3 0x77#12, .ADDI .x10 .x8 0x38#12,
   .ADDI .x12 .x8 0x50#12]

/-- Words 86..94 (9 insns): leaf call 4 (mid block k = 5). -/
def fcB_mid5pre : List Instr :=
  [.LD .x27 .x8 0xe8#12, .LD .x29 .x8 0x88#12, .SRLI .x30 .x26 0x28#6, .SLLI .x31 .x27 0x18#6,
   .OR .x30 .x30 .x31, .SD .x8 .x30 0x88#12, .SB .x8 .x4 0x8f#12, .ADDI .x10 .x8 0x50#12,
   .ADDI .x12 .x8 0x68#12]

/-- Words 97..105 (9 insns): leaf call 5 (mid block k = 6). -/
def fcB_mid6pre : List Instr :=
  [.LD .x26 .x8 0xf0#12, .LD .x29 .x8 0xa0#12, .SRLI .x30 .x27 0x20#6, .SLLI .x31 .x26 0x20#6,
   .OR .x30 .x30 .x31, .SD .x8 .x30 0xa0#12, .SB .x8 .x6 0xa7#12, .ADDI .x10 .x8 0x68#12,
   .ADDI .x12 .x8 0x80#12]

/-- Words 108..116 (9 insns): leaf call 6 (mid block k = 7). -/
def fcB_mid7pre : List Instr :=
  [.LD .x27 .x8 0xf8#12, .LD .x29 .x8 0xb8#12, .SRLI .x30 .x26 0x18#6, .SLLI .x31 .x27 0x28#6,
   .OR .x30 .x30 .x31, .SD .x8 .x30 0xb8#12, .SB .x8 .x7 0xbf#12, .ADDI .x10 .x8 0x80#12,
   .ADDI .x12 .x8 0x98#12]

/-- Words 74..74 (1 insns): leaf call 2: restore word 11. -/
def fcB_mid3post : List Instr :=
  [.SD .x8 .x29 0x58#12]

/-- Words 85..85 (1 insns): leaf call 3: restore word 14. -/
def fcB_mid4post : List Instr :=
  [.SD .x8 .x29 0x70#12]

/-- Words 96..96 (1 insns): leaf call 4: restore word 17. -/
def fcB_mid5post : List Instr :=
  [.SD .x8 .x29 0x88#12]

/-- Words 107..107 (1 insns): leaf call 5: restore word 20. -/
def fcB_mid6post : List Instr :=
  [.SD .x8 .x29 0xa0#12]

/-- Words 118..118 (1 insns): leaf call 6: restore word 23. -/
def fcB_mid7post : List Instr :=
  [.SD .x8 .x29 0xb8#12]

/-- Words 119..123 (5 insns): leaf call 7: word 26 := m31 >> 16 with tag 7, a0 = M+152, a2 = H. -/
def fcB_l8pre : List Instr :=
  [.SRLI .x30 .x27 0x10#6, .SD .x8 .x30 0xd0#12, .SB .x8 .x9 0xd7#12, .ADDI .x10 .x8 0x98#12,
   .ADDI .x12 .x21 0x0#12]

/-- Words 125..126 (2 insns): leaf harden: a0 := H, H[63] := 32. -/
def fcB_h0 : List Instr :=
  [.ADDI .x10 .x21 0x0#12, .SB .x21 .x14 0x3f#12]

/-- Words 128..128 (1 insns): leaf harden: H[63] := 33. -/
def fcB_h1 : List Instr :=
  [.SB .x21 .x15 0x3f#12]

/-- Words 130..130 (1 insns): leaf harden: H[63] := 34. -/
def fcB_h2 : List Instr :=
  [.SB .x21 .x16 0x3f#12]

/-- Words 132..133 (2 insns): leaf harden: H[63] := 35, a2 := leaf heap slot. -/
def fcB_h3 : List Instr :=
  [.SB .x21 .x17 0x3f#12, .ADDI .x12 .x23 0x0#12]

/-- Words 135..138 (4 insns): leaf: word 3 of the slot := word3 remu K; x20 += 1<<56. -/
def fcB_lred : List Instr :=
  [.LD .x30 .x23 0x18#12, .REMU .x30 .x30 .x22, .SD .x23 .x30 0x18#12, .ADD .x20 .x20 .x25]

/-- Words 139..141 (3 insns): leaf pointers: M += 256, salt += 16, slot += 32. -/
def fcB_ladv : List Instr :=
  [.ADDI .x8 .x8 0x100#12, .ADDI .x18 .x18 0x10#12, .ADDI .x23 .x23 0x20#12]

/-- Words 143..144 (2 insns): outer leaf loop: x24 += 1, x30 := x24 >> 16. -/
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
def fcMidBase (k : Nat) : Nat := 64 + 11 * (k - 3)
/-- Mid block `k`, words `fcMidBase k .. +8`: load `m(24+k)` (word `24+k`), save word `3k+2`,
tail := `prev >>> 8(10-k) ||| cur <<< 8(k-2)`, store it at word `3k+2` with tag `k-1` in byte 7,
`a0 := M + 8(3k-5)`, `a2 := M + 8(3k-2)`. The ECALL is word `fcMidBase k + 9`, the restore
`fcMidPost k` is word `fcMidBase k + 10`. -/
def fcMidPre (k : Nat) : List Instr :=
  [.LD (fcCurReg k) .x8 (BitVec.ofNat 12 (8 * (24 + k))), .LD .x29 .x8 (BitVec.ofNat 12 (8 * (3 * k + 2))),
   .SRLI .x30 (fcPrevReg k) (BitVec.ofNat 6 (8 * (10 - k))), .SLLI .x31 (fcCurReg k) (BitVec.ofNat 6 (8 * (k - 2))),
   .OR .x30 .x30 .x31, .SD .x8 .x30 (BitVec.ofNat 12 (8 * (3 * k + 2))),
   .SB .x8 (fcTagReg k) (BitVec.ofNat 12 (8 * (3 * k + 2) + 7)),
   .ADDI .x10 .x8 (BitVec.ofNat 12 (8 * (3 * k - 5))), .ADDI .x12 .x8 (BitVec.ofNat 12 (8 * (3 * k - 2)))]
/-- Restore of mid block `k` (word `fcMidBase k + 10`). -/
def fcMidPost (k : Nat) : List Instr := [.SD .x8 .x29 (BitVec.ofNat 12 (8 * (3 * k + 2)))]

theorem fcMidPre_3 : fcMidPre 3 = fcB_mid3pre := by decide
theorem fcMidPost_3 : fcMidPost 3 = fcB_mid3post := by decide
theorem fcMidPre_4 : fcMidPre 4 = fcB_mid4pre := by decide
theorem fcMidPost_4 : fcMidPost 4 = fcB_mid4post := by decide
theorem fcMidPre_5 : fcMidPre 5 = fcB_mid5pre := by decide
theorem fcMidPost_5 : fcMidPost 5 = fcB_mid5post := by decide
theorem fcMidPre_6 : fcMidPre 6 = fcB_mid6pre := by decide
theorem fcMidPost_6 : fcMidPost 6 = fcB_mid6post := by decide
theorem fcMidPre_7 : fcMidPre 7 = fcB_mid7pre := by decide
theorem fcMidPost_7 : fcMidPost 7 = fcB_mid7post := by decide

section FastCommitDecode
set_option exponentiation.threshold 2048
set_option maxRecDepth 8000
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

theorem fc_bm_pro0 : BlockMatches CommitGolf.Artifact.commitCode 0 fcB_pro0 :=
  fc_block_matches 0 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_setup : BlockMatches CommitGolf.Artifact.commitCode 11 fcB_setup :=
  fc_block_matches 11 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_l1pre : BlockMatches CommitGolf.Artifact.commitCode 40 fcB_l1pre :=
  fc_block_matches 40 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_l1post : BlockMatches CommitGolf.Artifact.commitCode 53 fcB_l1post :=
  fc_block_matches 53 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_l2pre : BlockMatches CommitGolf.Artifact.commitCode 56 fcB_l2pre :=
  fc_block_matches 56 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_l2post : BlockMatches CommitGolf.Artifact.commitCode 63 fcB_l2post :=
  fc_block_matches 63 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_mid3pre : BlockMatches CommitGolf.Artifact.commitCode 64 fcB_mid3pre :=
  fc_block_matches 64 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_mid4pre : BlockMatches CommitGolf.Artifact.commitCode 75 fcB_mid4pre :=
  fc_block_matches 75 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_mid5pre : BlockMatches CommitGolf.Artifact.commitCode 86 fcB_mid5pre :=
  fc_block_matches 86 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_mid6pre : BlockMatches CommitGolf.Artifact.commitCode 97 fcB_mid6pre :=
  fc_block_matches 97 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_mid7pre : BlockMatches CommitGolf.Artifact.commitCode 108 fcB_mid7pre :=
  fc_block_matches 108 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_mid3post : BlockMatches CommitGolf.Artifact.commitCode 74 fcB_mid3post :=
  fc_block_matches 74 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_mid4post : BlockMatches CommitGolf.Artifact.commitCode 85 fcB_mid4post :=
  fc_block_matches 85 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_mid5post : BlockMatches CommitGolf.Artifact.commitCode 96 fcB_mid5post :=
  fc_block_matches 96 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_mid6post : BlockMatches CommitGolf.Artifact.commitCode 107 fcB_mid6post :=
  fc_block_matches 107 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_mid7post : BlockMatches CommitGolf.Artifact.commitCode 118 fcB_mid7post :=
  fc_block_matches 118 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_l8pre : BlockMatches CommitGolf.Artifact.commitCode 119 fcB_l8pre :=
  fc_block_matches 119 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_h0 : BlockMatches CommitGolf.Artifact.commitCode 125 fcB_h0 :=
  fc_block_matches 125 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_h1 : BlockMatches CommitGolf.Artifact.commitCode 128 fcB_h1 :=
  fc_block_matches 128 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_h2 : BlockMatches CommitGolf.Artifact.commitCode 130 fcB_h2 :=
  fc_block_matches 130 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_h3 : BlockMatches CommitGolf.Artifact.commitCode 132 fcB_h3 :=
  fc_block_matches 132 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_lred : BlockMatches CommitGolf.Artifact.commitCode 135 fcB_lred :=
  fc_block_matches 135 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_ladv : BlockMatches CommitGolf.Artifact.commitCode 139 fcB_ladv :=
  fc_block_matches 139 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem fc_bm_louter : BlockMatches CommitGolf.Artifact.commitCode 143 fcB_louter :=
  fc_block_matches 143 _ (by decide) (fun i => by fin_cases i <;> rfl)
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

theorem fc_bm_midPre (k : Nat) (hk : 3 ≤ k ∧ k ≤ 7) :
    BlockMatches CommitGolf.Artifact.commitCode (fcMidBase k) (fcMidPre k) := by
  obtain ⟨h1, h2⟩ := hk
  interval_cases k
  · rw [fcMidPre_3]; exact fc_bm_mid3pre
  · rw [fcMidPre_4]; exact fc_bm_mid4pre
  · rw [fcMidPre_5]; exact fc_bm_mid5pre
  · rw [fcMidPre_6]; exact fc_bm_mid6pre
  · rw [fcMidPre_7]; exact fc_bm_mid7pre

theorem fc_bm_midPost (k : Nat) (hk : 3 ≤ k ∧ k ≤ 7) :
    BlockMatches CommitGolf.Artifact.commitCode (fcMidBase k + 10) (fcMidPost k) := by
  obtain ⟨h1, h2⟩ := hk
  interval_cases k
  · rw [fcMidPost_3]; exact fc_bm_mid3post
  · rw [fcMidPost_4]; exact fc_bm_mid4post
  · rw [fcMidPost_5]; exact fc_bm_mid5post
  · rw [fcMidPost_6]; exact fc_bm_mid6post
  · rw [fcMidPost_7]; exact fc_bm_mid7post

theorem fc_dec_10 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨10, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_52 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨52, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_62 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨62, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_73 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨73, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_84 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨84, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_95 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨95, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_106 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨106, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_117 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨117, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_124 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨124, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_127 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨127, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_129 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨129, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_131 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨131, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_134 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨134, by decide⟩) =
    some (.base (.ECALL)) := rfl
theorem fc_dec_142 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨142, by decide⟩) =
    some (.base (.BNE .x20 .x0 0x1e68#13)) := rfl
theorem fc_dec_145 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨145, by decide⟩) =
    some (.base (.BEQ .x30 .x0 0x1e5c#13)) := rfl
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

theorem fc_dec_midEcall (k : Nat) (hk : 3 ≤ k ∧ k ≤ 7) :
    decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.commitCode ⟨fcMidBase k + 9, by
      unfold fcMidBase; omega⟩) = some (.base .ECALL) := by
  obtain ⟨h1, h2⟩ := hk
  interval_cases k
  · exact fc_dec_73
  · exact fc_dec_84
  · exact fc_dec_95
  · exact fc_dec_106
  · exact fc_dec_117

end FastCommitDecode

/-! ### Block lengths, linearity and cycle counts (for `CommitSeg.linear`) -/

theorem fcB_pro0_facts : fcB_pro0.length = 10 ∧ fcB_pro0.all isLinearInstr = true ∧ blockCycles fcB_pro0 = 10 := by decide
theorem fcB_setup_facts : fcB_setup.length = 29 ∧ fcB_setup.all isLinearInstr = true ∧ blockCycles fcB_setup = 29 := by decide
theorem fcB_l1pre_facts : fcB_l1pre.length = 12 ∧ fcB_l1pre.all isLinearInstr = true ∧ blockCycles fcB_l1pre = 12 := by decide
theorem fcB_l1post_facts : fcB_l1post.length = 3 ∧ fcB_l1post.all isLinearInstr = true ∧ blockCycles fcB_l1post = 3 := by decide
theorem fcB_l2pre_facts : fcB_l2pre.length = 6 ∧ fcB_l2pre.all isLinearInstr = true ∧ blockCycles fcB_l2pre = 6 := by decide
theorem fcB_l2post_facts : fcB_l2post.length = 1 ∧ fcB_l2post.all isLinearInstr = true ∧ blockCycles fcB_l2post = 1 := by decide
theorem fcB_mid3pre_facts : fcB_mid3pre.length = 9 ∧ fcB_mid3pre.all isLinearInstr = true ∧ blockCycles fcB_mid3pre = 9 := by decide
theorem fcB_mid4pre_facts : fcB_mid4pre.length = 9 ∧ fcB_mid4pre.all isLinearInstr = true ∧ blockCycles fcB_mid4pre = 9 := by decide
theorem fcB_mid5pre_facts : fcB_mid5pre.length = 9 ∧ fcB_mid5pre.all isLinearInstr = true ∧ blockCycles fcB_mid5pre = 9 := by decide
theorem fcB_mid6pre_facts : fcB_mid6pre.length = 9 ∧ fcB_mid6pre.all isLinearInstr = true ∧ blockCycles fcB_mid6pre = 9 := by decide
theorem fcB_mid7pre_facts : fcB_mid7pre.length = 9 ∧ fcB_mid7pre.all isLinearInstr = true ∧ blockCycles fcB_mid7pre = 9 := by decide
theorem fcB_mid3post_facts : fcB_mid3post.length = 1 ∧ fcB_mid3post.all isLinearInstr = true ∧ blockCycles fcB_mid3post = 1 := by decide
theorem fcB_mid4post_facts : fcB_mid4post.length = 1 ∧ fcB_mid4post.all isLinearInstr = true ∧ blockCycles fcB_mid4post = 1 := by decide
theorem fcB_mid5post_facts : fcB_mid5post.length = 1 ∧ fcB_mid5post.all isLinearInstr = true ∧ blockCycles fcB_mid5post = 1 := by decide
theorem fcB_mid6post_facts : fcB_mid6post.length = 1 ∧ fcB_mid6post.all isLinearInstr = true ∧ blockCycles fcB_mid6post = 1 := by decide
theorem fcB_mid7post_facts : fcB_mid7post.length = 1 ∧ fcB_mid7post.all isLinearInstr = true ∧ blockCycles fcB_mid7post = 1 := by decide
theorem fcB_l8pre_facts : fcB_l8pre.length = 5 ∧ fcB_l8pre.all isLinearInstr = true ∧ blockCycles fcB_l8pre = 5 := by decide
theorem fcB_h0_facts : fcB_h0.length = 2 ∧ fcB_h0.all isLinearInstr = true ∧ blockCycles fcB_h0 = 2 := by decide
theorem fcB_h1_facts : fcB_h1.length = 1 ∧ fcB_h1.all isLinearInstr = true ∧ blockCycles fcB_h1 = 1 := by decide
theorem fcB_h2_facts : fcB_h2.length = 1 ∧ fcB_h2.all isLinearInstr = true ∧ blockCycles fcB_h2 = 1 := by decide
theorem fcB_h3_facts : fcB_h3.length = 2 ∧ fcB_h3.all isLinearInstr = true ∧ blockCycles fcB_h3 = 2 := by decide
theorem fcB_lred_facts : fcB_lred.length = 4 ∧ fcB_lred.all isLinearInstr = true ∧ blockCycles fcB_lred = 7 := by decide
theorem fcB_ladv_facts : fcB_ladv.length = 3 ∧ fcB_ladv.all isLinearInstr = true ∧ blockCycles fcB_ladv = 3 := by decide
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

theorem fcMidPre_facts (k : Nat) : (fcMidPre k).length = 9 ∧ (fcMidPre k).all isLinearInstr = true ∧
    blockCycles (fcMidPre k) = 9 := by
  simp [fcMidPre, isLinearInstr, blockCycles, instructionCycles]
theorem fcMidPost_facts (k : Nat) : (fcMidPost k).length = 1 ∧ (fcMidPost k).all isLinearInstr = true ∧
    blockCycles (fcMidPost k) = 1 := by
  simp [fcMidPost, isLinearInstr, blockCycles, instructionCycles]

end CommitGolfCandidate
