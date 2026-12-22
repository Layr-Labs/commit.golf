# Two-tile commit block (commitment 1,230,445,801)

The commit loop body now handles two tiles (8,192 leaves) per iteration: all first compressions, all salt
draws, the pair permutations of tile t and then of tile t+1, and finally the heap groups of both tiles. This
removes one set of phase setups and the latch between the two copies, 8 cycles per block over 2,048 blocks:
commitment 1,230,462,185 -> 1,230,445,801. Oracle calls, commitment and trapdoor values are unchanged. Eight
NOPs at words 172717..172724 keep every later address fixed. Proofs: `C19B/{Tile,Periodic,GroupEnvs,Commit}.lean`
and `C20A/{Leaf,Prefix,Passes,Bottom,TileCode,Whole}.lean`.

With the opening changes below, the certificate is 1,230,445,801 commitment cycles, 137,913 opening cycles
and 66,560 proof bytes. Totals quoted in older sections describe earlier versions.

# Record loop without jumps, tighter frontier charge (opening 137,913)

Two changes on top of the trimmed opening below (138,436):

1. The record head (old words 4396..4418), the salt writer (4919..4935) and the pair copy (4424..4444) now sit
   at 2923..2983, directly before the subtree rebuild at 2984, so a record no longer runs the three `JAL`s that
   linked them (4419, 4936, 4445). The loop branch at 3463 targets 2923 and word 4396 is one entry jump.
   Three cycles per record less, one more at entry: -383. The old words are NOPs.
   Proofs: addresses in `C19B/Open{Pair,Undo,Call,Copy,First,RecordProof,Body,Records,Bound}` and
   `C20B/{Select,InverseCut,Start,Copies,BuildRows,Low,Record,Batch,Records}`; `saltWords_run`/`saltWords_cut`
   and `first_level`/`height1` lose their jump steps; `enter_records`/`to_loop` and `finish_scan` gain the entry jump.
2. The cap-frontier writer charged every element 21 instructions and a 46-bit carry share (1574/64). A leaf
   field is 15 instructions but 39 bits, an internal field 46 bits but 13 instructions, so the charge is
   1539/64 (`C19B/OpenFinish.lean`): -140, proof only.

64*(5945 + 934*128) + 3130*128 + 1539*256 = 64 * 137,913, which the spread batch attains.

# Split-stream opening with a graded commitment tree

## Merged commit program (7bfc8501 on top of 86eb527a)

The commit image is TheBarLab's 7bfc8501 image (2x unrolled tile, 128-node pointer bumping on
L9..L16, knapsack-widened upper loops) with the 120-bit salt patch `addi x11,x0,15` applied at
both tile copies (words 24608 and 110954). Commit-side proofs (C19B Chunk/Commit/CommitCode/
CommitFacts/Linear/Paths/Periodic/SegC/Upper/Tile, C20A) come from 7bfc8501; everything else
is 86eb527a. Certificate: 66,560 bytes, 1,230,527,465 commitment cycles, 137,924 opening cycles.


The certificate in Solution.lean binds the deployed images to 66,760 proof bytes,
1,230,338,400 commitment cycles and 132,183 opening cycles for the 64–32 tracks.
The product is 82,146,216,121,080. The commitment program (straight-line tile groups, now one 64-group block per tile,
and widened upper heap loops) is TheBarLab's 4f3d2931; the opening rebuilds only the
sibling subtrees below height six, started from the height-one locator.

The two outer 64-byte message pieces are compressed separately. The middle 128 bytes,
176 selected bits of the first answer, 240 bits of the last, a split 32-bit index tag and
a 128-bit salt fill one permutation input. Fold the low 64 bits of the first compression
into the low word of the selected reply window. Store the modified 200-byte reply and
the extra word per entry. Opening inverts the modification before the permutation,
restores the window, and rebuilds heights 1 through 5. The graded tree and A/B split
codec keep the 66,760-byte worst-case bound for a 128-position record set.

Based on the promoted #712 tree at 45d15507682bef4ce3f6902a0cf5ab7b3235be94.
The unchanged GradedReference modules and generic portions of the C18 proofs come
from that distribution. The lineage includes jjllzhang, rajdeep-singha, 0xplemonade
and Mickey Johnnysson (mickeyjoes). The paired windows and 64-leaf postorder use
0xplemonade's prior work. The graded chain and split codec descend from Mickey's #598.
The C17 partial feed-forward construction, C18 assembler and integrations are new here.

C19-A supplies the masking bound. C19-B proves the executable resource bounds,
checker termination and oracle accounting. C20A and C20B establish the commitment
and opening value laws. C20E proves honest checker acceptance. C20C extracts the
recorded paths using the C20F checker prefix and C20G cap path proofs. These
results give the unconditional theorem CommitGolf.Challenge.certificate.

## One 64-group tile block

The tile-group section (words 73767..86375) is a single straight-line block of all 64 groups.
Group `k` uses TheBarLab's group code with its `x22` immediates shifted by `32k − 1024`, which
stays inside −1024..1536. To make that possible, `x22` carries a +1024 bias: the redundant
`addi x5,x0,0` at commit word 30 (x5 is never set by the loader, so it is already 0) becomes
`addi x22,x22,1024`. The block ends with one `add x22,x22,x17` (x17 = 2048), so a tile has one
`x22` bump instead of 16 (−61,440 commitment cycles). The tile latch is at 86376..86378, and
86379..86393 are unreachable padding. The kernel check of the 12,609-word block is split into one
chunk per group: `C19B/SegC.lean` and `C20A/Seg.lean` compose `claims`/`cert` checks through the
intermediate environments in `C19B/GroupEnvs.lean`. The `entry` site now also records `x5 = 0`.

## Implementation lineage

The 63 rows at F64Actions.lean lines 25–89 of #638 determine C18's postorder.
In the delivered commit image the 4-group unrolled pointer-bound loop occupies zero-based words 73760–74549.
Pair spacing has changed from 400 to 416 bytes. The reply pointer covers both
masked windows and the two adjacent saved words. The 64-leaf scratch
reconstruction approach from the #638 and #664 line is retained. C18 uses
separate height loops and immediate record emission. The old end-pointer and
cached-cursor optimizations are historical antecedents.

The hash-chain and proof widths are implemented by GradedReference/C8Spec.lean
and C7Tag. The new C18/Codec.lean proves the encoder length for arbitrary sets
and uses C4ProofSize for the frontier maximum. C18/Exposure.lean classifies the marked
rows. The C19-A probability proof ends in C18/Masking.lean.

## Straight-line top levels

Heights 17 through 24 of the upper heap (128, 64, 32, 16, 8, 4, 2 and 1 rows) previously ran
as BNE loops (four, two and then single iterations) with five- to seven-instruction headers.
They are now straight-line blocks: a short header sets `a0`/`a2` from `s5` (height 17 also
reloads the 238-bit mask), the rows keep the same `ECALL; LD; AND; SD` body, the dead pointer
bumps after each level's final row are dropped, and the branches disappear. Memory actions
are unchanged, so the C20A level invariants are reused through `C20A.once`, which turns a
branch-free certified block into a one-iteration `Repeats`. The commit image grows to
78,016 words. This saves 51 commitment cycles relative to the #814d0e93 base.

## Table-driven frontier scan

The opening's cap-frontier scan (510 unrolled slots, words 34..4373) used nine instructions per
slot (eight below height 16): two byte loads of the parent and child flags, XOR, the node id
store, the count add, a shift and the end-pointer add. It now uses five (six for height-16
slots): one `LHU` reads both sibling flags as a halfword, one `LBU` maps the pair through an
eight-byte table to twice the selection bit, then `ADDI`/`SH` store the node id and
`ADD x21` advances the end pointer by that value (`ADD x27` accumulates it below height 16).
The table (bytes 1536..1539 and 1792..1795) is written once by two `SD` stores; the count in
`x26` is recovered as `(x21 - x20) >> 1` and `x27` is halved, after which a `JAL` returns to word
4374 with exactly the old register state. Words 2851..4373 are padding. The C19B proof
(`C19B/OpenScanT.lean`) re-runs the frontier induction with the new invariant `ScanT` and the
C20B meaning proof (`C20B/DFST.lean`) re-derives the queued frontier list; everything after
word 4374 is unchanged. This saves 1,523 opening cycles.

## Unrolled per-record rebuild rows

Each opened position rebuilds heights 1 through 5 of its 64-leaf group with 32, 16, 8, 4 and 2
compressions. These ran as counted loops (`ECALL; [SH]; ADDI a0; ADDI a2; ADDI t1,-1; BNE`).
The loop-count setup before each loop (`ADDI t1,zero,N`) is now a `JAL` into a straight-line
block in the words freed by the frontier scan (2851..3066); each block repeats
`ECALL; [SH zero,30(a2)]; ADDI a0,d; ADDI a2,32`, drops the dead source bump of the last row,
and ends with a `JAL` to the old loop exit. The loop words stay in the image but are no longer
reached. Per record this saves 2 cycles per row, 124 cycles in all, i.e. 15,872 opening cycles
for a 128-position batch. Proofs: `C19B/OpenUnroll.lean` (`rowsU`, `rebuildU`), the new
`lower`/`first_level` pieces, and `C20B/RowsU.lean` (`rebuild_rowsU`, `jump_stage`) for the
exact row values; the counted-loop proofs (`LoopCode`, `rebuild`, `rebuild_rows`) are unused.

## Straight-line record path

The per-record path for heights 1..15 (sibling locate, field emission, rows of heights 2..5)
now runs as one straight-line block in free opening words 3067..3539. The height-1 block's exit
`JAL` enters it, the rows of heights 2..5 are inlined after their two register moves (no `JAL`
into and out of the shared blocks), and a single `JAL` returns to the record tail at 4859. The
split-field writer compares against the constant 64 already held in `a1` (the compression input
length) instead of loading it into `gp` (`BLTU sp,a1`; spill `SUB gp,a1,s7`), and for heights 2..5
the remainder mask (`SLLI/SRLI`) is dropped because the rebuilt nodes were just trimmed to 240
bits (`local_top`). Per record: 8 jumps, 14 constant loads and 8 mask shifts, i.e. 29 cycles,
3,712 opening cycles per batch. Proofs: `C19B/OpenFieldK.lean` (`fieldK`, `fieldN`, shared
`tail_stepK`), `C19B/OpenPath.lean` (`lowerN`, `high_pieceK`, `path_exit`),
`C20B/FieldCutK.lean` (`field_cutK`, `field_cutN` with the same `Emitted` summary),
`C20B/EmitK.lean` (`top_fit`, `emitK`, `emitN`), `C20B/Low.lean` (`local_top`, `heightN`) and
`C20B/RetainedK.lean`.

## Register-held path constants and paired masked writers

On top of 768df6dc; the commit and check images are unchanged, proofs keep the same 66,560-byte
bound. The record path (opening words 3268..3464) now sets two constants once per record,
`x17 = x9 + 32` and `x14 = 2^48 - 1` (three words after the leaf-index pair):

* a sibling address is `srli; slli; xor x27, x1, x17` (the trapdoor base is 2^33, so the XOR
  flips the sibling bit and adds the base), 3 instructions instead of 4 at nine heights;
* the commitment tag is cleared by one `and x1, x1, x14` instead of a shift pair;
* heights 8..13 are written by three masked paired writers (`fieldAM`/`fieldBM`), height 14 by
  one masked writer.

19 cycles per record, 2,432 per batch: opening 140,868 -> 138,436. Proofs: `C19B/OpenFieldM.lean`,
`C19B/OpenPath.lean` (`xor_slot`, `tagPathC`, `highX`), `C20B/FieldCutM.lean` and
`C20B/RetainedK.lean` (`sibling_fits`, `sibling_mask`). `Stable` now also preserves `x14`, `x17`.

## Unmasked retained heights

The ten retained siblings (heights 6..15) are read from the trapdoor's stored heap. For an honest
trapdoor (`Matches`) these nodes are `pad238` values (heights 6..8) or `hardStore` values keeping
`b h` low bits (heights 9..15), and `b h` equals the field width, so their top word already fits the
remainder and the two mask shifts per field are dropped (`C20B/HeapTop.lean`: `heap_soft`,
`heap_hard`, `upper_top`). The upper writers become `fieldN` (22 words per height, path block
3067..3519), 20 cycles per record, 2,560 opening cycles per batch. `Matches` is threaded from
`record_stage` into `retained_pathK`/`high_stageN` (`C20B/RetainedK.lean`).

## Multiplier-free reply offset

The inverse-permutation source `pairBase + 200·n` (n = index & 1) is computed as
`sub x10,x0,x1 ; andi x10,x10,200` instead of `addi x3,x0,200 ; mul x10,x1,x3` (`pick200` in
`C19B/OpenUndo.lean`), 3 cycles per record.

## Frontier loop

The frontier loop (opening words 4863..4918) sets `x11 = 64` and `x12 = 256` once, then runs a
bottom-tested loop: `lhu; slli; add; addi x20,2; bltu x26,x12` followed by the 13-instruction
unmasked writer (`fieldN 39` at 4871 or `fieldN 46` at 4895) and a closing `bne x20,x21` back to
4866. Cap nodes of an honest trapdoor fit their cap width (`cap_top` in `C20B/HeapTop.lean`: the
nodes below 256 are `pad238` values and nodes 256..511 are hardened with `b = 231`). An element
costs 19 cycles plus the amortized carry (charge 1446/64 instead of 1795/64); see `front_runK` in
`C19B/OpenFinish.lean` and `front_loopK` in `C20B/FrontLoop.lean`.

## Record loop tail in the path block

The per-record path block used to end with `jal` to a shared tail (`addi x18,8; addi x16,-1;
beq x16,x0 → frontier; jal → record head`). The tail now sits directly at the end of the path block
(now 3509..3512) as `addi x18,8; addi x16,-1; bne x16,x0 → 4396; jal → 4863`: 3 instead of 5 cycles per
record and one extra jump after the last record (`rec_more`/`rec_last` in `C19B/OpenRecords.lean`,
`batch_latch` in `C20B/Batch.lean`), −254 cycles per batch.

## Paired retained writers

The ten retained heights are written in five pairs (6,7), (8,9), (10,11), (12,13), (14,15), each
`locate; fieldA; locate; fieldB` (42 words at 3299 + 42k). `fieldA` is the unmasked writer without its
final `addi x23,x2,0`, so the updated bit count stays in `x2`; the locator only touches `x1` and `x27`;
`fieldB` shifts by `x2` (temporary `x3`), writes the new count to `x23` and spills with
`sub x3,x11,x2`. That removes one move per field, 10 cycles per record. Resource side:
`C19B/OpenFieldAB.lean` (`CursorX` holds the count in `x2`) and `pair_pieceN` in `C19B/OpenPath.lean`.
Value side: `C20B/FieldCutAB.lean` describes the intermediate state through its *shadow*
`s.setReg x23 (s.getReg x2)`, which satisfies the ordinary `Streams`/`Emitted` invariants; field B
never reads `x23`, so `Emitted` relative to the real state transfers to the shadow
(`Emitted.unshadow`). `pair_stageN` in `C20B/RetainedK.lean` composes the two.

## First-level setup without the multiplier

The first-level source address `x28 + 13312·(index>>6) + 168` is computed with three shifts and two
adds (`times13312` in `C19B/OpenFirst.lean`) instead of `lui; addi; mul`, and the scratch base 2048 is
`slli x12,x11,5` after `x11 = 64`. The setup block now sits at 4433..4444 with the jump to the unrolled rows at 4445. 2 cycles per record.

## Buddy pointer from the pair read

While the selected pair is read (`readWords`, 4404..4409) `x2` briefly holds `32·n` (n = index & 1);
one `sub x27,x26,x2` there gives `x27 = pair − 32·n`, and the buddy leaf is copied with offsets
200..224 (`= 168 + 32`) instead of recomputing `andi; xori; slli; add` after the inverse call.
`x27` survives the inverse permutation (all registers are preserved) and the salt copy. The record
prologue shrinks by three words (4396..4432), 3 cycles per record. Resource side:
`read_words`/`recover`/`saltWords_run`/`first_bytes`; value side: `select_pair`, `recover_record`,
`OnPair` (now carries `x27 = buddyLow i`) and `buddy_stage` in `C20B/Start.lean`.

## Shift-and-mask locators

The sibling locator of a rebuilt level at height `h` (2^k nodes, h + k = 6) was
`srli x1,x19,h; andi x1,x1,2^k−1; xori x1,x1,1; slli x1,x1,5; add x27,x26,x1`. It is now
`slli x1,x19,5−h; andi x1,x1,(2^k−1)·32; xori x1,x1,32; add x27,x26,x1`, and at height 5 just
`andi x1,x19,32; xori x1,x1,32; add x27,x26,x1`. The bit identities (`bits1`..`bits5` in
`C19B/OpenLower.lean`) are proved bit by bit; `LocCode` packages a locator's facts so `scratchL`,
`lowerL` (C19B) and `locate_stageL`/`heightN` (C20B) take any of them. Heights 1..5 save
1+1+1+1+2 = 6 cycles per record; the path block is now 3067..3502 with the loop tail at 3503..3506.

## Paired lower fields (superseded by sibling subtrees)

Heights 2..5 now build two levels' rows before writing either sibling: rows(2), rows(3),
then `locX; fieldA; locH; fieldB` for heights 2 and 3, and the same for 4 and 5. The
lower level's row survives the upper level's rows because they are written strictly above it
(`rows_keep` in `C20B/LowPair.lean` carries the lower `HeapRow` through `Away`). Its sibling
is addressed from the upper base: `−d` folds into the `xori` constant
(`((x<<3)&480)^(−480) = −512 + ((((x>>2)&15)^1)<<5)`, `offbits2`/`offbits4` in
`C19B/OpenLower.lean`), so the locator still costs four instructions. The paired writers
save one move per pair: 4 cycles per record, and the block shrinks to 3080..3502.

## Sibling subtrees (this revision)

Below height six only the siblings are emitted, so the opening no longer rebuilds whole
levels 2..5 (16+8+4+2 = 30 compressions). Each sibling at height `h` is rebuilt from its own
`2^(h-1)` level-one nodes (1+3+7+15 = 26 compressions), and there are no sibling locators:
every sibling ends at a fixed scratch address, read with `addi x27,x12,-k`.

* A subtree starts at `2048 + 2^(h+4)·(((i>>h) & (2^(6-h)-1)) ^ 1)`:
  `slli x1,x19,4; andi x1,x1,M; xori x1,x1,C; add x10,x26,x1` (`sbits2`..`sbits5`,
  `StartCode` in `C19B/OpenSub.lean`). `x26` stays at the level-one base 2048.
* Each further level reads the row just written: `addi x10,x12,-64k`.
* The value side (`C20B/Sub.lean`) tracks every scratch row written so far as a list of
  `(address, first heap index, count)` facts below the write pointer (`Built`). A level
  writes only at or above the pointer, so earlier rows survive (`HeapRow.away`). The start
  takes a slice of the level-one row (`HeapRow.sub`, `local_address`), and each level halves the
  index until it reaches the sibling `((LENGTH+i)/2^h) ^ 1` (`C20B/SubPath.lean`).

Heights 2..5 drop from 397 to 350 cycles per record (−47) and from 30 to 26 calls. The block is
3080..3267, the retained path 3268..3479 and the loop tail 3480..3483.
