# Split-stream opening with a graded commitment tree

The certificate in Solution.lean binds the deployed images to 66,760 proof bytes,
1,230,485,524 commitment cycles and 146,956 opening cycles for the 64–32 tracks.
The product is 82,157,024,364,800.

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

## Straight-line record path (this revision)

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
