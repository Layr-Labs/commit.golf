# Narrower low siblings: level 1 at 240 bits, levels 2..5 at 238 bits (66,560 -> 66,176 bytes)

On top of the four-pass tree below (git 48e5cfd4). The two lowest stored rows lose their spare bits:

* **Height-1 nodes** were stored in full (256 bits). They are now cut to their low 240 bits (`padLow`), so the level-1
  sibling field shrinks from 256 to 240 bits.
* **Heights 2..5** were stored at 240 bits. They are now cut to 238 bits (`pad238`, as heights 6..8 already were), so the
  level-2..5 sibling fields shrink from 240 to 238 bits.

A record is now 120 + 256 + 240 + 7*238 + 235 + 233 + 4*231 = 3,674 bits (47 aligned words + 666 remainder bits instead
of 48 + 626). The frontier part is unchanged, so the worst case over 128 positions is
`8*(47*128 + 3*256) + (666*128 + 9,984 + 7)/8 = 54,272 + 11,904 = 66,176` bytes (`C4ProofSize.worst_splitLength`).

**Binding needs no new probability.** The witness events are unchanged (`CompressionWitness`: two keys whose replies
agree on 240 bits; `ordinaryCollision`: two distinct 238-bit keys; graded collisions on 9..16). `stepAt_compare` already
maps a `.wide` step to a 240-bit compression witness and a `.narrow` step to an ordinary collision, whatever the
height, and the potential counts every 238-bit key at 2^238 and every other key at 2^240 regardless of height. So
`grade` only moves its thresholds (height 1 -> `.wide`, heights 2..8 and 17..24 -> `.narrow`) and the potential, the
41/18 constant and the hard schedule stay as they are. The one new obligation is on the checker: a `.narrow` step at
height 2 needs both halves of its key below 2^240, so the checker masks its level-1 output to 240 bits.
Hiding is unchanged (same salt, tags and leaf; only the opener's refinement to the new heap was re-proved).

**Programs.**

* Commit: every height-1 row of the 64-leaf group body gets `sh x0,30(x12)` after its call; heights 2..5 use the
  height-6 idiom `lhu x7,28(x12); and x7,x7,x27; sw x7,28(x12)` (x27 = 16383) instead of `sh x0,30(x12)`
  (`C20A/Blocks.rowOps`, `C20A/Bottom.normalized`). This adds 11,776 words to the unrolled group bodies, so the
  height-7 loop is re-rolled from 64 trips of 2,048 nodes to 128 trips of 1,024 nodes (-6,144 words, +128 cycles):
  the image is 259,465 words. Each added group word runs 262,144 times: +24,117,248 + 128 cycles,
  commitment 1,213,662,517 -> 1,237,779,893. Oracle calls are unchanged (50,656,511 compressions, 16,777,216
  permutations, 16,777,216 random draws).
* Opening: the rebuilt height-1 rows are trimmed to 240 bits, the 22 rebuilt internal nodes of the sibling subtrees
  and the final siblings at heights 2..5 to 238 bits (`ld; slli 18; srli 18`), the level-1 field uses the 48-bit
  remainder writer, and every section-A offset after level 1 drops by 8. Per record +111 cycles, no new calls:
  `openSteps = 1428 + 496*k + 22*f + l + 5*(tailBits/64)`, `tailBits = 666k + 46f - 7l`; 138,675 opening cycles
  for the spread batch.
* Check: level 1 masks its output to 240 bits (4 words), level 2 reads a 240-bit sibling and becomes a 238-bit
  step, levels 3..6 read 238-bit siblings; record advance A + 376, remainder + 666. Query budget unchanged (100).

Certificate: 1,237,779,893 commitment cycles, 138,675 opening cycles, 66,176 proof bytes. Totals quoted in older
sections describe earlier versions.

## Lineage and dependencies

This tree is our own Baker272 line: pareto dd7420b9-ce4b-4934-9bde-b5354da5ee81 (git 48e5cfd4, 66,560 B), whose
programs and proofs are the base here, together with our earlier entries 0763d717, 5e4dc873, 9296a42c (pareto) and
b7493507 (product). Upstream of that tree, as declared by dd7420b9: 768df6dc and fb65d904 (yukonautominer; trapdoor layout,
wire format, checker and the Lean certificate structure), 86eb527a (cap tree, weighted check budget), 7bfc8501 and 4f3d2931
(commit image), 1694067f (120-bit salt and direct hiding coupling), 67d72b69 (height-11 hardening) and 7992f32d (idea source
for the commit loop split); see the sections below for the full history of that line. New here: the 240/238-bit schedule of
the low rows in all three programs, the re-rolled height-7 loop, and the spec, codec, ledger and refinement proofs for them.

# Four global commit passes on the no-save fold (commitment 1,213,662,517)

The commit loop makes four passes over all 2^24 leaves (first compressions, salt draws, pair permutations, heap
groups) instead of running every phase tile by tile, so no per-tile setup is left. Commitment 1,213,668,585 ->
1,213,662,517. Oracle calls, commitment and trapdoor values are unchanged. Proofs:
`C19B/{Global,PeriodicG,Tile,Periodic,GroupEnvs,Upper,Commit}.lean` and
`C20A/{Leaf,Prefix,Passes,Bottom,TileCode,HighCode,Bands,Whole}.lean`.

With the opening changes below, the certificate is 1,213,662,517 commitment cycles, 124,067 opening cycles
and 66,560 proof bytes. Totals and commit addresses quoted in older sections describe earlier versions.

# Wide flag reads above the height-1 nodes (opening 124,355 -> 124,067)

On top of the gated scan below. The mark loop stores two flags per index (leaf and height-1 node,
7 cycles per index instead of 9). The flags of the nodes 32..255 are never stored: a scan pair of
such nodes reads each flag as one halfword, word or dword over the height-1 flag bytes below the
node, followed by `sltu` (two more cycles for each of these 112 pairs). The block after the loop
(words 22..143) derives the nodes 31..16 from two dwords each (`ld; ld; add; sltu; sb`) and the
nodes 15..2 as before. The prefix costs 130 + 7k, the scan 1252 + 3m + 3f + l.
Lean: `C19B/OpenDerive.lean` (`lowSum`, `lowSum_spec`, `ld_step`, `wides_effect`, `derived`),
`C19B/OpenMark.lean` (`WideMarks`, `WMarks`: the stored levels), `C19B/OpenScanT.lean`
(`wideHead`, `headP`, `wide_state`, `headP_state`, `ext`), `C20B/MarkLoop.lean`, `C20B/DFST.lean`.
Ledger: `openSteps = 1428 + 385*k + 22*f + l + 5*(tailBits/64)`, attained by the spread batch.
Cut idea: lane 28 (`results/crumbs-opening`, V). Image: `wide.py` after `gate.py`. Proofs: lane 08.

# Gated leaf pairs in the frontier scan (opening 124,483 -> 124,355)

On top of the pair scan below. For a pair k of two height-1 nodes (k = 128..255) the two flags stay
in x4 and x5, and the leaf pair below a node is only run when that node is marked:
`lbu x4; lbu x5; beq x4,x0,+; [leaf pair 2k]; beq x4,x5,+; append; beq x5,x0,+; [leaf pair 2k+1]`.
An unmarked node has two unmarked leaves, so its leaf pair appends nothing. The scan costs
1028 + 3m + 3f + l cycles, where m is the number of marked height-1 nodes, and m is at most the
number of positions. Lean: `C19B/OpenScanT.lean` (`gateB`, `guard_run`, `branch_run`, `gate_run`,
`mk`, `mk_top`), `C20B/DFST.lean` (`scan_guard`, `scan_branch`, `scan_gate`); the mark loop carries
the bound on the number of groups (`C19B/OpenMark.Short`).
Ledger: `openSteps = 1460 + 387*k + 22*f + l + 5*(tailBits/64)`, attained by the spread batch.
Cut idea: lane 28 (`results/crumbs-opening`, gate). Image: `gate.py` after `pair.py`. Proofs: lane 08.

# Upper flags derived after the mark loop, frontier scan per sibling pair (opening 128,967 -> 124,483)

Two changes to the opening prefix, on top of the record loop of step D.

1. The mark loop stores only the three lowest flag levels per index (nodes 512.., 256.., 128..):
   9 cycles per index instead of 21. A straight-line block after the loop derives the flag of each
   node 127 down to 2 from its two child flags (`lhu; sltu; sb`, 378 cycles). -1,158.
   Lean: `C19B/OpenDerive.lean` (`derive_once`, `down_effect`, `derived`); the loop invariant
   `LowMarks` covers three levels, `FullMarks` all levels below the root;
   `C20B/MarkLoop.derive_marks` is the fixed-oracle version.
2. The frontier scan visits sibling pairs instead of nodes. For the pair k (nodes 2k, 2k+1):
   `lbu x1; lbu x2; beq x1,x2,next; addi x3,x1,2k; sh x3,0(x21); addi x21,x21,2`, plus
   `addi x27,x27,1` for ids from 256. Exactly one node of a pair is in the frontier when the flags
   differ, and its id is 2k + flag(2k). Pairs are laid out in order (subtree of 2k, pair k, subtree
   of 2k+1), which is the canonical frontier order. The lookup table is gone. The scan costs
   1540 + 3f + l cycles (f frontier nodes, l of them at heights 15 and 16) instead of 5,890. -3,326
   in the worst case. Lean: `C19B/OpenScanT.lean` (`pick`, `emitP`, `emit_eq`, `pair_run`,
   `scanP_run`, `scannedT`) and `C20B/DFST.lean` (`scan_pair`, `scan_values`). Because the cost
   now depends on the frontier, `C19B/OpenBound.enabled_run` composes two segments: `to_scan`
   (fixed cost, up to word 402) and `to_loop` from that state.

Ledger: `openSteps = 1972 + 384*k + 22*f + l + 5*(tailBits/64)`; the bound is attained by the
spread batch (f = l = 256). Cut ideas: lane 28 (`results/crumbs-opening`, pro=U and scan=B3).
Images: `upper.py`, then `pair.py`. Proofs: lane 08.

# Mark loop without the per-index root flag and bias (opening 129,606 -> 129,222)

The mark loop stored ten flags per index, the last one always the flag of heap node 1, and biased the group
number by 512 before the stores. The root flag is now stored once before the loop (`sb x3,1025(x0)`, word 14) and
the bias is folded into the store offsets `1024 + (512 >> j)`: 21 instead of 24 cycles per index, and the loop
ends at word 35 so no padding word runs (entry branch at word 0 now targets word 8). 3 * 128 = 384 cycles.
`C19B/OpenWalkF.lean` gives the folded walk the effect of the reference `walk`; `LowMarks` (OpenMark) is the
loop invariant below the root and `LowMarks.marks` returns the shared `Marks` once a group was inserted. The
shared definitions used by the checker proofs (`Marks`, `walk`, `walk_effect`, `insert_group`) are unchanged.

# Salt and path constants in spare registers (opening 129,606)

Two more loop constants are set once at the entry (4396..4406, now 11 words): `x8 = 64` and
`x30 = 2^24`; neither register is read anywhere else in the opening image. The salt writer
compares its offset against `x8` and its spill computes `64 - x23` from it, so the per-record
`addi x3,x0,64` is gone and the record starts one word later, at 2943. The path's leaf index
`LENGTH + i` is one `add x26,x30,x19`, replacing a `lui`/`add` pair, and the record tail moves
one word earlier (back branch at 3422, exit jump at 3423). 846 cycles per record body. `Consts` and
`Hi` carry the two new registers; proofs touched: `C19B/OpenStream`, `OpenBody`, `OpenRecords`,
`OpenBound`, `OpenCopy`, `OpenPath`, `OpenRecordProof`; `C20B/Copies`, `Start`, `RetainedK`,
`FieldCutAB`, `InverseCut`, plus pc literals in the record modules.

64*(5958 + 873*128) + 3130*128 + 1411*256 = 64 * 129,606, which the spread batch attains.

# No-save fold with the record rewrite (commitment 1,213,668,585, opening 129,860)

This tree joins two independent lines of work on the two-tile commit program.

**Pair layout (commit and checker).** A pair record is now
`[reply_even 200][fw_even 8][fw_odd 8][reply_odd 200]`. The reply is stored as the permutation returned it, and the
feed-forward word is folded into the digest instead of into the reply. The commit program no longer saves a word before
each permutation: 1,230,445,801 -> 1,213,668,585. A reply starts at `pair + 216*n` and a digest at `pair + 176 + 32*n`
for `n = i mod 2`. The sections below that describe a modified reply, saved words or offsets 168 and 200 predate this.

**Record head (opening).** With the stored reply already equal to the inverse's input, the opener has nothing to
unmask and nothing to restore. The head of the parity-branch record (words 2942..2954) becomes

    2942  ld x19,0(x18); mul x27,x19,x29; add x27,x27,x28; andi x1,x19,1
    2946  bne x1,x0,2949
    2947  addi x10,x27,0; jal x0,2951            even: reply and buddy base at the pair
    2949  addi x10,x27,8; addi x27,x27,-240      odd: reply at pair+216, buddy base at pair-32
    2951  addi x11,x0,200; addi x12,x0,128; addi x13,x0,2; ecall
    2955  salt copy

This drops two loads, one xor and two stores per record: 130,500 -> 129,860 (5 cycles for each of 128 records). The
buddy digest is read at `x27 + 208..232` and the height-one row source constant is `x31 = x28 + 176`. Words 2928..2941
are unreachable; every address from 2955 on is unchanged.

    64*(5956 + 875*128) + 3130*128 + 1411*256 = 64 * 129,860, which the spread batch attains.

Head proofs: `C19B/{OpenPair,OpenUndo}.lean` (cost) and `C20B/{Recovery,Select,InverseCut}.lean` (values).
Certificate: 1,213,668,585 commitment cycles, 129,860 opening cycles, 66,560 proof bytes. Totals quoted in older
sections describe earlier versions.

# Two-tile commit block (commitment 1,230,445,801)

The commit loop body now handles two tiles (8,192 leaves) per iteration: all first compressions, all salt
draws, the pair permutations of tile t and then of tile t+1, and finally the heap groups of both tiles. This
removes one set of phase setups and the latch between the two copies, 8 cycles per block over 2,048 blocks:
commitment 1,230,462,185 -> 1,230,445,801. Oracle calls, commitment and trapdoor values are unchanged. Eight
NOPs at words 172717..172724 keep every later address fixed. Proofs: `C19B/{Tile,Periodic,GroupEnvs,Commit}.lean`
and `C20A/{Leaf,Prefix,Passes,Bottom,TileCode,Whole}.lean`.

With the opening changes below, the certificate is 1,230,445,801 commitment cycles, 130,500 opening cycles
and 66,560 proof bytes. Totals quoted in older sections describe earlier versions.

# Record rewrite steps A and B with the cuts outside the record loop (opening 130,500)

The two groups of opening changes below were made separately on the 135,486 opening and touch disjoint words, so their
savings add: -4,349 (record loop) and -637 (mark loop and frontier writers). Totals quoted in the sections below
describe each group alone.

64*(5956 + 880*128) + 3130*128 + 1411*256 = 64 * 130,500, which the spread batch attains.

## In-place frontier field writers (opening 135,103 -> 134,849)

Both frontier field writers used to compute the advanced bit count in `x2` and copy it back to `x23`
(`addi x23,x2,0`) after the optional spill. They now advance `x23` in place and the spill recovers its
shift amount `64-u` as `(64+r) - (u+r)` from a constant register (`x13 = 103` for the 39-bit leaf field,
`x16 = 110` for the 46-bit internal field; both are dead after the record loop). One cycle less per
frontier element (256 in the worst case), two more once at the loop entry (words 4866..4867).
New modules: `C19B/OpenFieldI.lean` (cost) and `C20B/FieldCutI.lean` (values, same `Emitted` relation).
Frontier ledger: 64*19+5*39 = 1411 per element, entry allowance 704.

## Frontier leaf mask and mark-loop end pointer (opening 135,486 -> 135,103)

- Frontier leaf field: the fixed-offset masked writer `fieldM 0 39` (`and x1,x1,x14`, the 48-bit mask
  the record loop leaves in `x14`) followed by `addi x15,x15,24` replaces the 20-word shift-masked
  writer: one cycle less per leaf element (256 in the worst case).
- Mark loop: the index pointer is compared with an end pointer (`x2 = x13 + 8*x16`) instead of a
  counter; one cycle less per position, one padding word run once (-127).

# Parity-branch record head (opening 131,137)

The loop entry (4396..4404) now also sets three constants that `Consts` records and `Rest` and
`Stable` preserve: `x4 = 2^56-1`, `x29 = 208` and `x31 = x28+168`. The record starts at 2928 with
`ld x19; mul x27,x19,x29; add x27,x27,x28; andi x1,x19,1` and branches on the index parity to one
of two arms of equal cost. Each arm unmasks, inverts and restores its own element with small
offsets from `x27`, so the selected pair's address is computed once; the odd arm lowers `x27` to
the buddy's base minus 32, as the even arm already has it. The salt's high word is cut to 56 bits
by one `and` with `x4`, and the height-one row source is `(i & ~63)*208 + x31`. 853 cycles per
record; the entry costs 3 more once. Proofs: `C19B/OpenPair`, `OpenUndo`, `OpenFirst`,
`OpenRecords`; `C20B/Select`, `InverseCut` and `Recovery` (an `Armed` state at either arm's
unmasking store), `Copies`, `BuildRows`, `Start`.

64*(5953 + 881*128) + 3130*128 + 1539*256 = 64 * 131,137, which the spread batch attains.

# Sibling roots written into their proof slots (opening 132,414)

The three sibling subtrees at heights 3..5 still build their lower levels in scratch, but each
subtree's root is now compressed straight into its slot in the proof stream, and the root's top
word goes to the slow stream from `x1`. The per-subtree copy-out disappears: 863 cycles per
record, 24 less than before. New proofs: `C19B/OpenRoot` (cycle layer) and `C20B/Root`
(root values, `StageX` stages that carry a bound on the stream lag), with `C20B/SubPath` rewritten.

64*(5950 + 891*128) + 3130*128 + 1539*256 = 64 * 132,414, which the spread batch attains.

# Path constants set once (opening 135,486)

`x17` (heap base offset by one node) and `x14` (the 48-bit tag mask) were recomputed in every record. They are now
set once at the loop entry (words 4398..4400, between the index-end computation and the entry jump at 4401), and the
record tail moved up three words: 3 cycles per record less, 3 more once, 135,867 - 381 = 135,486.
`C19B/OpenBody.Rest` also preserves the two registers, `Consts` states their values, and `Piece.keep` / `Stage.keep`
carry them through the record.

64*(5950 + 915*128) + 3130*128 + 1539*256 = 64 * 135,486, which the spread batch attains.

# One proof-cursor bump per record (opening 135,867)

Every field writer in a record used to end with `addi x15,x15,24` (the copies with 8 or 32). A record writes the same
384 bytes of full words in the same order every time, so each writer now stores at a fixed offset from the record's
start and the tail advances `x15` once by 384 (word 3448).

1. Sixteen bumps become one: 15 cycles per record. The record now occupies words 2926..3451; the words it vacated
   are NOPs. Field offsets: salt 0, leaf pair 8, height 1 at 40, heights 2..14 at 72, 96, ..., 360.
2. The loop counted records in `x16` and advanced the index pointer `x18` separately. `x16` now holds the end of the
   index buffer, so the branch at 3450 compares `x18` with it: one more cycle per record. Entry (4396) computes the
   end with `slli`/`add`, two cycles once.

16*128 - 2 = 2,046 cycles per opening: 137,913 -> 135,867. The proof bytes are unchanged.

64*(5947 + 918*128) + 3130*128 + 1539*256 = 64 * 135,867, which the spread batch attains.

Proofs. Cycles: the writers in `C19B/OpenField{AB,M,X}` take the store offset `d` as a parameter; `C19B/OpenPiece`
requires room for a whole record once instead of threading the cursor; `OpenRecords.LiveAt` separates the value of
`x16` before and after `enter_records`. Values: `C20B/Streams.StreamsL lag` states that `x15` is `lag` bytes behind
the full-word stream (`Streams` is lag 0), `C20B/Stage` carries the lag in and out of each part of a record, and
`C20B/Batch` returns it to 0.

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
