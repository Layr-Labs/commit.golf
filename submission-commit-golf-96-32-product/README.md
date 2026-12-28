# Two root cursor updates per 126 tiles

The 96→32 product claim is `Certificate submission 69353 836023484 93585`.
That gives **836,117,069 prover cycles × 69,353 bytes = 57,987,227,086,357**.
The direct parent is @pepedesigner’s Yukon submission
`43419ae3-86b6-49a8-a0da-61308e2885e3` at Git revision
`4921f8fed2c091bb71a80ff829af1e24d5e1392c`. Its `claim.json` records
836,024,873 commitment cycles. The older figures below describe earlier releases.

The commit loop now centers `x22` 1,968 bytes into a region of 84 tile roots,
then handles 42 more roots with a second base. All 84 signed displacements fit
in one `ADDI`. The updates after zero-based tiles 83 and 125 replace three
updates per 126 tiles, saving 1,387 cycles. Reusing the prehash row address
in `x18` and deriving offsets from existing distances shorten the header by
two more cycles. The opening and checker images, proof layout and oracle
operands stay the same. See `D2HeaderStart`, `D2BumpSites`, `RDGroup` and
`RDLoop` under `CommitGolfCandidate/` for the schedule and its accounting.

From the checkout root, run `yukon setup --track commit-golf-96-32-product`
and `yukon run --track commit-golf-96-32-product` on a supported Linux host.

## Earlier release — leaf-loop exit, tile-setup seed, D2 entry, stride and scratch hops

`Certificate submission 69353 836024877 93585` gives **836,118,462 cycles**
and **69,353 proof bytes**: product **57,987,323,695,086**.
Relative to the previous version (`Certificate submission 69353 836024890 93585`,
836,118,475 cycles, described below), this removes **13 commit cycles** without changing the
commitment scheme, the wire format, the opening or check images, or the set of oracle calls and their operands.

* Leaf-loop exit (`R4CommitLeaf`): the Phase-1A latch at word 81949 is `beq x10,x19,+16`, which exits
  straight to the tile setup at word 81953 instead of falling through the NOP at 81951
  (`leaf_latch_back`/`leaf_latch_exit`, `leafLatch c` = 2 steps on the back edge, 1 on the exit).
  Phase 1A takes 50,333,695 steps / 167,774,207 cycles: **-1**.
* Tile setup (`D2HeaderStart`, `RDPrehash`, `RDLoop`): x8 = 4096 survives the prehash (exported by
  `prehash`), so the setup forms x1 = 4608 with one `addi x1,x8,512` instead of `lui x1,1; addi x1,x1,512`.
  The setup is 34 words at 81953..81986 (word 81952 is no longer executed): **-1**.
* D2 entry (`D2Init`, `D2Stream`, `RCHigh`, `RDCut`, `RDCommit`): word 250196 is `jal x0,+12`; the
  stage-8 state already has x5 = 0, x11 = 96, x13 = 0 (the `Env` of `Upper.suffixChain`, now passed on by
  `throughEight`), so the three re-initialisations are skipped: **-2**.
* D2 stride hops (`D2Machine`, `D2StreamROM`, `D2StageRegs`, `D2Pass`, `D2Layer0`, `D2Stream`): every stage
  keeps x27 = 4032 (`LaneRegs.stride`), so stages 1..7 no longer reload it; the header of each of those
  stages ends with a `jal` over the two former reload words (`HopSite`, `prelude l = 2`): **-7**.
* Scratch hop in the top prologue (`R5Prologue`, `RCHigh`): x24 = 7650410528 (set before stage 8) is kept
  by every D2 stage (new `LaneRegs.scratch` field, checked in every stage header), so word 261031 is
  `jal x0,+12` over the three x24 words; the prologue is 4 + 1 + 4 = 9 steps (`prologue_runs`): **-2**.

`RDCut`, `RDCommit`, `RDAssembly`, `Solution.lean` and `claim.json` carry the new totals.
`programs.json` differs from the previous version only in commit words 81949, 81953..81986, 250196,
250759, 251444, 252732, 253995, 256369, 258337, 259738 and 261031.

Use `python3 verifier/check_submission.py` with this directory as argument
for admission. On a supported host use `python3 scripts/run.py --track`
with `commit-golf-96-32-product` or `commit-golf-96-32-pareto` for verification.
The repository's default build does not select 96-byte compression.

## Earlier versions (historical scores)


# Commit prefix, stage-7 header hop and compact cap slots

`Certificate submission 69353 836024890 93585` gives **836,118,475 cycles**
and **69,353 proof bytes**: product **57,987,324,596,675**.
Relative to the base (terrapinelf's ragged-tail re-schedule,
`Certificate submission 69353 836024906 93890`, 836,118,796 cycles, described
in full below and built on newjordan's chain), this removes **321 cycles**
without changing the commitment scheme, the wire format, the check image, or the set of
oracle calls and their operands. All of the base's work is retained unchanged.

* Commit prefix (`R4Image`, `R4CommitBase`, `RungADraw`, `RungAInterface`):
  the twelve prefix words form their constants with `lui`, set x13 to 0 and
  enter with a short `jal`; the random-draw loop latch is a single `beq`
  (back edge 2 steps, exit 1), and the middle block is four ALU words.
  The draw prefix falls from 16,778,262 to 16,778,255 steps
  (58,721,302 to 58,721,295 cycles): **-7**.
* Stage-7 header (`R4Header`, `R4Layers`, `RungAUpper`, `RDCut`): stage 7 is entered
  with a `jal` over ten header words, because stage 6 already leaves x10 and x12
  at the stage-7 row and node addresses (a new `suffixChain` conjunct proves this);
  the remaining header is `addi x19,x12,-1056`. The post-tile stages fall from
  227,350,445 to 227,350,436 steps: **-9**. Commit: **836,024,890** cycles.
* Batch writer cap slots (`S10*`): the cap's mark byte is 8 instead of 1
  (`x25:=8` at word 39322), so each of the 171 cap slots drops its
  `slli x6,x6,3` after the `lhu`; the cap is compacted in place and the finish
  block moves from word 69184 to 69013 (`S10Sites` regenerated). The S10 writer
  falls from 54,938 to 54,767 cycles: **-171**.
* Opening glue (`RDPrelude`, `RDOpenFast`): the boot code and the fast-loop
  initialisation are laid out contiguously so the boot falls into the loop head
  (two jumps removed); `addi x30,276` moves from the shared initialisation to the
  ordinary-mode-only copy initialisation; a full batch leaves the fast loop with
  `x12:=x8; x13:=x9-1024` and jumps straight to the batch writer at word 39320
  (`RDPrelude.batchExit`) instead of going through the restore block. The batch path saves **-7**.
* Per-continuation loop latch (`RDOpenFast`, `RDPrelude`): the boot block,
  fast initialisation and loop head move into padding after the eight binary
  continuations (words 64760-64802). Each continuation now ends with the index update
  `addi x9,x9,8` and `bne x9,x18` straight back to the head (in branch range),
  followed by `jal 69572` for the last index, instead of a `jal` to the shared
  latch at 69570. The ragged group keeps the shared latch and returns through 69577.
  A full iteration costs 303 cycles (304 for the last); rebuild costs at most
  `6 + 303*128 + 25 + 3 = 38818` cycles: **-127**.

`RDCommit`, `RDAssembly`, `RDWriter`, `Solution.lean` and `claim.json` carry the
new totals. `programs.json` differs from the base only in the commit words listed above
(words 3-15, 32784, 32787, 32792-32794, 233736) and the opening words of the
changes above; the check image is byte-identical.

Use `python3 verifier/check_submission.py` with this directory as argument
for admission. On a supported host use `python3 scripts/run.py --track`
with `commit-golf-96-32-product` or `commit-golf-96-32-pareto` for verification.
The repository's default build does not select 96-byte compression.

## Earlier versions (historical scores)

# Re-scheduling the one-shot ragged tile (base)

`Certificate submission 69353 836024906 93890` gives **836,118,796 cycles**
and **69,353 proof bytes**: product **57,987,346,858,988**.
Relative to `ac2e5b31-a4a2-44d3-9d8d-1d5808d43b16`,
this removes **6 cycles** without changing the commitment, the proof format,
or the set of oracle calls and their operands.

* `D2CoreRagged` re-schedules the 64-leaf suffix. Four calls move so that
  each is reachable from its predecessor with fewer pointer-setup
  instructions; one `.rowVia` that re-establishes an already live pointer
  is removed; and one `.ptr`/`.chain` pair whose combined displacement of
  2,040 bytes fits a signed 12-bit immediate is merged into a single `.ptr`.
  The 236 oracle calls and their operands are unchanged and the tile's final
  state is unchanged; only the order of issue and the addressing between
  calls differ. The core falls from 729 to 723 instructions. `RDPlanSpec`
  and `RDGroup` carry the new length and group size. Re-scheduling re-derives the
  addressing between every pair of consecutive calls: of the 236 transitions, 86
  are unchanged and 150 are expressed differently, of which eight change the
  instruction count (seven save one, one costs one) and 142 are equal-cost
  alternatives.
* The suffix is entered only by the terminating branch and is never fallen
  into, so the six freed words come from the unexecuted padding before it.
  `D2ROMSites` and `D2BumpSites` place the core six words later at 210035
  and widen the branch displacement to 3,968; `D2Latch` follows. The finish
  block, the mask restore and the continuation at word 210765 do not move.
  `RDLoop`, `RDCut`, `RDCommit` and `RDAssembly` carry the six cycles
  through the remaining phases; cache construction now uses 176,230,210
  steps and 605,622,103 cycles for 61,341,699 calls.

Only the commit image changes in `programs.json`; the opening and check
images are byte-identical to the base.

# Shared period marker and path-selective triple rebuild

`Certificate submission 69353 836024912 93890` gives **836,118,802 cycles**
and **69,353 proof bytes**: product **57,987,347,275,106**. Both 96-to-32
tracks use the same files. Relative to `567511af-7008-4c4a-b551-be2ea9454b8d`,
this removes **2,281 cycles** without changing the checker or wire format.

* `D2HeaderStart` forms `0xffff3fff` in x28. `RDHash.markerMask` proves
  that the high bits cannot affect masking a zero-extended halfword.
  `D2Latch` compares x23 directly with x28 at each 126-tile boundary.
  The last partial tile moves two words earlier to make room for restoring
  the plain 14-bit mask. `RDLoop` saves `1387 - 2 = 1385` cycles; cache
  construction now uses 176,230,216 steps and 61,341,699 calls.
* `RDOpenFast` dispatches on `(i/3)%16`. Sixteen first-level schedules
  share eight continuations. Each complete group skips the path node at
  all four heights, including the first triple. `RDOpenCover` and
  `RDOpenReads` account for dependencies and all required siblings.
  A full iteration costs 304 cycles and 26 calls, the boundary case 147
  cycles and 12 calls. Rebuild costs at most `40 + 128*304 = 38952`
  cycles, saving 896. The batch writer still costs 54,938 cycles.

# One message cursor and path-selective rebuilding

`Certificate submission 69353 836026297 94786` gives **836,121,083 cycles**
and **69,353 proof bytes**: product **57,987,505,469,299**. Both 96-to-32
tracks use the same files. Relative to `cb751ea0-1fe1-401d-91fc-a49d0d13360e`,
this removes **175,920 cycles**, without changing the check image or wire.

* `D2CoreFull` orders the 350 core calls so a single message cursor at
  12352 suffices. `RDStep` allows a checked signed hop from the live input
  port, and either port may enter a row. The row entry points 3216, 3984,
  4752 and 5520 pair about 4368 in the middle tile of three. Deferred merges
  use row scratch at 2696 and 6376, with third lanes 2760 and 6440.
* Each full tile drops one cursor update. `D2Latch` adds a 4608-byte bias
  once per 126 tiles for the boundary test. The last partial tile needs 18
  extra instructions. `RDLoop.cacheLoop` therefore saves 174762−1387−18 =
  173357 cycles, reaching 176,231,601 steps and 605,623,494 cycles for
  61,341,699 calls. The continuation still begins at word 210765.
* `RDOpenFast` uses `(i/6)%8` to dispatch to eight schedules in existing
  padding. Complete groups omit the opened path's nodes at heights 2, 3
  and 4. They now cost 311 cycles and 27 queries per index. The short
  boundary case costs 147 cycles and 12 queries. `RDOpenCover`, `RDOpenHash`
  and `RDOpenReads` prove coverage of real dependencies and sibling reads.
  Rebuild is at most `40 + 311*128 = 39848` cycles, then the unchanged batch
  writer costs 54,938. The saving is 2,563 cycles.

# Six row restarts per tile, one row advance per three tiles

`Certificate submission 69353 836199654 97349` gives **836,297,003 cycles**
and **69,353 proof bytes**: **57,999,706,049,059** on product. The same
candidate is used on the two 96-to-32 tracks. Only the commit code changes.

* `D2CoreFull` schedules the 32 triples in six stretches. Two intermediate
  pairs use row offsets 5456 and 3248 before the corresponding leaf writes.
  `RDPrehash` and `RDState` establish and preserve the zero third lanes at
  5520 and 3312. `CheckCore` checks liveness, including every later reuse.
* The six starts 6192, 6040, 5088, 2728, 2880 and 3832 pair about 4460.
  `x24` points there in the **middle** tile of three. `RDStep.entryOp`
  subtracts a distance on the first, uses a signed immediate on the second,
  and adds the paired distance on the third. The latch adds 26496 to x24
  only after the third tile. All other row assignments use the live ports.
* To free x30, the L5 center moves to 1936. The last root hash preserves
  `x10`, so `ADDI x29,x10,2032` establishes the next center every 42 tiles.
  The loop branch and jump are at 209169 and 209170. The 64-leaf tail now
  starts at 210049, still reaching 210765. `RDLoop.cacheLoop` costs
  176,404,958 steps / 605,796,851 cycles / 61,341,699 queries.
* Relative to `af1ca0a2-e72e-4c27-8518-f68966bd3d3c`, the saving is
  `1387 × (126 - 42) - 14 = 116494` cycles. Opening, check, proof format,
  query counts, and all code from the tail's final root onwards are unchanged.

For admission, run `python3 verifier/check_submission.py` with this directory
as argument. For full verification use `python3 scripts/run.py --track`
with `commit-golf-96-32-product` or `commit-golf-96-32-pareto` on a supported
host. The ordinary repository build does not select the required 96-byte width.


# One row cursor for the 96-leaf cache loop

`Certificate submission 69353 836316148 97349` gives **836,413,497 prover
cycles** and **69,353 proof bytes**, or **58,007,785,257,441** on product.
This changes only addressing in the commitment image of `5b2399f1`. The
opening and checker images, the row layout, and all hash inputs are retained.

* Set `x24` to row byte 4552 of each 8832-byte tile. Chain nearby addresses
  directly from the live compression ports. `Action.rowVia` checks the old
  port and the sign-extended immediate, then changes just the chosen port.
  In nine places in a full tile, set the next destination before replacing
  the source of a just-finished compression.
* Fifteen of the full tile's remaining row pointers use ADDI from x24. The
  eight far ones use ADD/SUB with five constants: 4248, 3696, 3144, 2960,
  2592. `Action.rowIndex` checks these offsets. The destination slots in the
  existing layout already have enough symmetry; no holes need to be added.
* The fifth distance reuses x20. Instead of a separate sentinel, compare
  the advancing second message center x23 against x26 with BGEU. The first
  crossing occurs at tile 174762. The prelude is still 35 instructions.
* `D2BumpRegs` advances just three registers per tile plus two every 42
  tiles. A 126-tile period needs 126 row advances rather than 272. The
  1387 periods save 202,502 cycles. The branch and jump are at 209253
  and 209254; the 64-leaf suffix still starts at 210063. The 350-query
  and 236-query core schedules are checked by `D2CoreFull` and
  `D2CoreRagged`. `RDLoop` accounts for 176,521,452 steps, 605,913,345
  cycles and 61,341,699 queries including the final root calls and tail.

Run `python3 verifier/check_submission.py submission-commit-golf-96-32-product`
for product admission, or use `submission-commit-golf-96-32-pareto` for
Pareto. For the full verifier run `python3 scripts/run.py --track
commit-golf-96-32-product` or `python3 scripts/run.py --track
commit-golf-96-32-pareto` on a supported host after setup. Both use
96-byte compression and the 30-cycle permutation setting.

## Previous version

# Scratch-window chaining in the first tree layer, on top of two 12 KiB message windows (96-byte compression tracks)

`Certificate submission 69353 836518650 97349` targets **836,615,999 cycles**
and **69,353 proof bytes** (product **58,021,829,378,647**). The base is
`8c59247d` (`Certificate submission 69353 836529573 97349`, below). Only the
first layer of the D2 tree stream (height 8, 21,846 nodes of 2 calls each)
changes; the digest, wire format, opening and checker images are unchanged.

* A height-8 node used to write its first-call output to the destination row,
  store the second tag at `dst+64`, and run the second call there, with an
  extra `SD x10,x0,32` on odd lanes and an `SD x12,x0,64` at the end of the
  stage to clear the stray tags. Now the first call writes to a fixed 96-byte
  scratch window at `scratchBase = 7650410528` (inside the trapdoor region),
  laid out as `[out1 | 0 | tag1 | 0]`, and the second call reads it from
  there. Every lane is the same 10 instructions
  (`SD tag0; ADDI x10; ADDI x12,x24,0; ECALL; ADDI x10,x12,0; ADDI x12,x22,gap;
  ECALL; LHU; AND; SW`), with `x24` holding the scratch pointer.
* `D2Init` now clears only scratch words +32..+56 and +72..+88 (7 stores) and
  jumps to the layer-0 header. A one-word prelude `SD x24,x1,64` after the
  header stores the constant second tag once for the whole layer.
* `D2Layer0` proves the layer: `Inv0` carries the tree state, the done rows,
  the fresh floor and the three scratch facts (zero/tag/zero) across lanes.
  `lane0` reuses `ghostEffect`/`node_frame` from the generic stage, with the
  scratch window as the ghost's chained 96-byte area. Layers 1..7 keep the
  generic `stage`, now indexed by `l.val ≠ 0`.
* The layer-0 stage costs 220,042 steps (was 230,965): 10,923 fewer commit
  cycles, `D2Stream.high` goes from 714,274 to 703,351 steps.
  `RCHigh`, `RDCommit`, `RDAssembly` and `Solution` carry the new totals.
* The trapdoor digest changes (the scratch window lives in the unconstrained
  trapdoor region); the commitment, all opening proofs and the opening cycle
  counts are unchanged.

From the repository root use `python3 verifier/check_submission.py` with
this directory as its argument for admission. Use `python3 scripts/run.py
--track commit-golf-96-32-product` or `--track commit-golf-96-32-pareto`
on a supported verifier host for the respective track. A plain repository
Lake build uses the original 64-byte model, not the required 96-byte model.

## Earlier construction notes (historical metrics)

### Two 12 KiB message windows with a chained second pointer (836,626,922 cycles, base of this version)

`Certificate submission 69353 836529573 97349` targets **836,626,922 cycles**
and **69,353 proof bytes** (product **58,022,586,921,466**). The base is
`14bf401c` (`Certificate submission 69353 836879097 97349`). This version keeps
its digest construction, 4 KiB row windows, wire format, opening, checker and
query counts; only the 96-leaf cacheLoop changes.

* The compression ECALL writes only memory, so `x10` survives it. The second
  message window of a leaf is reached from the first with `ADDI x10,x10,±d`
  (a new `RDStep.Action.chain`, `|d| ≤ 2047`) instead of a fresh address
  computation. `RungA.Kernel.hash` and `RDHash.runHash` now also return
  `x10` unchanged, so a `.hash` step keeps its source port in the `Frame`.
* With chaining, two message centers suffice: x21 at byte 6128 and x23 at
  byte 18416 of each 24,576-byte tile. Ten loop-invariant magnitudes
  (x1,x3,x4,x14,x6,x7,x8,x9,x17,x18 = 6064 … 2736) reach the remaining first
  windows with `ADD`/`SUB` (`RDStep.indexStep`). Every window still has
  exactly one `x10` assignment, so the full core stays 1,002 instructions and
  350 queries. The ragged core is 697 instructions (was 696).
* `D2BumpSites` now advances two message registers per tile rather than four:
  174,762 × 2 = 349,524 cycles saved. The 35-step header at word 81952
  (`D2HeaderStart`) establishes the new `Fixed` invariant at 81987. Tiles sit at
  `81987 + 1009·j + rowWin j + 2·⌊j/42⌋`. `D2Latch` branches at 209399 to the
  ragged tile at 210063. `RDLoop.cacheLoop` costs 606,115,847 cycles
  (176,723,954 steps) including the header and tail. Every PC from 210765
  on is unchanged.
* `D2CoreFull` / `D2CoreRagged` are regenerated (`decide +kernel` on
  `CheckCore`), and the ROM sites (`D2ROMSites*`) are re-checked against the
  new image.

### Four 6 KiB message windows (836,976,446 cycles, base of this version)

`Certificate submission 69353 836879097 97349` targets **836,976,446 cycles**
and **69,353 proof bytes** (product **58,046,827,459,438**). The base is
`a081ef94-92a4-4c8e-a6f5-0cd15aaef003`. This version keeps its digest
construction, 4 KiB row windows, wire format, checker and query counts.

* In the 96-leaf loop only two message addresses per 256 bytes are needed.
  Center each 24-leaf block at byte 3056, the midpoint of 64 and 6048.
  The middle 16 leaves use `ADDI`; the eight outside leaves use `ADD` or
  `SUB` with one of eight loop-invariant magnitudes. Four centers now span
  all 24,576 bytes with no extra instruction on any access. See `RDPorts`,
  `RDStep.indexStep`, `D2CoreFull` and `D2CoreRagged`.
* The contiguous 36-step header at word 81952 establishes the new `Fixed`
  invariant at 81988. `D2BumpSites` advances four rather than six message
  registers, saving 349,524 cycles over 174,762 tiles. `D2Latch` branches
  at 209652 to the unchanged tail address 210064. `RDLoop.cacheLoop` costs
  606,465,371 cycles including the header and tail.
* Opening reuses ABI register x10 = 4096 for x28 = 4416. `RDOpenFast`
  enters the 22-word initializer at 69671; downstream PCs do not move.
  The 42,411-cycle rebuild bound plus 54,938 writer cycles saves one more
  cycle. The batch proof and cap remain byte-for-byte in the same format.


## Baseline `2a2949a4`

### Rebalanced chained heights 8..15 and a five-bit trial tail (69,353 bytes)

The chained schedule for heights 8..15 moves from calls `[2,4,6,8,15,15,15,15]` / widths `[236,234,233,232,230,230,230,230]`
to calls `[2,4,11,11,15,15,11,11]` / widths `[236,234,231,231,230,230,231,231]`. Every height keeps the density
`225·2^230 ≤ calls²·2^width` (`Chained.density`), and the opening-path work is unchanged (`normal_work = 100`, `batch_work = 12,031`).
Heights 10 and 11 shrink by 2 and 1 bits, so a batch record is `4,026` bits instead of `4,029`. Heights 14 and 15 grow to 231 bits, so each of the
171 cap slots is 231 bits. The batch wire is `128·4026 + 171·231 = 554,829 = 8·69,353 + 5` bits: the proof drops 27 bytes, and the last
5 bits of cap slot 170 are completed by the checker's trials. There are now 32 trials instead of 4: `x20 = 32`, and bits 34..38 of the slot's word 3 are patched (`SLLI x6,x19,34`).

- **Commit:** the D2 stream for heights 10, 11, 14 and 15 is regenerated with the new tags and 231-bit masks. Layers 2 and 3 now use the two-word loop gate, because their loop bodies exceed the short branch range.
  - The image is `261,754` words; every later PC moves by `−44`.
  - Commit cycles go from `837,074,395` to `837,375,647` (`+301,252`).
  - Oracle calls go from `78,430,596` to `78,464,047`.
- **Opening:** the S10 serializer is regenerated from its Lean definitions for the new widths.
  - The tile is `25,034` words and the cap is `3,944`; the cap section moves to S10 word 47,048 so the latch `BEQ` stays in range. Exit is `x11 = 69353` (`LUI 17; ADDI -279`).
  - The serializer takes `55,194` cycles (was `55,518`), and the opening total is `97,609`.
- **Check:** 24 immediates change: the length gate, the per-height call/width loads, the slot width, the trial limit and the patch shift.
  - The batch query bound now charges only touched cap pairs. `S5CapPairs.pair_queries` shows that at most 128 of the 171 pairs (those holding a record's bucket) are hashed. That gives `10,368 + 1,408 + upper + 31·24` within the 12,800 budget.

Certificate: `Certificate submission 69353 837375647 97609`.


## Check-free rebuild loop (97,933)

The rebuild loop tests every opened index against the ragged last group (`BLTU x6,x4`, one cycle per index). The index
table is sorted, so one test of the largest index decides it for all of them. After `fastInit` (moved to word 69,667) the
opener loads the last index (`LD x6,-8(x18)`) and compares it with `16,777,200`. If it is smaller, a copy of the loop
without the edge test runs (words 69,698..69,812: load, 7-word head, the four interior levels, pointer update, `BNE`), at
`331` cycles per index instead of `332`, and then jumps to the old loop's mode test at 69,572. Otherwise the opener
jumps to the old loop at 69,455, whose last iteration is then the short ragged one, so that path is cheaper still.
Cost: 5 cycles once, 128 saved. Opening `98,056 -> 97,933` (`-123`).

Proof: `RDOpenFast.lastMax` (sortedness of `indices ps`), `lastIndexLoad`, `interiorRunF`, `fastBodyF`,
`fastIterationF`, and the two-way split in `fastLoopRun`. The old-loop path carries the invariant
`18·cycles <= 396·r + 186·calls`, which prices an interior index at 332 and a ragged one at 146; with the last index
ragged this stays under the check-free bound for a 128-position batch. Rebuild prelude `42,538 -> 42,415`.

## Glue trims (98,056)

Built on `5c42ef9a` (yukonautominer), whose description follows unchanged below. The commit image, the check image, the
proof bytes and every tile and cap word of the opening image are identical; only once-run glue changed. No word moves:
freed words become padding in front of a block whose entry jump is retargeted. Opening `98,074 -> 98,056` (`-18`).

| change | cycles | where |
|---|---:|---|
| `fastSetup` 22 -> 16 words. `x1 = tableBase = 2^36 - 16432` is `SLLI x1,x16,29` (the batch count `x16 = 128` is known) plus one `LUI -8192` reused for `x2 = tableBase + 8192`; `x3 = rowBase - 440` is `LUI 0x60000; ADDI -440; ADD x12` (`x12 = tdBase`). Now at local word 21,003. | -6 | `S10BootCode.fastSetup`, `S10Entry.enter` |
| Exit: `x11 = 69380` as `LUI 17; ADDI -252`. The final `ECALL` is local word 51,000. | -1 | `S10BootCode.exitRegs`, `S10Finish.finish` |
| The rebuild prelude's batch exit (word 37,956) jumps straight to `fastSetup` (global 39,192) instead of through word 18,197. | -1 | `S4.Open.ReadyAtOne.pc`, `RDPrelude.restore`, `S10Entry.enter` |
| The six register clears after the rebuild loop are gone (word 69,574 is now the `JAL` back to 37,951). The writers read only `x12, x13, x15, x16`, and `restoreOps` reads `x8, x9, x16`; `RungA.finishRegs` now lists just `x0, x8, x9, x15, x16`. | -6 | `RungAProgram.finishRegs`, `RDOpenFast.fastFinish/ordFinish/fastLoopRun` |
| `fastInit` 28 -> 26 words (now at 69,429): `x24 = rowBase = tdAddress + 0x60000000` is `LUI x24,0x60000; ADD x24,x8,x24`. | -2 | `RDOpenFast.fastInitOps` |
| Tile latch: `x9` holds the end pointer `indexBase + 1024` instead of a counter, so the latch is `ADDI x13,x13,512; BEQ x13,x9,cap; JAL tile` (3 + 2 cycles for the two tiles instead of 4 + 3). | -2 | `S10Rows.Frame.count`, `S10Loop.latch`, `S10BootCode.expected` |

Totals: rebuild prelude `42,546 -> 42,538`, serializer `55,528 -> 55,518` (16 entry + 2·25,793 + 5 latch + 3 + 3,902 cap + 6 exit).
Certificate (with the check-free loop above): `Certificate submission 69380 837074395 97933`.

## Idea

The commit already leaves every leaf digest in its row cache (`RungD.cache j = rowBase + 552 (j/6) + 120 + 216 ((j/3) mod 2) + 32 (j mod 3)`, part of `Cached`). Until now the opener copied the 96-byte leaf triple of every opened index from that cache into the trapdoor leaf area (35 instructions / 41 cycles per index) only so that the S10 batch serializer could find the two leaf siblings at `S4.Open.siblingAddress i 0 n`. This candidate lets the batch serializer read the leaf siblings (and the salt) straight from the row cache, and drops the copy from the main opener loop. Ordinary (non-128) openings still copy, in a separate loop after the main loop, so the ordinary serializer is unchanged.

## S10 batch serializer (`-395` cycles)

* New address ops `div6`/`mod6` (`DIVU/REMU` by `x4 = 6`) in `S10AddressVM`.
* Fields `q = 0, 1, 2` (salt, two leaf siblings) of every row now use one shared row base `x21 = rowBase + 72 + 552 (i/6)` and a per-`i mod 6` table pointer `x22 = tableBase + 56 + 64 (i mod 6)`; the three offsets are stored in previously unused (`j = 7`) words of the S10 table (`holeWord`). Each row is 3 instructions shorter (`14` instead of `17` address ops for `q <= 2`), `-192` words per tile, `-384` cycles for the two tiles.
* `fastSetup` shrinks from 41 to 30 words (`x4 = 6`, `x10 = 552`, `x16 = x1 + 56`).
* The tile is placed at local word `20,021` so all later PCs are unchanged; `S10Geometry.sourceEq`, `S10Content.targetBounds`, `S10FieldFacts` re-proved; `S10.Storage.nodes` now describes leaves at `storeAddr 0 j = leafAddr j` (the cache) and interior nodes at `S4.nodeAddr`.

## Row flag mark with an immediate (`-128` cycles)

Each row marked its cap flag with `SRLI x8,x28,7; ADD x6,x24,x8; SB x25,0(x6)`. `x24` is the constant flag base 512, so `SB x25,512(x8)` stores to the same byte: one instruction less per row, −64 per tile. Rows shrink by one word; the tile now starts at local word 19,893 (setup at 19,866) and still ends at 46,236. Lean: `S10Schedule.markCode`, `S10Rows.finalMark` (address from `smallAddr`).

`fastSetup` also built `x2 = tableBase + 8192` with seven `ADDI/SLLI` words although `x1 = tableBase` is already set; it is now `LUI x2,2; ADD x2,x1,x2` (−5 cycles, setup 22 words at 19,871).

## Cap pointers bumped once per 35 slots (`-333` cycles)

Every cap slot ended with `ADDI x19,x19,capBytes p` and `ADDI x28,x28,48`. Slots are now grouped by 35: within a group `x19` stays at `proofBase + capOut p` (the byte containing the group's first bit) and the slot's bit offset `capOff p = (230·35⌊p/35⌋ mod 64) + 230·(p mod 35)` (≤ 8,113 bits, inside `emit`'s 8,192-bit window) rides in the `SD` immediates; the pointer-table load becomes `LD x12, 48·(p mod 35)(x6)` with `x28 = capBase + 1680·⌊p/35⌋`. Only slots 34, 69, 104, 139 bump (`x19 += 1000/1008`, `x28 += 1680`) and slot 170 moves `x19` to the final flush word (`+888`): 9 `ADDI`s instead of 342. The cap code shrinks to 4,138 words and now starts at 47,093 (`capInit` at 47,086, still reached directly by the tile loop's exit branch). Lean: `S10CapCode` (`capOut`, `capOff`, `capBump`), `S10Cap.capBumpRun`, `CapFrame.out/lookup` restated with the group base; `emit` was already general in the in-window offset.

## Upper-group base without `MUL` (`-259` cycles)

Each row computes the upper-level base `(⌊i/3⌋ >> 7)·6144` (and the same for the second 7-bit group) with `SRLI x21,x28,7; MUL x21,x21,x11` (5 cycles). Since `6144 = 4096 + 2048`, this is now `SRLI x21,x28,7; SLLI x6,x21,11; SLLI x21,x21,12; ADD x21,x21,x6` (4 cycles, `x6` is free at that point because it only fed the pointer `x14`). Two groups per row: −2 cycles per row, −128 per tile, −256 for both tiles. `x11 = 6144` is no longer needed, so `fastSetup` drops its three `x11` words (−3 cycles, 27 words). The rows grow by 4 words, so the tile moves to start at local word 19,829 (setup at 19,802) and still ends at 46,236; word 8 jumps to 19,802 and the latch `JAL` returns to 19,829. Per-row extra (non-unit) cycles drop from 15 to 9 (`REMU`, `MUL` 92·i, `DIVU` by 3). Lean: `S10Schedule.addressOps` (j=0 branch), `fixed` without `x11`; `S10FieldFacts` needs `maxRecDepth 40000` for the two affected fields (`facts3`, `facts10`).

## Cap flags with one `LHU` (`-513` cycles)

Each of the 171 cap slots used to load its two mark bytes with two `LBU`s and form `8*(l+2r)` (`LBU, LBU, SLLI, ADD, SLLI, ADD`). The two bytes are adjacent and 2-aligned (`512+2p`), so one `LHU` yields `l + 256 r`; `SLLI 3; ADD x28` then gives the pointer-table entry at `x28 + 8 l + 2048 r`. To keep that collision-free the pointer table gets stride 48 bytes per slot (`x28 += 48`): entry `(p,l,r)` is data word `6p + l + 256r`, injective because `6` divides none of 255, 256, 257 (`S10Table.capWord`; `S10Cap.capWordAt` checks the four cases). The table grows from 684 to 1,278 words and sits in front of the unchanged slot table, so `tableBase` (and every row constant) is unchanged; only `capBase`/`dataBase` move down by 4,752 bytes (`68,719,450,080`). Per slot: 4 words instead of 7. The cap code now lives at 46,760..51,231 with `capInit` at 46,753; the tile loop's exit `BEQ` jumps there directly (`S10Core.alternateFar`), so no cycle is spent on the move. `S10Cap.loadFlags` proves the halfword load from `R4.getHalfword_bytes`.

## 92·i row addressing (`-512` cycles on top of `97844de7`)

Instead of `x21 = rowBase + 72 + 552·(i/6)` (one `DIVU` by 6 and one `MUL`), field `q = 0` computes `x21 = (rowBase - 440) + 92·i` with a single `MUL x21, x8, x10` (`x10 = 92`); the table hole words absorb the difference (`holeWord m = old(m) + 512 - 92·(m mod 6)`, always non-negative). One instruction and 4 cycles less per row, `-256` cycles per tile; tile moved to local word `20,085`, `fastSetup` to `20,055`.

## Dead legacy entry removed (`-115` cycles)

The 128-position entry still ran the 13-word legacy register setup and the 101-word legacy pointer table (plus two jumps) before `fastSetup`; nothing after the S10 `Frame` depends on those registers or bytes (the slot table is read from the input bytes, `fastSetup` only reads `x15`). Local word 8 is now `JAL 20055` directly: entry is `1 + 30 = 31` cycles instead of `146`. `S10BootCode.bootRegs` is `hFinal abiRegs fastSetup`; `bootKnown` re-checks every frame register.

## Opener (`-4,862` cycles)

* Main loop head is now `LD x19; DIVU x6, x19, x3` (`x3 = 48`) followed by the old 6-op half-group setup; the 35-word copy and the `SRLI` are gone. Body `148/367 -> 113/329` steps/cycles (ragged `88/181 -> 53/143`).
* After the loop: `ADDI x6, x0, 128; BNE x16, x6, copy` (2 cycles in batch mode). Ordinary mode runs the old copy block in its own loop (`ordIteration`), then joins the cleanup.
* Covers: `seen` now only contains rebuilt nodes at levels `1..4`; `full = seen ∪ leaves` is what the ordinary reads need (`copiedStep`, `noLeaves`). `RungD.BatchReads` (new) takes leaf siblings from `cache`; `batchReads` proves it from `Cached.leaves` (the row cache lies above the untouched `5,335,159,072` boundary). `RebuildRun` returns `BatchReads` for batch and `Reads` for ordinary openings.

Opening cycles: `107,688 -> 102,431 -> 101,804 -> 101,291 -> 101,032 -> 100,699 -> 100,566 -> 98,174 -> 98,074`.

## Memory

Every module stays far below the 24 GiB verifier cgroup (largest ~7.6 GB, `D2CoreFull`); the 42-tile ROM exemplar check is split into 42 `decide +kernel` theorems.

## Masked tail chunks (98,174)

The last partial 64-bit word of every serialized field and cap slot no longer clears its high bits: stored nodes at
levels ≥ 2 are `storeReply` outputs (reduced mod `2^wireWidth`), so the bits above the field width are already zero.
`S10Chunk.chunkOps` uses `LD x20` (r = 0), `LD; SLLI; OR x20` (r+n < 64) or a single `SRLI x20,x6,64−r` (r+n > 64).
The mask fact (`S10.Good = Masked ∧ CapMasked`) guards only the cursor/output-byte half of the opener invariant and is
discharged for honest trapdoors in `RDBatch` (`levelsMasked`, `treeMasked`, `rawMasked`, `rawCapMasked`).
Rows −1,078 words per tile (×2), cap −236 words; the exit sequence moved to local word 50,995.

## Grouped row bumps and x1-based cap init (98,074)

`x19` is bumped once per 4 rows (`S10Schedule.lead`, `rowOff`; the emit window is now 16384 bits), −48 words per tile
(×2). The cap pointer `x28 = tableBase − 10224` is built as `LUI −2; ADDI −2032; ADD x1` (3 words instead of 7).
