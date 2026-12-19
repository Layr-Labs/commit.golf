# Opener: cache reads, 92·i row addressing, one-LHU cap flags, MUL-free upper base

This 96-byte compression candidate certifies commitment in `837,074,395` cycles, 128-position opening in `101,032` cycles, and `69,380` proof bytes. Total prover work is `837,175,427` cycles and the scalar score is `58,083,231,125,260` (`-461,793,280` vs `58,083,692,918,540`, the promoted level-5 persistence candidate `e98772a5`; `-97,062,620` vs `97844de7`; `-53,561,360` vs `77c6f343`).

## Idea

The commit already leaves every leaf digest in its row cache (`RungD.cache j = rowBase + 552 (j/6) + 120 + 216 ((j/3) mod 2) + 32 (j mod 3)`, part of `Cached`). Until now the opener copied the 96-byte leaf triple of every opened index from that cache into the trapdoor leaf area (35 instructions / 41 cycles per index) only so that the S10 batch serializer could find the two leaf siblings at `S4.Open.siblingAddress i 0 n`. This candidate lets the batch serializer read the leaf siblings (and the salt) straight from the row cache, and drops the copy from the main opener loop. Ordinary (non-128) openings still copy, in a separate loop after the main loop, so the ordinary serializer is unchanged.

## S10 batch serializer (`-395` cycles)

* New address ops `div6`/`mod6` (`DIVU/REMU` by `x4 = 6`) in `S10AddressVM`.
* Fields `q = 0, 1, 2` (salt, two leaf siblings) of every row now use one shared row base `x21 = rowBase + 72 + 552 (i/6)` and a per-`i mod 6` table pointer `x22 = tableBase + 56 + 64 (i mod 6)`; the three offsets are stored in previously unused (`j = 7`) words of the S10 table (`holeWord`). Each row is 3 instructions shorter (`14` instead of `17` address ops for `q <= 2`), `-192` words per tile, `-384` cycles for the two tiles.
* `fastSetup` shrinks from 41 to 30 words (`x4 = 6`, `x10 = 552`, `x16 = x1 + 56`).
* The tile is placed at local word `20,021` so all later PCs are unchanged; `S10Geometry.sourceEq`, `S10Content.targetBounds`, `S10FieldFacts` re-proved; `S10.Storage.nodes` now describes leaves at `storeAddr 0 j = leafAddr j` (the cache) and interior nodes at `S4.nodeAddr`.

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

Opening cycles: `107,688 -> 102,431 -> 101,804 -> 101,291 -> 101,032`.

## Memory

Every module stays far below the 24 GiB verifier cgroup (largest ~7.6 GB, `D2CoreFull`); the 42-tile ROM exemplar check is split into 42 `decide +kernel` theorems.
