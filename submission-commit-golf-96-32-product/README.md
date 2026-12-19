# Opener reads leaves from the commit row cache; no per-index leaf copy

This 96-byte compression candidate certifies commitment in `837,074,395` cycles, 128-position opening in `102,431` cycles, and `69,380` proof bytes. Total prover work is `837,176,826` cycles and the scalar score is `58,083,328,187,880` (`-364,730,660` vs `58,083,692,918,540`, the level-5 persistence candidate it builds on).

## Idea

The commit already leaves every leaf digest in its row cache (`RungD.cache j = rowBase + 552 (j/6) + 120 + 216 ((j/3) mod 2) + 32 (j mod 3)`, part of `Cached`). Until now the opener copied the 96-byte leaf triple of every opened index from that cache into the trapdoor leaf area (35 instructions / 41 cycles per index) only so that the S10 batch serializer could find the two leaf siblings at `S4.Open.siblingAddress i 0 n`. This candidate lets the batch serializer read the leaf siblings (and the salt) straight from the row cache, and drops the copy from the main opener loop. Ordinary (non-128) openings still copy, in a separate loop after the main loop, so the ordinary serializer is unchanged.

## S10 batch serializer (`-395` cycles)

* New address ops `div6`/`mod6` (`DIVU/REMU` by `x4 = 6`) in `S10AddressVM`.
* Fields `q = 0, 1, 2` (salt, two leaf siblings) of every row now use one shared row base `x21 = rowBase + 72 + 552 (i/6)` and a per-`i mod 6` table pointer `x22 = tableBase + 56 + 64 (i mod 6)`; the three offsets are stored in previously unused (`j = 7`) words of the S10 table (`holeWord`). Each row is 3 instructions shorter (`14` instead of `17` address ops for `q <= 2`), `-192` words per tile, `-384` cycles for the two tiles.
* `fastSetup` shrinks from 41 to 30 words (`x4 = 6`, `x10 = 552`, `x16 = x1 + 56`).
* The tile is placed at local word `20,021` so all later PCs are unchanged; `S10Geometry.sourceEq`, `S10Content.targetBounds`, `S10FieldFacts` re-proved; `S10.Storage.nodes` now describes leaves at `storeAddr 0 j = leafAddr j` (the cache) and interior nodes at `S4.nodeAddr`.

## Opener (`-4,862` cycles)

* Main loop head is now `LD x19; DIVU x6, x19, x3` (`x3 = 48`) followed by the old 6-op half-group setup; the 35-word copy and the `SRLI` are gone. Body `148/367 -> 113/329` steps/cycles (ragged `88/181 -> 53/143`).
* After the loop: `ADDI x6, x0, 128; BNE x16, x6, copy` (2 cycles in batch mode). Ordinary mode runs the old copy block in its own loop (`ordIteration`), then joins the cleanup.
* Covers: `seen` now only contains rebuilt nodes at levels `1..4`; `full = seen ∪ leaves` is what the ordinary reads need (`copiedStep`, `noLeaves`). `RungD.BatchReads` (new) takes leaf siblings from `cache`; `batchReads` proves it from `Cached.leaves` (the row cache lies above the untouched `5,335,159,072` boundary). `RebuildRun` returns `BatchReads` for batch and `Reads` for ordinary openings.

Opening cycles: `107,688 -> 102,431`.

## Memory

Every module stays far below the 24 GiB verifier cgroup (largest ~7.6 GB, `D2CoreFull`); the 42-tile ROM exemplar check is split into 42 `decide +kernel` theorems.
