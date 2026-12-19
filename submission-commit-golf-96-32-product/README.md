# Persisted level-5 nodes: 48-leaf half-group opener rebuild

This 96-byte compression candidate certifies commitment in `837,074,395` cycles, 128-position opening in `107,688` cycles, and `69,380` proof bytes. Total prover work is `837,182,083` cycles and the scalar score is `58,083,692,918,540` (`-2,703,461,080` vs `58,086,396,379,620`, the frontier at `7cee8c3`).

## Idea

The opener used to rebuild, for every opened index, the whole 96-leaf tile subtree (levels 1..5: `32+16+8+4+2 = 62` compression calls) because the commit phase only persisted tree levels `>= 6` into the trapdoor. The commit tile loop already *computes* both level-5 nodes of every tile (they are the two inputs of the tile's level-6 hash), but kept them in a scratch row (`mem 768/800`) that was overwritten by the next tile.

This candidate writes those two level-5 nodes directly into their canonical trapdoor location (`Late.nodeAddress 5 (2t)`, `2t+1`, i.e. trapdoor row `5,335,159,072 + 96 t`), so the trapdoor satisfies `Cached 5` instead of `Cached 6`. The opener now only needs to rebuild the 48-leaf *half* tile that contains the opened leaf (levels 1..4: `16+8+4+2 = 30` calls); the sibling level-5 node comes straight from the trapdoor.

## Commit side (`+4,170` cycles)

* New tile-plan action `ptr5 src off` (`RDStep`): sets `x10`/`x12` to `x29 + imm5 g off`, where `x29 = 5,335,159,072 + 4032*(t/42) + 2016` and `imm5 g off = (96 g + off + 2080) mod 4096`, `g = t mod 42`. All 42 phases of the 96-byte row stride fit a signed 12-bit immediate around the shared base, so every tile still uses exactly one ADDI per pointer (no extra instruction in the 1,002-word tile core).
* The tile cores `D2CoreFull`/`D2CoreRagged` replace the scratch row `mem 768/800` by the new memory space `.l5` (`RDFacts`), and `CheckCore` re-verifies both plans with the extended fact language (`fiveFacts`, the zero lane `Padding 5 t 2` read from the gaps invariant).
* Every 42 tiles, the rotate block gains `ADD x29, x29, x30` (`x30 = 4032`), i.e. 2 extra words at the wrap (`D2BumpSites`, `D2Latch`, `D2BumpRegs`). Tile `j` of the 126-tile unrolled loop is at `81,981 + 1016 j + 2 (j/42)`.
* Because the tile ROM grows by 4 words, the loop back-edge and the ragged tile move; all later code is shifted by `+64` words to keep the 64-word alignment of the upper passes (`S5*`, `R4*`, `RCHigh*`, `D2Stream*`, `RDCut`...). The `x29/x30` initialisation lives in a 6-word appendix in the alignment gap, reached by one JAL from the original init.
* ROM site certificates: `D2ROMSites` now checks 42 exemplar tiles (one per phase `g`) by `decide +kernel` and proves the other 84 by chunk comparison with the tile 42 positions earlier (`copyListed`).
* Invariants: `RDStateBase.State` gains `fives` (level-5 nodes `j < 2k` already stored), `RDGroup.Kept` gains the separation of the L5 row, and `RDCut.Ground`/`RDCommit.Final` now conclude `Cached 5`.

Commit cycles: `837,070,225 -> 837,074,395` (`+4,170`: 3 setup words, 2 words per 42-tile wrap x 4,161 wraps, minus layout slack).

## Opener side (`-43,136` cycles)

* `RDHalf`: half-group frontier lemmas (`halfSize h = 2^(5-h)`, `halfBase`, `inHalf`, `halfFront`), a direct port of `RungAGroup` to 48-leaf groups truncated at level 4.
* `RDOpenView`: covered cells now live at levels `< 5`, the untouched trapdoor region starts at `5,335,159,072`, and node reads assume `Cached 5`.
* `RDOpenHash` / `RDOpenReads`: parent rows read children from the half-group frontier; proof reads at level `>= 5` come from the trapdoor (`Cached.stored`).
* `RDOpenFast` rewrite of words `69,491..69,883`: head computes `hg = i/48` (`SRLI x6, x22, 4` etc.), interior half-groups run levels `16/8/4/2`, the ragged half-group `hg = 349,525` runs `6/3/2/1`; loop tail and cleanup moved to `69,605..69,613`, rest padded with NOPs. Per-index cost `707 -> 370` cycles.
* `RDCache.calls48`: `publicCalls 5` per index is `30` (ragged: `12`); `calls_le` extended.

Opening cycles: `150,824 -> 107,688`.

## Unchanged

Proof bytes (`69,380`), S10 batch serializer, checker image, binding/hiding arguments and the commitment oracle-call count (`78,430,596`).
