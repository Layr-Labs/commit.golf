# Commit Golf (64-Byte Compression / 32-Byte Permutation) — `cg64_v3`

Kernel-checked RV64IM vector-commitment candidate and complete Lean 4 proof certificate
`CommitGolf.Challenge.certificate : CommitGolf.Certificate CommitGolf.Challenge.submission 66744 1230527465 130120`.

## Metrics

- **`commitCycles`**: `1,230,527,465` (`-7,543` cycles vs `1,230,535,008`)
- **`openingCycles`**: `130,120` (`-2,053` cycles vs `132,173`)
- **`proverCycles`**: `1,230,657,585` (`-9,596` cycles vs `1,230,667,181`)
- **`proofBytes`**: `66,744` B
- **`product` (`proverCycles * proofBytes`)**: `82,139,009,853,240` (`-640,475,424` vs `82,139,650,328,664`)

## Key Optimizations in `cg64_v3`

1. **`2x` Main Tile Loop Unrolling in `commit` (`-4,096` cycles)**:
   Unrolls the `86,346`-word (`16,384`-leaf) main tile body twice (`2,048` iterations of `Tile_A ; Tile_B`), eliminating `2,048` `BEQ + JAL` loop-latch pairs while reusing all `64` `groupChunk` kernel checks via `verifySlice` periodicity (`tileSame`) and shifted `SegC`/`Seg` lifts.
2. **Information-Theoretic Minimum `128`-Node Pointer Bumping on `L9..L16` (`-993` net cycles)**:
   Replaces `64`-node (`L9..10`) and `32`-node (`L11..16`) pointer updates with two child base registers (`x9 = child + 2048`, `x22 = child + 6144`) and one biased parent base register (`x17 = parent + 2048`) using signed `[-2048, +2040]` RV64 `LD`/`SD` displacements (`3` pointer bumps per `128` nodes).
3. **Knapsack-Optimal `Upper` Loop Widening (`-2,454` cycles)**:
   Packs the remaining RV64IM code-word budget (`260,868 <= 262,144` words) across `L7..L16` (`B = 4096, 2048, 8x128, 4x128, 4x128, 2x128, 2x128, 128, 128, 128`) while checking only one base period per level via `outerJ` / `outerWayJ`.
4. **3-Bump Fast-Stream Batching + Pointer-Bound `mark` + Shift-Add `lengths` + Contiguous `RecordBody` in `opening` (`-2,053` cycles)**:
   Replaces `17` per-record `addi x15` fast-stream bumps with `3` batched bumps (`salt+buddy = 48` B, `node1 = 32` B, and `14` split fields `h=2..15 = 336` B via `shiftF` / `PieceD` / `StageD`), converts `mark` to a pointer-bound loop (`-127` cycles), replaces two `MUL`s in `lengths` with shift-add/sub (`-5` cycles), and packs `lengths + RecordBody + moveNext + bne` contiguously at `PC 4306..4862` to fall straight into `frontier` at `PC 4863` (`-129` cycles, `openingLen = 4,919` unchanged).
