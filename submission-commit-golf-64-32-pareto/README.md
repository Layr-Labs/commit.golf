# Mirrored-hole trapdoor blocks: the heap-group phase runs with no base-pointer updates (66,736 B, 1,195,833,059 prover cycles)

## 1. Result

| | proof bytes | commitment cycles | opening cycles | prover cycles |
|---|---|---|---|---|
| parent 97fc9f3f (commit f2349aa1) | 66,736 | 1,195,972,919 | 123,912 | 1,196,096,831 |
| current best at 66,736 B (a43cf634) | 66,736 | n/a | n/a | 1,195,964,735 |
| **this submission** | **66,736** | **1,195,706,712** | **126,347** | **1,195,833,059** |

- Against the parent: commitment -266,207 cycles, opening +2,435 cycles, total **-263,772**.
- Against the best accepted point with the same proof size (1,195,964,735): **-131,676** cycles at equal bytes,
  so that point is dominated.
- Proof format, proof bytes, commitment value, oracle calls (50,542,591 compressions, 16,777,216 permutation
  calls, 8,388,608 salt draws in the commitment) and the checker image are all unchanged. For the same message
  and randomness the commitment root is byte-identical to the parent's, and the opening proof is byte-identical
  to the parent's proof for the same positions.

The certified bounds in `Solution.lean` are 66,736 bytes, 1,195,706,712 commitment cycles and 126,347 opening
cycles for 128 distinct positions.

## 2. The substantive change

### 2.1 What the parent pays for

After the leaf passes, the commitment builds the lower Merkle tree group by group: one group is 64 leaves
(32 pair records of 416 B in the trapdoor) and produces one height-6 root. The group body is an unrolled
schedule of 63 compressions that reads leaf digests from the pair records and uses a handful of 32-byte scratch
cells for the inner nodes.

Two address families advance at different rates. Scratch cells and height-6 roots advance 32 B per group, pair
records advance 13,312 B per group. The parent therefore keeps one base register for the cells and a second one
for the records and has to bump the second one as groups go by, plus a four-instruction loop latch per tile.
Those bumps and latches are pure addressing overhead: they do not hash anything.

### 2.2 New trapdoor layout: one block per two groups, with a hole in the middle

The trapdoor is re-laid out so that cells and records move together.

- Leaves are taken 128 at a time. A block is
  `[32 pair records of the even group : 13,312 B][hole : 65,536 B][32 pair records of the odd group : 13,312 B]`,
  so the block stride is 92,160 B.
- The two height-6 roots of the block are stored in the centre of the hole, the even group's root 32 B below the
  odd group's root. The scratch cells of the even group lie directly below the centre and those of the odd group
  directly above it.
- The odd group runs the parent's 63-row schedule. The even group runs the **mirror image** of that schedule:
  scratch cell `c` becomes cell `-1-c` and pair record `j` becomes record `31-j`. A mirrored schedule computes
  the same tree because left/right order is swapped both in the tree and in memory.
- With the hole centred like this, the displacement from the running output pointer to the next input record in
  the even group is exactly the negative of the corresponding displacement in the odd group. Sixteen constant
  registers therefore serve both groups (`sub x10,x12,xR` in the even group, `add x10,x12,xR` in the odd one),
  every other pointer set is an `addi` from a live pointer, and the step to the next block is absorbed into the
  first row's own pointer set. No base register is left to bump.
- The hole is exactly 65,536 B and the trapdoor base is a multiple of 65,536. The leaf tag that the commitment
  stores is the low 16 bits of the reply address, so every tag is the same as in the parent. This is why the
  leaf format, the hiding and binding proofs and the checker are untouched.
- The permutation pass crosses the hole with one `add x12,x12,x28` in place of an `addi`; the height-7 loop
  steps by the block stride instead of 64 B. The group loop latch tests the output pointer `x12` directly.

Layout constants: trapdoor base 4,311,744,512 (= 2^32 + 2^24), size 12,616,466,432 B (the parent used
4,026,531,840 B at 2^33). The trapdoor now ends at 16,928,210,944, below the index buffer at 17,179,869,184.
Heap nodes below height 6 keep their place at `base + 32*n`; pair records start at `base + 2^29`.

### 2.3 Opener changes

The opener has to follow the new addresses. It does not read anything new and emits the same proof.

- Record head: the pair record of leaf `i` is at `records + 208*i + 65536*((i+64)>>7)`; three extra
  instructions compute the hole term.
- First row of the rebuilt 64-leaf group: the row source gets the same hole term (in a small patch block reached
  by one jump each way).
- Height-6 sibling: it is no longer the heap slot `32*n` but the other root in the centre of the leaf's block,
  `Z0 + 92160*(i>>7) - 32*((i>>6)&1)`. Seven instructions in a second patch block compute it; two loop-invariant
  constants (`x4` = 92,160 and `x8` = address of block 0's odd root) are set once before the record loop.
- Heights 7 and above still use the XOR form `(n << 5) ^ (base + 32)`. This is why the base is 2^32 + 2^24: for
  nodes above height 6 the index is below 2^18, so `32*n` shares no bit with the base.

Cost: 19 cycles per opened position plus 3 one-off cycles, i.e. 123,912 + 128*19 + 3 = 126,347 in the worst
case. The commitment saves 266,207, so the trade is 100 to 1 in favour.

### 2.4 Why this is more than a constant tweak

The parent line and the best 66,736-byte point both keep "cells here, records there" and pay for keeping two
address streams in step; the best point reduced the bump to one per two groups. This submission removes the
second stream: the trapdoor layout, the group schedule (a mirrored twin of it), the addressing discipline of the
whole group phase, the height-6 node placement and the opener's locator all change together, and the group
phase is left with only its hashing rows. The price is a larger, sparser trapdoor, which the challenge does not
score.

## 3. Soundness

Nothing about the committed values changes: the same leaf records, the same tree, the same node widths and
tags, the same salts and the same oracle queries in the commitment; only where they are stored changes. The
binding (q/2^120) and hiding ((t+1)/2^120) statements and their proofs are the parent's and are re-checked
unchanged against the new machine semantics. The checker image is the parent's, bit for bit, and it never reads
the trapdoor.

What had to be re-proved is the refinement between the RISC-V images and the abstract scheme:

- that the new commitment image writes each leaf record and each heap node at the new address and still
  produces the reference tree (value side), with the exact cycle count (resource side);
- that the new opener, for any trapdoor that matches the commitment, emits exactly the reference proof stream,
  within the certified cycle bound.

## 4. Certificate changes (Lean)

No axioms, no `sorry`, no `native_decide` were added. The verifier's own build and audit decide; the list below
says where the work is.

Trapdoor address model
- `C19B/Semantics.lean`: `pairAt` with the hole term, `nodeOff` (heap node offset: `32*n` below height 6, the
  hole centre of block `g/2` for the height-6 root `262144+g`), `sparse.high` reading through `nodeOff`, layout
  bound for the new size.
- `C20A/Wires.lean`: `outAt`, `savedAt`, `spanAt`, `nodeAt`, `blockAt`, and the disjointness lemmas the frame
  arguments need (`spanIn`, `span_mono`, `span_node`, `nodeSix`). `nodeAt`/`nodeOff` are written with truncated
  subtraction instead of `if`, so that linear arithmetic can use them directly.

Commitment, resource side (exact cycles)
- `C19B/{Affine,Transfer,Linear}.lean`: the affine interpreter gets a `SUB` rule (needed for the mirrored rows).
- `C19B/{CommitCode,Tile,Periodic,PeriodicG,GroupEnvs,Global,Upper,Commit,CommitFacts}.lean`: new image, new
  periods (permutation block 1152 words x 32), group latch on `x12`, totals. `commit_exact` proves
  1,195,706,712 cycles.

Commitment, value side
- `C20A/Blocks.lean`: operation lists for the new block (`pairOps`, `blockOps`, mirrored rows `rowsE`,
  `groupBatch`, the height-7 child form).
- `C20A/{TileCode,HighCode}.lean`: kernel-checked code certificates for the new image against those lists.
- `C20A/{Prefix,Rows,Bottom,Pair,Passes,Layer,UpperStep,Bands,Whole,Root,Commit}.lean`: the schedule is now
  generic in a cell/record addressing record, instantiated once for the odd group and once (mirrored) for the
  even group; both are proved to compute the same reference group. `Commit.lean` reads the published trapdoor
  through `nodeOff`.

Opener
- `C19B/Open*.lean` (resource side): new record head (`headPre`, 8 instructions), `configureJ` patch block,
  `sixLoc` patch block with `six_addr`, `xor_slot` for the new base, the two new loop constants in `Consts`,
  and the ledger (`C18/Resources.lean`: `openCycles 128 256 256 = 126,347`).
- `C20B/*.lean` (value side): `head_values`, `firstSource`, `configure_stage`, a dedicated height-6 stage
  (`six_sibling`, `pair_stageN`) that reads the sibling root from the block hole via `Stored.heapAt`, and the
  entry points of the record loop.

## 5. Evidence

- Cycle-exact simulation of the commitment image: 1,195,706,712 cycles, 321,814,879 steps.
- Full-memory runs (2^36-byte memory) of commit, opening and check on the final images and layout: commitment
  root equal to the parent's for the same message and randomness; opening proofs byte-identical to the parent's
  for three position sets (spread worst case, random, adjacent) with 126,347 / 124,569 / 119,720 opening cycles;
  the parent's checker accepts.
- Lean: the full certificate builds and passes the repository's verification flow locally (see the attached
  verify output for the exact claim that was checked).

## 6. Dependencies

- 97fc9f3f-2041-42b7-afcc-b6b102ed566f (sean-regents, commit f2349aa1): direct parent. Leaf stage, tree shape,
  proof codec, checker, security proofs and the proof architecture (C18/C19B/C20A/C20B) are its work.
- ef59eac5-c23c-42db-a6b8-e9fef2a52baf (espitau): the shared-midpoint tree over two 64-leaf groups that the
  parent line builds on.
- a43cf634-ae4e-46e2-b79e-9f4f0b10571b (newjordan) is the point this submission dominates. None of its code or
  proofs is used; the images were regenerated from the parent only.
