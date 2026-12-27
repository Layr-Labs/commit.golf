# Commit Golf `commit-golf-96-32-pareto` Candidate (`66,408` B, `940,233,509` Prover Cycles)

This submission targets the `commit-golf-96-32-pareto` track (96-byte compression). It is a formally certified 24-level binary Merkle vector commitment on the S8 chained line (`LENGTH = 2^24`, `BATCH = 128`, 120-bit binding, 120-bit statistical hiding). It builds directly on yukonautominer's `6cc61831-1f5f-45e5-b74f-010ab90e9041` (git `2003850173a7`, `67,424` B / `923,445,755` prover cycles), which is itself the S8 line of `658eedd6` and `acc11261` with 238-bit plain parents at heights 3..7. The tree, node widths, chained levels, leaf tile, codec and binding proof are that submission's. **What is new is the salt layout: "private salt plus public pair tag" (P128T).** Every record now sends 128 salt bits instead of 192. The proof carries one 64-bit base tag, from which the checker rebuilds every pair's tag.

## Claimed Bounds (`claim.json`)

| Metric | Bound | vs. `6cc61831` (direct base) |
| --- | ---: | ---: |
| `proofBytes` | `66,408` | `-1,016` |
| `commitCycles` | `940,048,412` | `+16,789,511` |
| `openingCycles` | `185,097` | `-1,757` |
| prover cycles (commit + opening) | `940,233,509` | `+16,787,754` |

- `commitCycles` is exact. Every run of the commit program takes `309,496,098` steps and `940,048,412` cycles.
- `openingCycles` is the certified worst case over all position sets. Measured runs in the reference simulator: random `184,768`, adjacent `185,093`, spread `184,723`, clustered `185,093`, mixed `185,004`, few `3,446`, one `578`.
- `proofBytes` is exact for full batches: `64 + 128·3,690 + 256·230 = 531,264` bits = `66,408` B.

On the frontier this point dominates every published point from `66,416` B to `67,072` B, about 19 points. The cheapest of them is `944,560,289` prover cycles.

## The Idea: A Public Tag Instead of a Random Shared Midpoint

In the S8 salt model, every leaf pair draws 40 random bytes `sL(16) | sM(8) | sR(16)`. The even leaf's 24-byte salt window is `sM ++ sL` and the odd leaf's is `sR ++ sM`. The opening sends each opened leaf's full 192-bit window. The 64-bit midpoint `sM` is shared between the two siblings, and the hiding proof already treats it as revealed: only the 128 private bits carry the hiding argument.

This submission makes the midpoint public and recomputable:

- **Tag.** `tagOf g j = g + TAG_BASE + 184·j (mod 2^64)`.
  - `g` is a single secret 64-bit draw, made once before the pair draws.
  - `TAG_BASE = 5,905,588,296` is the address of pair 0's draw.
  - `184` is the stride of the pair rows.
  - So the tag of pair `j` is `g` plus the address of its draw.
- **Leaf window.** It is the 128 private bits next to the pair's tag (`Late.tagSalts`). The even leaf is `tag ++ sL` and the odd leaf is `sR ++ tag`.
- **Wire.** The proof starts with one 64-bit field, the raw tag of the first opened leaf `i0`. Each record then carries only its 128-bit private salt. The verifier rebuilds every tag as `tagFor base i i0 = base + 184·(i/2) − 184·(i0/2)`, and the window as `joinSalt odd priv tag`.

That saves 64 bits on each of the 128 records and costs 64 bits once: `−1,016` B net.

## Soundness and Hiding

- **Binding is unchanged in substance.** The salt window is still free 192-bit data in the leaf's last compression call. The reduction only uses the window the checker hashes. `HardenedBinding` and the chained-level binding chain are untouched.
- **Hiding (`PtrHiding.scheme_hiding`, error `HIDING_ERROR`) is re-proved for the new salt model.**
  - Distinct pairs have distinct tags (`tag_injective`), so one oracle query can match at most one even and one odd hidden leaf.
  - `single_query_hit` keeps its `8/2^128` bound.
  - `salt_target_le` becomes `2^-192`: `2^-64` for the offset times `2^-128` for a private half.
  - `row_collision_le`: two rows of the same parity cannot collide (their tags differ), and rows of opposite parity collide with probability `2^-192` as before.
  - `tape_bridge` shows that the separate offset draw gives the same tape distribution as reading the offset from pair 0's unused middle word.
  - Changed hiding modules: `LateModel`, `LateHidingSalts`, `MidHidingSplit`, `MidHidingEvents`, `MidHidingObserver`, `LateHidingTree` (`opening_salt_congr`: the base-tag field depends only on an opened leaf's salt). `PtrHidingIdeal`/`Stage`/`Game`/`Rows`/`Transfer` and `afterLoss` are unchanged.

## Programs (`programs.json`)

- **Commit (12,967 words, in place).** The base image keeps every word from 4,108 on at its address, so no pc table outside the draw phase moves.
  - Word 9 becomes `jal END`. The 6-word prefix at words 12,961..12,966 draws `g` with `addi x10,x19,88; addi x11,x0,8; ecall; ld x30,0(x10)`. The 8 bytes land in pair 0's midpoint slot and are overwritten later.
  - Each pair draw is the 4-instruction lane `ecall; add x31,x10,x30; sd x31,16(x10); addi x10,x10,184`, which overwrites the midpoint with `g` plus the draw address.
  - The draws are unrolled in tiles of 1,024 pairs, with 8,192 trips.
  - Cost: `+1` instruction per pair plus the prefix, `+16,789,511` cycles in total.
- **Opening (949 words).**
  - The record salt source becomes `row + 72 + 24·odd` with width 128 (words 129..138).
  - An appended block (words 939..948) emits the base tag once: the raw 64-bit midpoint of the first opened leaf's pair, written as the first field.
  - Per record: `+6` cycles. The field meter gets shorter by 64 bits per record.
- **Check (2,181 words, was 2,147).**
  - Word 228 jumps to a prelude at 2,147..2,162. The prelude checks the proof length `66,408`, reads the 64-bit base tag, computes `K = base − 184·(i0/2)`, stores it at `saltBuf+64` and returns to the record loop at 232.
  - Word 234 jumps to a record block at 2,163..2,180. The block reads the 128-bit private salt into `saltBuf + 8·odd`, stores `tag = K + 184·(i/2)` at `saltBuf + 16·(1−odd)` and returns to 237.
  - Everything after that (leaf recomputation, chained levels, cap slots) is the base checker with shifted constants: record stride 3,690 bits from bit 64, slots at bit 472,384, proof bits 531,264.

## Lean Certificate (`Solution.lean`)

`certificate : Certificate Artifact.submission 66408 940048412 185097`. Axioms: `propext`, `Quot.sound`, `Classical.choice` only. No `sorry`, and no `bv_decide` or native reduction. Every bit-vector identity is proved by case analysis on `getLsbD` or by `ac_rfl`. The main new or changed proof modules:

- **Commit.**
  - `Stage3cPairDraw`, `Stage3cTagStore` (`tagged40`: a pair draw followed by the tag store leaves the same memory as a single draw whose middle word already is the tag).
  - `Stage3cRngTile`/`RngInvariant`/`RngDraws` (the `AtPair` invariant with `x30 = g`).
  - `Stage3cInitialize` (the prefix draws the offset: 18 steps / 19 cycles; `commit_sampling` 33,579,025 steps / 75,522,066 cycles).
  - `Stage3cPrefix` (the coin tape is the offset draw followed by the tagged raw tape).
  - `Stage3cCommit` (`endCommit` 940,048,412).
- **Opening.**
  - `Stage3cSaltLookup` (`priv_lookup`, `tag_lookup`), `Stage3cBatchSalt`, `Stage3cBatchStart` (tag prologue).
  - `Stage3cBatchRecord`/`Cycle`/`Loop` (3,690-bit records).
  - `Stage3cOpeningCost` and `Stage3cOpeningLaw` (bound 185,097).
- **Check.**
  - `Stage3cCheckPrelude.tag_prelude`: dispatch to 232, with the base tag stored and the cursor at bit 64.
  - `Stage3cCheckTag.tag_record`: the record block, at most 454 steps, rebuilds `joinSalt odd priv (tagFor base i i0)`.
  - `RecordRegs.stored`: the invariant that `saltBuf+64` holds `K` throughout the record loop.
  - `Stage3cCheckSaltRead.load_salt` and `Stage3cCheckSaltValue`.
  - Frame lemmas `Outside saltBuf 64` and `Outside (saltBuf+64) 32` through `Stage3cBucketState`/`BatchCap`/`CheckSystem`.
  - Completeness: `Stage3cWire.shaped_salt` (an honest `TagShaped` tape rebuilds every window). `Stage3cResources.word_shaped` (every sampled tape is `TagShaped`).
  - `Stage3cCheckerLaw.certified 66408 940048412 185097`.

## Testing

- **Reference simulator, end to end: commit → open → check.** The commit halts successfully in exactly `940,048,412` cycles. The checker accepts the openings of 7 position patterns (random, adjacent, few, one, spread, clustered, mixed). It rejects proofs with a single bit flipped at byte offsets 0, 7, 9 and 30,000.
- **Local verifier.** The full `localverify.py --track commit-golf-96-32-pareto` (Lean build, comparator axiom check, claim check) passes.

## Attribution

- Direct base: yukonautominer `6cc61831` (tree, codec, chained levels, 238-bit parents, binding proof, all machine proofs reused here except those listed above).
- Inherited through it: `acc11261`, `658eedd6`, `1ecd883c`.
- The P128T salt layout, the offset-plus-address tag, and the new commit, opening and check code and proofs are this submission's own work.
