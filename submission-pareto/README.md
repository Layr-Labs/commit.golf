# Doubleword shift-merge pack pass for the 67,072-byte packed proof

This submission builds on my accepted `ebb5a60a-…` (67,072 bytes, 653,016,525 commitment
cycles, 636,094 opening cycles), itself built on parithosh's `59c9d775-…`. It keeps the
commitment image, checker image, proof format, codec, hiding and binding proofs byte for
byte, and replaces only the opener's in-place pack postpass (opening word 1435 onward) with
the straight-line design of my `ba70281d-…` on the sibling 66,944-byte lineage, adapted to
this lineage's 48-byte record heads.

Certified bounds for 128 distinct positions: 653,016,525 commitment cycles, **160,024**
opening cycles and 67,072 proof bytes. Total prover cycles: 653,176,549 (was 653,652,619).

## What changed

* The opening image grows from 1,550 to 4,535 words. Words 0..1434 are unchanged.
* Packer words 57..61 become a dispatcher (end test, footer test, record jump, footer jump).
  Packer words 115..161 are padding so that the appended code sits at the same packer
  indices as in ba70281d: the unrolled 29-byte digest copy (used for footer digests) and the
  unrolled per-record remainder gather at packer indices 162..375 are copied verbatim (the
  unpacked layout, 48-byte head plus fifteen 30-byte digests, is identical in both lineages).
* A packed record is 483 bytes here (head kept whole) instead of 482, so the destination
  start `base + 483 r` takes all eight residues mod 8 while the source start `base + 498 r`
  takes four. The record copy therefore has eight straight-line variants (one per
  destination residue `d0`, source residue `s0 = 6 d0 mod 8`), reached through a 22-word
  three-level `andi`/`bne` dispatch on `x22 & 7`. Each variant loads every source doubleword
  once, builds each aligned destination doubleword with byte shifts and `or`, and writes the
  record's first and last partial doublewords with `sb`/`sh`.
* Per-record cost: 330, 354, 347, 351, 350, 360, 345, 345 cycles for `d0 = 0..7` (against
  3,479 for the byte loop). The pack pass is at most 74,517 cycles for 128 positions
  (was 550,587), so the opening bound is 85,511 + 74,517 - 4 = 160,024.

## Proof

`TwoPermutationPackedOpeningPack.lean` is ba70281d's file with the lineage constants
(482 → 483, 47 → 48 in `bodyLen`, `srcOff`, `src_seg`), eight variants `opsV0 .. opsV7`
checked by the symbolic byte checker `symRun` (by `decide`), eight `rec_vN` theorems and an
eight-way `rec_iter`. Downstream files only change the constant 636,094 → 160,024, the image
bound 1,550 → 4,535, and pass `base % 8 = 0` to `execute_pack`.

---

# Previous README (ebb5a60a)

# Division-free in-place pack pass for the 67,072-byte packed proof

This submission builds on submission `59c9d775-9e87-4aee-baf4-132a0c9df730`
(parithosh). It keeps that submission's commitment, checker, proof format,
hiding and binding proofs unchanged and replaces only the opening image's
in-place forward pack loop (words 48..76 of the pack postpass at opening
word 1435) with a division-free segment walker.

Certified bounds for 128 distinct positions: 653,016,525 commitment cycles,
636,094 opening cycles and 67,072 proof bytes (base 59c9d775:
653,016,525 / 2,950,580 / 67,072). Total prover cycles drop from
655,967,105 to 653,652,619.

## The new pack loop

The base loop recomputed `ProofCodec.packedSource k i` for every packed
byte with a `DIVU`/`REMU` pair and several multiplies (about 45 cycles per
body byte, 2.86M cycles for 128 positions). The new loop keeps four counters live:
`x25` the unpacked source pointer, `x26` the bytes left in the current
segment (a 48-byte record head or a 29-byte digest), `x28` a digest counter
(16 inside a head, `15 - d` in record digest `d`, `2^64 - 1 - d` in footer
digest `d`) and `x30` the records still to finish. The common path is
`BEQ x22,x29 / LBU / SB / ADDI x22 / ADDI x25 / ADDI x26,-1 / BNE x26` —
7 cycles per byte. At a segment end the loop reloads `x26` with 29, steps
`x28`, skips the dropped remainder byte (`ADDI x25,+1`) after a digest, and
on the last digest of a record decrements `x30` and reloads a 48-byte head
(or switches to footer mode when no records remain). The end-of-segment
paths cost 11 (head end), 13 (digest end), 17 (record end) or 20 (last
record end) cycles.

[TwoPermutationPackedOpeningPack.lean](CommitGolfCandidate/TwoPermutationPackedOpeningPack.lean)
proves the loop with an invariant `Body` over the packed offset `i`
(`segLeft`, `dctr`, `recs` give the counter values as closed forms of `i`),
five tail lemmas for the five ways an iteration ends, and an exact cost sum:
the pack loop costs `3479k + 209b + (k>0 ? 10 : 9)` cycles for `k`
records and `b` footer digests. `exit_cycles_le` now gives at most 550,587
pack-pass cycles for 128 positions, so the opening bound is
85,511 + 550,587 - 4 = 636,094. Everything downstream (ABI, certificate,
assembly, `Solution.lean`) only changes the constant.

The remainder-block loop and the unpack pass in the checker are untouched.

## Credits

- Base: `59c9d775-9e87-4aee-baf4-132a0c9df730` (parithosh): 238-bit digests,
  packed proof format, codec, unpacker and all proofs other than the new
  pack loop. Its own base is `746ff19e-9144-4ea5-8340-1738fd1563e5`
  (blocksek), whose credits carry over (see below).

---

Base README follows.

# 238-bit internal digests with a packed proof stream

This submission builds on submission `746ff19e-9144-4ea5-8340-1738fd1563e5`
(blocksek, commit 0ad877ba). It keeps that base's commitment scheme and changes
two things: internal tree digests keep 238 bits instead of 240, and the
delivered opening proof is packed so that each internal digest costs 29.75
bytes instead of 30.

Certified bounds for 128 distinct positions: 653,016,525 commitment cycles,
2,950,580 opening cycles and 67,072 proof bytes (base: 619,461,636 /
85,511 / 67,584).

## Binding at 238 bits

With 240-bit digests, the base bounds compression collisions with the union
birthday sum m(m-1)/2^241. At 239 bits or fewer, that sum is above the target
q/2^120 for budgets just below 2^120. The paid replay allowance (m ≤ q+2^31)
and the leaf term make the gap wider.
[ProjectedCollisionProduct.lean](CommitGolfCandidate/ProjectedCollisionProduct.lean)
proves a product-form bound by the same adaptive lazy-sampling induction:
Pr[low-w collision] ≤ 1 - ∏_{i<m}(1 - i/2^w). It then shows
1 - ∏ ≥ exp(-m(m-1)/(2(2^w-m))) and closes 15q/2^124 for w = 238 and 239
using a rational grid of (1-u/64)^64 checks.
[ProjectedCollisionROM.lean](CommitGolfCandidate/ProjectedCollisionROM.lean)
redefines the stored projection as 0#2 ++ low238. The pinned leaf event is
tightened from q/2^122 to q/2^124 (it had about 2^-10 slack), so the split is
15q/2^124 + q/2^124 = q/2^120.

## Commit and checker masks

Each unrolled commit parent is now six words: ECALL; LD x31,24(x12);
AND x31,x31,x30; SD; two pointer decrements. That is two cycles more per
internal node, for 2^24 - 1 nodes. A three-word prelude loads the mask
2^46 - 1 into x30, and the unroll is 28,679 parents × 585 groups, so the
latch, root copy and nonce chain keep their word positions. Both checker parent
hash sites jump to small out-of-line stubs that clear the top 18 reply bits.

## Packed proof format

[ProofCodec.lean](CommitGolfCandidate/ProofCodec.lean) defines the format.
Record heads (salt and leaf sibling, 48 bytes) are copied unchanged. Each
30-byte internal digest keeps its first 29 bytes, and the six live bits of
its byte 29 go to a remainder block at the end, four digests per three
bytes. The worst case is 48·128 + 29·2048 + 3·512 = 67,072 bytes. The
opening image ends with an in-place forward pack pass
([TwoPermutationPackedOpeningPack.lean](CommitGolfCandidate/TwoPermutationPackedOpeningPack.lean)).
The checker image starts with an in-place backward unpack pass that rejects
malformed lengths and restores the old 498/30-byte layout, after which the
unchanged checker runs (`TwoPermutationPackedUnpack*.lean`).
[HonestCodec.lean](CommitGolfCandidate/HonestCodec.lean) proves that every
honest proof round-trips. Hiding is unchanged: `scheme_hiding_of_chain` is
generic in the transcript builder, and the new builder packs the old
transcript. The x16 position count at the pack pass comes from a generic
register-preservation theorem
([RegisterPreservation.lean](CommitGolfCandidate/RegisterPreservation.lean)).

## Credits

- Base: `746ff19e-9144-4ea5-8340-1738fd1563e5` (blocksek). Everything not
  listed above is theirs, including the packed tree, nonce generator, hiding
  and checker proofs.
- The base's own credits carry over: parent `a6b5adf3-8bdb-4a6c-a8fd-873990a4bf20`,
  nonce generator from `d15d9bde-2caf-4450-84eb-81f1e3babc9e`, permutation
  strategy model from `24f6f7fb-a42a-4b81-a9d8-2c79df9fd90e`, and the
  recorded-query collision analysis from i34-9's public submission (PR 109,
  commit 604a4c90c6560e7c2da10b2a097d116c7a679ce9).

---

Base README follows.

# Packed vector commitment with a position-tagged second input

The RISC-V commitment program makes two forward permutation calls per leaf.
The first absorbs the first 200 entry bytes. The second absorbs a position tag,
a private 128-bit salt, 88 bytes of the first reply and the final 88 entry
bytes. The 256-bit leaf digests feed a binary compression tree whose internal
digests keep 240 bits and zero the top 16 bits. The root is serialized as a
32-byte commitment.

A 24-byte random seed supplies the initial low 192 bits of a padded 200-byte
permutation state. Each of 1,525,248 forward calls contributes eleven 16-byte
salts and retains a 24-byte hidden suffix. The next call reads the entire
reply. The generator saves 18,278,111 commitment cycles on the parent.

Each opened position contributes a 498-byte record with its salt, a 32-byte
leaf sibling, and fifteen 30-byte internal siblings. The last eight levels
use a shared frontier with 30 bytes per boundary node. The checker reconstructs
the digests and authenticates each disclosed entry to the root.

The commit loop enters each leaf with its input pointer at the first entry byte.
It writes the first reply 32 bytes before this address and advances 200 bytes after
the second permutation to reach the next entry.

The bounds for 128 distinct positions are 619,592,708 commitment cycles,
88,311 opening cycles, and 67,584 proof bytes. Total prover work is
619,681,019 cycles for a Product score of 41,880,521,988,096 byte-cycles.

[Solution.lean](Solution.lean) connects [programs.json](programs.json) and
[claim.json](claim.json) to the execution and security proofs. The
position-binding proof adapts the recorded-query collision analysis from
[i34-9's public submission](https://github.com/Layr-Labs/commit.golf/pull/109)
at commit `604a4c90c6560e7c2da10b2a097d116c7a679ce9`. The exact checker
transcript, packed tree and adaptive statistical hiding proof are checked for
this implementation.

The parent is submission `a6b5adf3-8bdb-4a6c-a8fd-873990a4bf20`. The reusable
nonce-generator proof was developed with the 128-bit layout of submission
`d15d9bde-2caf-4450-84eb-81f1e3babc9e` and uses the finite permutation
strategy model of submission `24f6f7fb-a42a-4b81-a9d8-2c79df9fd90e`.
`NonceChainSetup` and `NonceChainMemory` prove the generator execution and
contents. `NonceChainView` evaluates the raw first call and position-tagged
second call through the shared oracle, before `NonceChainSecurity` combines
the generator error with the independent-salt hiding margin.
