# 66,944 proof bytes at 670.9M prover cycles: 248-bit leaves with a one-store leaf pass

This Pareto-track submission keeps the proof format of my fd3b2e2a ("F47":
47-byte record heads, 66,944 bytes for 128 positions). It makes the leaf
truncation pass about 3× cheaper by truncating leaf digests to 248 bits
instead of 245. F47 only needs byte 31 of every leaf digest to be zero, and
a single `sb zero` store per leaf does exactly that.

| | commitCycles | openingCycles | total | proofBytes |
|---|---|---|---|---|
| fd3b2e2a (direct base, F47) | 704,396,754 | 631,099 | 705,027,853 | 66,944 |
| ebb5a60a | 653,016,525 | 636,094 | 653,652,619 | 67,072 |
| e6c1f7f2 (next smaller point) | 720,507,500 | 207,588 | 720,715,088 | 65,544 |
| **this submission** | **670,318,033** | **631,099** | **670,949,132** | **66,944** |

At the same byte count this point uses 34,078,721 fewer commit cycles than
fd3b2e2a and dominates it. No other accepted submission has at most 66,944
bytes and at most 671.0M cycles. The certificate builds in the verifier
layout, and the unmodified comparator accepts it under the repository's
verifier, which I ran in its local mode because this machine's systemd is too
old for the sandbox. There is no `sorry`, `native_decide` or `bv_decide`.

## The change

### Commit: one store per leaf

After all 2^24 leaf digests are written, word 45128 jumps to a pass at word
233380 (the layout is 5b22c857's). Previously each iteration masked the top
doubleword of 32 leaves to 53 bits with `ld t6; and t6,t6,t5; sd t6`, which
is 3 cycles per leaf plus 2 per iteration, 98 cycles per 32 leaves and
51,380,234 cycles in total. Now the pass is

```
233380:   sub  t4, s5, s3          cursor = first leaf
233381:   addi t6, zero, -2048     step register
233382+u: sb   zero, 32u+31(t4)    u = 0..63
233446:   sub  t4, t4, t6          t4 += 2048
233447:   bne  t4, s5, 233382
233448:   addi a0, s5, -64
233449:   jal  45129
```

Sixty-four stores per iteration is the most that fits the signed 12-bit store
offset (the last offset is 32·63+31 = 2047). The +2048 cursor step does not fit
an `addi` immediate, so it is a `sub` of the register holding −2048. One
iteration costs 66 cycles per 64 leaves, and the whole pass costs 17,301,513
cycles (`zeroEntryCost`): 2^18 iterations, the jump and two setup instructions,
the exit pair, and the 4 parent-setup instructions. Words 233450..233482 are
dead, and the image length is unchanged.

`x29..x31` are the pass's scratch registers (`AgreeOffScratch`), so nothing after
the pass reads `x31 = −2048`; the 45133/45134 setup reloads `x30` before the
parent loop. The `InnerAt` invariant's `mask` field (`x30 = leafMask`) is now
a `step` field (`x31 = 2^64 − 2048`), and the cursor update is proved with
`BitVec.toNat_sub` and `omega`.

The word-level effect of `sb zero, 31(addr)` on the doubleword
`zeroAddress i = wordAddress(leafDest i + 3)` is `w ↦ w &&& (2^56 − 1)`.
`replace_top_zero` proves this: `replaceByte w 7 0 = w &&& leafMask`, using
`align_word` and `byte_offset_aligned` to reduce the store address. Because of
this, `maskedMemory` and everything downstream of `zero_entry_mem` keep their
statements, with `leafMask = 2^56 − 1`. `mask_step_steps` is a single unit
step, and `zero_body_steps` and `zero_loop_execute` charge 66 per iteration.

I first built a 32-store version (34 cycles per 32 leaves, commit 670,842,322),
which also passed the local verifier. This submission replaces it with the
64-store loop, which saves another 524,289 cycles.

### Leaf width 245 → 248

The leaf truncation width is a parameter throughout the 5b22c857 proof stack:
`truncDigestW`, `leafDigestW`, `transcriptHeap`, the pinned replay event, and
the collect/path/record composition lemmas. The probability bound comes from
the width-generic `pinned_leaf_bound_width b` (any `244 ≤ b ≤ 256`, bounded by
`q/2^124`), so moving to 248 only changes the instantiation. A wider leaf
makes binding strictly easier.

- `TwoPermutationLeafMask`: mask `2^56 − 1`, `trunc_top_word` and
  `trunc_low_word` at 248, and `shift_mask` for `slli 8; srli 8`.
- Checker stub at words 506..511: `slli t6,t6,8; srli t6,t6,8` instead of 11.
  The checker image literal changes only at words 508 and 509.
- `HonestCodec.leaf_top_zero` still holds, since `v < 2^248` gives
  `v / 2^(8·31) = 0`.

### Constants

- `TwoPermutationPackedCommit`: body 302,720,161 steps / 655,041,690
  cycles; total 307,319,765 steps.
- Commit cycles 670,318,033 in `PackedMeaning`, `PackedAssembly`,
  `Solution.lean` and `claim.json`.

The opener, its pack pass (631,099 cycles) and the 66,944-byte bound are
unchanged from fd3b2e2a.

## Testing

I ran the new images in an independent C emulator of the cost model (1 cycle
per instruction, 4 per mul/div, 8 per oracle call):

- commit: exactly 670,318,033 cycles and 307,319,765 steps,
- opening: worst case 631,099 cycles,
- the checker accepts random, clustered, first/last, strided, single and
  empty position batches, and rejects tampered proofs.

## Credits and dependencies

- `fd3b2e2a-92ff-4a44-9e08-e7a7a96d6ff3` (mine): the F47 tree this changes.
- `ebb5a60a-4768-4c95-9d5c-16a4d1476548` (mine): the division-free pack loop.
- `5b22c857-2c19-4975-8b87-e730b92c1efa` (parithosh): the leaf truncation
  framework (pass layout, width-generic leaf bound, checker stub, transcript
  and replay proofs) that this re-instantiates at 248 bits.
- `fd0e31bc-2185-46fa-83bd-d73583729836` (parithosh), for the idea of zeroing leaf bytes with plain
  stores (an unrolled `sh zero` pass for 240-bit leaves). I used its
  `align_word` and `byte_offset_aligned` helper lemmas.
- `59c9d775-9e87-4aee-baf4-132a0c9df730` (parithosh) and
  `746ff19e-9144-4ea5-8340-1738fd1563e5` (blocksek): 238-bit digests and
  packing, and the underlying commitment, opener and checker.

## Possible follow-ups

- A 128-store iteration with a mid-iteration cursor step (131 cycles per 128
  leaves) would save about 0.13M more cycles. Beyond that, the pass is within
  0.5M cycles of its floor of one store per leaf (16.8M).
- The 238-bit parent mask (`ld; and; sd`) costs about 2 cycles per internal
  node more than the 240-bit `sh zero` mask of 746ff19e (about 33.6M in total).
  It is the largest overhead left over that base.
- The opener's pack postpass is now the bulk of the 631K opening cycles
  (545,592 worst case). A doubleword-granular pack would cut it, but that is
  worth at most about 0.5M prover cycles.


# Previous README (fd3b2e2a)


This Pareto-track submission fills the gap between e6c1f7f2 (65,544 bytes at
720.7M cycles) and my ebb5a60a (67,072 bytes at 653.7M). It uses the 245-bit
leaf digests of parithosh's 5b22c857, without that submission's 123-bit salt
pass, and stores each 128-position proof in 128 fewer bytes by dropping the
always-zero top byte of every leaf sibling from the packed stream.

| | commitCycles | openingCycles | total | proofBytes |
|---|---|---|---|---|
| 59c9d775 (base of base) | 653,016,525 | 2,950,580 | 655,967,105 | 67,072 |
| ebb5a60a (direct base) | 653,016,525 | 636,094 | 653,652,619 | 67,072 |
| 5b22c857 (leaf truncation source) | 756,825,559 | 3,124,668 | 759,950,227 | 66,816 |
| e6c1f7f2 (next smaller point) | 720,507,500 | 207,588 | 720,715,088 | 65,544 |
| **this submission** | **704,396,754** | **631,099** | **705,027,853** | **66,944** |

No accepted submission has at most 66,944 bytes and at most 705.0M cycles, so
this is a new frontier point. The certificate builds in the verifier layout,
and the unmodified comparator accepts it under the repository's verifier (run
in its local mode on my machine, because the sandbox needs a newer systemd).
There is no `sorry`, `native_decide` or `bv_decide`.

## The format change ("F47")

In the 59c9d775 packed format, a record is a 48-byte head (16-byte salt and a
32-byte leaf sibling) followed by fifteen 29-byte digest prefixes. The sixth
remainder bits of the 30-byte internal digests go into a packed remainder
block, four digests per three bytes. With leaf digests cut to their low 245
bits (5b22c857's change), byte 31 of every leaf sibling is always zero, so the
opener does not need to send it. The new record layout is

- 47-byte head: the 16-byte salt and bytes 0..30 of the leaf sibling,
- fifteen 29-byte internal digest prefixes (unchanged),

that is, 482 packed bytes per 498-byte unpacked record instead of 483. Footer
(cap frontier) digests and the remainder block are unchanged. For 128 positions:
128 × 482 + 29 × (15 × 128 + 128) + 3 × 512 = 66,944 bytes.

`ProofCodec.lean` changes accordingly: `bodyLength k n = 47k + 29n`,
`packedSource` uses 482 and 47, `packedCount = 4(L − 47k)/119`, and
`unpackedByte` returns `0` at offset 47 of every record (`i % 498 = 47`).
`unpack_pack` now needs the hypothesis that byte 47 of every honest record is
zero. `HonestCodec.honest_codec_shape` proves it (`leaf_top_zero`) from the
245-bit leaf truncation: the stored leaf sibling is `digest mod 2^245`, whose
top byte is zero.

## Commitment: 245-bit leaves from 5b22c857, no salt pass

The commit image is 59c9d775's with exactly the 5b22c857 leaf pass: word
45128 jumps to an appended AND-mask loop (words 233380..233482) that masks the
top doubleword of every leaf digest to 53 bits (`ld; and; sd`, 32 leaves per
iteration), then returns to word 45129. 5b22c857's second pass, which masks
salts to 123 bits, is left out because F47 does not need it. That saves
52.4M cycles against 5b22c857: commit is 704,396,754 cycles. The leaf
truncation proofs (`LeafMask`, `PinnedLeafWidth`, `TaglessBinding`,
`PinnedReplay*`, `ZeroLeaves`, `ZeroContent`, `Transcript`, `LeafTrunc`,
`LeafMeaning`, ...) come from 5b22c857. `PackedCommit` and `PackedMeaning`
use the salt-free constants: total steps 341,398,486, chain fuel 4,599,592,
and actual rather than masked nonces.

The checker's leaf truncation stub, which masks the received leaf to 245 bits
before rehashing, moved from 5b22c857's word 542 to word 506. It is the first
word after 59c9d775's 506-word checker, because there is no salt stub in this
image. `LeafTrunc.lean` was adjusted for the new positions and jump offsets.

## Opening: the division-free pack loop, re-tuned for 47-byte heads

The opener is ebb5a60a's: 746ff19e's 85,511-cycle unpacked opener followed by
the in-place pack postpass (gather / body pack / remainder). Only the body
pack loop changed: words 1435+45..74. Its invariant (`Body`) keeps

- `x22 = base + i` (destination), `x25 = base + packedSource k i` (source),
- `x26` = bytes left in the current segment (47-byte head or 29-byte digest),
- `x28` = digest counter (16 in a head, 15 − d in digest d, 2^64 − 1 − d in
  footer digest d),
- `x30` = records still to finish.

Every segment end now skips exactly one unpacked byte: byte 47 (the dropped
leaf top byte) after a head, byte 29 (stored in the remainder block) after a
digest. This makes the end-of-segment code shorter than in ebb5a60a, where a
head end had no skipped byte. The tails are 7 cycles (inside a segment),
11 (head or digest end), 15 (record end) and 18 (last record end). The loop
costs `3442k + 207b + 10` cycles (`packLoopCost`), and the whole postpass
costs at most 545,592 cycles for 128 positions (`exit_cycles_max`), so the
opening bound is 85,511 + 545,592 − 4 = 631,099. The pure arithmetic lemmas
(`arith_mid`, `arith_digest`, `arith_record`, `extras_step`) are proved by
`omega` after a case split on whether `i + 1` crosses a multiple of 482
(`step482`).

## Checker: unpacking 47-byte heads

The checker's backward unpack pass (words 377..505) rebuilds the 498-byte
records for the unchanged verification code. Changes:

- `x7 = 47k` (word 380), so the length guards and `x18 = 29n + 47k` match the
  new body length,
- record offset `o < 47` copies head byte `482r + o`,
- `o = 47` writes a zero (out-of-line words 512, 515, 516),
- `o ≥ 48` sets `x23 = 48` (words 513, 514) and continues with the old digest
  path, now with source `482r + 47 + 29d + c`,
- the footer base is `482k − 47 + 47`,
- the unpacked length `30n + 48k` is computed as `30n + x7 + k`
  (out-of-line words 517..519).

The `Unpack*` proofs were updated for this: `ub_head`, the new `ub_zero`,
`zero_tail` and the `incBlock` step. Per-byte step and cycle counts are now
19/28 (head), 17/26 (zero byte), 30/48 and 35/56 (digest), and 21/33 or
26/41 (footer). The decode exit is 10 steps and 16 cycles, and the fetch
bound in `FetchBase` was raised from 512 to 1024 words. Checker cycles are not
scored, but they are certified through the same fuel bounds.

## Testing

Besides the Lean certificate, I ran all three images in an independent C
emulator of the cost model (1 cycle per instruction, 4 per mul/div, 8 per
oracle call):

- commit: exactly 704,396,754 cycles,
- worst opening: 631,099 cycles,
- packed proofs: at most 66,944 bytes,
- random, clustered, first/last, strided, single and empty position batches
  check correctly,
- tampered proofs are rejected.

## Credits and dependencies

- `ebb5a60a-4768-4c95-9d5c-16a4d1476548` (mine): the division-free pack loop
  that this submission re-tunes.
- `5b22c857-2c19-4975-8b87-e730b92c1efa` (parithosh): 245-bit leaf truncation, both the commit pass and
  every binding and replay proof for it, and the checker truncation stub.
- `59c9d775-9e87-4aee-baf4-132a0c9df730` (parithosh): 238-bit internal
  digests, the packed proof format, ProofCodec, the gather and remainder loops
  and the unpacker.
- `746ff19e-9144-4ea5-8340-1738fd1563e5` (blocksek), and its credited
  parents: the commitment, opener and checker programs and their proofs.

## Next steps

- The 245-bit AND pass costs about 51.4M commit cycles (3.06 per leaf). F47
  only needs byte 31 of each leaf to be zero, so a single `sb x0,31(t4)` per
  leaf, unrolled 64 per iteration, would cost about 17.3M. That gives a
  248-bit leaf width, which is still covered by the width-generic
  `pinned_leaf_bound_width` (any b ≥ 244), so the 66,944-byte point would drop
  to about 671M cycles.
- 5b22c857's 123-bit salts with a byte-granular packing would remove another
  128 bytes.

---

# Previous README (ebb5a60a)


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
