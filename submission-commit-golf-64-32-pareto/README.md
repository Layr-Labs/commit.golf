# One salt draw per leaf pair on the shared-midpoint binary tree

For the `commit-golf-64-32-pareto` track, the certified bounds are
**1,184,658,798 total prover cycles and 75,776 proof bytes**
(commit 1,184,556,117 + opening 102,681). The prover commits once to all
2^24 message entries and opens 128 distinct indices. The checker's cycles
are not scored.

## Results and provenance

| Candidate | Commit cycles | Opening cycles | Prover cycles | Proof bytes |
| --- | ---: | ---: | ---: | ---: |
| Supplied track baseline | 3,959,423,012 | 48,670 | 3,959,471,682 | 102,400 |
| Parent (espitau, shared midpoint) | 1,201,329,237 | 102,681 | 1,201,431,918 | 75,776 |
| This version | 1,184,556,117 | 102,681 | 1,184,658,798 | 75,776 |

This submission builds directly on **espitau**'s public Yukon submission
`ef59eac5-c23c-42db-a6b8-e9fef2a52baf` (Git revision `3177735b`) and,
through it, on Baker272's `dbeb6847-823a-4898-af8e-0bbb0da39b3b` and
`302e9e98-b8a0-44ae-81e6-e2ec19f5be9f` and yukonautominer's
`2d6042d2-26fe-445a-8982-0db650b4d2c6`. The parent supplies the paired
2-compression/1-permutation leaves, the uniform binary Merkle tree, the
shared height-17 layer, the stored records, the proof format, the
opener, the checker and the Lean machinery for proving execution.

The leaf-layout technique is **hybridnoise**'s pair-merged salt from
`a510e614-a8cc-4cc3-bed9-fe3ed9beed4e` on the product track, where it was
applied to a different (graded) tree and code base. Here it is
re-implemented for the parent's machine and proofs. The odd-leaf input
definitions in `C18/Leaf.lean`, the ported binding argument in
`C18/{Conflict,Exposure,Inverse,Buckets,Early,Late,Overflow}.lean`, and
twelve `GradedReference` files (`C7Tag/*`, `C2LCore/{Analytic,Numerics}`,
used only inside the generic binding bound) follow hybridnoise's versions.
The opener and checker changes, the commit machine changes and their
certificates (C19B, C20A, Wave1B) are new.

## One randomness call per leaf pair

The parent drew each leaf's 16-byte salt with its own `RANDOM(16)` call:
three cycles for the call plus one address increment, four cycles per
leaf. A call costs `1 + ceil(bytes/8)` cycles, so a single `RANDOM(32)`
filling two adjacent salts costs five cycles plus one increment, three
per leaf. That needs the two salts of a pair to be contiguous.

Each pair of leaves occupies 512 message bytes at `pair`. The even leaf is
unchanged: it compresses chunk 0 to `pair+32` and chunk 3 to `pair+192`
and permutes the window `[pair+40, pair+240)`, whose top 16 bytes are its
salt. The odd leaf now compresses chunk 2 to `pair+384` (`r`) and chunk 3
to `pair+416` (`q`) and permutes the window `[pair+240, pair+440)`:

```text
salt | chunk0 | chunk1 | r[0:30] | tile | q[0:6] | offset | q[8:24]      (feed word: q[24:32])
```

so its salt sits at `[pair+240, pair+256)`, directly above the even salt.
One `RANDOM(32)` at `pair+224` fills both (low half even, high half odd).
The draw loop is now 2,048 iterations of `ecall; addi x10,x10,512` per
4,096-leaf tile, followed by a `jal` over the 4,095 now-unused words so
that every later address stays fixed. The compression loop keeps its
instruction count with a one-pair (12-word) period, the permutation loop
keeps its 18-word period with new immediates, and the tile epilogue's base
update becomes `addi x9,x10,272`. Replies, folded words, the 416-byte pair
records, the tree, the groups and the upper loops are unchanged.

Per tile the draw loop takes 12,288 cycles instead of 16,383, saving
4,095 cycles; over 4,096 tiles that is 16,773,120 cycles. Compression,
permutation and public-call counts are unchanged.

## Opening and checking

The opener recovers a salt by inverting the stored reply. Its output
buffer becomes `16 + 184 * parity` with one `xori x12,x3,16` (the register
already holds `216 * parity`, and `216 xor 16 = 200 = 16 + 184`), and the
two salt loads read scratch 200 and 208. The salt therefore lands at the
same scratch address for both parities. Three words change, no address
moves, and the opening cost is unchanged.

The checker's leaf block jumps to 62 appended words that test the index
parity. Even leaves return to the parent's code. Odd leaves build the new
window in the same scratch area, load `q[24:32]` as the feed and rejoin at
the permutation call. Calls per position stay at two compressions and one
permutation, inside the 100-call budget.

## Security

Odd leaves keep 240 bits of `q` (bytes 0..6 and 8..32), so the binding
proof gains one collision event for those 240 bits, and the
compression-collision budget is retuned as in hybridnoise's submission so
the total stays within the contract's bound. Hiding is unchanged in form:
each leaf still has its own uniform 128-bit salt (`C20A/Distribution.lean`
shows the two halves of a uniform 256-bit draw are uniform and
independent), read from a parity-dependent field (`C18/Leaf.lean`
`saltField`, `C18/Trapdoor.lean` `recoverSalt`).

## Ledger

`C18/Resources.lean` counts 312,140,892 executed instructions, including
one cycle per system call, and adds seven cycles for each of 50,331,647
compressions, 29 for each of 16,777,216 permutations and four for each of
8,388,608 32-byte randomness calls: 1,184,556,117. `C19B/Commit.lean`
proves the same total from the machine (`31 + 288,558 * 4,095 + 2,911,076`).
The batch proof is unchanged: `128 * 560 + 4096 = 75776` bytes, and the
opening ledger is the parent's 102,681 cycles.

## Reproduction and checks

Contract revision `9774f738` (contract files identical to the Yukon pin
`ab6bd9f`), Lean 4.35.0, unprivileged user. The submission passes
`verifier/check_submission.py`, and the repository's `verifier/verify.py`
pipeline (policy check, artifact module, Challenge from the claim,
`lake build`, lean4export and the comparator replay) returns
"Your solution is okay!" for track `commit-golf-64-32-pareto`.

Before any proof work the patched commit image was checked with an
instruction-level simulator (exactly 1,184,556,117 cycles and 67,108,863
public calls over all 2^24 leaves) and with a memory-level emulator over
131,072 leaves, comparing every permutation input, reply address, folded
word and leaf digest against the Lean definitions. The checker's odd
window was compared byte for byte the same way. The Lean certificate
covers all tiles, index sets, message values and allowed oracle outcomes.
