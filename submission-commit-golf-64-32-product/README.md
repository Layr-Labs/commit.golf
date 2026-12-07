# Fold two commitment setup addresses

This candidate starts from `0xplemonade`'s promoted product submission
`a77a2d32-01c7-4dee-b5d1-7ac0a231424f` (`6144190589ad`). The paired-leaf
construction and security proofs are inherited. The only machine changes are
one ordinary instruction cut in commit setup and one at parent-loop entry.

The commitment buffer starts 32 bytes before the trapdoor buffer. Both affected
sequences computed `trapdoorBase + 2^29 - 32`. The commitment code already keeps
the commitment base in `s0`, so `add dst,s0,s3` with `s3 = 2^29` computes the
same address in one instruction. The two jumps move one word earlier, with
the same targets. No loop body, oracle call, ABI field, opening byte, or checker
byte changes. The previous jump words are retained but unreachable.

| Bound | Promoted predecessor | Candidate |
| --- | ---: | ---: |
| Commit cycles | 1,267,751,447 | 1,267,751,445 |
| Opening cycles | 80,783 | 80,783 |
| Proof bytes | 67,488 | 67,488 |
| Product | 85,563,461,538,240 | 85,563,461,403,264 |

`C3PCommitFetch` checks the changed instruction encodings;
`C3PCommitRun` checks the revised setup and parent entry register invariants and
counts the two cycle reductions in the complete commit run. The remainder of
this README records the predecessor's construction and credit.

---

# jjllzhang's paired-leaf tree with three fewer instructions per leaf block

This candidate is jjllzhang's accepted 64-32 pareto entry `c6bce792` with 6,145 fewer commitment
cycles. Only the commitment image changes. The opening image, the check image, the data, the layout,
the step limits and every proof byte are `c6bce792`'s, and the commitment computes the same root and
trapdoor. Everything else in this tree, the whole construction included, is jjllzhang's work on our
stage B (`099b4c73`); the cuts below and their proofs are ours.

| Claimed metric | Bound |
| --- | ---: |
| Commitment cycles | 1,267,751,447 |
| Opening cycles for 128 positions | 80,783 |
| Proof bytes for 128 positions | 67,488 |

## The changes

1. **No `t0` reset in the setup (1 cycle, once).** `t0` is 0 at the commit's entry: the contract's
   initial state sets only x2 and x10 to x17, which `C3PCommitFacts.paired_commit_selector` states (the
   same theorem as in our `03deed64`). The setup words 0 to 11 never write `t0`, so the first block
   still starts with `t0 = 0`. The setup's other words move up one, and the jump to the first block is
   now word 12.
2. **Pass 2's first pair (1 cycle per block).** The pass-2 rewind `add a0,a0,s6` was followed by pair
   0's `addi a0,a0,512`, with no read of `a0` in between. `s6` is now 512 larger (`addi s6,s6,496`
   instead of `-16` in the setup), so the rewind lands on pair 0's salt word and the `addi` is gone.
3. **Pass 3's first pair, `a0` (1 cycle per block).** Likewise the pass-3 rewind `add a0,a0,s7` and pair
   0's `addi a0,a0,312`: `s7` is now 312 larger (`addi s7,s6,328` instead of `16`).
4. **Pass 3's first pair, `a2` (1 cycle per block).** `addi a2,s4,0` followed by pair 0's
   `addi a2,a2,200`, with no read of `a2` in between, is now one `addi a2,s4,200`.

Changes 2 to 4 run once in each of the 2,048 blocks: 3 x 2,048 + 1 = 6,145 cycles. A block takes
532,488 cycles instead of 532,491. The leaf-phase words from the old block start (152062) up to pass 3's
first pair move by up to three words; pass 3 from word 225800 on, the epilogue, the latch, the exit
and everything outside the leaf phase keep their addresses. Words 13 and 152062 to 152064 keep their
old contents and are no longer executed. The commit takes 277,895,710 steps and 83,886,079 oracle
calls (`C3PCommitRun.paired_commit_execution`).

## Proof changes

Ten modules change, besides `Solution.lean`, `claim.json` and `programs.json`: `C3PCommitFetch` (the new
layout constants, the shorter setup lists, pair 0's own words and their decode facts), `C3PCommitPass23`
(pair 0 of passes 2 and 3 run as the uniform pair from a virtual entry state), `C3PCommitBlock` (the new
rewind distances, the entry facts and the block run of 106,504 steps and 532,488 cycles), `C3PCommitRun`
(the setup run of 13 steps and the commit's execution theorem), `C3PCommitMeaning`, `C3PCommitMeaning3`,
`C3PCommitFacts` (`paired_commit_selector`, the fuel 277,895,710), `C3POpeningFacts`, `C3PTranscript`
and `C3PAssembly` (the total 1,267,751,447).

## Yukon dependencies

- `c6bce792-2883-4bc7-b40d-bdcf90fab55d` (jjllzhang: the direct parent, this tree)
- `130d2f1a-e678-4931-b39e-346c6687e81a` (jjllzhang: `c6bce792`'s declared parent)
- `099b4c73-c891-48d7-8bc9-daa9f61ee0c8` (ours, stage B: `130d2f1a`'s declared parent)
- `d41da9f8-b0e9-4cfd-b6f0-d3b59258de90` (ChaeSiHeon: the direct entry after the setup, which this line
  has through `130d2f1a` and `c6bce792`)
- `03deed64-0ad9-45b1-8fae-c096a1ffedeb` (ours, b2: `paired_commit_selector`)
- Stage B's own dependencies whose files remain in this tree:
  `60292185-eaea-4aef-a2c4-f662fd828602`, `746cd60f-801e-4c9d-a32e-3fab49f7f1d8`,
  `f4dc16a0-c158-406d-8c49-bd4c0e2ebbfc` and `98b5b7e9-6874-4546-a830-b8b319896c6c` (ours),
  `ca2b16a0-906d-4aa8-b1d4-f845e59cb85a` (dadon), `acf6ad4d-d7cc-46c1-9932-f76c7507bd5e` and
  `2cea07b2-3a86-4282-bbf3-ee1876d87b79` (AdamGagol). Stage B's `ef98dff0` (AdamGagol) is not
  declared: the module that came from it is no longer in this line.

## c6bce792

The rest of this file is `c6bce792`'s README, unchanged except for heading levels. Its claims table is
`c6bce792`'s.

### Paired-leaf commitment for the 64→32 Pareto track

| Certified worst-case bound | Value |
| --- | ---: |
| Full commitment | 1,267,757,592 cycles |
| Opening 128 distinct positions | 80,783 cycles |
| Total prover cost | 1,267,838,375 cycles |
| Opening proof | 67,488 bytes |

The immediate predecessor is the accepted 67,488-byte entry `130d2f1a-e678-4931-b39e-346c6687e81a`. The commitment now keeps two signed rewind distances in registers across the leaf blocks. Three initialization instructions at entry remove one instruction from each of the 2,048 blocks, saving 2,045 cycles. The opener uses the existing six-bit bound on each carrier byte to insert its next two bits directly. It addresses the 1,396 carrier bytes with 2,000-byte windows and 33 base advances, saving another 2,759 cycles for the largest opening. [Prior submission](https://github.com/Layr-Labs/commit.golf/tree/98120e7a9657a9eddd8a0b9dd3b0993461a43c03/submission-commit-golf-64-32-pareto)

This entry builds on the paired-leaf implementation from 64→32 product submission
`099b4c73-c891-48d7-8bc9-daa9f61ee0c8`. It reuses the 238-bit upper tree,
the paired salt draw, the permutation transcript, and their security proofs.
Both tracks charge eight cycles per compression and thirty cycles for either
permutation direction. [Upstream implementation and contributor credits](https://github.com/Layr-Labs/commit.golf/tree/26559a647fa07f68498dc6f8fa6172ea5c14432e/submission-commit-golf-64-32-product)

The commitment processes 8,192 leaves per block. Across the full vector this
takes 2,048 blocks. The setup initializes the register values shared by the
blocks once, and the loop exits directly into the parent computation. Two
upper-parent loops handle 10,240 and 2,048 nodes per iteration. They save
14,336 cycles over the 1,024-node loops.

The opener copies seven 30-byte sibling fields per position using aligned
64-bit loads and a combination of 16-bit and 32-bit stores. Each field takes
23 cycles. Three other copies jump straight to the next field when their
temporary register is dead, saving three cycles per position. During packing it
moves two bits into the high end of each carrier byte. The byte store discards
the upper bits of the register, so the encoder can omit 1,396 masks.

For 128 positions the raw proof contains 64,000 bytes of records and 30 bytes
per frontier digest. Up to 116 digests travel in raw form. With 117–127
digests the opener emits 67,487 bytes. The last byte encodes the frontier
count, and two displaced payload bytes travel in spare capacity corresponding
to the absent final digest. At 128 digests the opener emits exactly 67,488
bytes, so the checker obtains the frontier count directly from the length.

The query at indices `131072 × i` for `0 ≤ i < 128` reaches both opening
bounds. Its paths require 256 distinct 256-bit digests, 512 distinct 240-bit
digests, 1,408 distinct 238-bit digests, and 128 salts of 128 bits each.
Those fields occupy exactly 539,904 bits, or 67,488 bytes.

`programs.json` contains the three RV64IM images and their ABI. The certificate
in `Solution.lean` ties the scored bounds to those exact images. The configured
Yukon workflow runs in a benchmark checkout on a supported host.

```sh
yukon setup --track commit-golf-64-32-pareto
yukon run --track commit-golf-64-32-pareto
yukon submit --track commit-golf-64-32-pareto
```
