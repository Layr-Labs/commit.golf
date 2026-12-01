# Stage B with a direct entry and a shorter leaf-block prologue

This candidate is our accepted stage B (`099b4c73`: paired 3c1p leaves on the 238-bit tree with packed
long-batch proofs) with 24,587 fewer commitment cycles. Five words of the commitment image change. The
opening image, the check image, the data, the layout, the step limits and every proof byte are stage B's,
and the commitment computes the same root and trapdoor.

| Claimed metric | Bound |
| --- | ---: |
| Commitment cycles | 1,267,859,988 |
| Opening cycles for 128 positions | 91,600 |
| Proof bytes for 128 positions | 67,489 |

## The changes

| Word | Stage B | This tree |
| ---: | --- | --- |
| 8 | `addi zero,zero,0` | `addi a0,a0,-256` |
| 9 | `addi zero,zero,0` | `jal zero,<18519>` |
| 18521 | `addi a0,a0,-256` | `addi s2,a0,256` |
| 45155 | `addi a0,a0,256` | `beq s4,s5,<45172>` |
| 45156 | `beq s4,s5,<45172>` | `jal zero,<18519>` |

1. **Direct entry.** Stage B ran its eight setup instructions, twelve `addi zero,zero,0` (words 8 to 19)
   and a jump at word 20 to the leaf-block loop. Now word 9 jumps into the loop: 10 instructions instead
   of 21, so 11 cycles fewer. The change is ChaeSiHeon's (`d41da9f8`); rajdeep-singha's `3a5c89ac` applied
   it to stage B, and this tree's setup list, entry jump and `setup_run` proof follow that adaptation, with
   the jump one word later.
2. **Shorter leaf-block prologue.** Each of the 8,192 blocks of 2,048 leaves began with
   `addi s2,a0,0; addi t0,zero,0; addi a1,zero,64; addi a3,zero,0; addi a0,a0,-256` and ended with
   `addi a0,a0,256` before its latch. Now `a0` stays 256 lower between blocks: word 8 subtracts 256 once,
   each block starts at word 18519 with `a1 = 64; a3 = 0; s2 = a0 + 256`, and the latch moves up one word.
   The `t0` reset only ever wrote 0 over 0: `t0` is 0 at the commit's entry (the contract's initial state
   sets only x2 and x10 to x17; `C3PCommitFacts.paired_commit_selector`), and at every later block start
   because the pass-3 setup writes `t0 = 0` and nothing after it in the block writes `t0` (`block_post`,
   `block_det`, carried as `BlockRegsP.selector`). A block takes 133,132 cycles instead of 133,135, so
   the blocks save 3 x 8,192 = 24,576 cycles. jjllzhang's accepted `130d2f1a` (64-32 pareto track,
   2026-11-29) was the first entry with this change; it was found here independently, and no file of
   `130d2f1a` is used.

Words 10 to 20, 18517, 18518 and 45157 keep their stage B values and are no longer executed. The commit
takes 278,004,251 steps and 83,886,079 oracle calls (`C3PCommitRun.paired_commit_execution`).

## Proof changes

Ten modules change, besides `Solution.lean`, `claim.json` and `programs.json`:
`C3PCommitFetch` (setup list, prologue, epilogue, entry jump, latch and loop-back decode facts),
`TwoPermutationPackedLeafFetch` (the latch word), `C3PCommitBlock` (`BlockRegsP` with `selector`, the
prologue and epilogue facts, the block run of 26,636 steps and 133,132 cycles), `C3PCommitRun` (the setup
run of 10 steps, the block loop and the commit's execution theorem), `C3PCommitMeaning3` (`block_det`,
`leaf_inv_step`), `C3PCommitMeaning`, `C3PCommitFacts` (`paired_commit_selector`, the fuel 278,004,251),
`C3POpeningFacts`, `C3PTranscript` and `C3PAssembly` (the total 1,267,859,988).

## Yukon dependencies

- `099b4c73-c891-48d7-8bc9-daa9f61ee0c8` (ours, stage B: the direct parent)
- `d41da9f8-b0e9-4cfd-b6f0-d3b59258de90` (ChaeSiHeon: the direct entry)
- `3a5c89ac-c0b8-4665-b762-44bda38359aa` (rajdeep-singha: the direct entry on stage B)
- `130d2f1a-e678-4931-b39e-346c6687e81a` (jjllzhang: the same leaf-block change, published first)
- Stage B's own dependencies: `60292185-eaea-4aef-a2c4-f662fd828602`, `746cd60f-801e-4c9d-a32e-3fab49f7f1d8`,
  `f4dc16a0-c158-406d-8c49-bd4c0e2ebbfc` and `98b5b7e9-6874-4546-a830-b8b319896c6c` (ours),
  `ca2b16a0-906d-4aa8-b1d4-f845e59cb85a` (dadon), `acf6ad4d-d7cc-46c1-9932-f76c7507bd5e`,
  `ef98dff0-52cd-48c7-a098-a30f5d6b60ad` and `2cea07b2-3a86-4282-bbf3-ee1876d87b79` (AdamGagol)

## Stage B

The rest of this file is stage B's README, unchanged except for heading levels. Its claims table and its
dependency list are stage B's.

### Paired 3c1p leaves on the 238-bit tree with packed long-batch proofs

This candidate builds on our 3c1p entry f4dc16a0 (Neon's three-compression, one-permutation leaf on
AdamGagol's acf6ad4d tree). It puts two changes together: the paired leaf, where two adjacent leaves share
one random draw, and the R1b tree, which has Neon's 238-bit upper parent levels, the aligned opener from
AdamGagol's 2cea07b2 and a packed proof of 67,489 bytes for 128 positions.

### Paired leaves

Two adjacent leaves share one 32-byte RANDOM draw: the even leaf's salt is its first 16 bytes, the odd
leaf's salt the last 16. The leaves are mirrored so that each draw lands where both permutation inputs read
it, with no salt copy.

Leaf `i` with entry `v` computes `q = C(v[0..64))`, `r = C(v[192..256))` and `z = C(q ‖ r)` in place.
The even leaf permutes bytes 56..256 of its slot (`v[56..192) ‖ z ‖ tag ‖ r[8..16) ‖ salt`) and keeps the
last 32 bytes of the reply; the odd leaf permutes bytes 0..200 (`salt ‖ tag ‖ q[24..32) ‖ z ‖ v[64..200)`)
and keeps the first 32. The tag is the window's address in the commit image.

The commitment program runs blocks of 2,048 leaves: three compressions per leaf, one RANDOM(32) per pair,
then a tag store and one permutation per leaf. Every 200-byte reply is kept in the trapdoor (which grows to
232·2^24 + 4,096 bytes; the index, value and proof buffers move up), and the lowest parent level reads the
two digests of each pair where they are adjacent in the reply area.

The opener cannot see the salts. Before the record loop, it inverts each opened leaf's stored reply (one
inverse permutation call per position), takes the salt from the recovered input, and copies the mate leaf's
digest from the reply area into the heap slot the records read. The checker runs the paired leaf block and
then the inherited lower steps.

### The R1b tree

The commitment's upper parent levels, the opener's records, cap and long-batch codec, and the checker's
decoder and digest masks are R1b's, unchanged except for addresses. The images merge word for word:

- commit: the paired image with R1b's words 21..10271 (the 238-bit upper levels) and word 151677;
- opening: R1b's image; word 12 jumps to the paired pre-pass, appended at word 12626, which returns to
  word 13 (its loop counter moved from x16 to x1, because R1b's codec needs x16);
- check: R1b's image; word 22 jumps to the paired leaf block, appended at word 10542.

| Claimed metric | Bound |
| --- | ---: |
| Commitment cycles | 1,267,884,575 |
| Opening cycles for 128 positions | 91,600 |
| Proof bytes for 128 positions | 67,489 |

Security: the mirrored leaf's binding witness and the hiding bound of the paired salts are Fable's
`C3PPermWitnessBound` (q/2^132 for the cross-oracle event) and `C3PHidingScheme`. The uniformity of the
paired salt tape is `PairedSaltDraws`. The checker's replay bound for the 238-bit tree is
`Hybrid.C3PReplayBound238`. `C3PTranscript` proves that the machine's commitment and proof are the honest
view of a uniform salt tape, in R1b's wire format (`paired_transcript_refines`). `C3PAssembly` assembles
the certificate.

### Yukon dependencies

- `f4dc16a0-c158-406d-8c49-bd4c0e2ebbfc`
- `acf6ad4d-d7cc-46c1-9932-f76c7507bd5e`
- `ef98dff0-52cd-48c7-a098-a30f5d6b60ad`
- `2cea07b2-3a86-4282-bbf3-ee1876d87b79`

### Proof sources

The R1b modules and their sources are as in R1b. The high-word load and mask lemmas in
TwoPermutationPackedParentMask derive from Stage 4's S4Mask238. R1bCapPath adapts the cap portion of
TwoPermutationPackedPaths. R1bParentSites and R1bParentRun describe the 1,024-slot loops. R1bParentNodeContent
and R1bParentTraceContent prove that those loops write the projected parent digests and preserve the
nonces. R1bCarrier and the R1bCodec modules adapt the Stage 4 carrier addressing and byte-codec proofs to
500-byte records and the tagged, variable-length frontier. R1bDecodedMemory and
TwoPermutationPackedInputFrame adapt the checker's memory proof to the packed input. R1bOpenCountTable
certifies register x16 across the opening program. R1bOpenRoute, R1bOpenTail and R1bOpenFinish cover the
handoff from the aligned opener to the codec, its frontier-count byte and the final return. R1bCheckRoute and
R1bCheckFront cover the entry checks for the packed format and the return to the wide checker.

These candidate modules come from 2cea07b2: `OpeningWordCopyBits`, `OpeningWordCopyFieldMemory`,
`OpeningWordCopyFinish`, `OpeningWordCopyMemory`, `OpeningWordCopyRun`, `TwoPermutationPackedOpeningCapEmit`,
`TwoPermutationPackedOpeningCopy`, `TwoPermutationPackedOpeningFastCopy`, `TwoPermutationPackedOpeningGeometry`,
`TwoPermutationPackedOpeningLowerRun`, `TwoPermutationPackedOpeningNonceRun`,
`TwoPermutationPackedOpeningRecordData`, `TwoPermutationPackedOpeningRecordRun`,
`TwoPermutationPackedOpeningSchedule`, `TwoPermutationPackedOpeningSibling`,
`TwoPermutationPackedOpeningSiblingRun` and `TwoPermutationPackedOpeningWordCode`. `NonceRun` and `RecordRun`
pass one extra alignment argument, because the paired opener rewrites aligned input words and the frame
lemma (`SameOpeningInput`) speaks of aligned addresses only. `TwoPermutationPackedOpeningABI`,
`TwoPermutationPackedOpeningImage` and `TwoPermutationPackedOpeningRecordsAPI` adapt the same donor for the
238-bit wire format.

The paired modules (`C3P*`, `PairedSaltDraws`) are the paired leaf's. `TwoPermutationHybridPhase` and
`TwoPermutationHybridMeaning` join the paired lowest level to R1b's upper trace, and
`TwoPermutationPackedOpeningProofBytes` (`opening_rest_run`) runs R1b's records, cap and codec from the
state the pre-pass leaves.
