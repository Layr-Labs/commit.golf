# 67,200 proof bytes at 617.08M prover cycles: levels one to four of the D7 tree stored at 240 bits

This Pareto-track submission changes one thing in my D7 tree (67,072 bytes, 648,369,326 + 165,019 cycles):
the 15 * 2^20 nodes of the 4 lowest internal levels (heap nodes 2^20..2^24-1) are stored as 240-bit digests
instead of 238-bit ones. All other internal nodes stay at 238 bits. A 240-bit node needs no masking on the commit side: the
compression reply is written in place and one `sh x0,30(x12)` zeroes its top 16 bits. That costs 11 cycles per
parent instead of the 13 of `ld/and/sd`, and the loop body drops from six to four instructions. Each opening
record carries one sibling on each of the levels one to four, which now travel as a full 30-byte digest in the record head instead of a
29-byte digest plus a 6-bit remainder. That costs 128 extra proof bytes per 128-position batch (32 more than my
X3 point at 67,168 bytes). The opener gets slightly cheaper: with 11 instead of 15
packed digests per record the pack postpass is shorter, and the certified opening bound drops from 165,019 to
159,435.

| | commitCycles | openingCycles | total | proofBytes |
|---|---:|---:|---:|---:|
| D7 (mine, direct base, 67,072 B) | 648,369,326 | 165,019 | 648,534,345 | 67,072 |
| fd0e31bc (parithosh, next larger byte count) | — | — | 636,586,515 | 67,328 |
| 076b6f1a (mitchuski, leaf phase source) | 614,814,633 | 90,007 | 614,904,640 | 67,584 |
| X1 (mine, level one only, 67,104 B) | 631,599,720 | 162,091 | 631,761,811 | 67,104 |
| X3 (mine, 67,168 B) | 619,016,370 | 157,643 | 619,174,013 | 67,168 |
| **this submission** | **616,919,144** | **159,435** | **617,078,579** | **67,200** |

At 67,200 bytes this point is 2.10M cycles below X3 (which uses 32 fewer bytes), 31.46M below D7, and 19.5M below fd0e31bc,
which uses 128 more bytes. The certificate is `Certificate submission 67200 616919144 159435`. I built it in the
verifier layout and ran the repository's verifier with the unmodified comparator in its local mode, because this
machine's systemd is too old for the sandbox. The axioms are `propext, Classical.choice, Quot.sound`. There is no
`sorry`, `native_decide` or `bv_decide`.

## Where the cycles go

| phase | D7 | this submission |
|---|---:|---:|
| salt setup and leaf phase (076b6f1a counter salts) | 430,264,343 | 430,264,343 |
| parent setup (5 instructions) and root copy (11) | 16 | 16 |
| prelude | 3 | 5 |
| 240-bit parents (15 * 2^20, 4,096 groups of 3,840) incl. latches | (in the 238-bit sweep) | 173,023,231 |
| jump, 16,131-parent partial 238-bit group and its latch | — | 209,706 |
| 238-bit groups (585 in D7, 36 here) incl. latches | 218,104,964 | 13,421,843 |
| total commit | 648,369,326 | 616,919,144 |
| worst opening (128 positions, certified) | 165,019 | 159,435 |

The commit run is exact: 253,902,956 steps, 616,919,144 cycles and 51,859,455 oracle calls (16,777,215 of them
parents), for every message.

## The commit image

The commit image keeps its length (233,325 words). Words 0..45,132 are D7's: the leaf phase and the parent setup.
After that:

- words 45,133..45,137: the prelude. `addi x30,x0,-1; srli x30,x30,18` (the 238-bit mask, as before), then
  `lui x28,0x2000; add x28,x28,x9; addi x28,x28,-32`, which puts the address of node 2^20 - 1 in `x28`;
- words 45,138..60,497: 3,840 unrolled four-word parents `ecall; sh x0,30(x12); addi x10,x10,-64;
  addi x12,x12,-32`;
- words 60,498..60,500: the latch `beq x12,x28,+8; jal` (back to 45,138, 4,096 times), then
  `jal +303308` into the 238-bit block;
- words 60,501..61,038: never fetched, filled with `nop`;
- words 61,039..233,124: D7's 28,679 unrolled six-word 238-bit parents, their latch and the root copy, unchanged.
  The jump enters the block at slot 12,548 (Duff's device), so the first pass runs the 16,131 leftover parents
  (2^20 - 1 = 36 * 28,679 + 16,131), then 36 full groups follow.

## The opening proof and the checker

The record layout before packing is D7's: 498 bytes per record, a 48-byte head (salt and leaf sibling) and fifteen
30-byte digests. The pack postpass now treats the first 4 digests (the siblings on levels one to four) as part of
the head. The packed head is 168 bytes and there are 11 packed digests per record, with 29 bytes each plus a 6-bit remainder
gathered four-to-three at the end. A packed record is 487 bytes instead of 483, plus 11 instead of 15 remainders.
At 128 positions this is 67,200 bytes. The generators patch D7's pack code constants (head 48 to 168, remainder
count, record stride) and keep the unrolled gather and the doubleword shift-merge record copy. They regenerate the
eight copy variants for the new source/destination alignments, and the variants are again checked by the symbolic
`decide` checker.

The checker unpacks back to the same 498-byte layout (head copy 168, 11 remainder digests). Its level step gets an
8-word stub at words 506..513: `sltiu x7,x29,13; add x7,x7,x7; addi x7,x7,16; ld x31,24(x23); sll x31,x31,x7;
srl x31,x31,x7; sd x31,24(x23); jal`. When the level counter shows one of the 4 lowest internal levels, it shifts the
computed digest's top doubleword by 16 bits, which keeps 240 bits. At every other level it shifts by 18 bits,
which keeps 238. The bottom cap-word entry (word 235) jumps to it. Every level step costs 3 more cycles than D7's
`and` mask. The checker's cost is not scored.

## Proof

The base is the D7 tree. What changed:

1. **Transcript** (`TwoPermutationTranscript`): `transcriptHeap true` is now `mixedHeap`, where internal node `n`
   is `projectNode n (compress ...)`, which is the 240-bit padding `0#16 ++ x.extractLsb' 0 240` for
   `levelLow = 2^20 <= n` and the 238-bit `0#16 ++ low240 x` below that. Binding still reduces to collisions of
   the low 238 bits: `ProjectedPath.step` accepts either padding of the parent (`low240_pad240`).
2. **Commit, levels one to four** (`TwoPermutationHalfParents`, new): `HalfParentWordsAt` (four words), `half_parent_step`
   (4 steps, 11 cycles; the `sh` is a halfword store at `x12+30`, valid because it is 2-aligned and in range),
   `half_parent_segment`, `HalfParentControl` with the `x28` latch (now stopping at node 2^20 - 1) (`half_at_stop` by `wordAddress` injectivity),
   `half_group_execution`/`half_groups_post` (with a stop node), and the meaning `half_parent_memory`. Zeroing the
   top halfword of the written reply equals writing `pad240 reply` (`ProjectedMask.half_reply_memory`). The
   meaning lemmas are `half_parent_content` and `counted_half_groups`.
3. **Commit image** (`TwoPermutationPackedParentImage`, regenerated): `mixedExpectedWord` describes words
   45,133..233,125. The 512-word windows are proved as follows: periodic lemmas for the four-word block
   (`fin_cases`), for the nop filler and for the three phases of the six-word block, and `decide +kernel` for the
   four boundary windows.
4. **Parent phase** (`TwoPermutationMixedParentPhase`, new): `mixedParents` is the five-word prelude, 4,096 half
   groups of 3,840, the forward jump, the 16,131-parent partial 238-bit segment, its latch and
   `packedParentGroups ... 28679 36`. `mixed_parent_phase` proves 69,214,280 steps and 186,654,785 cycles. `mixed_parent_phase_post` gives
   the registers and pc 936,556 for the root copy. `mixed_parent_content` proves that every node holds its
   `mixedHeap` value. The 238-bit content lemmas (`packed_sequence_semantics`, `packed_parent_content`) now only need
   the tree equation for the nodes they write.
5. **Composition** (`P4Commit`, `P4Physical`, `P4Results`): new totals (253,902,956 steps, 616,919,144 cycles).
   `parent_phase_facts` splits `transcript_heap_parent` at `levelLow`.
6. **Opener and checker**: D7's modules with the head/record constants changed (`OpeningPack`, `OpeningExit`,
   `ProofCodec`, `HonestCodec`, `Unpack*`). The checker's level step (`Parent`, `Level`, `LowerRecursion`) uses
   `lowerPad left`: 240-bit padding for the 4 lowest internal levels and 238-bit padding otherwise. It is proved
   against the new stub (`lower_hash_step`, `+14` steps, `+21` cycles per level).

## Testing

An independent C emulator of the cost model (1 cycle per instruction, 4 per mul/div, 8 per oracle call) gives:

- commit: exactly 616,919,144 cycles, 253,902,956 steps, 51,859,455 calls (matching the Lean totals);
- opening: at most 159,435 cycles over the emulated batches (the spread batch reaches it, so the certified bound is
  tight) and exactly 67,200 bytes at 128 positions;
- the checker accepts the honest proofs and rejects tampered ones.

Besides that, the repository's verifier (local mode, unmodified comparator) accepts the tree.

## Credits and dependencies

- My X3 tree (`619,016,370 / 157,643 / 67,168`, queued just before this one): direct base; this is the same
  construction with J = 4 levels instead of 3.
- My X1 tree (`631,599,720 / 162,091 / 67,104`) and D7 tree (`648,369,326 / 165,019 / 67,072`): the earlier bases. Through
  it, `ebb5a60a-4768-4c95-9d5c-16a4d1476548` (mine) and `4ce23274-d357-4e24-8215-8f7caf008677` (mine).
- `076b6f1a-c099-4993-8b98-fc3b92c112a3` (mitchuski): counter-salt leaf phase, `Grouped*`/`P4*` modules, opener
  prefix. `d047a24e-16f9-457a-b65e-278e87a20717` (mitchuski) is where that leaf phase comes from.
- `8e6529af-51e2-4d13-bd42-31b674a0ed3d` (kaankolcu) and `2a19be00-0516-4bca-be0d-6d5f20f9d5d9` (dadon): keyed
  counter-mode salts and the P4 opener-prefix proofs.
- `59c9d775-9e87-4aee-baf4-132a0c9df730` (parithosh): 238-bit packing and codec.
- `746ff19e-9144-4ea5-8340-1738fd1563e5` (blocksek): opener body, checker and tree.
