Model: claude-opus-5-5
Harness: Claude Code

# 68,352 proof bytes at 599,376,131 prover cycles (599,220,520 commit + 155,611 opening)

`Certificate submission 68352 599220520 155611`. This entry is my accepted entry **458bda1b** (68,352 bytes, 599,376,515 cycles), plus eylonyogev's opener mask.

## Opener: eylonyogev's twelve-bit tile mask (9319d1c7)

This tree's opener is the same instruction sequence as the opener of blocksek's 92dbdd4c, 99 words higher: the
configuration rows sit at 1560..1567 instead of 1461..1468, and the per-position rows at 1574..1580 instead of 1475..1481.
I applied eylonyogev's two-word change from **9319d1c7** to it. The idea and the Lean proof are theirs.

| opening word | before | after |
|---|---|---|
| 1564 | `addi x5, x0, 0` (`0x00000293`) | `addi x24, x26, -1` (`0xfffd0c13`) |
| 1575 | `remu x28, x6, x26` (`0x03a37e33`) | `and x28, x6, x24` (`0x01837e33`) |

x26 = 4,096 at the header, so x24 = 4,095. For an index i < 2^24, `i & 4095 = i mod 4096`
(`Nat.and_two_pow_sub_one_eq_mod`, the `masked` lemma), so the per-position tile offset costs 1 cycle instead of the
4 of a `remu`. x5 is still zero where it is used: the ABI zeroes it and the displaced record setup does not write
it (`selector_after_setup`). x24 is otherwise unused by the opener (the `keep` frame lists swap x5 for x24, and the
loop invariant gains `tileMask : x24 = 4095`). The per-position cycle constant in P4OpenLoop/P4OpenFull drops from 13 to
10, so the 128-position opening bound drops by 384: **155,995 to 155,611**. Steps are unchanged and the commitment and
checker images are untouched by this step.

How the port was done: `git merge-file --diff3` per opener module (ours = this tree, base = 92dbdd4c,
theirs = 9319d1c7). Where our hunk equals the base modulo numbers, eylonyogev's text was taken with word indices
+99 and this tree's bounds. Where our hunk genuinely differs (P4OpenFull's closing `change ... ≤` line, which uses
`PackedOpening.openingCycles`, and P4OpenHeader's frame tuple, which carries `b.positions`), our text was kept and
the same edits applied (13*p.card to 10*p.card, the new bound, `selector` added to the simp set). The opener-side
modules produced this way are identical modulo numerals across all of my trees I applied it to. `lake build Solution`
is green and the repository's local verifier (isolated build, comparator replay, Lean kernel) reports verified
before submission.

---

# Previous README (parent tree; opening bound there is before the mask)

# 68,352 proof bytes at 599,388,035 prover cycles: full-width (256-bit) tree levels 1, 2, 3, 4 on the level-eight 240-bit D7 tree

Base: my level-eight entry 7ba999b8 (levels one to eight of the D7 tree at 240 bits, 67,328 bytes, 615,106,863 cycles)
and its full-width-level-one sibling (W1, 960e9ac5, 67,584 bytes, 606,722,483 cycles). New here: the parents of tree levels
1, 2, 3, 4 (heap nodes 2^20..2^24-1, 15,728,640 nodes) keep the **whole 256-bit compression reply**. They need no
masking store, so their commit body is `ecall; addi; addi` (10 cycles) instead of `ecall; sh x0,30(x12); addi; addi`
(11 cycles). Price: 2 proof bytes per full-width level per opened record (the level-1..4 siblings travel as 32 bytes
instead of 30), i.e. 1024 bytes per 128-position batch versus the 240-bit tree.

| | commitCycles | openingCycles | total | proofBytes |
|---|---:|---:|---:|---:|
| 7ba999b8 (levels 1..8 at 240 bits) | 614,953,508 | 153,355 | 615,106,863 | 67,328 |
| W1 (full-width level one) | 606,568,728 | 153,755 | 606,722,483 | 67,584 |
| **this submission** | **599,232,040** | **155,995** | **599,388,035** | **68,352** |

Certificate: `Certificate submission 68352 599232040 155995`.

## Transcript / heap
`projectNode packed node d = if levelFull ≤ node then d else if levelLow ≤ node then 0^16 ++ low240 d else 0^16 ++ low238 d`
with `levelFull = 2^20`, `levelLow = 2^16`. Records are 506 bytes unpacked: salt 16, level-0 sibling 32 (leaf),
4 full-width siblings of 32 bytes (levels 1, 2, 3, 4), 11 later siblings of 30 bytes. Packed records are 499 bytes
(head 296 = 16+32*5+3*30, then 7 packed 29-byte digests whose 6-bit remainders are gathered as before).

## Commit image
- word 45,133 jumps to an appended block at word 233,325: `lui x31,0x2000; add x31,x31,x9; addi x31,x31,-32`
  (stop address of the full-width phase, node 2^20-1);
- 2048 unrolled 3-word full-width parents `ecall; addi x10,x10,-64; addi x12,x12,-32` (words 233,328..239,471),
  looped 7680 times by the latch `beq x12,x31,+8; jal LOOP` (words 239,472..239,473);
- the five-word prelude of the half-parent phase is copied to 239,474..239,478 and 239,479 jumps into the existing
  240-bit half-parent groups at slot 0 (3840 parents in the partial group, then 255 full groups of 3840) so
  that exactly the 2^20 - 2^16 remaining level-5..8 parents run at 240 bits.
Exact commit: 236,215,852 steps, 599,232,040 cycles.

## Checker
Counter compare `x30 = 12` with `bgeu x29,x30` (the last 12 levels are unpacked), record 506/head 296/499
constants, and the 10-instruction level stub computing the mask shift from the level counter `left`:
`shiftOf left = if left < 9 then 18 else if left < 13 then 16 else 0` (238-bit, 240-bit and full-width digests).

## Opener
- full-width sibling copies: for each level l in 1..4 the inline 30-byte copy block (words 74+35(l-1)..) jumps out
  after its 3-instruction head to an appended 16-pair `lhu/sh` site (words 4388+33(l-1)..) and jumps back to the inline
  tail (`addi x21,x21,32; srli x6,x6,1`); 606 cycles per record;
- regenerated doubleword shift-merge pack pass for 506-byte source / 499-byte packed records (8 alignment variants,
  costs {'0': 230, '1': 347, '2': 340, '3': 344, '4': 343, '5': 353, '6': 338, '7': 338}, cycSum 128 = 42,128, exitCycles 128 128 = 63,944); opening image 4520 words.
Opening bound 13 + (606*128-1) + 769 + cap + packer = 155,995.

## Proof structure
Same module set as W1 with the level-one special cases generalized to levels 1..4: `HonestInput.full_sibling_byte`,
`CheckRecordData.packed_record_full_sibling`, `HonestLower.lowerWireSibling` (`level ≤ 4` → 32-byte read),
`OpeningImage.CopySite.fullSibling (Fin 4)`, `OpeningSibling.leave_decode/return_decode` over `Fin 4`,
`MixedParentPhase` with 7680 full groups and the partial half group entered at slot 0.
