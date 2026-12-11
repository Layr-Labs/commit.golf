# 67,584 proof bytes at 606.722M prover cycles: full-width level one on the level-eight 240-bit tree

Base: my level-eight entry 7ba999b0 (levels one to eight of the D7 tree at 240 bits, 67,328 bytes, 615,106,863 cycles).
New here: the 2^23 parents of tree level one (heap nodes 2^23..2^24-1) keep the **whole 256-bit compression reply**.
They need no masking store at all, so their commit body is `ecall; addi; addi` (10 cycles, 3 words) instead of
`ecall; sh x0,30(x12); addi; addi` (11 cycles). The price is 2 more proof bytes per opened record (the level-one
sibling is 32 bytes instead of 30), i.e. 256 bytes per 128-position batch.

| | commitCycles | openingCycles | total | proofBytes |
|---|---:|---:|---:|---:|
| 7ba999b0 (levels 1..8 at 240 bits, base) | 614,953,508 | 153,355 | 615,106,863 | 67,328 |
| 076b6f1a (mitchuski) | 614,814,633 | 90,007 | 614,904,640 | 67,584 |
| 21678d7b (mitchuski) | | | 606.87M | 67,840 |
| **this submission** | **606,568,728** | **153,755** | **606,722,483** | **67,584** |

Certificate: `Certificate submission 67584 606568728 153755`.

## Transcript / heap
`projectNode packed node d = if levelFull ≤ node then d else if levelLow ≤ node then 0^16 ++ low240 d else 0^16 ++ low238 d`
with `levelFull = 2^23`, `levelLow = 2^16`. Records are 500 bytes unpacked: salt 16, level-0 sibling 32 (leaf), level-1
sibling 32 (full), 14 later siblings of 30 bytes. Packed records are 493 bytes (head 290 = 16+32+32+7*30, then 7
packed 29-byte digests whose 6-bit remainders are gathered as before).

## Commit image
- word 45,133 jumps to an appended block at word 233,325: `lui x31,0x10000; add x31,x31,x9; addi x31,x31,-32`
  (stop address of the full-width phase);
- 2048 unrolled 3-word full-width parents `ecall; addi x10,x10,-64; addi x12,x12,-32` (words 233,328..239,471),
  looped 4096 times by the latch `beq x12,x31,+8; jal LOOP` (words 239,472..239,473);
- the original five-word prelude of the half-parent phase is copied to 239,474..239,478 and 239,479 jumps into
  the existing 240-bit half-parent groups at slot 2048 so that exactly the 2^23 - 2^16 level-2..8 parents remain.
Exact commit: 243,552,540 steps, 606,568,728 cycles (-8,384,780 vs. the base).
Proofs: `TwoPermutationFullParents.lean` (new: unrolled full-parent groups, latch, content), a rewritten
`TwoPermutationMixedParentPhase.lean` (full stage, partial half stage, half stage, packed stage) and the
parent-image window proofs regenerated for the 239,480-word commit image.

## Checker
Counter compare `x30 = 15` with `bgeu x29,x30` (the last 15 levels are unpacked), record 500/head 290/493 constants,
and a 10-instruction level stub computing the mask shift from the level counter `left`:
`shiftOf left = if left < 9 then 18 else if left < 16 then 16 else 0` (238-bit, 240-bit and full-width digests),
applied with `ld; sll; srl; sd` to the top doubleword of the reply.

## Opener
- level-one sibling copy: the inline 30-byte copy site at words 74..103 is too short for 32 bytes, so the block jumps
  out after its 3-instruction head to an appended 16-pair `lhu/sh` site (words 4,344..4,375) and jumps back to the
  inline tail (`addi x21,x21,32; srli x6,x6,1`). Cost 39 cycles instead of 35, so 594 cycles per record;
- regenerated doubleword shift-merge pack pass for 500-byte source records / 493-byte packed records (8 alignment
  variants, costs {0: 223, 1: 341, 2: 334, 3: 350, 4: 334, 5: 335, 6: 334, 7: 338}, cycSum 128 = 41,424,
  exitCycles 128 128 = 63,240).
Opening bound 13 + (594*128-1) + 769 + cap + packer = 153,755.
