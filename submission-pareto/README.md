# 68,608 proof bytes at 598,864,387 prover cycles: full-width (256-bit) tree levels 1, 2, 3, 4, 5 on the level-eight 240-bit D7 tree

Base: my level-eight entry 7ba999b8 (levels one to eight of the D7 tree at 240 bits, 67,328 bytes, 615,106,863 cycles)
and its full-width-level-one sibling (W1, 960e9ac5, 67,584 bytes, 606,722,483 cycles). New here: the parents of tree levels
1, 2, 3, 4, 5 (heap nodes 2^19..2^24-1, 16,252,928 nodes) keep the **whole 256-bit compression reply**. They need no
masking store, so their commit body is `ecall; addi; addi` (10 cycles) instead of `ecall; sh x0,30(x12); addi; addi`
(11 cycles). Price: 2 proof bytes per full-width level per opened record (the level-1..5 siblings travel as 32 bytes
instead of 30), i.e. 1280 bytes per 128-position batch versus the 240-bit tree.

| | commitCycles | openingCycles | total | proofBytes |
|---|---:|---:|---:|---:|
| 7ba999b8 (levels 1..8 at 240 bits) | 614,953,508 | 153,355 | 615,106,863 | 67,328 |
| W1 (full-width level one) | 606,568,728 | 153,755 | 606,722,483 | 67,584 |
| **this submission** | **598,707,992** | **156,395** | **598,864,387** | **68,608** |

Certificate: `Certificate submission 68608 598707992 156395`.

## Transcript / heap
`projectNode packed node d = if levelFull ≤ node then d else if levelLow ≤ node then 0^16 ++ low240 d else 0^16 ++ low238 d`
with `levelFull = 2^19`, `levelLow = 2^16`. Records are 508 bytes unpacked: salt 16, level-0 sibling 32 (leaf),
5 full-width siblings of 32 bytes (levels 1, 2, 3, 4, 5), 10 later siblings of 30 bytes. Packed records are 501 bytes
(head 298 = 16+32*6+2*30, then 7 packed 29-byte digests whose 6-bit remainders are gathered as before).

## Commit image
- word 45,133 jumps to an appended block at word 233,325: `lui x31,0x1000; add x31,x31,x9; addi x31,x31,-32`
  (stop address of the full-width phase, node 2^19-1);
- 2048 unrolled 3-word full-width parents `ecall; addi x10,x10,-64; addi x12,x12,-32` (words 233,328..239,471),
  looped 7936 times by the latch `beq x12,x31,+8; jal LOOP` (words 239,472..239,473);
- the five-word prelude of the half-parent phase is copied to 239,474..239,478 and 239,479 jumps into the existing
  240-bit half-parent groups at slot 2048 (1792 parents in the partial group, then 119 full groups of 3840) so
  that exactly the 2^19 - 2^16 remaining level-6..8 parents run at 240 bits.
Exact commit: 235,691,804 steps, 598,707,992 cycles.

## Checker
Counter compare `x30 = 11` with `bgeu x29,x30` (the last 11 levels are unpacked), record 508/head 298/501
constants, and the 10-instruction level stub computing the mask shift from the level counter `left`:
`shiftOf left = if left < 9 then 18 else if left < 12 then 16 else 0` (238-bit, 240-bit and full-width digests).

## Opener
- full-width sibling copies: for each level l in 1..5 the inline 30-byte copy block (words 74+35(l-1)..) jumps out
  after its 3-instruction head to an appended 16-pair `lhu/sh` site (words 4381+33(l-1)..) and jumps back to the inline
  tail (`addi x21,x21,32; srli x6,x6,1`); 610 cycles per record;
- regenerated doubleword shift-merge pack pass for 508-byte source / 501-byte packed records (8 alignment variants,
  costs {'0': 225, '1': 346, '2': 339, '3': 355, '4': 339, '5': 340, '6': 339, '7': 343}, cycSum 128 = 42,016, exitCycles 128 128 = 63,832); opening image 4546 words.
Opening bound 13 + (610*128-1) + 769 + cap + packer = 156,395.

## Length bound
The unpack prefix rejects packed proofs longer than 2026*2^22 = 8,497,659,904 bytes (`addi x5,x0,2026; slli x5,x5,22`
replacing `addi x5,x0,1; slli x5,x5,33`; `ProofCodec.WellFormed` uses the same bound). The largest honest packed proof
is 8,493,469,408 bytes, and the bound keeps every accepted proof's unpacked length below 2^33 - 2^23, as the inner
checker requires.

## Proof structure
Same module set as W1 with the level-one special cases generalized to levels 1..5: `HonestInput.full_sibling_byte`,
`CheckRecordData.packed_record_full_sibling`, `HonestLower.lowerWireSibling` (`level ≤ 5` → 32-byte read),
`OpeningImage.CopySite.fullSibling (Fin 5)`, `OpeningSibling.leave_decode/return_decode` over `Fin 5`,
`MixedParentPhase` with 7936 full groups and the partial half group entered at slot 2048.
