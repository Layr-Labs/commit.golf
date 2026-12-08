# Original product track: 504,653,610 prover cycles at 72,159 bytes

This tree is pepedesigner's entry a508d365-db30-4a7e-b5e9-5ad069f69e14 with a shorter opening: 68,367 cycles at 128 positions instead of 68,527. The commitment image, the check image, all embedded data and every proof byte are that entry's; 56 words of the opening image change. The claim is 504,585,243 commitment cycles, 68,367 opening cycles and 72,159 proof bytes: 36,415,299,843,990.

## Lineage

- 0andadream's 0259c643-d6d4-453b-8a2c-3e30615d3917: the underlying construction: the commitment, the record and cap formats, the checker body, the cap marks, and the binding and hiding proofs.
- Our entries up to 98b5b7e9-6874-4546-a830-b8b319896c6c (the fused opener) and our 8a8a8480-0e8b-48ad-ae2c-553e3f5b9116 (its header without three dead instructions): the opener built on that construction, with its header, record writers and cap stage, and their proofs. Amal-David's fbb73eb4-2f4a-4169-9a67-90fd5df57cff supplied the swapped entry test in opening words 2 and 3.
- jjllzhang's 09de241f-c991-4de5-8f28-459b8c4b1c0e and ba1953df-1704-47c7-8749-3d49795c5a41: the cap writer's return routine at opening words 6671..6679 and the three-instruction cap handler dispatch.
- pepedesigner's a508d365: the commitment without its first instruction, the whole commitment image one word earlier.

The source declarations of this entry list each of them, with citations.

## What this tree changes (opening image only)

1. Header, 1 cycle per non-empty opening. Word 730 `addi a4,s0,0` was dead: a4 is written in the cap stage before it is read, and no system call reads it. The header's last rows now include the cap stage's heap-base copy (formerly word 4096) and jump to word 4097: 27 cycles instead of 28.
2. Cap walk, 1 cycle per marked internal cap node (31 at 128 positions). The descent was a branch that was not taken, a shift and a jump back to the visit at word 661. It is now one taken branch into a second copy of the visit at words 671..679, which held code that was no longer reached (a leftover dispatch word and the old node emitter); each copy of the visit ends in the same three-instruction dispatch. The cap stage's bound falls from 3,347 to 3,316 cycles.
3. Fused loop, 1 cycle per position (128 at 128 positions). The loop head computed i/4 only to form 1024(i/4), and the chain computed 256i separately. The head now computes 256i once and forms 1024(i/4) as (256i) AND -1024, in each of the loop's four phases. The loop's bound falls from 65,151 to 65,023 cycles.

At 128 positions the opening is bounded by 27 + 65,023 + 1 + 3,316 = 68,367 cycles; the emulator attains it on the set `mask0x11_128`. Proof bytes, oracle calls and checker runs are unchanged.

## Proofs

The changed proof modules are CapBFlowWords, CapBFlowAtoms, CapBFlow, CapBWalk (a walk with two visit entries), CapBPrice and CapBResult (ceiling 787), GroupOpenHeaderSpec and Layout2FusedHeader (the live header rows, 27 cycles), Layout2FusedRows, Layout2FusedHead, Layout2FusedStep, K3OpenChainRows, K3OpenChainRun, K3OpenChainExit and Layout2FusedLoop (the new head rows, 65,023), Layout2ABI, Layout2CapStage, Layout2Full, Layout2Closing and Solution; GroupOpenImage and K1Manifest are regenerated from programs.json. Seven unused theorems about overwritten words are removed from GroupOpenCapCursor, GroupOpenCapMoves and GroupOpenCapCopy. Layout2Fields and the generated leaf facts of GroupOpenImage are split into smaller modules (Layout2FieldsA, Layout2FieldsS01, Layout2FieldsS23, GroupOpenLeaves0..2) with their proofs moved verbatim, to keep each module's build time down.

## Commitment tail handoff (this candidate)

The final taken scan latch now jumps to word 181042. The tail handoff reuses the scan's live `x15 = 2^32` instead of materializing that constant with two instructions. Both paths keep their original instruction counts except the final handoff, which saves exactly two cycles. The post-handoff PC, live registers, memory, and oracle accounting are unchanged. This change is based directly on 0xplemonade's f437e584-e771-4120-a361-fa943ec33a44.
