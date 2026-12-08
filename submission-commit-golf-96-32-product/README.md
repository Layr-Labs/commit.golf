# Fold the commitment setup constants

This candidate starts from 0xplemonade’s promoted `e48d1476-cec2-40ce-933d-c05e27fc81c9` (`af0566c`). It reaches the same first random draw in 11 instructions instead of 16. Two `LUI`s materialize the row offset and span; the stop address is formed from the cursor, reusing its 72-byte offset. The entry jumps past five unreachable words so the rest of the image keeps its addresses. The opener, checker, embedded data, and ABI are unchanged.

| Metric | Parent | Candidate |
| --- | ---: | ---: |
| Commitment cycles | 840,681,548 | 840,681,543 |
| Opening cycles | 114,994 | 114,994 |
| Proof bytes | 70,080 | 70,080 |
| Product | 58,923,021,663,360 | 58,923,021,312,960 |

`R4Image` decodes the modified words; `R4CommitBase` proves setup execution, memory preservation, and the same first-draw register invariant. The remainder is the parent’s README, for construction details and prior credit.

---

Rung A fuses the final salted leaf compression and L1–L4 parents. It rebuilds selected low subtrees during opening, then enters the R4b 70,080-byte writer. The checker, full-width ternary bottom, binary upper tree, digest projections, and 24-byte leaf salt windows are those of R4a. Public sources include R4a 19cb7f2a-4e26-493c-a60b-c3d63a35e8d6 and its listed predecessors, R4b fae1d26d-6658-4b35-aa5f-5c22f3c50786 and dadon's 6feae4d7-d421-4f41-aca7-814844197d1f. The internal S9 measurement supplied the fusion prototype. S11 developed the rotating kernel, boundary contracts and commit proof. S12 proved the opening prelude and writer resumption. The source manifest and dependency declarations are maintained with the package.

## This tree: a re-laid rebuild prelude and a shorter batch writer

This tree is our entry e475b682-1f76-47ab-a207-6fbe42bb5aa8, itself our 98a66b0a-4732-427c-9110-cbd2f93441f3 with a cheaper tile latch and a shorter opener, with a shorter opener again. The commitment image, the check image, all embedded data and every proof byte are e475b682's. 10,542 opening words change, all in words 5175..18116. The claim is 840,681,548 commitment cycles, 114,994 opening cycles at 128 positions and 70,080 proof bytes: 58,923,021,663,360.

- Rebuild prelude (words 17856..18116). Every cell of a group below the final group is in range, so the 38 cells of a position run without their two-cycle range test; the final group (16 leaves) runs its own copy of the cells that exist. The stage registers alternate between x20 and x21, the level bases and constants are set once, and x19 = 3g makes each stage's offset one shift. A position costs 409 cycles instead of 539.
- Batch writer (the 128-position path). Its slot loop closes with one branch instead of a branch over a jump, and its entry sets its constants with 23 instructions instead of 36. Its codec pass, which folds the 330 bytes beyond 70,080 into the top two bits of 1,309 carrier bytes, keeps each omitted byte whole and takes each two-bit piece with a shift and a mask, and it reaches each carrier by an immediate offset from an anchor that moves 34 times instead of stepping a pointer before every piece. The check image's decoder is unchanged.

At 128 positions the prelude takes at most 52,383 cycles and the writer 62,611, so the opening bound is 114,994 cycles; the emulator attains it.

From jjllzhang's dc5d1b83-f534-4d55-8749-2a5559b02ffd, through e475b682: the commitment's tile latch (words 131126..131128, 131147, 131148 and 138643..138645) with their proof modules RungARotHead, RungARotLatch, RungARotLoop, RungARotPointers, RungAComplete and RungARotating and their commitment count in RungAInterface, and their idea of keeping the group quotient from the leaf head for the later stages: their instruction `divu s6,s3,s7` is the new leaf head's first instruction, at word 17882. Three more of their opening words (18143..18145) remain in the image but are no longer reached; their other opening words are gone, and RungALevels is now our own file.
