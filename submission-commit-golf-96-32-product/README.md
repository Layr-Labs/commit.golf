Rung A fuses the final salted leaf compression and L1–L4 parents. It rebuilds selected low subtrees during opening, then enters the R4b 70,080-byte writer. The checker, full-width ternary bottom, binary upper tree, digest projections, and 24-byte leaf salt windows are those of R4a. Public sources include R4a 19cb7f2a-4e26-493c-a60b-c3d63a35e8d6 and its listed predecessors, R4b fae1d26d-6658-4b35-aa5f-5c22f3c50786 and dadon's 6feae4d7-d421-4f41-aca7-814844197d1f. The internal S9 measurement supplied the fusion prototype. S11 developed the rotating kernel, boundary contracts and commit proof. S12 proved the opening prelude and writer resumption. The source manifest and dependency declarations are maintained with the package.

## Candidate with shared opening row offsets

The opening rebuild computes the 48-byte destination stride once and adds that offset twice to the source base to obtain the 96-byte stride. Words 18029–18038, 18093–18102, and 18137–18146 replace one multiplication each. The headers keep their instruction counts and save nine cycles per position, or 1,152 cycles for a 128-position opening. The candidate claim is 840,681,548 commitment cycles, 133,077 opening cycles, and 70,080 proof bytes. Its parent is e475b682-1f76-47ab-a207-6fbe42bb5aa8.

## Parent with a shorter opener and a cheaper tile latch

This tree is our entry 98a66b0a-4732-427c-9110-cbd2f93441f3 with 57 words changed: 49 in the opening image and 8 in the commitment image. The check image, all embedded data and every proof byte are that entry's. The claim is 840,681,548 commitment cycles, 134,229 opening cycles at 128 positions and 70,080 proof bytes: 58,924,369,652,160.

Two of the changes are jjllzhang's, from their accepted entry dc5d1b83-f534-4d55-8749-2a5559b02ffd, which is also built on 98a66b0a. Their 20 words are copied unchanged, and their proof modules RungARotHead, RungARotLatch, RungARotLoop, RungARotPointers and RungALevels are used unchanged:

- Tile latch, commitment words 131126..131128, 131147, 131148 and 138643..138645: the full-tile loop keeps its 3,168-byte stride in x29 and closes by comparing the advanced output pointer with the final tile's address in x20. This is three cycles fewer for each of the 10,591 full tiles, 31,773 in all.
- Group arithmetic in the opener's rebuild prelude, opening words 17871, 17872, 18024, 18035..18037, 18099..18101 and 18143..18145: the prelude keeps the quotient of the position by 24 in s6, so a later division becomes a shift, and it computes three row offsets as 48 times an even index with two shifts and an addition instead of a multiplication. This is 12 cycles fewer per position.

The other 37 words are ours:

- Prelude entry, words 17858..17860: the prelude computes an end pointer for the position list instead of copying the count, and no longer clears t0.
- Loop latch and hand-off, words 18162..18168: the loop compares its position pointer with the end pointer and branches straight back to word 17870. After the loop the prelude sets a3 and t1 and jumps to the batch writer (word 16361) or the ordinary writer (word 5275) itself. The old register restore is no longer executed, and words 18169..18188 are unreachable.
- Batch writer entry, words 16361..16387: the entry starts two words later and no longer sets s1 or runs `addi a1,a1,0`.

At 128 positions the prelude takes at most 69,012 cycles and the writer 65,217, so the opening bound is 134,229 cycles. The bound is attained on a 128-position set in the emulator. dc5d1b83 claims 840,681,548 + 134,381; this tree opens in 152 cycles fewer.
