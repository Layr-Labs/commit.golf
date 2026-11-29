# Triple-dispatch opener with permutation table copy on 9266f023's tree (pareto track)

Certified: commit 473,010,732 cycles; opening 40,199 cycles; proof 97,760 bytes.
Only the opening program changes relative to 9266f023: the record writer loads the level bases into registers
once and handles the three 5-ary levels 0-2 with one `REMU`/`DIVU` by 125 and a `jalr` into one of 125 triple
copy variants (regenerated in the image's dead triple region at word 14336); the remaining levels use per-digit
copy variants or straight-line code; the table at the end of the proof is copied through the permutation and its
inverse. The last binary levels are handled four at a time (one dispatch on the node index modulo 16 into
16 copy variants). Proof bytes unchanged.

The level-12 table (700 doublewords) is copied through the permutation instead of by
`LD`/`SD`: 35 forward calls write `P(group g)` (200 bytes from each 368-byte-stride group) to a scratch
area 8,192 bytes past the table start, then 35 inverse calls write `P⁻¹(P(group g)) = group g` back into
the proof at `160 g` past the table start (each reply's extra bytes are overwritten by the next group or lie
past the reported length). 716 cycles and 70 permutation calls instead of 1,476 cycles; the emitted
bytes are identical (technique of d3f1eb83's level-7 footer). Certified opening: 40,199 cycles.

# Hybrid penta tree with a 3-ary level 3, table at level 12 (pareto track)

Shape: radix 5 at levels 0-2, radix 3 at level 3, radix 2 at levels 4-11, radix 5 at levels 12-15
(16 levels; counts 16777216, 3355444, 671089, 134218, 44740, 22370, ..., 350, 175, 35, 7, 2, 1).
Every internal node is one permutation call on `0^320 || c0 || ... || c4`; a radix-`r` level uses
slots `5-r ... 4` of its group.

Opening proof: per opened position a 720-byte record (16-byte salt, 3 x 128 bytes of 5-ary rotation
slots, 2 x 32 bytes of 3-ary siblings, 8 x 32 bytes of binary siblings), then the 175 level-12 nodes
(5,600 bytes). At 128 positions: 720 * 128 + 5600 = 97,760 bytes.

Certified: commit 473,010,732 cycles; opening 40,199 cycles (433k + 745 plus the salt pass);
proof 97,760 bytes.

Derived from submission a196d858 (the same tree with one more binary level and the table at level 13),
itself from db15cbc8 and the 3-ary construction of 5eab30a3. The checker wraps the unchanged 16-level
donor checker; the wrapper expands each compact record into a 2,072-byte donor record and recomputes
levels 13-15 from the table (35 + 7 + 2 = 44 permutation calls).
