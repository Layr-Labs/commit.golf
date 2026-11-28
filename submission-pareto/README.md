# Five 5-ary levels, a 3-ary level 5 and three binary levels (pareto track)

Shape: radix 5 at levels 0-4, radix 3 at level 5, radix 2 at levels 6-8, radix 5 at levels 9-12
(13 levels; counts 16777216, 3355444, 671089, 134218, 26844, 5369, 1790, 895, 448, 224, 45, 9, 2, 1).
Every internal node is one permutation call on `0^320 || c0 || ... || c4`; a radix-`r` level uses
slots `5-r ... 4` of its group.

Opening proof: per opened position an 816-byte record (16-byte salt, 5 x 128 bytes of 5-ary rotation
slots, 2 x 32 bytes of 3-ary siblings, 3 x 32 bytes of binary siblings), then the 224 level-9 nodes
(7,168 bytes). At 128 positions: 816 * 128 + 7168 = 111,616 bytes.

Certified: commit 472,473,324 cycles; opening 45,641 cycles (316k + 939 plus the salt pass);
proof 111,616 bytes.

The level-9 table (224 nodes, 7,168 bytes) is copied through the permutation instead of by
`LD`/`SD`: 45 forward calls write `P(group g)` (200 bytes from each 368-byte-stride group) to a scratch
area 8,192 bytes past the table start, then 45 inverse calls write `P⁻¹(P(group g)) = group g` back into
the proof at `160 g` past the table start (each reply's 40 extra bytes are overwritten by the next group;
the exit subtracts the 32 bytes the last reply covers past the table). 916 cycles and 90 permutation
calls instead of 1,888 cycles; the emitted bytes are identical (technique of d3f1eb83's level-7 footer).

The opener's record writer handles levels 0-1 and 2-3 as pairs: one `REMU`/`DIVU` by 25 per pair and a
`jalr` into one of the image's 25 pair variants (words `6144 + 4096 p + 128 v`), level 4 dispatches into
its per-digit copy variant, the 3-ary level into one of three variants; the nine level bases and the
divisor 25 are loaded into registers once. 316 instead of 488 cycles per record. The proof bytes, the
trapdoor, the commitment image and the checker are unchanged from f4571c54.

Derived from submission d981758b (the same tree with a 4-ary level 5) with the 3-ary construction of
88953167 / 5eab30a3. The checker wraps the unchanged 13-level donor checker; the wrapper expands each
compact record into a 1,688-byte donor record and recomputes levels 10-12 from the table
(45 + 9 + 2 = 56 permutation calls).
