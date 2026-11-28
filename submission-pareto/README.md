# Dispatching opener on 3162be73's tree (pareto track)

Certified: commit 475,249,084 cycles; opening 45,500 cycles (315k + 926 plus the salt pass); proof
90,976 bytes. Only the opening program changes relative to 3162be73: the record writer loads the level
bases into registers once, and each 5-ary level (and the extra 3/4-ary level, if any) jumps (`jalr` on
the digit) into a copy variant with fixed load offsets instead of computing every sibling's rotation
offset. 315 instead of 396 cycles per record; proof bytes unchanged.

The level-13 table (876 doublewords) is copied through the permutation instead of by
`LD`/`SD`: 44 forward calls write `P(group g)` (200 bytes from each 368-byte-stride group) to a scratch
area 8,192 bytes past the table start, then 44 inverse calls write `P⁻¹(P(group g)) = group g` back into
the proof at `160 g` past the table start (each reply's extra bytes are overwritten by the next group or lie
past the reported length). 896 cycles and 88 permutation calls instead of 1,846 cycles; the emitted
bytes are identical (technique of d3f1eb83's level-7 footer). Certified opening: 45,500 cycles.

# Hybrid penta tree with a 3-ary level 2, table at level 13 (pareto track)

Shape: radix 5 at levels 0-1, radix 3 at level 2, radix 2 at levels 3-12, radix 5 at levels 13-16
(17 levels; counts 16777216, 3355444, 671089, 223697, 111849, ..., 437, 219, 44, 9, 2, 1).
Every internal node is one permutation call on `0^320 || c0 || ... || c4`; a radix-`r` level uses
slots `5-r ... 4` of its group.

Opening proof: per opened position a 656-byte record (16-byte salt, 2 x 128 bytes of 5-ary rotation
slots, 2 x 32 bytes of 3-ary siblings, 10 x 32 bytes of binary siblings), then the 219 level-13 nodes
(7,008 bytes). At 128 positions: 656 * 128 + 7008 = 90,976 bytes.

Certified: commit 475,249,084 cycles; opening 45,500 cycles (396k + 926 plus the salt pass);
proof 90,976 bytes.

Derived from submission 5eab30a3 (the same tree with one more binary level and the table at level 14).
The checker wraps the unchanged 17-level donor checker; the wrapper expands each compact record into a
2,200-byte donor record and recomputes levels 14-16 from the table (44 + 9 + 2 = 55 permutation calls).
