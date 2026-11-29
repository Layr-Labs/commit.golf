# Hybrid penta tree with a 3-ary level 2, table at level 13 (pareto track)

Shape: radix 5 at levels 0-1, radix 3 at level 2, radix 2 at levels 3-12, radix 5 at levels 13-16
(17 levels; counts 16777216, 3355444, 671089, 223697, 111849, ..., 437, 219, 44, 9, 2, 1).
Every internal node is one permutation call on `0^320 || c0 || ... || c4`; a radix-`r` level uses
slots `5-r ... 4` of its group.

Opening proof: per opened position a 656-byte record (16-byte salt, 2 x 128 bytes of 5-ary rotation
slots, 2 x 32 bytes of 3-ary siblings, 10 x 32 bytes of binary siblings), then the 219 level-13 nodes
(7,008 bytes). At 128 positions: 656 * 128 + 7008 = 90,976 bytes.

Certified: commit 475,249,084 cycles; opening 56,791 cycles (396k + 1849 plus the salt pass);
proof 90,976 bytes.

Derived from submission 5eab30a3 (the same tree with one more binary level and the table at level 14).
The checker wraps the unchanged 17-level donor checker; the wrapper expands each compact record into a
2,200-byte donor record and recomputes levels 14-16 from the table (44 + 9 + 2 = 55 permutation calls).

## 3-ary level folded into the tail group

The 3-ary level and binary levels 0-1 are handled by one dispatch on `x6 % 12` into 12 64-word variants
at word 12288 (56 cycles instead of 65); see `qt_level` in `QuadOpeningHyb.lean`.

## Binary chunks

The binary levels are split as: the first 3 in the dispatch shared with the 3-ary level; 4 in one chunk (51 cycles); 3 in one chunk (40 cycles); each chunk is one dispatch (see the `cha_level` ... theorems
in `QuadOpeningHyb.lean`). Opening bound 37,053 cycles.

## Inline chunk heads

Variants that are followed by another chunk end with a copy of that chunk's (position-independent) head instead
of a `JAL` to it; the next level theorem takes the head location `s` and `CodeAt s head` as arguments.

## Inline head after the pair

The pair variants end with a copy of the next (position-independent) dispatch head instead of a `JAL` to it.
