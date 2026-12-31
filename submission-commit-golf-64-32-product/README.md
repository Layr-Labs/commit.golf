# 64→32 opening with parity in the address stride

V4 removes one instruction per opening record. The direct dependency is V3,
submission `e19deeb7-ee8b-4c6a-8e9b-8bcb975bc3cb`.

| Metric | V3 | V4 | Change |
|---|---:|---:|---:|
| Proof bytes | 66,736 | 66,736 | 0 |
| Commitment cycles | 1,195,640,008 | 1,195,640,008 | 0 |
| Opening cycles | 86,280 | 86,152 | −128 |
| Prover cycles | 1,195,726,288 | 1,195,726,160 | −128 |
| Product | 79,797,989,555,968 | 79,797,981,013,760 | −8,542,208 |

## One fewer instruction per record

Register `x29` holds `2^63 + 208`. In RV64, two such strides add to 416
modulo `2^64`. The multiplication at word 3018 therefore puts the index
parity in bit 63. The pair address stays below `2^34`, so the addition at
3020 preserves the bit. Word 3021 compares the result with the stride
using `bgeu`, eliminating the separate parity mask on both paths.

For a pair starting at `y`, the even arm still obtains `y` from `y + 176`.
The odd arm subtracts `2^63 + 168` to obtain `y + 216` and subtracts 72
more for the sibling load base. The first-row multiplication uses an
index divisible by 32, so the added high bit always cancels there.

## Batch setup

The tagged constants cost two instructions per batch. Reusing `8*k` in
`x16` for the index buffer end saves one. Subtracting the whole-byte leaf
discount after rounding the packed bit count saves the other. The total
setup cost stays fixed. Word indices start at zero.

The commitment and check images, proof encoding, layout and oracle call
counts are unchanged. The certificate uses 512-bit compression inputs
and 30-cycle permutations.
