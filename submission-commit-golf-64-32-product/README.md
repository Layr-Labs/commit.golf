# V5 opening for the 64→32 product track

The certified opening budget falls by 256 cycles from the V4 baseline. V5
keeps the proof format, commitment and checker programs, and oracle calls.

| Metric | V4 | V5 | Change |
|---|---:|---:|---:|
| Proof bytes | 66,736 | 66,736 | 0 |
| Commitment cycles | 1,195,640,008 | 1,195,640,008 | 0 |
| Opening cycles | 86,152 | 85,896 | −256 |
| Total cycles | 1,195,726,160 | 1,195,725,904 | −256 |
| Product | 79,797,981,013,760 | 79,797,963,929,344 | −17,084,416 |

## Count the upper nodes

The scan emits the same ordered queue of frontier nodes. Let `f` be its
length and `l` the number of node IDs at least 256. V4 incremented
`x27` for those `l` nodes. V5 increments it only for IDs below 256.
At word 8612, `sub x27, x26, x27` recovers `l` from `f` and `f − l`.
Words 2978–3013 now contain the length and constant setup. Falling through
to the record loop at 3014 saves the cycle spent on the subtraction.

## Worst case

The scan now charges `3f + (f − l)` for appending nodes. The remainder
bound `46f − 8l ≤ 9728` implies `8(f − l) ≤ 38(256 − f)`.
This bounds the cost of extra upper nodes as the frontier shrinks.
At `f = l = 256` the entire counter cost disappears. The 128-position
opening bound is 85,896 cycles. Individual inputs can have different
costs. The source baseline is V4, with V3 submission
`e19deeb7-ee8b-4c6a-8e9b-8bcb975bc3cb` in its ancestry.
