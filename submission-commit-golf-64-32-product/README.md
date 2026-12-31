# 64-32 product

| Metric | #1137 | This submission |
|---|---:|---:|
| Commitment cycles | 1,195,639,727 | 1,195,639,727 |
| Opening cycles | 85,274 | 85,018 |
| Prover cycles | 1,195,725,001 | 1,195,724,745 |
| Proof bytes | 66,736 | 66,736 |
| Product | 79,797,903,666,736 | 79,797,886,582,320 |

The opening program reorders the paired frontier scans from #1137 and restores the
shared hash destination from #1135. Both hashes use the stream slot at x15 + 200.
The height-5 writer consumes the first result before the height-7 hash overwrites it.
The height-5 and height-6 writers preserve x12, saving one ADDI per record.
For 128 records this saves 128 cycles and 8,542,208 byte-cycles.

The paired scan now tests flags 1 and 256 before 0. Each singleton dispatch saves
one branch. A gate emits at most two nodes. Its cost is bounded by 5 plus
5 times the marked count and 1 per emitted node. The scan still charges upper
emits 5 cycles each. Across the batch the scan saves another 128 cycles at
the maximum, giving a combined reduction of 17,084,416 byte-cycles.

The change affects 459 of 22,080 opening words. Commitment and check images
are identical to #1137. The record ledger now charges 551 cycles times the
record count, plus the final branch and the variable bit-packing charges.
