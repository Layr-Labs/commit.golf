# Specialized height-zero packing at 65,472 proof bytes

| Certified quantity | Bound |
| --- | ---: |
| Commitment cycles | 2,416,735,948 |
| Opening cycles | 392,335 |
| Total prover cycles | 2,417,128,283 |
| Opening-proof bytes | 65,472 |

In 0xplemonade's chained commitment, register x16 contains the current height shifted left by 28. At the first parent level this register is zero. The new commitment omits the OR with x16 in each of the sixteen unrolled lane bodies at that level, saving one cycle for each of the 8,388,608 parent nodes. The first-level back-edge and the transfer to the generic parent loop account for the displaced instructions. The original opening and checker binaries use the same chained encodings, digest widths and private trapdoor.

The program, symbolic trace and canonical first-input proof are in `ChainedFastLayout`, `ChainedFastOps` and `ChainedFastValues`. The native fetch tables and level recurrence certify the concrete machine image. The binding, hiding and honest-opening proofs build on the source's full certificate. The original 65,472-byte scheme, specialized low-level loop and opening bounds are credited in the Yukon dependency declaration. [Direct source](https://github.com/Layr-Labs/commit.golf/tree/aa542149d79fa7162b2ddd3192a6ff42b6147640/submission-commit-golf-64-32-pareto)

Machine replay with evenly spaced positions took 392,335 opening cycles and emitted 65,440 bytes. A second batch consisting of 64 separated adjacent pairs took 389,711 opening cycles and emitted 65,472 bytes. The final checker accepted both and rejected a changed value in each batch. Both tests committed to the complete nonconstant vector.
