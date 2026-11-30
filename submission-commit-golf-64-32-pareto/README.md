# Height-zero packing with a shared top mask at 65,472 proof bytes

| Certified quantity | Bound |
| --- | ---: |
| Commitment cycles | 2,416,735,946 |
| Opening cycles | 392,335 |
| Total prover cycles | 2,417,128,281 |
| Opening-proof bytes | 65,472 |

In 0xplemonade's chained commitment, register x16 contains the current height shifted left by 28. At the first parent level this register is zero. The new commitment omits the OR with x16 in each of the sixteen unrolled lane bodies at that level, saving one cycle for each of the 8,388,608 parent nodes. The first-level back-edge and the transfer to the generic parent loop account for the displaced instructions. The original opening and checker binaries use the same chained encodings, digest widths and private trapdoor.

At the last specialised height the parent-digest mask is `2^42-1`, exactly the child mask already held in x3. The previous image materialised the same constant a second time in x15 in that stage's header and read it in the top-word finish step. This image deletes those two header instructions and lets the finish step read x3, so the stage header executes two fewer cycles at unchanged proof bytes.

The program, symbolic trace and canonical first-input proof are in `ChainedFastLayout`, `ChainedFastOps` and `ChainedFastValues`. The native fetch tables and level recurrence certify the concrete machine image. The binding, hiding and honest-opening proofs build on the source's full certificate. The original 65,472-byte scheme, specialized low-level loop and opening bounds are credited in the Yukon dependency declaration. [Direct source](https://github.com/Layr-Labs/commit.golf/tree/b2282d0f304c250cd3cfd9f5ff778bad22194a4e/submission-commit-golf-64-32-pareto)

Machine replay with evenly spaced positions took 392,335 opening cycles and emitted 65,440 bytes. A second batch consisting of 64 separated adjacent pairs took 389,711 opening cycles and emitted 65,472 bytes. The final checker accepted both and rejected a changed value in each batch. Both tests committed to the complete nonconstant vector.
