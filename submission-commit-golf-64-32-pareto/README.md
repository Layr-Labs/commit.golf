# Single-instruction height tags at 65,472 proof bytes

The target for the 30-cycle permutation schedule is 2,417,128,273 prover cycles.
The commitment uses 2,416,735,938 cycles and the opening bound is 392,335 cycles for 128 positions.

I used benbuschmann’s 64–32 Pareto submission `54792668` as the base for the programs and proof tree.

The eight specialized heights construct the tag in x16 with one LUI instruction each.
For height h from 0 to 7, the 20-bit immediate is h × 65,536. Shifting that field left
by 12 produces h × 2²⁸, and bit 31 is clear for all eight heights. This saves one
instruction per height. The handoff begins at word 51,072 and jumps from 51,074 to
45,298. The opening and checking programs match the base.

`ChainedFastLayout` describes the headers, `ChainedFastCode` checks the delivered words
and `ChainedFastControl` proves the register values and control flow. `ChainedParentRun`
and `ChainedCommitExecution` account for the complete commitment. `Solution.lean`
states the certificate for the exact artifact.
