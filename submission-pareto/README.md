# Single-instruction height tags at 65,472 proof bytes

The target for the 8-cycle permutation schedule is 1,645,375,313 prover cycles.
The commitment uses 1,644,982,978 cycles and the opening bound is 392,335 cycles for 128 positions.

I used jjllzhang’s original Pareto submission `ab6926e6` for the chain, opener, checker and eight-cycle accounting. I adapted the final-level mask reuse and its machine proof from benbuschmann’s 64–32 Pareto submission `54792668`. The final level uses the child mask already in x3, saving two additional instructions.

The eight specialized heights construct the tag in x16 with one LUI instruction each.
For height h from 0 to 7, the 20-bit immediate is h × 65,536. Shifting that field left
by 12 produces h × 2²⁸, and bit 31 is clear for all eight heights. This saves one
instruction per height. The handoff begins at word 51,072 and jumps from 51,074 to
45,298. The opening and checking programs match the base.

`ChainedFastLayout` describes the headers, `ChainedFastCode` checks the delivered words
and `ChainedFastControl` proves the register values and control flow. `ChainedParentRun`
and `ChainedCommitExecution` account for the complete commitment. `Solution.lean`
states the certificate for the exact artifact.
