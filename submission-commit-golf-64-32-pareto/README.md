# Word-aligned parent input at 65,472 proof bytes

The target for the 30-cycle permutation schedule is 2,041,082,713 prover cycles.
The commitment uses 2,040,690,378 cycles and the opening bound is 392,335 cycles for 128 positions.
Proof bytes, the opening program and the security argument are unchanged.

This builds on 0xplemonade's 64-32 Pareto submission `efaba658` (and through it on benbuschmann's
`54792668`, jjllzhang's `4f61b812` and ekrembal's `1a30c52f`). The change is to the hash input
layout of every first-stage parent call, and to the code that builds it.

## What changed

A first-stage parent input used to be `h·2^476 | right·2^238 | left`: the right child was packed
directly above the 238-bit left child, so building one input in place took 5 loads, 2 masks,
12 shift/or instructions, 5 stores of the packed words and 5 more stores to put the children back
after the call (36 ordinary instructions per node at height 0, 37 above).

The input is now word-aligned: `h·2^494 | right·2^256 | left`. The left child fills bits 0..237,
the right child bits 256..493, and the height sits above the right child, so bit 511 stays clear and
the first-stage and continuation domains stay disjoint (`ChainedEncoding.lean`). Each child is
already in its own 32-byte slot in the heap, so the input is the two children themselves with
only their top words masked in place. The specialized heights 0..7 now spend, per node:

- height 0: `ld, and, sd` for each top word, then the four calls: 13 ordinary instructions;
- heights 1..7: the right top word also gets the height (`or`) for the first call and is stored
  back masked after it: 15 ordinary instructions.

The heap therefore ends each node with exactly the masked children it held before, so the opener,
the trapdoor and every heap-content proof are unchanged. The four-call chains, their counters and
the truncation widths are unchanged.

The shared packer used by the generic loop for heights 8..23 and by the checker copies seven words
and ORs the height into the eighth. It keeps its 31-step length (twelve no-ops), so the cycle
accounting of its callers does not change.

| | efaba658 | this |
|---|---:|---:|
| ordinary instructions, commit | 825,924,293 | 449,878,733 |
| compressions / permutations | 67,302,655 / 35,079,680 | same |
| commit cycles | 2,416,735,938 | 2,040,690,378 |
| opening bound | 392,335 | 392,335 |
| proof bytes | 65,472 | 65,472 |

## Proof changes

- `ChainedEncoding`: the new `symbolCode` for first-stage symbols and its injectivity proof.
- `ChainedFirstPackValue`, `ChainedFirstPackCode`: the word-aligned packed value and the new packer.
- `ChainedFastLayout`, `ChainedFastOps`, `ChainedFastValues`, `ChainedFastControl`: the new node
  plan (in-place masking, tagged top word, restore), the height register `h << 46`, and the new
  hand-off address 48,248. The symbolic node simulation and the heap-content proofs are reused.
- `ChainedCheckerControllerCode`: the checker's packer words.
- `ChainedParentRun`, `ChainedCommitExecution` and the delivered certificate: the new totals.
- `Solution.lean` states the certificate for the exact artifact.
