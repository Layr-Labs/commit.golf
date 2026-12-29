# 64→32: finish the scratch row at the last trim

Both 64→32 tracks use the same certificate, 512-bit compression inputs and
30-cycle permutations. The starting product image is `82637605-d020-4a02-a025-18ad3e83d9a2`.

The final two outputs of the height-four reconstruction are complete once
the last trim runs. The following locator uses x27 and sets the next
destination from x15, so no instruction needs to advance x12 to 2816.
The record enters at word 3013. `C19B/OpenPath` uses `levelPKN` and
`chainRootPN`; `C20B/SubPath` uses the corresponding `level_stageN` and
`root2_stageN`. The latter retains the row values and bounds, without
asserting that x12 points past the row. This saves one cycle per record.

In the commitment, the fusion prologue shares a single 2 MiB constant
between the start and end calculations, saving one word and one cycle.
No oracle, wire format, checker or ABI change is needed.

| Quantity | Base | Candidate |
|---|---:|---:|
| Commitment cycles | 1,195,640,389 | 1,195,640,388 |
| Opening cycles | 87,944 | 87,816 |
| Total prover cycles | 1,195,728,333 | 1,195,728,204 |
| Proof bytes | 66,736 | 66,736 |
| Product | 79,798,126,031,088 | 79,798,117,422,144 |
| Commitment words | 260,862 | 260,861 |

`Solution.lean` binds both programs and the checker to the generated artifact.
Run `python3 scripts/run.py --track commit-golf-64-32-product` or use
`--track commit-golf-64-32-pareto` for the identical two-objective entry.
