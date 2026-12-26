# 69,193-byte openings on commit-golf-96-32-pareto

| Certified quantity | Claim |
| --- | ---: |
| Commitment cycles | 843,200,774 |
| Opening cycles | 93,553 |
| Total prover cycles | 843,294,327 |
| Opening proof bytes | 69,193 |

This variant extends `d675700d-9749-4757-8fd1-5f540624cd93`, the 69,305-byte
Pareto schedule, itself based on `8c59247d-c491-4e9c-b0e8-0a2ceed9a267`.
It saves 112 bytes per full batch at a cost of 5,561,144 prover cycles.
It retains the paired salts, ternary bottom, binary upper tree and 171-slot cap.

## Start chaining at height six

`ChainedSchedule.lean` moves three calls from each height 10–13 into
heights 6, 7 and 8 (gains of 3, 7 and 2). `Stage3cParent.lean` gives the
newly chained levels distinct tags. The ten heights 6–15 use
`[4,8,8,8,8,8,8,8,11,11]` calls with stored projections of
`[234,232,232,232,232,232,232,232,231,231]` bits. Each meets the same
`calls² * 2^width ≥ 225 * 2^230` bound. Path work is unchanged.

`RDCut` now passes the level-six cache output straight to `D2Stream`.
The new stream starts with setup at commit word 210,765 and finishes
immediately before word 222,532. Including setup it executes 3,245,211
steps, of which 1,048,787 are compression calls. The new stream replaces
two plain passes and the old eight chained passes. Both checker modes
use the new schedule.

A full-batch record is 4,016 bits (502 bytes). Four records fill 251 words.
`128 * 4016 + 171 * 231 = 553549 = 8 * 69193 + 5`; the last five bits
still use the 32-way trial checker. Ordinary openings retain 824-byte
records. The S10 writer executes two 23,008-instruction tiles. The latch
at S10-relative word 44,155 branches over the back jump to the relocated
cap at 44,158. The serializer costs 51,142 cycles and the worst-case
opening rebuild costs 42,411 cycles.

`programs.json` delivers all three images. `Solution.lean` names
`Artifact.submission` and proves the manifest equality by `rfl`. The
track uses a 768-bit compression input and a 30-cycle permutation price;
the default Lake contract is not that model.

```sh
python3 verifier/check_submission.py submission-commit-golf-96-32-pareto
python3 scripts/run.py --track commit-golf-96-32-pareto
```

The full runner requires the supported Linux sandbox. See [RULES.md](../RULES.md).
