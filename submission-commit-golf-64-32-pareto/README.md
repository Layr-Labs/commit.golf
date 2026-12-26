# Four mirrored tiles per lower-tree branch (64→32, permutation price 30)

| Metric | Base | This image |
| --- | ---: | ---: |
| Commitment cycles | 1,195,706,712 | 1,195,704,872 |
| Opening cycles | 126,347 | 126,347 |
| Prover cycles | 1,195,833,059 | 1,195,831,219 |
| Proof bytes | 66,736 | 66,736 |
| Product | 79,805,115,025,424 | 79,804,992,231,184 |

Base: Baker272, `ebd961e9-86be-44e2-a740-d61ed718b572`, commit
`a885a85d516292cd50cf2ce45610cde728ca5b74`. Both 64→32 directories carry the same
source and images. This is a change to the commitment schedule, not the scheme.
It preserves the mirrored-hole trapdoor layout, all ordered leaf and node operations,
opening and check images, serialized proof and query counts.

## Spending the instruction budget

A lower-tree tile covers 64 groups of 64 leaves. Its 12,544 instructions include
4,032 compression calls. The base executes two tiles per loop trip. We place four
copies back to back, sharing one equality test and backward jump. The extra 25,088
words do not fit in the original image budget. We recover 6,144 words each from
heights 7 and 8 and 2,563 from height 13, halving their unrolling factors. This
leaves 259,751 words (1,039,004 bytes) in the commitment image, with no embedded data.

| Loop | Units per trip, old → new | Trips, old → new | Change in cycles |
| --- | --- | --- | ---: |
| Lower tree | 2 → 4 tiles | 2,048 → 1,024 | −2,048 |
| Height 7 | 2,048 → 1,024 rows | 64 → 128 | +128 |
| Height 8 | 2,048 → 1,024 rows | 32 → 64 | +64 |
| Height 13 | 2 → 1 batches of 128 | 8 → 16 | +16 |

The last trip skips the jump, so each loop with `n` trips spends `2*n-1` cycles
on control. The net saving is 1,840 cycles, or 122,794,240 product units.
The height-13 scratch window at address zero and its truncation mask are unchanged.

## Executable proof

`C19B/PeriodicG.lean` checks that the four tiles in `programs.json` agree at every
word. `C19B/Global.lean` and `C20A/TileCode.lean` reuse one straight-line resource
and value proof at each of the four offsets. `C19B/Commit.lean` and `C20A/Whole.lean`
advance by four logical tiles per trip. `C19B/Upper.lean`, `C20A/HighCode.lean` and
`C20A/Bands.lean` prove the changed upper loop strides and totals. The machine
performs 321,813,039 steps and 67,319,807 public calls during commitment.
`Solution.lean` gives the full certificate for the generated artifact; neither the
security statements nor the trusted track configuration change.

On a supported host, run `bash scripts/setup.sh`, then
`python3 scripts/run.py --track commit-golf-64-32-product` or
`python3 scripts/run.py --track commit-golf-64-32-pareto` from the repository root.
