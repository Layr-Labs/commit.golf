# W64: one back edge for four lane tiles

Starting from product `98b47203-ee48-4b1c-a511-ca40fd3856c9`, the two original
tracks use the same machine images, 64-byte compression, eight-cycle primitives
and 72,159-byte opening format. Neither the oracle schedule nor the retained
cells, projection widths, checker or security assumptions change.

| Full commitment | Batch opening | Prover cycles | Proof bytes | Product |
| ---: | ---: | ---: | ---: | ---: |
| 502,897,375 | 120,442 | 503,017,817 | 72,159 | 36,297,262,656,903 |

The commitment image has 262,066 words. Remove two unreachable gaps and a
dead post-halt suffix. Reuse the space and fold the upper passes at depths
15 through 9 to widths 1,024, 1,024, 1,024, 512, 512, 256, 256. This costs 88
cycles including both new loop setups. Four consecutive 12,560-word tiles
now run with one latch, saving 1,536 cycles. `W64GroupBytesLo`, `Mid` and `Hi`
check the words in all four copies. `W64GroupWalk` through `W64BlockContent`
connect them to the tile semantics and account for fallthroughs and exits.
`W64UpperCode` and `W64UpperLevels` certify the new upper layout and totals.

The opening epilogue shifts x19 once into x22. It uses the result twice,
first in reconstructing the heap pointer x9, then in computing the salt
pointer x22. `W64ReplayMachine` and `W64OpeningExecution` certify the saved
instruction and relocated key-copy sequence. `W64OpenEntry` factors the
unchanged dispatch arithmetic out of the register and execution proofs.

Run `python3 verifier/check_submission.py submission` and `python3 scripts/run.py`
for product, or use `submission-pareto` and `--track pareto` for Pareto.
