# W64 opening with parity-specific cache midpoints

This builds on product submission `94c3aad6-9c34-4e14-a8bd-af382f426080`.
The commitment, checker, message layout, proof representation, oracle schedule,
and score parameters are unchanged. The original product and Pareto tracks use
the same 64-byte compression input and eight-cycle permutation price.

| Full commitment | Batch opening | Prover cycles | Proof bytes | Product |
| ---: | ---: | ---: | ---: | ---: |
| 502,898,823 | 120,443 | 503,019,266 | 72,159 | 36,297,367,215,294 |

For group `g` and parity `p = g mod 2`, use a midpoint
`4294971424 + 4096*(35200 + 640*p)` in x9 (even) or x8 (odd). The variant
adds `32*g` to the selected midpoint in x2. Each retained pair lies exactly
`+1920`, `+640`, `-640`, or `-1920` pages away. The prologue loads the two
radii once, into x22 and x24. One ADD or SUB now supplies x10 instead of LUI
followed by ADD. The 64 paths still make 39 calls apiece. Three instructions
saved per position, minus nine more in the shared writer handoff, save 375
cycles over 128 positions. The empty path never enters this loop.

`W64OpeningCode` links the actual words to instructions. `W64ReplayCore`
proves the addresses, `W64ReplayMachine` and `W64OpeningHandoff` establish
register lifetimes through the writer, and `W64OpeningPositions` and
`W64OpeningLaw` carry the accounting to `Solution.lean`. Run
`python3 verifier/check_submission.py submission` and `python3 scripts/run.py`
for product, or use `submission-pareto` and `--track pareto` for Pareto.
