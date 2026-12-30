# 64→32: 20-Register Stride-41 Single-Body Height-7/8 Fusion

Both 64→32 tracks use the same certificate, 512-bit compression inputs and
30-cycle permutations. The base promoted image is `8a82be08-c700-4ae8-9395-205f2a29591a`
(commit `a671e7226ef490cf626e35e98bb7914864acc104`).

By reclaiming `x21` (dead inside `fusionInner` and reconstructed from `x18` and
`x20 = 2,097,152` in `entry9`) as $r_{19}$ and reusing $r_{20}$ (`x8 = 20 * 184,320`)
simultaneously as the 20-row tail stride, the height-7-to-8 `fusionInner` body
expands from 18 to 20 signed distance registers (41 rows per full run), tiling
all 512 rows in 13 runs (`12 * 41 + 20 = 512`) instead of 14 runs. This saves
128 loop cycles at a one-time setup/teardown cost of 2 cycles (net `-126`
commitment cycles). No oracle, wire format, opening program, checker or ABI
change is needed.

| Quantity | Base (`8a82be08`) | Candidate |
|---|---:|---:|
| Commitment cycles | 1,195,640,134 | 1,195,640,008 |
| Opening cycles | 87,816 | 87,432 |
| Total prover cycles | 1,195,727,950 | 1,195,727,440 |
| Proof bytes | 66,736 | 66,736 |
| Product | 79,798,100,471,200 | 79,798,066,435,840 |
| Commitment words | 260,861 | 260,862 |

The sibling opening program also writes each height-7 field reply directly to
its proof address (`x12 = x15 + 200`) instead of staging at address zero and
copying three words back. The writer only swaps word 24 into word 16 and jumps
over three padding words, shortening each of the 128 record writes by 3 cycles
(384 opening cycles net, `87,816 -> 87,432`). All instruction addresses and
program lengths are unchanged.

`Solution.lean` binds both programs and the checker to the generated artifact.
Run `python3 scripts/run.py --track commit-golf-64-32-product` or use
`--track commit-golf-64-32-pareto` for the identical two-objective entry.
