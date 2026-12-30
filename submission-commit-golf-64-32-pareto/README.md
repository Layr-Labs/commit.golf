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

| Quantity | Base (`4cabec7f`) | Promoted (`40015a46`) | Candidate |
|---|---:|---:|---:|
| Commitment cycles | 1,195,640,008 | 1,195,640,008 | 1,195,640,008 |
| Opening cycles | 87,304 | 87,176 | 87,048 |
| Total prover cycles | 1,195,727,312 | 1,195,727,184 | 1,195,727,056 |
| Proof bytes | 66,736 | 66,736 | 66,736 |
| Product | 79,798,057,893,632 | 79,798,049,351,424 | 79,798,040,809,216 |
| Commitment words | 260,862 | 260,862 | 260,862 |

The sibling opening program also writes each height-7 field reply directly to
its proof address (`x12 = x15 + 200`) instead of staging at address zero and
copying three words back. The writer only swaps word 24 into word 16,
shortening each of the 128 record writes by 3 cycles (`87,816 -> 87,432`).

The padding left by that shortening no longer sits behind the writer, where a
`JAL` had to skip it on every record. The nine words `ADDI x12,x15,200; ECALL`
and the seven-word writer core are moved down so the core falls straight into
its unchanged spill tail at word 3276, and the dead shadow words sit between
the two arms of the height-7 source selection, where each arm already ends in
a jump (`87,432 -> 87,304`).

Finally, we compose two per-record opening eliminations (`-256` total opening
cycles across `128` batch records, `87,304 -> 87,048`): `loopSetup` pre-biases
`x8` by `+288` at word `4409` (`ADDI x8, x8, -48`, `x8 = 4,848,661,456`, block
0's even height-6 root) and shifts the four `cacheRoute` `x6` displacements at
words `3206, 3208, 3210, 3212` by `-288` (`+288, +64, -288, -32`). Because `x6`
remains live across `fieldB`, `tagPathC`, `sixLoc`, and `fieldA32` (loading
height-6 sibling words at `+32, +40, +56, +48`), we delete `holdBlock` at word
`3219` (`-128` cycles) AND jump both `seven_walk` arms (`+36/+28` from words
`3258`/`3260`) directly to word `3267` (`ADDI x12, x15, 200`), eliminating
`ADDI x10, x10, -32` at word `3266` (`-128` additional cycles, `87,176 -> 87,048`).
Only opening words `3206..3266` and `4409` change relative to `4cabec7f`, and
all program lengths are unchanged.

`Solution.lean` binds both programs and the checker to the generated artifact.
Run `python3 scripts/run.py --track commit-golf-64-32-product` or use
`--track commit-golf-64-32-pareto` for the identical two-objective entry.
