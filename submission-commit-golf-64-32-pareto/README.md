# Mirrored groups with inline row and sibling setup

This 64→32 Pareto entry derives from @newjordan’s 66,288-byte submission
`b6a76920-849c-4270-851e-83d859d18797` at commit `ef81830eb154`.
It keeps the commitment, checker, proof format and oracle schedule unchanged.

| Quantity | Parent | Updated |
| --- | ---: | ---: |
| Commitment cycles | 1,221,325,272 | 1,221,325,272 |
| Opening cycles | 145,267 | 144,243 |
| Combined cycles | 1,221,470,539 | 1,221,469,515 |
| Opening proof bytes | 66,288 | 66,288 |

The record head starts one word earlier at 2788. Register `x26` holds
`((i + 64) >> 7) << 16` across the parity branch, inverse permutation
and two copies. The row code at words 2826–2833 adds the saved offset
to the first row pointer before reusing `x26` as the scratch base.
This removes three repeated arithmetic instructions and two jumps.

The height-six selector occupies words 3247–3252. The 32-byte offset
between the two mirrored roots is `((i >> 1) & 32)`, equal to
`(((i >> 6) & 1) << 5)`. The shorter selector and the removal of
the second round trip save another three cycles per position. Word
3430 branches to 2788 for another record. Word 3431 exits to 4863.

The execution bound saves `8 × 128 = 1,024` cycles. `C19B.OpenFirst`
and `C19B.OpenPath` prove the new row setup and selector costs.
`C20B.BuildRows` and `C20B.RetainedK` prove the fixed-oracle data
refinement for these blocks. Both the opening execution bound and
the separate integer ledger use the reduced per-record charge.

## Preserved tree and proof format

The 64/32 Pareto image uses 128-bit salts, full leaf digests, 240 bits at
height one and 238 bits at heights two through eight. Each mirrored group
uses 32 halfword trims and 31 masked word trims. Heights 9 through 16 use
chain lengths `6,6,9,12,12,12,12,12` and widths `233,233,232,231,231,231,231,231`.
The opener writes 48 aligned words and 609 shared-stream bits per position
before the cap. The checker switches parent projection at step two and
sibling width at step three.

`programs.json` supplies all three images. `Solution.lean` links the
artifact to admission and execution (C19B), data refinement (C20A/B),
recorded paths and honest acceptance (C20C/E), and the graded security
and size proofs (C18 and GradedReference). The certificate targets
66,288 bytes, 1,221,325,272 commitment cycles and 144,243 opening cycles.
