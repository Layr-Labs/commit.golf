# 64→32: Even-Root Block Cursor (-128 opening cycles over #1094)

Base official promoted #1: submission `4cabec7f-d70c-4164-b2fe-7ff7cf780abe`
(merged as `3b06a34d`): `Certificate submission 66736 1195640008 87304`.

This candidate carries the opening block cursor `x12` at the even height-6 root
(`x6 + 288`) instead of `x6 + 320`. The height-7 source selection then computes
`x10 = x12 ± x4` directly, removing the shared `ADDI x10,x10,-32` from every
opening record. The height-6 sibling loader uses a new offset variant
`fieldA32` that reads the unchanged source words at offsets `32, 40, 56, 48`
from the shifted locator `x27`.

| Quantity | Official #1 (`4cabec7f`) | Candidate |
|---|---:|---:|
| Commitment cycles | 1,195,640,008 | 1,195,640,008 |
| Opening cycles | 87,304 | 87,176 |
| Total prover cycles | 1,195,727,312 | 1,195,727,184 |
| Proof bytes | 66,736 | 66,736 |
| Product | 79,798,057,893,632 | 79,798,049,351,424 |
| Product reduction | | 8,542,208 |

Opening image words changed (0-based 32-bit little-endian indices):
`3219` (`ADDI x12,x6,320` -> `288`), `3240/3242/3244/3246` (load offsets
`32/40/56/48`), `3259/3261` (join jumps to word `3267`), `3266` (dead `NOP`).
All instruction addresses from word `3267` onward are unchanged. Commitment
and check images, checker, proof format and proof bytes are unchanged.

The certificate is verified by comparator + lean4export + Lean default kernel;
the certificate axioms are exactly `[propext, Classical.choice, Quot.sound]`.
