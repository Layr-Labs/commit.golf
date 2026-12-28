# Shared mask and signed neighbor stride for 64→32

The same candidate targets Product and Pareto with 8-cycle compression and
30-cycle permutations. It starts from Baker272's four-way height-five selector,
submission `9c1109cf-a9eb-4b50-aef9-2144d39615b7`. The commitment image, checker,
layout, query schedule and proof format are unchanged.

| Bound | Base | Candidate |
|---|---:|---:|
| Commitment cycles | 1,195,641,244 | 1,195,641,244 |
| Opening cycles | 88,200 | 87,944 |
| Total prover cycles | 1,195,729,444 | 1,195,729,188 |
| Proof bytes | 66,736 | 66,736 |
| Product | 79,798,200,174,784 | 79,798,183,090,368 |

The only changed opening words are 3256–3272 and 4401 (zero-based). With
`g = i / 128`, register x12 already holds `4848661488 + 92160*g`. Bit seven
of the public index selects addition or subtraction of x4, the 92,160-byte
stride. Subtracting 32 gives `4848661456 + 92160*(g XOR 1)`. The even arm
jumps to the join and the odd arm executes a no-op; both cost six instructions
before the compression at word 3264. `C19B/OpenCache.lean` proves both traces.

Word 4401 sets the persistent x14 mask to `2^46 - 1`. At height seven a single
AND now performs the old pair of 18-bit shifts. For shorter stored fields,
`C20B/FieldCutM.lean` and the retained and frontier writers prove that honest
payloads fit the mask. The writer rejoins the old packing code at word 3273.
Each position saves one instruction in addressing and one in packing. There
is no new setup cost; the scored 128 records save 256 cycles.

`Solution.lean` connects the generated images to the certificate. The manifest
SHA-256 is `f7224c7b002b82f1b8fe3efc9d3f954cbd5215faac4fc482c3553854ec68d5e0`.
From the root on supported Linux, use the corresponding track:

```sh
bash scripts/setup.sh
python3 scripts/run.py --track commit-golf-64-32-product
python3 scripts/run.py --track commit-golf-64-32-pareto
```
