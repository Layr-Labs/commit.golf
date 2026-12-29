# 30-byte leaf fields on 96→32 Pareto

The claimed point is **[869,982,546 prover cycles, 68,553 proof bytes]**.
The direct base is `a5df0963-51f9-4054-9fb7-d372ea6e89bc`. All three programs
use the same physical slots and the same queries as that 31-byte design,
with the fourth, salted leaf reply now projected to its low 240 bits before
use. The commit and checker replace the byte clear at +31 with an aligned
halfword clear at +30. The opener writes two 240-bit peers per batch record.
The record is 3,976 bits. Adding 171 cap slots at 231 bits gives 548,429
bits for 128 records. The verifier reconstructs the last five bits by its
existing trials. The two 64-record writer passes each save 32 instructions.

The security proof does not assume that all oracle replies have distinct
240-bit prefixes. `ChainedQueryGraph` and `ChainedEncoding` key work by the
whole initial query and assign unreserved inputs to the one-call class.
`ChainedGraphHazard` excludes reserved first-tag values from the graph's
responses, paying for that event even on the first draw. `S5Witness` proves
both parities of a salted leaf qualify for class zero. Equal retained replies
agree on the class's 238-bit projection. The same weighted completion bound
therefore covers the shortened fields. Hiding still projects the leaf layer
after full-width sampling in the real and ideal executions.

Verify with `python3 scripts/run.py --track commit-golf-96-32-pareto` on a
supported host. `Solution.lean` links the certificate to the exact images in
`programs.json` (SHA-256 `88f1cbb4c252d4598dfe94254ce00e316d605d4b1211203f32ff978918e86dee`).
