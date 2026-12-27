# 69,065-byte openings on commit-golf-96-32-pareto

| Certificate quantity | Claim |
| --- | ---: |
| Commitment cycles | 853,686,538 |
| Opening cycles | 99,171 |
| Total prover cycles | 853,785,709 |
| Proof bytes | 69,065 |

This variant extends `fc2cdaf7-3ffb-4b8e-8f21-3440d4dbab4e` by moving the
238-bit projection boundary from output level six to level two. It saves
128 bytes for a batch of 128 leaves and adds 10,491,382 prover cycles.
The lower plain binary nodes now use all the space savings allowed by
`ChainedSchedule` at one call per parent. No extra oracle queries are needed.

`Chained.wireWidth` in `Stage3cParent.lean` retains 256 bits for the
ternary result and the root. Plain binary levels keep 238 bits. The ten
heights 6–15 still use `[4,8,8,8,8,8,8,8,11,11]` calls and keep
`[234,232,232,232,232,232,232,232,231,231]` bits. The local cache, opener
and both checker modes agree on the new node values. The cache uses a
halfword load, a 14-bit mask and a word store instead of a halfword clear
on 5,242,882 nodes. The tagged stream moves to commit word 218,369;
the last 727 words start at 230,136. Its rounds and tags are unchanged.

The batch encoder writes 4,008 bits per record, then 171 slots of 231 bits.
`128 * 4008 + 171 * 231 = 552525 = 8 * 69065 + 5`. The last five bits
still use 32 trials. The S10 writer executes two 24,024-instruction tiles,
then writes the cap. Rebuild costs at most 45,997 cycles and serialization
costs 53,174. Non-batch records still use 824 bytes.

`Solution.lean` uses `Artifact.submission` directly. `programs.json` contains
all three images. Use the 96-byte compression, 30-cycle permutation track,
not the default Lake contract:

```sh
python3 verifier/check_submission.py submission-commit-golf-96-32-pareto
python3 scripts/run.py --track commit-golf-96-32-pareto
```

The full runner requires the supported Linux sandbox. See [RULES.md](../RULES.md).
