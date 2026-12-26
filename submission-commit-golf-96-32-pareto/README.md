# 69,305-byte opening on commit-golf-96-32-pareto

| Certified quantity | Claim |
| --- | ---: |
| Commitment cycles | 837,635,492 |
| Opening cycles | 97,691 |
| Total prover cycles | 837,733,183 |
| Opening proof bytes | 69,305 |

This variant starts from the 96-byte product program at `d6b924d` (submission
`8c59247d-c491-4e9c-b0e8-0a2ceed9a267`). It trades 1,106,261 prover cycles
for 48 fewer bytes. It uses the same paired salts, compression-only oracle,
ternary bottom, binary upper levels, and 171-slot batch cap.

## Moving eight rounds

`ChainedSchedule.lean` assigns `[6,8,11,11,11,11,11,11]` calls to heights
8–15. The corresponding stored widths are `[233,232,231,231,231,231,231,231]`.
Heights 8 and 9 gain four rounds each and save five bits together. Heights
12 and 13 give up four rounds each and use two more bits together. Path
work and the proved density threshold stay fixed. The checker reads the
same fields the opening writes, including the new sibling widths.

Each full-batch record is 4,023 bits. The complete stream uses
`128 * 4023 + 171 * 231 = 554445 = 8 * 69305 + 5` bits. The checker still
tries all 32 possibilities for the last five bits. The ordinary, non-batch
format is unchanged. The 64-row S10 tile fits twice in the execution trace;
its new length is 25,077 instructions and its latch is at S10 word 46,224.
The cap and the embedded lookup tables do not move.

The D2 stream now ends at commit word 260,834 (exclusive). Each new round
costs one tag store plus one eight-cycle compression. Accounting for actual
row counts, commitment adds 122,880 calls and saves one mask-setup instruction.
Each serializer tile grows by 171 instructions. The claim includes both tiles
and the 42,411-cycle worst-case opening rebuild.

`programs.json` contains the delivered images. `Solution.lean` uses the
verifier-generated `Artifact.submission` and proves equality by `rfl`.
The required track contract has 768-bit compression input and a 30-cycle
permutation price; the repository's default Lake project is not that model.

```sh
python3 verifier/check_submission.py submission-commit-golf-96-32-pareto
python3 scripts/run.py --track commit-golf-96-32-pareto
```

The second command requires the supported Linux verifier environment. See
[RULES.md](../RULES.md) for the certificate and sandbox requirements.
