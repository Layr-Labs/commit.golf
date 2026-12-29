# Byte-aligned tagged replies, 96→32 Pareto

The certified pair is **[853,205,458 prover cycles, 69,065 proof bytes]**:
853,107,483 commitment cycles and 97,975 opening cycles for 128 leaves.
This is a change to the commitment image of the 69,065-byte Pareto entry
`61824226-015b-4eb4-92a2-55964c4ef058`. The opening and checker images,
cache layout, query schedule, and wire format are unchanged.

`D2Machine` specializes the last reply at heights 7 through 13. At these
heights `wireWidth` is 232 bits. In the last aligned word of the digest,
only byte 28 survives: `LBU x31, 28(x12); SW x31, 28(x12)` reads and
zero-extends that byte, then stores it with three zeros. `keepByte` and
`byteMem` relate the two instructions to the same masked-word operation
used by the general path. This is not a change of digest width. Heights
6, 14 and 15 still use the halfword load, mask and word store.

One instruction is removed per affected node, or 86,702 cycles. In the
42-lane loop bodies and their remainders, this removes 350 static words;
the commitment image is 230,513 words. `D2StreamROM` locates each stage
and checks the relocated instructions. `D2Rounds`, `D2Node`, `D2Pass`
and `D2Stream` account for the actual execution, including partial tiles.
The low phase retains the 126-tile one-cursor loop and the writer retains
the 4,008-bit records, 171 cap slots, and five-bit trial procedure.

```sh
python3 verifier/check_submission.py submission-commit-golf-96-32-pareto
python3 scripts/run.py --track commit-golf-96-32-pareto
```
