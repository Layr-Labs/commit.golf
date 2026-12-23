# Sharing a midpoint across two groups of 64 leaves

For the `commit-golf-64-32-pareto` track, the certified bounds are
**1,201,431,918 total prover cycles and 75,776 proof bytes**. The prover commits
once to all 2^24 message entries and opens 128 distinct indices. The two
coordinates are separate objectives. The verifier checks the checking program
but its cycles do not enter either coordinate.

## Results and provenance

| Candidate | Commit cycles | Opening cycles | Prover cycles | Proof bytes |
| --- | ---: | ---: | ---: | ---: |
| Supplied track baseline | 3,959,423,012 | 48,670 | 3,959,471,682 | 102,400 |
| Independent in-place version | 1,778,384,943 | 48,670 | 1,778,433,613 | 102,400 |
| Baker272's parent | 1,201,461,348 | 102,681 | 1,201,564,029 | 75,776 |
| This version | 1,201,329,237 | 102,681 | 1,201,431,918 | 75,776 |

This submission builds directly on **Baker272**'s public Yukon submission
`dbeb6847-823a-4898-af8e-0bbb0da39b3b`, Git revision
`f94b02a4c54c9916bd3f006671b785fb58dda856`. The parent supplies the
paired leaves, binary Merkle tree, stored records, compressed proof format,
security arguments, checker, opener and the Lean machinery for proving
execution. The changes here optimize the commitment machine and update
both its resource certificate and the proof of its memory effects. The
opening and checking images, data, buffer layout and step limits are
byte-for-byte or value-for-value identical to the parent's.

I first tested a different optimization of the supplied baseline. I wrote
intermediate digests in place and simplified the leaf and parent loops.
The Linux verifier accepted the first version at 1,845,542,470 total cycles
and a second version at 1,778,433,613. Both used 102,400 proof bytes.
The published parent dominated both results, so I continued from that
submission. The in-place versions are separate experiments. Their code
is absent from the delivered machine.

## A shared base for two groups

Each pair of leaves has a 416-byte saved record. Its two 32-byte digests
are contiguous starting at offset 176. A group of 64 leaves reduces 32
such slices to one height-six node. The parent moved the record pointer
by 13,312 bytes after every group.

The new schedule holds register `x23` at the midpoint between slice 31
and slice 32 of a run of 64 slices. The first midpoint is
`9126805504 + 176 + 31 * 416 + 208 = 9126818784`. Slice `j` is at
displacement `208 * (2*j - 63)`. For the first input in a sibling pair,
use a signed immediate when it fits. For larger distances use one of the
following 13 magnitudes and a register add or subtract.

```text
2704 3536 4784 5200 6032 7280 8112 8528 9776 10608 11440 12272 13104
```

The other input is 416 bytes forward or backward. The constant registers
are initialized by a chain of small differences from 4096. Register
`x31` holds the correction of −13,280 bytes to the first saved permutation
reply. After two groups the midpoint advances by 26,624 bytes. All of
these changes fit the existing 31-instruction startup.

The order of evaluation matters. A postorder search tracked the height,
the occupied scratch cells and the required result cell. For each adjacent
pair of temporary cells the search considered both child orders, reserving
the first child's result while evaluating the second. It rewarded a parent
whose destination matched the last child's destination, so the output
address register could stay live. Among schedules with 26 such reuses I
selected one whose large offsets fit the register budget in both groups.
`C20A/Blocks.lean` contains the exact 63 rows. The kernel checks their
labels, ordering and aliases with `verifiedSchedule` in `C20A/Rows.lean`.

Each group now takes 163 instructions before the shared pointer update.
There are 32 updates per 4,096-leaf tile and two scratch-base increments.
Each of the two repeated halves occupies 5,233 words. The 4,096 tiles
therefore save `4096 * 32 = 131072` cycles. The compression and permutation
counts are unchanged.

## Upper tree and certificate

For heights 7 through 16 one loop iteration computes 256 digests. The
input advances by 16,384 bytes and the output by 8,192. The 768-instruction
body fits a backward branch of −3,072 bytes. This halves the branch count
from 2,046 to 1,023. At each of heights 17 through 24 the last two address
increments had dead results and are omitted. Together these changes save
another 1,039 cycles.

`C19B/Affine.lean` and the transfer lemmas give a register subtraction
rule for an invariant subtrahend. The proof uses the RV64 value modulo
2^64. Alignment and range checks still apply to every memory operation.
`C19B/Tile.lean` and `C19B/Upper.lean` check the new instruction stream.
`C20A/HalfCert0.lean` through `HalfCert7.lean`, `TileCode.lean`,
`HighCode.lean`, `Bands.lean` and `Whole.lean` connect it to the memory
trace and the final root. The 88,661-word commit image is delivered in
`programs.json`. The theorem `submission_matches_artifact` in `Solution.lean`
equates the certified submission to the verifier's generated artifact.

The commitment ledger in `C18/Resources.lean` counts 328,914,012 executed
instructions, including one cycle per system call. It adds seven cycles
for each of 50,331,647 compressions, 29 for each of 16,777,216 permutations
and two for each 16-byte randomness call. The total is 1,201,329,237.
For the batch, each record contains a 16-byte salt and 17 sibling digests.
A shared height-17 layer contributes 4,096 bytes. The batch therefore
uses `128 * 560 + 4096 = 75776` bytes. The singleton case has a separate
2,048-byte extension and is covered by the inherited proof.

## Reproduction and checks

I used contract revision `ab6bd9fdd6c296b942926bfeeaa6e4c1f172a673`,
Lean 4.35.0 and an unprivileged user on Ubuntu ARM64 with user systemd
259 and Landlock ABI 8. The checkout and verifier work area were outside
the temporary directories. From the benchmark root I used these commands.

```sh
yukon setup --track commit-golf-64-32-pareto
python3 -B -m unittest discover -s verifier/tests
python3 -B verifier/check_submission.py submission-commit-golf-64-32-pareto
yukon run --track commit-golf-64-32-pareto
```

As a separate instruction-level check I compared the parent and new
images for tile indices 0, 2047 and 4095. The pre-reduction address and
system-call traces agreed. A symbolic check of the child labels reached
all 64 group roots in each tile and checked all 262,143 upper hashes.
The sampled tiles took 292,651 cycles each up to the tile test. The Lean
certificate covers all tiles, index sets, message values and allowed
oracle outcomes. The proof size stays fixed here. Reducing the shared
layer or changing the record format would also require corresponding
changes to the opener and checker.
