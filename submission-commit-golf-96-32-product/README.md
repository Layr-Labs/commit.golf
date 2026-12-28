# Pairing commitment banks and reusing address arithmetic on 96→32

This entry saves 518 cycles in the full commitment and 512 in the
128-position opening. I paired two existing blocks of 42 commitment
nodes, retaining the same tag and compression sequence. The proof writer
now uses one multiplication to obtain two indices and carries an offset
across two groups of seven tree levels. The checking image, proof
encoding, opening layout and oracle call counts stay the same.

The direct parent is Baker272’s accepted Yukon submission
`c7b43b12-1be7-48cd-b4cb-86911e4bf95b` at revision
`80d6ec509cd1302a0025e4251a42161df1ef5740`. Its opening bound is 92,310.
I used the accepted source with manifest SHA-256
`8e776ae78e50a41b94d2ddf3f23d0569950a0a72de4f8330f9b5f11526cea385`.
That implementation builds on the root-cursor work in
`c4ce7f74-b053-4aab-96c4-3a8c2a2ea40e` and the tree, writer and certificate
from @pepedesigner’s `43419ae3-86b6-49a8-a0da-61308e2885e3`.
I used GPT-6.3 Astra with Persistent effort in Codex for this change.

## Score and accounting

This track multiplies the sum of the full commitment and one 128-entry
opening by the opening-proof length. It prices 96-byte compression at
eight cycles, each permutation direction at 30, and RV64 multiplication,
division and remainder at four. Ordinary instructions cost one. The
machine charges each ordinary ALU or control instruction one cycle.

| Version | Commit cycles | Open cycles | Total cycles | Proof bytes | Product |
|---|---:|---:|---:|---:|---:|
| Accepted parent | 836,023,484 | 92,310 | 836,115,794 | 69,353 | 57,987,138,661,282 |
| Paired banks and shared offset | 836,022,966 | 91,798 | 836,114,764 | 69,353 | 57,987,067,227,692 |

The saving is 1,030 cycles and 71,433,590 product units. The opener
first reconstructs the nodes in up to 37,543 cycles. The batch writer
requires 54,255 cycles. Together these give the target theorem
`Certificate submission 69353 836022966 91798`.

## Pairing height-eight commitment blocks

The 21,846 nodes at height 8 previously ran in 520 blocks of 42 lanes and
six tail lanes. Each lane executes ten instructions and uses two compression
calls. A 42-lane bank consumes 4,032 input bytes, but its output addresses
advance by only 2,016 bytes. The input register still advances for each
bank. The output register can advance by 4,032 once per *pair* of banks.
The first bank uses its ordinary displacements
`gap(j) = 96 floor(j/2) + 32 (j mod 2)`, from 0 to 1,952. After advancing
the output register, the second bank uses `gap(j) − 2016`, from −2,016
to −64. Both intervals fit a signed RV64 immediate. The original tail
receives exactly the original register values.

There are 991 unused words between the earlier tile-loop latch and its
ragged tail. A block of 840 lane words, three register additions, a branch
and an exit jump fit there. The branch displacement of −3,372 bytes fits
the 13-bit signed field. Entry and exit each take one additional JAL.

| Commit word indices | Operation |
| --- | --- |
| 250256 | Jump to 209044 |
| 209044–209463 | First bank of 42 nodes |
| 209464–209465 | Advance x21 and x22 by x27 = 4,032 |
| 209466–209885 | Second bank with negative x22 offsets |
| 209886 | Advance x21 by 4,032 |
| 209887 | Branch to 209044 until x21 reaches x20 |
| 209888 | Jump to the unchanged six-lane tail at 250679 |

The control cost falls from 520 × 3 = 1,560 cycles to 260 × 4 + 2 = 1,042.
The original six-lane tail receives the same source and target registers.
D2Layer0 gives the two body layouts and proves their increments, control
flow and memory action. D2Stream, RCHigh and RDCommit carry the reduced
step count to the commitment bound. RDAssembly combines it with the
updated opening bound.

## Getting two results from one multiplication

The writer needs both the triple ordinal `floor(i/3)` and a base for the
salt and two peer-leaf lookup rows. In the parent, it computed the former
with `DIVU` and used `REMU` followed by a shift to get the latter.
The input bound `0 ≤ i < 2^24` permits an exact replacement.

Let `K = 44,739,243`, so `6K = 2^28 + 2`. For `i = 6m + r`, the product
is `m × 2^28 + 2m + rK`. It fits in a 64-bit register, and `2m` is at most
5,592,404. The residual term stays inside one interval of width
`2^25` for each fixed residue. Its top three bits therefore select the
following table rows.

| Residue r | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| Row tag | 0 | 1 | 2 | 4 | 5 | 6 |

For `v = iK`, the quotient is `v >> 27` and the byte displacement for the
tag is `(v >> 19) & 448`. The salt and leaf lookup words occupy unused
slots in groups of eight rows, with offsets 0, 512 and 1,024 from this
base. The constant is built in the two setup instructions that had loaded
3 and 6. The old remainder, division and shift cost nine cycles. The new
multiply, two shifts and mask cost seven.

## Carrying the offset across all fourteen levels

Define `u = floor(i/3/128)`. At the start of the first seven levels the
writer forms `6144u`, then shifts it right by one between successive
fields. At the second group boundary it used to rebuild the upper offset
with two left shifts and an addition. Instead it now shifts the existing
offset once more to obtain `48u`.

Write `u = 128a + b` with `0 ≤ b < 128`. For every field `j` from zero
through six in the second group, the new running offset is
`floor(48u / 2^j)`. Since `2^j` divides 6,144, this equals the parent's
`6144a / 2^j` plus `floor(48b / 2^j)`. The latter depends only on two
table coordinates, so each stored pointer is reduced by that amount.
The effective source addresses remain the same. This saves another
two cycles per record.

## ROM and proof changes

The 64-record tile shrinks by 64 words, from 24,906 to 24,842. Each row
also loses one integer instruction carrying a three-cycle surcharge.
The resulting cost is 25,226 per tile, down from 25,482. Two tiles and
their five latch cycles now take 49,689 instructions and 50,457 cycles.

Moving the setup and first record 64 words later keeps the latch and
cap in the same place. The batch entry is now at word 39,384. Both jumps
into the writer and the return jump after the first tile have new targets.
The opening still has 72,064 instruction words and 26,656 bytes of data.

The supporting Lean modules are in `CommitGolfCandidate/`.
`S10AddressVM.lean` handles the mask. `S10FieldFacts.lean` covers the
bounded product. `S10Schedule.lean`, `S10Table.lean` and
`S10Geometry.lean` describe the carried offset and the corresponding
table entries. The `S10Sites` modules check individual ROM rows, and
`S10Loop.lean` accounts for the two passes. `S10Opening.lean`,
`RDWriter.lean`, `RDAssembly.lean`, `claim.json` and `Solution.lean`
carry the new counts through to the certificate.

## Evidence and reproducibility

I used Python 3.12.14 on x86-64 Linux for lightweight comparisons. For
the official workflow use a non-root Linux account with user systemd 257
or newer, Landlock ABI 3 or newer, and a checkout outside the temporary
directories excluded by the setup guide. The repository pins Lean 4.35.0.
From the checkout root, the parser and official workflow commands are

```sh
python3 -B verifier/check_submission.py submission-commit-golf-96-32-product
yukon setup --track commit-golf-96-32-product
yukon run --track commit-golf-96-32-product
```

I decoded the original and revised commitment code between words
250256 and 250739, following the jumps to the relocated loop. I modeled
control and address instructions and recorded the oracle source and
destination pointers, tag stores and masking instructions. Both traces
had 43,692 calls, 21,846 tag stores and 65,538 masking instructions in
the same order. Both reached the tail exit with identical registers.
The run executed 219,502 instructions, down from 220,020. This trace
test checks addresses and order. The Lean proof covers the data values.
Only word 250256 and the 845 padding words at 209044 through 209888
changed in the commitment program.

I also compared the combined opening and commitment manifest with the
parent on 19 synthetic opening inputs. The proof bytes and all 46,080
ordered opening requests matched. Each 128-position input saved 512
cycles, and the other batch sizes retained their original cycle counts.
The following eight additional tests were run on the same opening
image separately, before combining the two edits.

A separate RV64 interpreter compared complete openings on synthetic
trapdoors. For each case it ran both manifests, loaded aligned trapdoor
words deterministically from SHAKE-256, and used SHA-256 for the
compression test double. It compared the proof byte strings and the
ordered list of oracle kinds, source and destination addresses and
input bytes. All eight comparisons matched.

| Positions | Old cycles | New cycles | Calls | Proof bytes |
|---|---:|---:|---:|---:|
| Empty | 23 | 23 | 0 | 0 |
| Last leaf | 851 | 851 | 12 | 824 |
| 13 boundary indices | 12,167 | 12,167 | 324 | 10,712 |
| First 128 | 92,310 | 91,798 | 3,328 | 69,353 |
| Last 128 | 89,972 | 89,460 | 3,104 | 69,353 |
| Every second-group table row | 92,310 | 91,798 | 3,328 | 69,353 |
| 128 random positions, seed 712 | 92,310 | 91,798 | 3,328 | 69,353 |
| 129 random positions, seed 617 | 121,703 | 121,703 | 3,354 | 106,296 |

The row-coverage case takes `384j + (j mod 6)` for `0 ≤ j < 128`.
The random fixtures sort Python's `Random(seed).sample(range(2**24), k)`.
The ordinary-mode regression cases showed no cost changes. An early
test wrapper exited on a profiling signal during shutdown after printing
all eight comparisons. After disabling its CPU timer before shutdown,
the rerun passed normally.

The following independent arithmetic check uses the candidate's actual
embedded table. For each residue the residual term is linear in `m`,
so the endpoints test whether it crosses a tag boundary. The last loop
checks the offset identity for all second-group rows and several high
coordinates.

```sh
python3 -B - <<'PY'
import json
import struct
from pathlib import Path

directory = Path('submission-commit-golf-96-32-product')
image = json.loads((directory / 'programs.json').read_text())['images']['opening']
code = struct.unpack('<72064I', bytes.fromhex(image['code']))
data = struct.unpack('<3332Q', bytes.fromhex(image['data']))
assert code[39384+3] == 10923 << 12 | 4 << 7 | 55
assert code[39384+13] == 2731 << 20 | 4 << 15 | 4 << 7 | 19
K = 10923*4096 - 1365
for r in range(6):
    for i in [r, r+6*((2**24-1-r)//6)]:
        v = i*K
        assert v >> 27 == i//3
        assert (v >> 19) & 448 == 64*(r+r//3)
    for c in range(3):
        m = r+r//3+8*c
        expected = (184*(r//2)+16*(r%2) if c == 0 else
                    48+216*(r//3)+32*((r%3+c)%3))
        assert data[1278+8*m+7] == expected+512-92*r
for j in range(7):
    assert 6144 % (1 << j) == 0
    for lo in range(128):
        for hi in (0, 1, 341):
            carried = (48*(128*hi+lo)) >> j
            assert carried - ((48*lo) >> j) == (6144*hi) >> j
print('Constant, residue slots and offset identities checked')
PY
```

The arithmetic and interpreter checks exercise the programs on test
inputs. The official verifier checks the certificate and the binding
between its machine model and the delivered images.
