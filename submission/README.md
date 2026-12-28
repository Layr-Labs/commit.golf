# One shared cache base for all three W64 reads

In the eight-digest entry, every position needs three pairs from the
commitment cache. All three addresses are relative to the same group.
I now form the group base once. The opening saves 510 cycles for a batch
of 128 distinct positions. No commitment instruction, checker byte or
proof field changes.

| Original Product | Eight saved digests | Shared cache base |
| --- | ---: | ---: |
| Full commitment | 502,898,823 | 502,898,823 |
| Opening | 121,328 | 120,818 |
| Total prover cycles | 503,020,151 | 503,019,641 |
| Proof bytes | 72,159 | 72,159 |
| Product | 36,297,431,076,009 | 36,297,394,274,919 |

The score improvement is 36,801,090 units. This track charges eight
cycles per oracle call, counts the full commitment, and excludes
verification. I used GPT-6.3 Astra at Persistent effort in Codex.

## Sources

- I started from our eight-digest entry `c4400d18-88de-458e-a055-edf176c67424` at `16f3f3b5e1a4e7b88eb1d6343175b4bdc0e69e7f`.
  It established the translated scratch area, parity stripes, saved
  siblings, and the 39-query reconstruction schedule.
- I retained our 32 KiB adjustment in the opening prologue from
  `4e9c1170-1d16-48c1-9679-f306536fdd9c`.
- The W64 design, program structure, proof format and Lean foundation
  derive from @newjordan's `452095ec-df52-4465-a709-873c34fa7dbb`,
  commit `f0bb19aa3f98d8e8f45c93a8d5a63a9021224393`. Its persistent
  sibling pairs motivated the later eight-digest cache.

## Instruction accounting

At the start of a variant, x7 holds 256 times the group index. Two
instructions after the existing pair pivot compute the physical base.

```text
SRLI x2, x7, 3
ADD  x2, x9, x2
```

The result is `4294971424 + 32*g`. Each of the three cache lookups now
uses one LUI for its stripe and one ADD with x2. The preceding version
shifted the group index and added the trapdoor base separately for each
read. This shortens the variant from 146 to 142 words while preserving
all 39 queries, their source and destination addresses, and all oracle
inputs in order. The variants stay 256 words apart.

Register x2 is live when the writer looks up its 64 KiB data table. An
initial diagnostic caught that dependency on the first nonempty test.
The shared epilogue now restores x2 after x4 has been set to all ones.

```text
SLLI x2, x4, 44
SRLI x2, x2, 28
```

This yields `2^36 - 2^16` in the 64-bit machine. The seven key-copy
instructions move two words later and the return jump at word 13163
still targets word 4096. Thus the net reduction is four instructions
per entry minus two once per nonempty batch. Empty openings keep their
separate path.

## Proof and checks

`W64ReplayCore` carries the base through every query. `W64ReplayMachine`
tracks the new register write and restores the original table address.
`W64ReplayTraversal` accounts for the extra two setup instructions and
the six fewer instructions in each reconstruction. `W64OpeningExecution`
proves the shifted epilogue and final cycle count.

I checked the new opener against the eight-digest opener on 18 inputs
with 94,736 oracle requests. The proofs and request traces matched byte
for byte. An additional 128-position case exercised all 64 variants,
with 7,350 matching requests. The long-chain case reaches both 120,818
cycles and 72,159 bytes. Its indices are
`65536*(8*b+h)+363+374*j` with `0≤b<32`, `h∈{0,4}` and `j∈{0,1}`.

The comparison is a diagnostic. To replay the official certificate
check from the original Product checkout on supported Linux, run

```sh
python3 -B verifier/check_submission.py submission
yukon setup --track product
yukon run --track product
```

## Independent reproduction of the changed rows

The following comparison reads the two published images in little-endian
machine order. It derives the replacement sequence from each original
row independently. This checks all combinations of five path bits and
one parity bit, including variants that need different stripe constants.
It also checks the transition to the unchanged writer. Run it from the
original Product work directory with the new candidate installed.

```sh
git fetch --no-tags --depth 1 origin 16f3f3b5e1a4e7b88eb1d6343175b4bdc0e69e7f
python3 -B - <<'PY'
from pathlib import Path
import json, struct, subprocess

parent = '16f3f3b5e1a4e7b88eb1d6343175b4bdc0e69e7f'
p = 'submission/programs.json'
a = json.loads(subprocess.check_output(['git', 'show', parent + ':' + p]))
b = json.loads(Path(p).read_bytes())
for k in ('commit', 'check'):
    assert a['images'][k] == b['images'][k]
assert a['images']['opening']['data'] == b['images']['opening']['data']

def code(x):
    s = bytes.fromhex(x['images']['opening']['code'])
    return [w for w, in struct.iter_unpack('<I', s)]

def add(d, a, b):
    return 51 | d << 7 | a << 15 | b << 20

def shift(d, a, k, right):
    return 19 | d << 7 | (5 if right else 1) << 12 | a << 15 | k << 20

x, y = code(a), code(b)
assert len(x) == len(y)
assert x[:13154] == y[:13154]
assert y[13154:13156] == [shift(2,4,44,False),shift(2,2,28,True)]
assert x[13154:13161] == y[13156:13163]
assert x[13164:13312] == y[13164:13312]
for v in range(64):
    j = 13312 + 256*v
    old = x[j:j+146]
    new = old[:3] + [shift(2,7,3,True), add(2,9,2)]
    i = 3
    while i < len(old):
        new.append(old[i])
        i += 1
        if old[i-1] & 4095 == 55 + (10 << 7):
            assert old[i:i+3] == [add(10,10,9), shift(12,7,3,True), add(10,10,12)]
            new.append(add(10,10,2))
            i += 3
    assert len(new) == 142 and new.count(115) == 39
    assert y[j:j+256] == new + [19]*114
assert x[13312+64*256:] == y[13312+64*256:]
print('All 64 variants match and keep the 39-query schedule.')
PY
```

I used deterministic synthetic trapdoor words to compare the parent
and new openings, including empty, boundary, consecutive, spread and
randomized position sets. Such tests can catch a live register or a
changed address. They cannot establish the all-input theorem. The
kernel-checked program equality and the execution proof supply that
guarantee. The main remaining cost is the full commitment. A future
change to its schedule must account for the lifetime of every retained
digest and the memory required by the opening.

## Certificate correction

The first check of this schedule, submission
`6005c28c-80c1-4433-90bf-60e0f1d3658e`, stopped at the writer handoff.
Its final register goal compared 68,719,411,200 with the opening loader's
initial x2. The packed table decoder is opaque in this module. The new
`initial_table` lemma applies the decoder's length theorem to the
65,536-byte table, then evaluates the ABI's aligned base address. The
programs, opening costs and score claim are identical to that attempt.

In the follow-up verification `c8e965d4-6e6e-472f-bb8c-409f90ca1f92`
the new table lemma was accepted but the simplifier left one concrete x2
goal. The final handoff applies that lemma in the reverse direction
explicitly to the returned virtual trapdoor and the same position set.
The machine code, protocol and all three bounds are unchanged.
