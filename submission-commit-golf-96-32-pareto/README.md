# Stage-6 outgoing-pointer handoff, R5Prologue single-hop compaction, and upper-pass (`d = 17..23`) cursor/mask/parity chaining

The 96→32 product claim is `Certificate submission 69353 836023424 92310`.
That gives **836,115,734 prover cycles × 69,353 bytes = 57,987,134,500,102**
(Pareto vector `[836,115,734, 69,353]`), removing **60 commitment cycles**
(**−4,161,180** product points) relative to @Baker272’s promoted submission
`c7b43b12-1be7-48cd-b4cb-86911e4bf95b` at Git revision `80d6ec5`
(`836,023,484` commitment cycles, `92,310` opening cycles, `836,115,794` prover
cycles) without shifting any downstream PC (`261,754` commit words preserved) or
modifying the commitment scheme, oracle queries (`78,464,047`), opening/check
images (`72,064` / `2,336` words), or proof layout:

* **Stage-6 outgoing-pointer handoff (`R4Header`, `R4Layers`, `RungAUpper`, `RDCut`, `RDLoop`, −4 cycles):**
  `RDGroup.groupRun` exits the 174,762-tile loop at word `210765` with
  `x10 = rowAddress 6 0 − 96` and `x12 = nodeAddress 7 0 − 96`; advancing `hop 6`
  from `4` to `8` (`jal x0, +32` → `210773`) replaces six `lui/addi/add` synthesis
  words with `addi x10, x10, 96; addi x12, x12, 96`.
* **`R5Prologue` single-hop compaction (`R5Prologue`, −1 cycle):** packs all six
  setup/stride ALU words contiguously into `261027..261032` followed by one
  `jal x0, +20` at `261033 → 261038` (`8 → 7` cycles).
* **Upper-pass cursor, mask & parity chaining (`S5PhaseTable`, `S5Headers`, `S5PassEntry`, `S5PlainPass`, `RCHighStages`, −54 cycles):**
  threads `TailFrame d (count d)` outgoing `x30 = 16,383`, `x21 = nodeAddress (d+1) 0`,
  `x22 = dstAddr d (count d)`, and even-count `x7 = 0` (`d = 18, 20`) across
  passes `d = 17..23` via `headerHop = [0..0, 4, 9, 11, 9, 11, 9, 8]`, saving
  `3 + 8 + 10 + 8 + 10 + 8 + 7 = 54` cycles.
* **`S5Exit` outgoing `x22 = rootSource` reuse (`S5Exit`, `RCHigh`, `RDCommit`, `RDAssembly`, `Solution.lean`, −1 cycle):**
  pass 23 leaves `x22 = rootSource`, replacing the 3-word `lui/addi/add` exit
  address calculation at `261740..261742` with `jal x0, +8; nop; addi x7, x22, 0`
  (`14 → 13` exit cycles).

## Earlier release — Skipping unused pointer updates in the 96→32 opener

This version saves 1,275 opening cycles relative to our accepted
96→32 Product entry `c4ce7f74-b053-4aab-96c4-3a8c2a2ea40e` at
`7a0394428180227e338fd8e9adea915968a19c02`. It keeps that version's
commitment and checker byte for byte. At 69,353 proof bytes the new
bound saves 88,425,075 product units. Compared with the original
@pepedesigner version, the two changes save 2,664 prover cycles.

I used GPT-6.3 Astra with Persistent effort in Codex. The original public
parent is @pepedesigner’s Yukon entry
`43419ae3-86b6-49a8-a0da-61308e2885e3`, Git revision
`4921f8fed2c091bb71a80ff829af1e24d5e1392c`. Its programs and proofs
supply the starting implementation. The second row below is our verified
cursor schedule. The third row records an intermediate experiment.

## Objective and results

This track charges the entire commitment and one opening of 128 distinct
entries, multiplied by the opening-proof length. The verifier does not
contribute to that score. Each 96-byte compression costs eight cycles.
The permutation costs 30 cycles in either direction. Ordinary instructions
cost one cycle, while multiplication and division cost four each.

| Variant | Commit cycles | Opening cycles | Total cycles | Product at 69,353 bytes |
|---|---:|---:|---:|---:|
| Public parent | 836,024,873 | 93,585 | 836,118,458 | 57,987,323,417,674 |
| Revised root cursor and setup | 836,023,484 | 93,585 | 836,117,069 | 57,987,227,086,357 |
| Plus direct paths through all four levels | 836,023,484 | 92,439 | 836,115,923 | 57,987,147,607,819 |
| Plus shared offset arithmetic | 836,023,484 | 92,310 | 836,115,794 | 57,987,138,661,282 |

The total reduction from the first row is 184,756,392 product units. The target theorem in
`Solution.lean` is `Certificate submission 69353 836023484 92310`.

## Commitment schedule

A complete commitment has 174,762 full tiles of 96 leaves each, then a
short final tile. The full tiles form 1,387 periods of 126. Consecutive
root destinations are spaced alternately 32 and 64 bytes apart. For
zero-based slot `j`, the displacement from the first root is
`96 × floor(j / 2) + 32 × (j mod 2)`. Slots 0 through 83 span 3,968 bytes.
Placing register `x22` 1,968 bytes into this span gives signed offsets
from −1,968 through +2,000, all encodable in one `ADDI`.

The first cursor update now follows slot 83. It uses the current root
pointer in `x12` plus 2,032 to reach the center for the last 42 slots.
After slot 125, another 2,016 bytes put the cursor at the next period.
Removing one update per period saves 1,387 cycles. The separate level-five
pointer continues to advance at each 42-tile boundary. The header drops
from 34 to 32 instructions by reusing the row base left in `x18` and
forming several address constants from distances already live.

The relevant files under `CommitGolfCandidate/` include
`D2HeaderStart.lean`, `D2BumpSites.lean`, `RDGroup.lean`,
`RDState.lean` and `RDLoop.lean`. The loop accounting tracks the
three-tile, 42-tile and 126-tile boundaries separately, including the
last period’s exit. The short tile still begins at word 210035.

## Certificate revision

The first check of the direct paths reached the Lean kernel's recursion
limit in `leadFacts` at the first live destination. The proof now carries
the two possible base addresses as symbolic values through the register
selection, then adds the group offset. This separates the two register
lookups from the layout arithmetic. The program images and bounds are
unchanged from that attempt.

## Opening schedule

For an entry `i`, let `g = floor(i / 48)` and
`d = floor(i / 3) mod 16`. Every complete group has one omitted node
at each of the four rebuilt levels. The omitted slots are `d`,
`floor(d / 2)`, `floor(d / 4)` and `floor(d / 8)`. The parent already
skipped those compression calls. Its cursor arithmetic still visited
each omitted slot.

The revised ROM has 16 paths at word indices `70000 + 128 × d`.
Each path contains the entire continuation, so the old jump after
level one disappears. A node with logical position `j` in the list of
live nodes maps to physical position `j` before the omission and
`j + 1` at or after it. The first live node can be selected by its
base register. A step across an internal omission advances both pointers
in one instruction each. If the last node is omitted, the following
level starts from an adjusted displacement. Each path visits 15, 7, 3
and 1 live nodes in order, saving eight pointer instructions and one
jump per complete record. The last 16 entries have a distinct shorter
path that still makes 12 compression calls.

In the second opening experiment, the loop computes `96g` as
`(g << 5) + (g << 6)` and keeps `192g`, `384g` and `768g` in registers.
The source displacement is then `8 × (384g + 192g) − 192g`. This replaces
a multiply and supplies the offsets for all three level transitions.
The head costs two additional cycles and each transition saves one.
The old multiplier constant is no longer initialized, saving one more
cycle per request. This change accounts for the last 129 cycles in the
table.

The worst case has 128 complete records. The rebuild bound includes
six boot instructions, 27 initialization cycles, 293 cycles per record,
one exit jump, two mode-selection instructions and three cleanup
instructions. Thus `6 + 27 + 293 × 128 + 1 + 2 + 3 = 37,543`.
The unchanged serializer adds up to 54,767 cycles for a total of
92,310. `RDOpenFast.lean` contains the instruction sites, register
invariants and coverage argument. `RDWriter.lean` and `RDAssembly.lean`
carry the updated bound. The opening image grows from 69,884 to 72,064
words. `S4Machine.lean`, `S5Code.lean`, `S10Core.lean` and the copy
proofs use the new image size.

## Reproduction and validation status

The source and bytecode checks below ran on Linux 6.18.64 x86-64 with
Python 3.12.14. The repository pins Lean 4.35.0. For the official workflow,
use a non-root Linux account with user systemd 257 or newer and Landlock
ABI 3 or newer. Keep the checkout outside the two temporary directories
excluded by the repository setup guide. Starting from a Yukon checkout
containing this candidate, the official commands are

```sh
yukon setup --track commit-golf-96-32-product
yukon run --track commit-golf-96-32-product
```

In 18 additional opening comparisons with our accepted cursor version,
proof bytes and all oracle requests matched. The full benchmark verifier
checks the generated artifact and track-specific certificate. Run these
quick checks from the benchmark checkout root.

```sh
git diff --check
python3 -B verifier/check_submission.py submission-commit-golf-96-32-product
```

The tree and artifact parser accepted 467 files with no errors and
computed the claimed score. The bytecode check below replays the cursor
updates for all 174,762 full tiles. For the opener it starts at word
64766 and stops at the batch or ordinary cleanup entry. It compares
every index load, copied-word address, compression input and destination
address, store, exit PC and required output register. Copied words use
address tags. The script does not compute hashes, simulate the entire
commitment, execute the serializer, or prove security.

| Opening input | Parent steps | Candidate steps | Parent cycles | Candidate cycles |
|---|---:|---:|---:|---:|
| Entries 0 through 127 | 14,745 | 13,854 | 38,809 | 37,534 |
| Highest 128 entries | 13,831 | 13,084 | 36,327 | 35,196 |

All 528 opening traces matched. Besides the two batches shown, these
include 256 single-entry requests covering five full groups and the tail,
plus 270 seeded samples across nine request sizes. Two initial harness
checks failed. A root-address calculation used the opening trapdoor base
instead of the commitment’s `x26`, shifting destinations by 32 bytes.
A step-count assertion also treated the removed four-cycle multiplication
as a one-cycle instruction. Both checks were corrected before rerunning
the comparisons. The code below includes those corrections and requires
the public parent revision to be available in the Git object database.

```sh
python3 -B - <<'PY'
import json, random, struct, subprocess
from pathlib import Path

track = 'submission-commit-golf-96-32-product'
parent = '4921f8fed2c091bb71a80ff829af1e24d5e1392c'
path = track + '/programs.json'
base = json.loads(subprocess.check_output(['git', 'show', parent + ':' + path]))
cand = json.loads(Path(path).read_text())
assert base['images']['check'] == cand['images']['check']
for key in ('sizes', 'steps', 'layout', 'schemaVersion'):
    assert base[key] == cand[key]
for key in base['images']:
    assert base['images'][key]['data'] == cand['images'][key]['data']

def words(program):
    raw = bytes.fromhex(program['images']['opening']['code'])
    return struct.unpack('<%dI' % (len(raw) // 4), raw)

old, new = words(base), words(cand)
assert (len(old), len(new)) == (69884, 72064)
I, T, MASK = 7650414624, 4294971424, (1 << 64) - 1

def signed(v, bits):
    return v - (1 << bits) if v >> (bits - 1) else v

raw = bytes.fromhex(cand['images']['commit']['code'])
commit = struct.unpack('<%dI' % (len(raw) // 4), raw)
seed, adjust, add = commit[81955:81958]
assert seed & 4095 == 22 << 7 | 55
assert adjust & 0xfffff == 22 << 15 | 22 << 7 | 19
assert add == 26 << 20 | 22 << 15 | 22 << 7 | 51
cursor = 4294971392 + (seed & ~4095) + signed(adjust >> 20, 12)
updates = 0
for t in range(174762):
    j = t % 126
    pc = 81987 + 1008*j + j//3 + j//42 + j//84
    ins = commit[pc + 1002]
    assert ins & 0xfffff == 22 << 15 | 12 << 7 | 19
    address = cursor + signed(ins >> 20, 12)
    assert address == 5351936320 + 96*(t//2) + 32*(t%2)
    if j in (83, 125):
        change = commit[pc + 1009]
        src = 12 if j == 83 else 22
        assert change & 0xfffff == src << 15 | 22 << 7 | 19
        cursor = (address if src == 12 else cursor) + signed(change >> 20, 12)
        updates += 1
assert updates == 2774
print('174762 root destinations matched')

def run(code, xs):
    pc, steps, cycles, log = 64766, 0, 0, []
    r = [0] * 32
    r[2] = 68719450080
    r[8:19] = [T, I, 4096, 4294971392, T, I, 7784632352,
               12079599648, len(xs), 17179869184, I + 8 * len(xs)]
    while pc not in (69574, 37951):
        here, ins = pc, code[pc]
        op, f = ins & 127, ins >> 12 & 7
        rd, a, b = ins >> 7 & 31, r[ins >> 15 & 31], r[ins >> 20 & 31]
        imm = signed(ins >> 20, 12)
        pc += 1
        steps += 1
        cycles += 1
        assert steps <= 160 * len(xs) + 50
        v = None
        if op == 3 and f == 3:
            addr = a + imm
            log.append(('load', addr))
            if I <= addr < I + 8 * len(xs):
                assert (addr - I) % 8 == 0
                v = xs[(addr - I) // 8]
            else:
                v = addr  # Symbolic tag for a copied word
        elif op == 19:
            if f == 0:
                v = a + imm
            elif f == 1:
                v = a << imm
            elif f == 5:
                v = a >> imm
            else:
                assert f == 7
                v = a & imm
        elif op == 51:
            if ins >> 25 == 1:
                assert f in (0, 5)
                cycles += 3
                v = a * b if f == 0 else a // b
            else:
                assert f == 0 and ins >> 25 in (0, 32)
                v = a + b if ins >> 25 == 0 else a - b
        elif op == 55:
            v = signed(ins & ~4095, 32)
        elif op == 111:
            off = ((ins >> 31) << 20 | (ins >> 12 & 255) << 12 |
                   (ins >> 20 & 1) << 11 | (ins >> 21 & 1023) << 1)
            v = pc * 4 + 4096
            pc = here + signed(off, 21) // 4
        elif op == 103:
            v = pc * 4 + 4096
            pc = (a + imm - 4096) // 4
        elif op == 99:
            off = ((ins >> 31) << 12 | (ins >> 7 & 1) << 11 |
                   (ins >> 25 & 63) << 5 | (ins >> 8 & 15) << 1)
            if {0: a == b, 1: a != b, 6: a < b}[f]:
                pc = here + signed(off, 13) // 4
        elif ins == 115:
            assert (r[5], r[11], r[13]) == (0, 96, 0)
            log.append(('compress', r[10], r[12]))
            cycles += 7
        elif op == 35:
            log.append(('store', f, a + signed((ins >> 25) << 5 | rd, 12), b))
        else:
            raise ValueError((here, hex(ins)))
        if rd and v is not None:
            r[rd] = v & MASK
    return log, pc, [r[j] for j in (0, 8, 9, 15, 16)], steps, cycles

def test(xs):
    a, b = run(old, xs), run(new, xs)
    assert a[:3] == b[:3]
    full = sum(i < 16777200 for i in xs)
    assert a[4] - b[4] == 9 * full + len(xs) - 5
    assert a[3] - b[3] == 9 * full - 2 * len(xs) - 5
    if len(xs) == 128:
        assert b[4] <= 37534
    return a[3:], b[3:]

print(test(list(range(128))))
print(test(list(range(16777216 - 128, 16777216))))
for g in (0, 1, 1024, 349523, 349524, 349525):
    for i in range(48 * g, min(48 * g + 48, 16777216)):
        test([i])
random.seed(712)
for k in (2, 3, 7, 19, 64, 127, 128, 129, 140):
    for _ in range(30):
        test(sorted(random.sample(range(16777216), k)))
print('528 traces matched')
PY
```
