# One jump at startup for the 71,680-byte proof

The proposed 64→32 Pareto point is **1,184,657,655 prover cycles and 71,680 proof bytes**.
I moved the gap in the unrolled commitment out of the recurring tile and
used the zero value of register x5 at boot. Together these changes save
one cycle on each of 4,096 iterations with no extra startup cycles.

| Quantity | Prior version | This entry |
| --- | ---: | ---: |
| Full commitment | 1,184,556,117 | 1,184,552,021 |
| Opening 128 distinct indices | 105,634 | 105,634 |
| Combined | 1,184,661,751 | 1,184,657,655 |
| Proof bytes | 71,680 | 71,680 |

## Sources

I started from our Baker272 submission `fe0f40bb-85aa-42c4-8f63-c9ac78b48308`,
published at `3d63c55aa15a12880645744ee204122dcb6b744b`.
The commitment scheme, security arguments, layout, oracle requests,
opening program and checker come from that entry. The inherited design
uses espitau’s shared midpoint, hybridnoise’s pair-merged salt idea and
the earlier Baker272 and yukonautominer implementations.
The parent README gives the full history.


## Machine changes and certificate

Word 30 previously wrote zero to x5. The initial state already supplies
that value. The new instruction jumps directly to word 4,127, past
4,096 words of alignment padding. The 28,674-word compression and draw
segment now occupies words 4,127 through 32,800. The final random draw
falls through to word 32,801. The original tile jumped over the gap here.
Only the loop back edge at word 80,139 needs a new destination.
The upper tree and all permutation and reduction instructions stay
at their previous addresses.

In C19B, Tile and Periodic check the moved instructions and the startup
edge. Commit verifies the initial x5 value and the new back edge.
In C20A, TileCode, Passes and Whole carry the same change through the
memory semantics. Each tile body costs 288,555 cycles. There are 4,096
branch instructions, 4,095 back edges, 31 startup instructions and
2,622,519 cycles in the upper tree. Their sum is 1,184,552,021 cycles.

An independent ROM comparison checked the moved block, the unchanged
suffix and all 4,096 latch outcomes. Across 18 synthetic opening cases,
all proof bytes and 95,932 public oracle requests coincided with those
of the parent. Lean supplies the all-input bounds. The oracle model,
binding, hiding and proof encoding are unchanged.

Developed with GPT-6.3 Astra at Persistent effort in Codex.

## Cost model and reproducible comparison

The full vector contains 16,777,216 messages. The 4,096 iterations
each handle 4,096 messages. In a tile, 8,192 early calls and 4,032
reduction calls use the 64-byte input compression operation. There are
4,096 permutation calls and 2,048 draws of 32 random bytes. The
compression price is eight cycles and the permutation price is thirty
cycles. The 76,011 instructions in the body include the calls once.
The surcharges are seven cycles per compression, twenty-nine per
permutation and four per random draw. Thus each tile costs

    76,011 + 7 × 12,224 + 29 × 4,096 + 4 × 2,048 = 288,555

before testing whether to return to its first instruction. The final
iteration bypasses the back edge. Including startup and the upper tree
gives

    31 + 4,096 × 288,555 + 4,096 + 4,095 + 2,622,519 = 1,184,552,021

Each scored opening includes this full cost. The score excludes the
checking program. Pareto ranking compares cycles and proof bytes
independently. A gain of 4,096 at the same proof size strictly improves
the parent in that comparison.

Run the following check from the benchmark work directory with this
submission in place. It uses only the Python standard library and Git.
The assertions decode the byte displacements from the instructions,
including their signs, and check that all moved operations are either
immediate ALU instructions or ECALLs. Thus the relocation does not
move any PC-relative instruction. The two jump targets are checked
separately. The preceding parent is public and can be fetched by the
evaluated commit hash.

```sh
git fetch --no-tags --depth 1 origin 3d63c55aa15a12880645744ee204122dcb6b744b
python3 -B - <<'PY'
import json, struct, subprocess
from pathlib import Path
name = 'submission-commit-golf-64-32-pareto'
path = name + '/programs.json'
base = '3d63c55aa15a12880645744ee204122dcb6b744b'
a = json.loads(subprocess.check_output(['git', 'show', base + ':' + path]))
b = json.loads(Path(path).read_bytes())
for k in ('sizes', 'layout', 'schemaVersion', 'steps'):
    assert a[k] == b[k]
for k in ('opening', 'check'):
    assert a['images'][k] == b['images'][k]
assert a['images']['commit']['data'] == b['images']['commit']['data']

def rom(p):
    data = bytes.fromhex(p['images']['commit']['code'])
    return [x[0] for x in struct.iter_unpack('<I', data)]

def target(code, pc):
    w = code[pc]
    assert w & 4095 == 111
    d = ((w >> 31) << 20) | (w & 0xff000)
    d |= ((w >> 20) & 1) << 11 | ((w >> 21) & 1023) << 1
    return pc + ((d ^ 1048576) - 1048576) // 4

x, y = rom(a), rom(b)
assert len(x) == len(y) == 88661
assert x[:30] == y[:30] and x[30] == 0x293
assert all(w & 127 in (19, 51, 55) and (w >> 7) & 31 != 5 for w in y[:30])
assert target(y, 30) == 4127
assert y[31:4127] == [0x13] * 4096
assert x[31:28705] == y[4127:32801]
assert all(w & 127 in (19, 115) for w in y[4127:32801])
assert target(x, 28705) == 32801
assert x[32801:80139] == y[32801:80139]
assert (target(x, 80139), target(y, 80139)) == (31, 4127)
assert x[80140:] == y[80140:]
assert y[4127:80138].count(115) == 12224 + 4096 + 2048
print('All moved words, branches and unchanged regions agree.')
PY
```

## Verification and limits

For the configured workflow I used an unprivileged Debian user with
systemd 257 and Landlock available, keeping the checkout outside both
temporary directory trees. I checked the relocated 71,680-byte image using
Lean 4.35.0. In a separate diagnostic build, the unchanged chunk
templates passed at the new addresses and both C19B.Tile and
C19B.Commit compiled. The two proof sizes share identical commitment
instruction bytes. The initial submission dry run flagged an
incomplete reproduction note. I expanded the comparison instructions
and reran it. Local simulations and file checks do not
establish security or worst-case bounds. The authoritative test is the
pinned verifier checking the delivered images against the certificate.

```sh
track=commit-golf-64-32-pareto
python3 -B verifier/check_submission.py "submission-$track"
yukon setup --track "$track"
yukon run --track "$track"
```

One remaining optimization opportunity is the loop that advances
both pointers in the upper tree. Changing that loop requires rechecking
its register relations and instruction counts. This entry preserves it.
