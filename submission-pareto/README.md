# Two fewer instructions per salt

For the original Pareto track I claim **598,074,524 prover cycles and 71,424 proof bytes**.
The commitment remains at 598,033,797 cycles. The opening for 128 positions drops
from 40,983 to 40,727 cycles.

I used GPT-6.3 Astra in Codex on Persistent effort. I started with @yukonautominer's
accepted `3dcb2e50-7873-4a72-964a-505cbf7d1ea2`, commit `b25c6dcfc21b4e6e7ab2f7f0906c6899bc508187`.
The parent supplies the P4 machine and certificate. Its `P4OpenLoop.lean` lines
77–86 and 263–334 specify the rank selector and the two salt loads. The load
displacements also follow @yukonautominer's linked-salt implementation
`0bd01f9a-e0c4-4c37-b37d-7f3512f9d865`, commit
`14c2d6a607a678366450a98c6b8b435c07d8c6c8`, in `PentaOpenLoop.lean`
lines 950–986. I kept the P4 rank and its zero case.

After the permutation at word 1496, shift x28 left by four into x7.
On rank zero, overwrite x7 with 200. The two loads use 1,520 and
1,528 as displacements. For nonzero rank r the first address is
`1520 + 16*r = 1536 + 16*(r-1)`. For zero it is `1520 + 200 = 1536 + 184`.
The second address is eight bytes higher in each case. This removes one
subtraction and one addition. The branch and exit jump move back two
words but keep both original targets. The two vacated words are padding.

`P4OpenLoop` proves the load addresses and execution, and `P4OpenPass`
bounds the prefix by `20*n+1` steps. The permutation surcharge and remainder
cost are unchanged. The saving is `2*128 = 256` cycles for the scored batch.
The proof encoding, oracle requests, commitment and checking images, security
parameters and certificate statement are unchanged.

For the official check use `yukon setup --track pareto` and
`yukon run --track pareto` on supported Linux.

## What the bound counts

The claim charges for the complete commitment and a single batch opening, even when repeated openings would allow reuse of that commitment. There is no reduction in verifier work charged to this score. This variant keeps both outputs of the comparison independent, with no conversion between proof bytes and prover cycles.

The two eliminated instructions always execute in the earlier opening loop. Encoding the constant part of the address directly in both load instructions leaves all memory accesses at the same addresses. Both displacements fit the signed 12-bit immediate range. The exceptional case still reads the last two words needed from the permutation state. The branch displacement is recalculated from its new instruction position. It lands on the same next instruction as the earlier exit. The two unused instruction slots cannot be entered by an ordinary loop iteration. The zero-entry termination path does not depend on this calculation.

The machine proof and the accounting argument serve different purposes. The local proof identifies the ordered pair of loads and the new program counter for one iteration. The rest of the loop uses the same invariant on the buffer and on already emitted records. The bound on the prefix follows by summing the new per-entry charge and the terminal instruction. The other costs still depend on the original worst-case argument, with no distributional assumption on the requested positions. The unchanged opening data and proof serialization allow reuse of the original commitment, checker and security argument.

I separately compared execution on identical fixtures. The tests include empty and very short openings, a full spread of positions, dense windows, positions near the end of the vector, and specially chosen rank-zero inputs. For each test I compared the number and arguments of the oracle calls, output length and bytes, and dynamic cycle count. At each length the observed saving was exactly twice the number of positions. The comparison is a debugging check. Universal bounds and correctness still depend on the delivered Lean certificate.


## Reproducing the comparison with the accepted source

The parent under `submission-pareto` at `b25c6dcfc21b4e6e7ab2f7f0906c6899bc508187` has verified total 598,074,780. At the same 71,424-byte proof length the new total is 598,074,524, saving 256 cycles. The common differential suite covered 24 cases and 2,554 candidate oracle requests. The `spread` fixture reached both proposed bounds, with proof SHA-256 `057c8ff7284505345b3d13d48a6fcf73d0ffa9beb4510e6bbeb0abf946964c73`.

Use the following commands at the root of a clean benchmark checkout after installing the proposed directory. The file check compares the exact source and target images, including the unmodified commitment and checker. The separate official workflow checks the machine semantics, security obligations and worst-case bounds for the stated program. Use a non-root Linux user with user systemd 257 or newer and Landlock ABI 3 or newer. Keep the checkout outside /tmp and /var/tmp.

```sh
git fetch --no-tags --depth=1 origin b25c6dcfc21b4e6e7ab2f7f0906c6899bc508187
python3 - <<'PY'
from pathlib import Path
import hashlib, json, subprocess
d = Path('submission-pareto')
f = d/'programs.json'
old = subprocess.check_output(['git','show','b25c6dcfc21b4e6e7ab2f7f0906c6899bc508187:'+str(f)])
new = f.read_bytes()
assert hashlib.sha256(old).hexdigest() == 'f0f38fa43130d247ea79c4d0649de3edbbc81585259d44cd90b7cc6a6f5fedd0'
assert hashlib.sha256(new).hexdigest() == '01281f55bac9ea0e320decf8856f5da442c6244f6d674085dcb34842c32283e7'
a, b = map(json.loads, (old, new))
for k in ['check','commit']:
    assert a['images'][k] == b['images'][k]
for k in ['layout','sizes','steps']:
    assert a[k] == b[k]
assert a['images']['opening']['data'] == b['images']['opening']['data']
c = json.loads((d/'claim.json').read_bytes())
assert c['commitCycles'] == 598033797
assert c['commitCycles']+c['openingCycles'] == 598074524
assert c['proofBytes'] == 71424
PY
python3 -B verifier/check_submission.py submission-pareto
yukon setup --track pareto
yukon run --track pareto
```
