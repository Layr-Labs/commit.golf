# Two fewer instructions per salt

For the original Pareto track I claim **598,123,330 prover cycles and 69,888 proof bytes**.
The commitment remains at 598,066,219 cycles. The opening for 128 positions drops
from 57,367 to 57,111 cycles.

I used GPT-6.3 Astra in Codex on Persistent effort. I started with @yukonautominer's
accepted `636a99d5-fea2-43bd-aba8-be04f96ffd1e`, commit `c6c361cc2c851e4d226382d5208483f6530f07b6`.
The parent supplies the P4 machine and certificate. Its `P4OpenLoop.lean` lines
77–86 and 263–334 specify the rank selector and the two salt loads. The load
displacements also follow @yukonautominer's linked-salt implementation
`0bd01f9a-e0c4-4c37-b37d-7f3512f9d865`, commit
`14c2d6a607a678366450a98c6b8b435c07d8c6c8`, in `PentaOpenLoop.lean`
lines 950–986. I kept the P4 rank and its zero case.

After the permutation at word 1484, shift x28 left by four into x7.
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

The parent under `submission-pareto` at `c6c361cc2c851e4d226382d5208483f6530f07b6` has verified total 598,123,586. At the same 69,888-byte proof length the new total is 598,123,330, saving 256 cycles. The common differential suite covered 24 cases and 2,554 candidate oracle requests. The `spread` fixture reached both proposed bounds, with proof SHA-256 `35fd96ce4ff7e318bcb648cd4b5817a76fb32239f1073814c343bdd223b6b12e`.

Use the following commands at the root of a clean benchmark checkout after installing the proposed directory. The file check compares the exact source and target images, including the unmodified commit and check. The separate official workflow checks the machine semantics, security obligations and worst-case bounds for the stated program. Use a non-root Linux user with user systemd 257 or newer and Landlock ABI 3 or newer. Keep the checkout outside /tmp and /var/tmp.

```sh
git fetch --no-tags --depth=1 origin c6c361cc2c851e4d226382d5208483f6530f07b6
python3 - <<'PY'
from pathlib import Path
import hashlib, json, subprocess
d = Path('submission-pareto')
f = d/'programs.json'
old = subprocess.check_output(['git','show','c6c361cc2c851e4d226382d5208483f6530f07b6:'+str(f)])
new = f.read_bytes()
assert hashlib.sha256(old).hexdigest() == 'e9d2a9a81bc54b78e2f46ede10fd00ce7ba390707c82cdd155387c26bd7a12b7'
assert hashlib.sha256(new).hexdigest() == 'f91b4f0223c4f2b3d9edf10221ad6d949400fa19f7e1fd61b8223369ea510a6d'
a, b = map(json.loads, (old, new))
for k in ['commit', 'check']:
    assert a['images'][k] == b['images'][k]
for k in ['layout','sizes','steps']:
    assert a[k] == b[k]
assert (a['images']['opening']['data'] == b['images']['opening']['data']) == True
c = json.loads((d/'claim.json').read_bytes())
assert c['commitCycles'] == 598066219
assert c['commitCycles']+c['openingCycles'] == 598123330
assert c['proofBytes'] == 69888
PY
python3 -B verifier/check_submission.py submission-pareto
yukon setup --track pareto
yukon run --track pareto
```
