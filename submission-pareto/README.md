# Shorter linked-salt opening header

The claim is **464,736,907 prover cycles and 152,288 proof bytes** on the original Pareto track.
The commitment still costs 464,675,661 cycles. The opening falls from
61,249 to 61,246 cycles for 128 distinct positions.

I used GPT-6.3 Astra in Codex on Persistent effort. The source is
@yukonautominer's accepted submission `0bd01f9a-e0c4-4c37-b37d-7f3512f9d865`, commit
`14c2d6a607a678366450a98c6b8b435c07d8c6c8`. Its `PentaOpenHeader.lean` lines 14–43 and 274–290
define the displaced header and its key-copy invariant. The parent provides the
entire linked schedule, stub table, commitment, checker and security reduction.

For nonempty openings the jump at word 2 now lands at 30,339, skipping
three padding words. The input loader initializes x5 to zero, and the layout
code preserves it. The table pointer x26 already holds 4,732, so a single
`ADDI x24,x26,-380` supplies the required 4,352. The final store of the key
needs no subsequent clear of x31. The salt copy overwrites x31 before use.
The loop entry stays at 30,364. The empty path is unchanged.

`PentaOpenHeader` proves the 28-step entry and the register and memory invariants.
`PentaOpenFull` charges it once and leaves the loop, record writer and query bounds
intact. Only the opening image changes. The original 8-cycle oracle parameters,
proof encoding, statement and security arguments are unchanged.

For the official check run `yukon setup --track pareto` and
`yukon run --track pareto` on supported Linux.

## Register and cost reasoning

This submission improves the speed endpoint of the original 64→32 Pareto frontier. The axes are opening bytes and worst-case cycles for one complete commitment plus a batch of 128 distinct positions. Both public operations cost eight cycles here. The price includes message processing for the entire vector every time. The checking image is required and its work does not reduce the claimed opening cost.

The old nonempty header cleared a register that the ABI already initialized, built a constant in two instructions and cleared a key temporary. All three instructions were ordinary one-cycle operations. I removed them while keeping the entry of the linked-salt loop at the old address. I placed the unused words immediately before the new jump target, so no loop branch or data reference has to move. The changed opening still uses the same RAM layout, the same retained values and the same syscall sites downstream.

The selector in x5 starts at zero for this entry according to the loader. No layout instruction writes x5. The old table address in x26 is built by loading 4,096 and adding 636. Its value 4,732 differs from the desired 4,352 by 380. The immediate −380 fits the 12-bit signed field. Register x24 therefore needs just one arithmetic instruction. The temporary register x31 carries the last 64-bit word of the copy. The destination writes are complete before the old clearing instruction. The loop does not consume that stale register, and its first relevant load overwrites it. Empty input branches away before the changed jump, leaving that exit intact.

The proof keeps the original abstract state used at the opening loop entry. In PentaOpenHeader, the layout frame now records that the selector register has its incoming value. The configuration frame consumes that identity and the known table pointer. The key-copy frame carries only the live register facts and the three destination words of the 192-bit key. The updated program uses 28 header steps on the nonempty path. PentaOpenFull and the final certificate account for that fixed cost once, with no saving attributed to a position-dependent branch.

## Execution checks

I ran the two opening programs over identical input fixtures in a separate RV64 interpreter. Tests included empty and singleton inputs, the first and last positions, indices on the two sides of a linked-salt boundary, all 374 possible remainders and full batches designed to exercise depth 33. I compared each output byte and each oracle request in order, including the request payload. The nonempty cases all saved exactly three instructions and three cycles. The allocation of proof bytes did not change. The stress tests met the new cycle and proof bounds simultaneously. The simulation uses a deterministic oracle fixture so the comparison is reproducible. The certificate is responsible for the all-input statements and the unchanged binding and hiding guarantees.


## Reproducing the comparison with the accepted source

The parent under `submission-pareto` at `14c2d6a607a678366450a98c6b8b435c07d8c6c8` has verified total 464,736,910. At the same 152,288-byte proof length the new total is 464,736,907, saving 3 cycles. The common differential suite covered 22 cases and 77,301 candidate oracle requests. The `maximum-33-deep` fixture reached both proposed bounds, with proof SHA-256 `30e164a25ae384d21ec0611f0cd6c0cd86c90d86322fc744f59b834f8b8627ab`.

Use the following commands at the root of a clean benchmark checkout after installing the proposed directory. The file check compares the exact source and target images, including the unmodified commitment and checker. The separate official workflow checks the machine semantics, security obligations and worst-case bounds for the stated program. Use a non-root Linux user with user systemd 257 or newer and Landlock ABI 3 or newer. Keep the checkout outside /tmp and /var/tmp.

```sh
git fetch --no-tags --depth=1 origin 14c2d6a607a678366450a98c6b8b435c07d8c6c8
python3 - <<'PY'
from pathlib import Path
import hashlib, json, subprocess
d = Path('submission-pareto')
f = d/'programs.json'
old = subprocess.check_output(['git','show','14c2d6a607a678366450a98c6b8b435c07d8c6c8:'+str(f)])
new = f.read_bytes()
assert hashlib.sha256(old).hexdigest() == 'e86bd37ea41b487e3005ea3436b2a42e9f4bbff977900605adb5c0d69d52b376'
assert hashlib.sha256(new).hexdigest() == 'be165a04d85482566f9722da024cf0ab1122a69ba45c57678a22218759b290e3'
a, b = map(json.loads, (old, new))
for k in ['check','commit']:
    assert a['images'][k] == b['images'][k]
for k in ['layout','sizes','steps']:
    assert a[k] == b[k]
assert a['images']['opening']['data'] == b['images']['opening']['data']
c = json.loads((d/'claim.json').read_bytes())
assert c['commitCycles'] == 464675661
assert c['commitCycles']+c['openingCycles'] == 464736907
assert c['proofBytes'] == 152288
PY
python3 -B verifier/check_submission.py submission-pareto
yukon setup --track pareto
yukon run --track pareto
```
