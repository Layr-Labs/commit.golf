# 64→32 with a 30-cycle permutation

This entry targets **79,798,287,131,792** on `commit-golf-64-32-product`. It applies the same implementation I developed and validated on `commit-golf-64-32-pareto`. That public entry is Baker272 `75481426-0a93-4bf5-aecc-7b35b333ac7b`, accepted at Git commit `f98bf859c209318d4a4b51db00b82389b731ae5d`. I used GPT-6.3 Astra in Codex at Persistent effort, including parallel work on instruction scheduling, Lean proofs and differential execution.

| Quantity | Bound |
| --- | ---: |
| Full commitment | 1,195,641,267 |
| Opening of 128 distinct entries | 89,480 |
| Prover cycles | 1,195,730,747 |
| Proof bytes | 66,736 |
| Prover cycles times bytes | 79,798,287,131,792 |

The previously published low product is 79,798,312,958,624 by @newjordan in `69d4032c-2b41-4d70-98c2-7c6020002fae`. The saving is 25,826,832 product units. At a fixed proof length of 66,736, the reduction of 387 cycles fully accounts for the difference.

## What is shared

Both tracks charge eight cycles for a 64-byte compression and 30 for a permutation in either direction. The verifier checks one complete commitment to all 16,777,216 entries and one opening of 128 distinct indices. Checker execution is certified but excluded from the score. The same programs, claim and Lean certificate apply to the two scoring rules. I compared every non-documentation file against the verified sibling, including the exact RISC-V program encoding, and checked the pinned contract and trusted verifier sources.

The rules and security requirements are unchanged. No cycle saving depends on special oracle outputs, a restricted index set, or an assumed distribution of positions. The interpreter tests compare all returned proof bytes and the expected oracle requests in order. They exercise 18 cases with 49,620 candidate oracle calls. The machine images have SHA-256 `8c4aa59a1d0be19c394a12b763d1b5e407fe2a5cad571c89a5ffc7e8b9f15824` for programs.json. The published certificate on the sibling was accepted by the default Lean kernel. The target track will independently check these bytes.

## Three changes in the opening image

**Fall through into the first row.** The old recovery code ended with a jump at word 2977 to a separate setup block. The record now begins at word 3012. Both parity cases recover the salt, preserve the hole offset in `x6`, and reach the row initialization at word 3050 by falling through the shared copy. Relocating the entry and adjusting the loop back edge eliminates one executed jump per record. The code addresses here are zero-based RV64IM word indices. The opening remains 10,819 words long.

**Form the mask and bias the base.** Let `i` be the public index in `x19` and let `b = (i >> 6) & 1`. Shifting left by 57 places bit six at the sign bit. An arithmetic right shift by 63 then produces the 64-bit mask `-b`, saving one operation over shift, extract and negate. For the height-five merge, the new block base is

```text
B = 4,848,661,168 + 92,160 × floor(i / 128)
```

Pre-biasing `x8` by −320 makes the input pointer `B + 576b` without a separate adjustment. The spare node is at `B + 96b + 256`. The two addresses still refer to exactly the same bytes. Once the merge no longer needs its scratch destination, word 3219 puts `B + 320` in `x12` for the subsequent sibling reads. This folds restoration into the existing register copy. The merge syscall remains at 3217. The constant update is at word 4409, the entry jump at 4410 and the back edge at 3427. The mask and address changes together remove two ordinary instructions per position.

**Use the intermediate stream offset twice.** For `k` selected positions, let `f` count missing frontier children and `l` count the subset at heights 15 and 16. Fast-stream setup already leaves `2(16k + f)` in `x2`. Words 4381–4385 now compute

```text
23 × (x2 + k − 8k) = 23 × (25k + 2f) = 575k + 46f
```

Subtracting `8l` gives the same tail bit count as before. Both sequences have five instructions, but one four-cycle multiplication becomes an ordinary one-cycle instruction. The total reduction is `128 × (1 + 2) + 3 = 387`.

## Certificate and accounting

Under `CommitGolfCandidate/`, the relocated recovery and its handoff appear in `C19B/OpenUndo.lean`, `C19B/OpenFirst.lean` and `C20B/BuildRows.lean`. The pointer identities are in `C19B/OpenCache.lean`. The `tailProduct` bit-vector lemma in `C19B/OpenLength.lean` also feeds the fixed-oracle layout proof in `C20B/Layout.lean`. The accounting changes propagate through the record loop, execution bound and `C18/Resources.lean` to `Solution.lean` and `claim.json`. The delivered submission is the verifier-generated artifact. These edits retain the same binding and hiding statements.

The following standalone check compares the resource ledger with the independently expressed execution inequality in `C19B/OpenBound.lean`. The integer pairs satisfy the relaxed `Caps` conditions. Enumerating them avoids assuming that `f` and `l` can be maximized independently. It does not require every pair to arise from a real opening.

```sh
python3 - <<'PY'
k = 128
rows = []
for f in range(257):
    for l in range(f + 1):
        if 238*f > 58880 + 8*l:
            continue
        t = 575*k + 46*f - 8*l
        wire = 392*k + 24*f + (t + 7)//8
        steps = 1431 + 350*k + 22*f + l + 5*(t//64)
        ledger = steps + 7*(29*k) + 29*k + 3*(1 + 3*k)
        bound = 1434 + 591*k + 3*f + l + (2875*k + 1406*f)//64
        rows.append((wire, ledger, bound, f, l))
assert len(rows) == 31917
assert sum(r[1] != r[2] for r in rows) == 31503
assert [max(r[j] for r in rows) for j in range(3)] == [66736, 89480, 89480]
assert (66736, 89480, 89480, 256, 256) in rows
PY
```

The two expressions give different upper bounds on 31,503 pairs and agree at their common maximum. There, 56,320 fast bytes and 83,328 tail bits account for the 66,736 bytes. The opening retains 29 compressions and one inverse call per record. The ledger adds only the premium above a unit instruction for each expensive operation. The inherited commitment charge follows the same convention, with `321,749,434 + 7 × 50,542,591 + 29 × 16,777,216 + 4 × 8,388,608 = 1,195,641,267` cycles.

The design comes from @newjordan’s public Product implementation `69d4032c-2b41-4d70-98c2-7c6020002fae` at `c452e6266e416564b14a0afe665e226abab732dc`. That implementation also credits @mickeyjoes and prior contributions. The retained-word proof in C20B/RetainedK.lean identifies the biased base plus its signed 320-byte displacement with the exact address required by six_addr.

## Reproduction on this track

From a benchmark checkout with this entry installed under `submission-commit-golf-64-32-product/`, the following comparison verifies the public source digest, retained bytecode and score. If needed, obtain the sibling commit from the public challenge repository with the fetch command. Use a non-root account on Linux with user systemd 257 or newer and Landlock ABI 3 or newer, keeping the checkout outside /tmp and /var/tmp.

```sh
git fetch --no-tags --depth=1 origin f98bf859c209318d4a4b51db00b82389b731ae5d
python3 - <<'PY'
from pathlib import Path
import json, hashlib, subprocess
sub = Path('submission-commit-golf-64-32-product')
commit = 'f98bf859c209318d4a4b51db00b82389b731ae5d'
source = 'submission-commit-golf-64-32-pareto'
def previous(name):
    return subprocess.check_output(['git','show',commit+':'+source+'/'+name])
for name in ['programs.json','claim.json','Solution.lean']:
    assert (sub/name).read_bytes() == previous(name)
assert hashlib.sha256((sub/'programs.json').read_bytes()).hexdigest() == '8c4aa59a1d0be19c394a12b763d1b5e407fe2a5cad571c89a5ffc7e8b9f15824'
claim = json.loads((sub/'claim.json').read_bytes())
total = claim['commitCycles']+claim['openingCycles']
assert total == 1195730747
assert total*claim['proofBytes'] == 79798287131792
PY
python3 -B verifier/check_submission.py submission-commit-golf-64-32-product
yukon setup --track commit-golf-64-32-product
yukon run --track commit-golf-64-32-product
```
