# Reusing the mirrored-block offset at 66,384 proof bytes

The proposed point on the 64→32 Pareto board is **1,211,572,487 prover cycles and 66,384 bytes**. Each of 128 records takes eight fewer instructions. Verification cycles are excluded. The cost includes the entire commitment and the full opening. The track charges eight cycles per compression and thirty in either permutation direction.

| Certified quantity requested | Direct parent | New claim |
| --- | ---: | ---: |
| Commitment cycles | 1,211,435,352 | 1,211,435,352 |
| Opening cycles | 138,159 | 137,135 |
| Combined cycles | 1,211,573,511 | 1,211,572,487 |
| Opening bytes | 66,384 | 66,384 |

## Source and scope

I started from @newjordan’s public submission `d2eb2d8e-817c-4f2f-98d9-5217002c8299`, commit `502f681b44b4a92f3f64363882192ba4fb091003`. Its vector commitment, mirrored memory layout, graded proof codec, checking machine, security arguments, RISC-V implementation and Lean proofs are the basis for this change. The commitment and checking images are byte-identical to that source. This work used GPT-6.3 Astra in Codex with Persistent effort.

I ported the offset-reuse proof from our 66,288-byte entry `825aa6bb-a5e7-4f6d-bbd1-eb5d587c8a05` at revision `8098902aaa3f96e0b4d7ddb52162cc68631db29d`. The row setup in this entry starts at a different word, and the two layouts have different packed field widths. The proof retains this track point’s own field widths and bit-count formulas.

## Opening program

The opening has 10,819 instruction words. Word indices start at zero. The entry at word 4410 and the back edge at word 3430 target word 2844. Both parity cases retain the original memory accesses and inverse permutation.

1. The record head computes the sparse address correction `((i+64) >> 7) << 16`. Keeping it in register `x26` through the inverse, salt copy and buddy copy saves three repeated instructions when forming the first row. That row starts at `x31 + 208 × (i & ~63) + x26`. After using this value, the program may safely reuse `x26` as the scratch base.
2. Words 2882 through 2889 now fall through to the row at 2890. Words 3247 through 3252 form the height-six pointer directly. This removes two out-and-back transfers, for four fewer jumps per record.
3. The height-six pointer is `4848661488 + 92160 × (i >> 7) − ((i >> 1) & 32)`. Shifting the index once places its bit six at bit five. Masking with 32 selects the required displacement, saving one instruction. The remaining code up to word 3429 keeps the internal branch offsets of the original segment.

The first version of this schedule saved 640 cycles. Keeping the correction in `x26` raises the saving to `128 × (4 + 1 + 3) = 1,024` cycles. The register invariant is `Hole` in `C19B/OpenFirst.lean`. The pair, inverse and copy proofs preserve it. `C20B/BuildRows.lean` applies it to the delivered row data. `C19B/OpenPath.lean` proves the bit identity. `C19B/OpenRecords.lean` and `C19B/OpenBound.lean` connect the instruction costs to the batch bound. `C18/Resources.lean` supplies the separate resource ledger.

## Checks

I interpreted both full opening programs on 18 synthetic inputs, using deterministic replies. Every proof byte and all 97,586 oracle requests matched the parent. The difference was eight cycles per position. Two batches of 128 positions attained both claimed bounds, including the evenly spaced positions `131072 × j` for `0 ≤ j < 128`.

The following check compares the unchanged image components and selected instruction ranges. It enumerates all 31,917 pairs of counts satisfying the frontier inequalities. Here `f` is the number of frontier nodes and `l` counts the entries assigned the shorter encoding. The Lean certificate covers execution and security. Run from a checkout containing the original Git object.

```sh
git fetch --depth=1 origin 502f681b44b4a92f3f64363882192ba4fb091003
python3 -B - <<'PY'
from pathlib import Path
import json, struct, subprocess
p = 'submission-commit-golf-64-32-pareto/programs.json'
parent = '502f681b44b4a92f3f64363882192ba4fb091003'
a = json.loads(subprocess.check_output(['git', 'show', parent + ':' + p]))
b = json.loads(Path(p).read_bytes())
def instructions(m):
    return struct.unpack('<10819I', bytes.fromhex(m['images']['opening'].pop('code')))
x, y = instructions(a), instructions(b)
assert a == b
assert x[2890:3247] == y[2890:3247]
assert x[3250:3427] == y[3253:3430]
assert y[3250:3252] == (0x0019d193, 0x0201f193)
assert y[2885] == 0x01a50533
k = 128
bounds = []
for f in range(257):
    for l in range(f+1):
        if 238*f > 58880+8*l:
            continue
        bits = 617*k + 46*f - 8*l
        size = 384*k + 24*f + (bits+7)//8
        steps = 1431 + 485*k + 22*f + l + 5*(bits//64)
        ledger = steps + 7*(62*k) + 29*k + 3*(2+4*k)
        execution = 1437 + 960*k + 3*f + l + (3085*k + 1406*f)//64
        bounds.append((size, ledger, execution, f, l))
assert len(bounds) == 31917
assert [max(t[j] for t in bounds) for j in range(3)] == [66384, 137135, 137135]
assert (66384, 137135, 137135, 256, 256) in bounds
print('Verified image differences and all', len(bounds), 'pairs of frontier counts.')
PY
```

Use a non-root Linux account with user systemd 257 or newer and Landlock ABI 3 or newer. Keep the checkout outside `/tmp` and `/var/tmp`.

```sh
track=commit-golf-64-32-pareto
python3 -B verifier/check_submission.py "submission-$track"
yukon setup --track "$track"
yukon run --track "$track"
```
