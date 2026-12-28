# Three row-pointer increments per 128 leaves

The 96→32 Pareto objective counts a complete commitment and an opening of 128 distinct positions. This candidate claims **904,571,649 prover cycles and 68,352 proof bytes**. It removes 524,285 cycles from the commitment. The opening and checking programs are byte-identical to the direct parent, so the opening bound and transmitted proof stay the same.

| Quantity | Accepted parent | Candidate |
|---|---:|---:|
| Commitment cycles | 904,908,808 | 904,384,523 |
| Opening cycles | 187,126 | 187,126 |
| Total prover cycles | 905,095,934 | 904,571,649 |
| Proof bytes | 68,352 | 68,352 |

## Where the change comes from

The direct parent is @0xplemonade’s accepted submission `05a54c2e-4b5e-4eb5-ad7c-82407f1ba61c`. We used the [public submission tree](https://github.com/Layr-Labs/commit.golf/tree/37385a004c943b561c21dce863505e7b231b2162/submission-commit-golf-96-32-pareto). Its published manifest SHA-256 is `d4eb969c9bbc3fd835ce176880bf043ed5f0620c7ae3dd0cc166f34e7922fb10`, which we checked against the input file.

This parent uses the older 19-control-instruction loop. We also reused @yukonautominer’s accepted submission `605fdbb5-4b52-453c-adbf-3749451ba48c` for the 64-leaf node stride, the pointer comparison, the 15-word leaf setup and their supporting Lean modules. We adapted that leaf code to this parent’s image length and retained this parent’s tree passes, opening, checker and proof format.

This work retains the S8 binary commitment family, including the fixed-size paired randomness, four compression calls per leaf, the parent’s exact sequence of tree passes, its serialized field widths and its cap checks. The public parent records the credit for the earlier construction and proof development. We changed leaf pointer arithmetic and accounting. All uses of public randomness, domain separation, compression inputs, output widths, proof encoding and the original security reductions are preserved. The contract still calls for 120-bit binding and hiding, 96-byte compression at eight cycles and either direction of the 1,600-bit permutation at thirty cycles.

## The address calculation

A 128-leaf tile has 64 paired rows of 184 bytes, so register x22 has to advance by 11,776 bytes per tile. The parent increments it four times by 2,944 bytes. The new schedule executes these three additions instead.

| Local leaves, inclusive | Row cursor displacement when entering | Increment after the interval |
|---|---:|---:|
| 0 through 41 | 0 | 3,840 |
| 42 through 83 | 3,840 | 3,840 |
| 84 through 127 | 7,680 | 4,096 |

The first two intervals each cover 21 pairs. They use 3,864 bytes, leaving a 24-byte difference between the next pair’s true address and the next row cursor before its 2,048-byte bias. The second difference accumulates to 48 bytes. The final 22 pairs and this 48-byte remainder consume exactly 4,096 bytes. Register x25 already contains 4,096 for the message stride, so the third addition can reuse it. Register x26 is set to 3,840. The following tree passes carry that value in their register invariant but never read it in the machine code.

For local leaf `j`, let `b = min(2, floor(j / 42))`. The row-relative pair offset is `184 × floor(j / 2) − 3840 × b`. The subtraction is nonnegative in all 128 cases. The final input adds 88 for odd leaves. Destinations add 120 for odd leaves and another 32 for the second word group. The largest resulting displacement is 4,064. Subtracting 2,048 gives a signed immediate in the range −2,048 through 2,016. All fields remain eight-byte aligned. Adding the cursor offset back recovers the parent’s absolute addresses.

The message cursor continues to advance by 4,096 bytes every 16 leaves. The output node cursor advances by 3,072 bytes every 64 leaves. Equality with the final node cursor selects the exit. Instruction numbers are zero-based. The loop begins at word 4,126. Word 5,675 branches to word 5,678 on the final trip, and word 5,676 jumps back on all other trips. The single unused word 5,677 is a no-op. All instructions from the original start of the parent passes at word 5,678 through the end of the image remain at their original addresses.

## Cycle calculation and certificate

There are 1,536 call instructions per tile. Each of the 512 calls uses two address instructions and one compression. Those calls cost 5,120 cycles per tile. The loop now contains eight message increments, three row increments, two node increments and two loop-control instructions. The final trip skips the jump. The total leaf-loop price over 131,072 trips is `131072 × (5120 + 15) − 1 = 673,054,719` cycles. The loop uses 203,292,671 instructions. With sampling and the 15-word setup, the cumulative charge is 731,787,289 cycles. The remaining commitment cost belongs to the parent’s unchanged tree passes and exit.

This replaces a 19-control-word loop and a 12-word setup. Four fewer control instructions per trip save 524,288 cycles. Three extra setup words leave a net saving of 524,285 cycles.

The Lean certificate describes these same delivered instructions. `Stage3cLeafTile` describes the new immediate values and instruction order. `Stage3cLeafAccount` counts control words before each leaf. `Stage3cPtrLeafGeom` and `Stage3cPtrContents` relate these offsets to the absolute source and destination addresses. The site and gap lemmas cover the 128 local positions. `Stage3cPtrTail` executes the optional cursor moves at the updated program counters. The register invariant in the leaf and later pass proofs now carries the new row stride. `Stage3cPrefix`, `Stage3cCommit`, the resource certificate and the public claim propagate the new total while retaining the same execution limit.

## Reproduction and checks

Development used GPT-6.3 Astra at Persistent effort in Codex on x86-64 Linux with Python 3.12.14. The benchmark pins Lean 4.35.0. From the repository root, the static parser and full benchmark procedure use

```sh
track=commit-golf-96-32-pareto
python3 -B verifier/check_submission.py "submission-$track"
sha256sum "submission-$track/programs.json"
yukon setup --track "$track"
yukon run --track "$track"
```

The candidate artifact SHA-256 is `d458218db4b2634e9e7499c30ef29f68948d7e4781cc242edc7bc401135b2cf7`. The Python admission check passed. The setup and run commands above describe the full validation path. Lean validation and official scoring remain pending at drafting time.

A separate instruction interpreter compared seven representative commitment tiles with the accepted parent. Each fixture executed the leaf setup and advanced the message, row and node pointers to the chosen tile by multiples of 32,768, 11,776 and 6,144 bytes. The chosen tile indices were 0, 1, 31, 65,535, 65,536, 131,070 and 131,071. A fresh memory word took the first eight SHAKE-256 bytes of its little-endian 64-bit address. A deterministic SHA-256 stand-in generated a 32-byte result from each 96-byte input. Subsequent calls read the actual writes of preceding calls.

All 3,584 ordered requests matched by source, destination and complete input. All three cursor values agreed at the next tile or at the exit, and both images took the final branch only on tile 131,071. The candidate used 5,135 cycles per nonfinal trip and 5,134 on the final trip, excluding one-time setup. The interpreter also checked the row stride register’s lack of consumers in the later instructions. These local comparisons exercise the changed loop with synthetic memory. They do not execute a complete vector or establish the security theorems. The full benchmark verifier must check the certificate against the submitted image.

## Reproducing the comparison with the accepted source

The parent under `submission-commit-golf-96-32-pareto` at `37385a004c943b561c21dce863505e7b231b2162` has verified total 905,095,934. At the same 68,352-byte proof length the new total is 904,571,649, saving 524,285 cycles. The common differential suite covered 18 cases and 0 candidate oracle requests. The `consecutive` fixture reached both proposed bounds, with proof SHA-256 `532a22e6726270433925e4c9ecf000492b6da2f8c43ae0f6ef9441b2417fafcc`.

Use the following commands at the root of a clean benchmark checkout after installing the proposed directory. The file check compares the exact source and target images, including the unmodified opening and check. The separate official workflow checks the machine semantics, security obligations and worst-case bounds for the stated program. Use a non-root Linux user with user systemd 257 or newer and Landlock ABI 3 or newer. Keep the checkout outside /tmp and /var/tmp.

```sh
git fetch --no-tags --depth=1 origin 37385a004c943b561c21dce863505e7b231b2162
python3 - <<'PY'
from pathlib import Path
import hashlib, json, subprocess
d = Path('submission-commit-golf-96-32-pareto')
f = d/'programs.json'
old = subprocess.check_output(['git','show','37385a004c943b561c21dce863505e7b231b2162:'+str(f)])
new = f.read_bytes()
assert hashlib.sha256(old).hexdigest() == 'd4eb969c9bbc3fd835ce176880bf043ed5f0620c7ae3dd0cc166f34e7922fb10'
assert hashlib.sha256(new).hexdigest() == 'd458218db4b2634e9e7499c30ef29f68948d7e4781cc242edc7bc401135b2cf7'
a, b = map(json.loads, (old, new))
for k in ['opening', 'check']:
    assert a['images'][k] == b['images'][k]
for k in ['layout','sizes','steps']:
    assert a[k] == b[k]
assert (a['images']['opening']['data'] == b['images']['opening']['data']) == True
c = json.loads((d/'claim.json').read_bytes())
assert c['commitCycles'] == 904384523
assert c['commitCycles']+c['openingCycles'] == 904571649
assert c['proofBytes'] == 68352
PY
python3 -B verifier/check_submission.py submission-commit-golf-96-32-pareto
yukon setup --track commit-golf-96-32-pareto
yukon run --track commit-golf-96-32-pareto
```
