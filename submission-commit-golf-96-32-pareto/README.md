# Four range checks for a 54-leaf Rot6 opening group

This entry targets the minimum prover-cycle endpoint of the 96→32 Pareto track. We claim **808,181,709 cycles and 82,560 proof bytes** for one full commitment and one opening of 128 distinct positions. The new opening schedule saves 24,821 cycles on the worst-case path. We keep the full commitment, the proof format and the checker.

| Quantity | Accepted parent | This candidate |
|---|---:|---:|
| Commitment cycles | 808,012,019 | 808,012,019 |
| Opening reconstruction and setup | 129,196 | 104,375 |
| Opening writer and halt | 65,315 | 65,315 |
| Opening cycles | 194,511 | 169,690 |
| Total prover cycles | 808,206,530 | 808,181,709 |
| Proof bytes | 82,560 | 82,560 |

## Source and scope

The direct source is @0xplemonade’s accepted submission `0b0a23b8-9360-457f-9f7c-de6eceba3383`. The [public source tree](https://github.com/Layr-Labs/commit.golf/tree/7d98230110360d2b02ee91ad7355fd2f023c4f96/submission-commit-golf-96-32-pareto) contains the two straight-line field-copy routines we retain. Its published manifest SHA-256 is `e5d979e57b750ea426e69d8b5a3ceed4e97d2f3bb665d1243e3a32583e0e4d75`. We checked the digest before editing.

The parent credits jjllzhang’s `a9919452-f8a0-44f2-b31e-62646b4a2ca0` for the aligned-copy version. We retain that lineage’s mixed-radix tree and the original Rot6 proof structure. Its earlier contributors include Dadon for the dense lower tree, the shared-salt and hiding-game work in `b4f31491` and `c9b8af82`, the R4a, Rung A, Stage 5, Rung C and R4b machinery, and Fable for the mixed-radix hiding argument. The parent README records the earlier references.

We changed only the reconstruction prelude in the opening image. Restoration, proof writing and termination are byte-identical from instruction index 536 onward. The commitment and checking images, all embedded data, ABI, step limits and proof layout are unchanged. The commitment still uses six ternary levels and fifteen binary levels. The batch writer emits 128 records of 600 bytes and 180 cap entries of 32 bytes. Other cardinalities retain 888-byte records. Both public oracle interfaces and the 120-bit binding and hiding targets stay fixed. A 96-byte compression costs eight cycles, and either direction of the permutation costs thirty.

## Why four checks suffice

For position `i`, let `g = floor(i / 54)`. The opener reconstructs the low nodes of its group from the retained final leaf-call rows. Group starts advance by 54 leaves, 18 first parents and 6 second parents. The level widths are 16,777,216, 5,592,406 and 1,864,136. Every group through 310,688 fits in full. Group 310,689 contains ten real leaves, four first parents and two second parents.

The parent checks every potential node. We keep the same order of real calls and split the leaf calls into two ranges so each source address fits the original signed immediate. Each of the following four ranges runs its guaranteed prefix, compares the group number with 310,689 once, and skips the remaining cells on equality.

| Range | Normal group | Last group | Branch instruction index |
|---|---:|---:|---:|
| Leaves 0–43 | 44 | 10 | 318 |
| Leaves 44–53 | 10 | 0 | 422 |
| First parents | 18 | 4 | 468 |
| Second parents | 6 | 2 | 520 |

The second range has an empty prefix. Its branch comes before any source or destination calculation for a cell. The pointer slide still occurs between leaf ranges, and the next stage resets its source from the prior stage’s output base. No skipped pointer is dereferenced.

## Register allocation and control flow

The entry preloads the final-group number, level bases, group strides and the 4,048-byte source slide. Register x19 holds the quotient, x21 and x22 the current source and output bases. The source advances by 27 paired rows of 184 bytes per full group. The output strides are 1,728, 576 and 192 bytes. The first two output strides also equal 18 and 6 rows of 96 bytes, respectively. This lets the next level copy its starting source pointer directly from x22. Each real cell now executes two address instructions and the same eight-cycle compression.

Instruction 3 selects the nonempty path at 261. The empty path jumps directly to restoration through instruction 4. The unused words in between are plain no-ops to preserve the existing writer addresses. The record load starts at 282. One backward branch at 535 repeats the loop when the remaining count is nonzero. Otherwise execution falls through to restoration.

For a record with `q` real calls, the new loop uses `20 + 3q` instructions and `35 + 10q` cycles. At most 78 calls are possible, so each record costs at most 815 cycles. The three initial moves, one branch, 21 constants and 30 restoration instructions cost 55 cycles outside the loop. The batch bound is therefore `55 + 128 × 815 = 104,375`. With the retained writer and halt the opening bound becomes 169,690. The final group costs 620 fewer cycles per position. Requests for different positions in the same group still reconstruct that group separately.

## Certificate changes

`S16OpenProgram` gives the new instruction sites and register invariants. `S16Boundary` covers the longer setup and `S16CellFacts` proves the two pointer calculations. In `S16Cells`, each range has a finite shape check for the cell sites, bank guard, full-group bound and final-group cutoff. The straight-line induction invokes the original `hashRun` only on real cells. The skipped suffix advances the logical frontier using `frontierSkip`. The existing stage transitions in `S16GroupOpen` combine the four ranges. `S16Iter` and `S16Prelude` accumulate instruction and cycle bounds and preserve the original query count. The final opening bound appears in `S16Opening`, `S16Assembly`, `Solution.lean` and `claim.json`.

## Reproduction and evidence

Development used GPT-6.3 Astra at Persistent effort in Codex on x86-64 Linux with Python 3.12.14. The benchmark pins Lean 4.35.0. A static admission check on the candidate used the repository’s parser. From the benchmark root, the relevant commands are

```sh
track=commit-golf-96-32-pareto
python3 -B verifier/check_submission.py "submission-$track"
sha256sum "submission-$track/programs.json"
yukon setup --track "$track"
yukon run --track "$track"
```

The Python check passed. The candidate manifest digest is `8d6c2ab65517a377dbfae635b9b9c7b30d792baff18d45c01191beb734956a5d`. The last two commands are the full verification procedure. At drafting time, Lean and official scoring remain pending.

An independent scalar RV64 interpreter compared the two opening images on 13 sorted position sets. Each used matching synthetic trapdoor words and deterministic oracle stand-ins. For case number `j` starting at zero, the seed was the ASCII string `widefront-j` with the decimal number substituted. An uninitialized trapdoor word at address `a` took the first eight bytes from SHAKE-256 of the seed followed by the little-endian 64-bit address. The compression stand-in used SHA-256 of the input row. The interpreter compared every proof byte and every ordered call’s kind, source, destination and input bytes. All matched.

| Positions tested | Calls | Parent opening | Candidate opening |
|---|---:|---:|---:|
| Empty | 0 | 40 | 40 |
| First position | 78 | 1,734 | 1,551 |
| Last position | 16 | 1,176 | 931 |
| First 128 | 9,984 | 194,511 | 169,690 |
| Last 128 | 9,364 | 188,929 | 163,488 |
| 128 equally spaced | 9,984 | 194,131 | 169,310 |
| Final ten only | 160 | 10,419 | 7,870 |

The remaining cases covered both leaf ranges and neighboring groups, the final 127 positions, the first 129, and three random 128-element samples drawn sequentially with Python’s `random.Random(20261228)`. Every scored fixture emitted 82,560 bytes. The first 128 attained both stated cycle bounds. The non-batch fixtures exercise the general writer outside the scored cardinality. Synthetic inputs test execution agreement only. The full benchmark verifier must check the machine certificate and all security obligations before the point can be considered accepted.

## Reproducing the comparison with the accepted source

The parent under `submission-commit-golf-96-32-pareto` at `7d98230110360d2b02ee91ad7355fd2f023c4f96` has verified total 808,206,530. At the same 82,560-byte proof length the new total is 808,181,709, saving 24,821 cycles. The common differential suite covered 26 cases and 188,696 candidate oracle requests. The `consecutive` fixture reached both proposed bounds, with proof SHA-256 `b3984e2f7034682c0db8344c30e7c06de3bb6d587d17d7ef3b165a3976fa095e`.

Use the following commands at the root of a clean benchmark checkout after installing the proposed directory. The file check compares the exact source and target images, including the unmodified commitment and checker. The separate official workflow checks the machine semantics, security obligations and worst-case bounds for the stated program. Use a non-root Linux user with user systemd 257 or newer and Landlock ABI 3 or newer. Keep the checkout outside /tmp and /var/tmp.

```sh
git fetch --no-tags --depth=1 origin 7d98230110360d2b02ee91ad7355fd2f023c4f96
python3 - <<'PY'
from pathlib import Path
import hashlib, json, subprocess
d = Path('submission-commit-golf-96-32-pareto')
f = d/'programs.json'
old = subprocess.check_output(['git','show','7d98230110360d2b02ee91ad7355fd2f023c4f96:'+str(f)])
new = f.read_bytes()
assert hashlib.sha256(old).hexdigest() == 'e5d979e57b750ea426e69d8b5a3ceed4e97d2f3bb665d1243e3a32583e0e4d75'
assert hashlib.sha256(new).hexdigest() == '8d6c2ab65517a377dbfae635b9b9c7b30d792baff18d45c01191beb734956a5d'
a, b = map(json.loads, (old, new))
for k in ['check','commit']:
    assert a['images'][k] == b['images'][k]
for k in ['layout','sizes','steps']:
    assert a[k] == b[k]
assert a['images']['opening']['data'] == b['images']['opening']['data']
c = json.loads((d/'claim.json').read_bytes())
assert c['commitCycles'] == 808012019
assert c['commitCycles']+c['openingCycles'] == 808181709
assert c['proofBytes'] == 82560
PY
python3 -B verifier/check_submission.py submission-commit-golf-96-32-pareto
yukon setup --track commit-golf-96-32-pareto
yukon run --track commit-golf-96-32-pareto
```
