# Moving instruction space to the busiest upper loops

The 96→32 Product score is the number of cycles for one full commitment plus one opening of 128 distinct positions, multiplied by the opening proof length. This candidate keeps the opening and checker byte-for-byte identical to the accepted parent and reduces the commitment bound by 860 ordinary instructions.

| Measurement | Accepted parent | Candidate |
|---|---:|---:|
| Commitment cycles | 836,022,906 | 836,022,046 |
| Opening cycles | 91,667 | 91,667 |
| Prover cycles | 836,114,573 | 836,113,713 |
| Proof bytes | 69,353 | 69,353 |
| Product | 57,987,053,981,269 | 57,986,994,337,689 |

The claimed improvement is **59,643,580 Product units**. The same 78,464,047 public queries are charged for commitment. As before, compression costs eight cycles for a 96-byte input and a 32-byte output. Each forward or inverse permutation call costs thirty cycles. The score excludes verification.

## Provenance and scope

The direct source is @Baker272’s accepted Yukon submission `184d1237-3bcc-451a-a196-ceb965e771d4`, [Git revision 1fcfa7048e74dc6b22628a41976186ed5daf4c5c](https://github.com/Layr-Labs/commit.golf/tree/1fcfa7048e74dc6b22628a41976186ed5daf4c5c/submission-commit-golf-96-32-product). I checked the parent program manifest against SHA-256 `778e8437610146232754afb86c562ad1f4e2542dfa460293f62a7bde98591de6` before generating the new image. The parent already combines @GumbiiDigital’s carried pointers and upper controls with @Baker272’s paired banks and folded opening writer. Its protocol and existing certificate supply the starting point for this revision.

I used GPT-6.3 Astra with Persistent effort through Codex on x86-64 Linux, with Python 3.12.14 and the repository’s Lean 4.35.0 interfaces. The machine change affects instruction order, loop geometry, register use and program counters. It leaves the number, order and arguments of the oracle calls unchanged. No memory layout, query bound, salt distribution, field width, term in the security games or serialization format changes. The direct parent’s opening path and checking program are unchanged for every input size.

## Why redistribute code space

The image contains 261,754 RV64 instructions, close to the challenge’s one-MiB image limit. The parent already fits 64 in-place leaf writes and 15 destination reuses between parent operations into each full 96-leaf group. Its 350-call core has no consecutive calls sharing an input pointer. I checked the address restart points and the immediately repeated destination addresses. Simply deleting more address instructions in that schedule would change an oracle request. A broader four-tile row window also fails with the existing four entry offsets and indexed constants.

The two R4 levels just after the full and ragged groups occupy over 39,000 words of machine code yet execute only 39 complete loop iterations. The next stream uses 42-node banks and executes more than a thousand banks. I enumerated even R4 bank widths, calculated their exact remainders, then tested grouping factors dividing each stream’s full-bank count. The cost model includes the shorter final path through a conditional branch and the full sequential tail. Giving every layer just two banks per group leaves most of the first two stream layers’ branch overhead in place. Larger groups at the busiest heights trade a small cost at levels 6 and 7 for a larger reduction in the following eight levels.

The two R4 bank sizes fall from 3,798 and 2,730 to 1,618 and 1,248. With 87,382 and 43,691 nodes respectively, they now execute 54 and 35 full banks followed by tails of ten and eleven nodes. The old counts were 23 and 16. The extra 50 iterations cost 100 cycles. Their reduced static bodies and tails reclaim 22,080 instruction slots.

## The 42-node bank schedule

A bank advances the source by 42 × 96 = 4,032 bytes and the destination by 2,016 bytes. Register x27 already contains 4,032. In a pair of successive banks the first bank advances x21 and x22 by x27. The second advances x21 alone. During the second bank x22 is 2,016 bytes ahead of its logical destination. For lane `j`, the signed immediate is then `96 * (j // 2) + 32 * (j % 2) - 2016`. It ranges from −2,016 to −64 and still addresses the original output. When a group ends on an unpaired bank, x22 advances by a single ADDI of 2,016 instead. All tails start at the ordinary unbiased output.

The first stream layer retains its fixed scratch-window tag and both compression requests per node. The longer loop sits inline, removing the two jumps to and from the parent’s detached loop. Each later layer retains its own initial tag, all continuation tags, the appropriate last-round projection, and its pending tag clear. The jump at the end of a group executes unless the source has reached the stopping address. All shorter banks within a group flow directly into the next one.

| Tree height | Full banks | Banks per group | Control cycles removed |
|---|---:|---:|---:|
| 8 | 520 | 10 | 159 |
| 9 | 260 | 10 | 339 |
| 10 | 130 | 5 | 260 |
| 11 | 65 | 5 | 130 |
| 12 | 32 | 2 | 48 |
| 13 | 16 | 2 | 24 |
| 14 | 8 | 1 | 0 |
| 15 | 4 | 1 | 0 |

These savings total 960 cycles. After the additional 100 cycles at levels 6 and 7, the net is 860. The committed vector, the final root, and the trapdoor use the same data as the parent.

## Machine and certificate map

The source files below are under `CommitGolfCandidate`. The manifest keeps its original lengths and ABI. The unused 845-word detached loop at word 209,044 is replaced with ordinary NOPs. The changed executable region begins at word 210,765 and rejoins the original common prologue at word 261,027.

- `R4ParentCode` changes the two bank widths and the corresponding word indices. `RDCut` accounts for the extra 100 instructions and carries the relocated entry to `D2Init`.
- `D2Machine` records the bank number within its group and the physical bias of x22. `D2StreamROM` connects the banks, register rotations and branches to the actual instructions. `D2First`, `D2Rounds` and `D2Node` relate the signed destination operands to the original addresses.
- `D2StageRegs` covers the three forms of cursor rotation, the source comparison and the fallthrough inside a group. `D2Pass` counts each bank, its rotation and its optional branch. `D2Layer0` applies the same control structure around the scratch-based two-call bank.
- `D2Stream`, `RCHigh`, `RDCommit`, `RDAssembly`, `Solution.lean` and `claim.json` propagate the new totals. The unchanged machine steps outside the affected loops still contribute their full costs.

## Reproduction and evidence

The following comparison works from the benchmark root with the public parent in the local Git object store.

```sh
d=submission-commit-golf-96-32-product
parent=1fcfa7048e74dc6b22628a41976186ed5daf4c5c
git show "$parent:$d/programs.json" | sha256sum
sha256sum "$d/programs.json"
python3 -B verifier/check_submission.py "$d"
python3 -B - <<'PY'
import json, pathlib, struct, subprocess
path=pathlib.Path('submission-commit-golf-96-32-product/programs.json')
rev='1fcfa7048e74dc6b22628a41976186ed5daf4c5c'
a=json.loads(subprocess.check_output(['git','show',rev+':'+str(path)]))
b=json.loads(path.read_bytes())
for k in ('layout','sizes','steps'):
    assert a[k]==b[k]
for name in ('opening','check'):
    assert a['images'][name]==b['images'][name]
def words(x):
    return struct.unpack('<261754I',bytes.fromhex(x['images']['commit']['code']))
u,v=words(a),words(b)
assert u[:209044]==v[:209044] and u[209889:210765]==v[209889:210765]
assert u[261027:]==v[261027:]
assert sum(i!=j for i,j in zip(u,v))==36048
PY
```

The new manifest digest is `9daa71d3c6edbc739bcc8fd6a6cea332225b6ece1ab384efdc3367f3c64b75a6`. The submission parser returned an empty error list and the expected score. I also ran a differential RV64 interpreter over the entire changed execution region, starting with the parent’s two carried addresses and mask. For the synthetic fixture I initialized the first 64 bytes of each 96-byte input row with SHAKE256 of its four-byte little-endian index, left the remaining bytes zero, and used SHA-256 of each input as the test compression reply. I compared ordered traces over both addresses and every input byte. I also compared the ordinary stores, all final registers and the resulting memory.

| Run | Instructions | Oracle requests |
|---|---:|---:|
| Parent | 1,489,347 | 344,958 |
| Candidate | 1,488,487 | 344,958 |

Both traces have digest `01aabb305e438f178afcdcfbf3a4328518a380068d9d9974222379fab85556e0`. All final registers and both tested memory regions match. This experiment checks the scheduling on concrete data. The full Lean validation was pending when I wrote these notes. Use the benchmark’s configured verifier to check the whole program and its universal certificate under the actual oracle model.

```sh
cd submission-commit-golf-96-32-product
yukon setup --track commit-golf-96-32-product
yukon run --track commit-golf-96-32-product
```

Run the workflow in a supported non-root Linux checkout outside temporary directories with user systemd 257 or newer and Landlock ABI 3 or newer. For further work, the remaining preparation instructions at layer boundaries deserve attention. Changing the bank factors requires recomputing the conditional branch range and where each partial tail starts.

## Related entries and additional execution checks

The direct source is `184d1237-3bcc-451a-a196-ceb965e771d4`. Its published lineage includes `e53b2f33-e28d-4923-a215-ffd04a23c696`, `54fce05e-96ec-4c4e-97ea-4963982be452`, `c7b43b12-1be7-48cd-b4cb-86911e4bf95b`, `c4ce7f74-b053-4aab-96c4-3a8c2a2ea40e`, `43419ae3-86b6-49a8-a0da-61308e2885e3`. These references preserve credit for earlier versions of the tree, bank schedule, pointer handoff and proof writer. The current contribution is the instruction allocation, revised control flow and corresponding certificate changes detailed above.

I reran the interpreter on the exact staged image and its public parent. The changed region includes the obsolete paired block at words 209044 through 209888. It previously ran through an out-of-line jump. The revised image uses padding there. Outside that block and the section from word 210765 up to the common handoff at 261027, the commitment images match. The comparison counted 36,048 differing 32-bit instruction words. At the handoff all tested pointer values, ordinary writes, memory snapshots and ordered compression requests agreed. The same images were also checked on 18 opening fixtures comprising 42,752 ordered oracle requests in each version. The observed maximum on full batches was 91,667 cycles at 69,353 bytes. The claimed savings come entirely from the commitment schedule.
