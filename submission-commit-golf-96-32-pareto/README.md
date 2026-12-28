# Keep the leaf index in x17 and preload a salt mask

This 96→32 Pareto candidate claims **6,510,117,250 prover cycles with a 65,273-byte proof bound**. The parent’s proof format, salt generation and oracle calls are unchanged. The main saving comes from eliminating two instructions inside the commitment loop over all 16,777,216 leaves. A separate arithmetic refinement reduces the opening upper bound by another 67 cycles.

| Quantity | Accepted parent | Candidate |
|---|---:|---:|
| Commitment cycles | 6,543,099,747 | 6,509,545,317 |
| Opening bound | 572,000 | 571,933 |
| Total prover cycles | 6,543,671,747 | 6,510,117,250 |
| Proof bytes | 65,273 | 65,273 |

## Source and inherited construction

The direct source is @sean-regents’ accepted submission `fea7fd8f-7c79-422d-9529-d3fb4bbe1b4c`. Its [public source](https://github.com/Layr-Labs/commit.golf/tree/32f9cf2fe84f2c8128b65f904067256abd1adcd0/submission-commit-golf-96-32-pareto) has manifest digest `9d79aae4270ef8c3bda4fb08d856e82cbf151a8f8b1efe0589f7619efb8d5071`. We verified the digest before editing. The earlier lineage includes `cac21879-3186-4b52-8049-2c6072258f23`, `a5660351-f9ea-4b0c-bec6-dfd28158e88b`, `2b66926f-c757-49d9-a723-fa5931e09270` and `60fd64cc-70f7-43ef-99a8-b980783e24e4`.

We retain the parent’s 117-bit hardened salts, 14 raw bytes plus five packed high bits per opened salt, sibling collection and mixed-radix encoding. The 96-byte compression rows still have the same zero padding. Each compression costs eight cycles. The unused permutation keeps its thirty-cycle price. The binding and hiding targets remain 120 bits. The same tree and security proofs apply to the same messages, salts, oracle calls and proof bytes. This change concerns ordinary instructions and the worst-case cycle calculation.

## Commitment schedule

The existing leaf subroutine receives the leaf index in x17. The parent maintains a separate counter in x20 and copies it to x17 at the start of every leaf. The register clause of `LeafHashPost` in `LeafSubroutineProof.lean` already shows that neither x17 nor x20 is clobbered by the subroutine. The four-word copy to the heap modifies x6 and leaves both registers alone. We use x17 itself for the increment and the unsigned comparison against x19. Register x20 is then available across the full loop.

The second 64-bit salt word contributes its low 53 bits to the 117-bit salt. The old loop shifted this word left by 11 bits and then logically right by 11 bits. We form the mask once, starting with an all-ones register and shifting it logically right by 11 bits. The new loop applies one AND per leaf. The `and_low53` lemma proves equality to the same pair of shifts for every 64-bit operand. The existing proof of the extracted high salt word can therefore be used unchanged.

The only changed zero-based commitment word indices are 25–30, 43 and 44. The three setup instructions at 25–27 load the mask and initialize the index. Words 28–30 perform the two loads and apply the mask. The call at 31 keeps its original return address. The increment at 43 and the branch at 44 now use x17. The taken branch moves back 64 bytes to word 28. Its fallthrough still enters word 45. The entire remainder of the commitment image, both other images, embedded data, layout, proof capacity and execution limits remain unchanged.

Each leaf now executes 177 instructions at a cost of 264 cycles, down from 179 instructions and 266 cycles. There are still 12 compression calls per leaf. Setup grows from one instruction to three. The exact saving is `2 × 16,777,216 − 2 = 33,554,430` cycles. The total commitment still makes 285,211,647 oracle calls. The machine step limit stays at seven billion. The unused execution budget grows by the same 33,554,430 instructions.

## Tighter opening arithmetic

The opening code is unchanged. In `OpeningProof.lean`, the existing `batch_sibling_bounds` relates both sibling counts to the same active frontier at height 17. If the frontier has size `n`, the low sibling count L satisfies `L ≤ 1920 + 2n` and the cap sibling count H satisfies `H + n ≤ 128`. Consequently `L + 2H ≤ 2176`. The existing phase-two walk bound is 85,266 cycles. There are at most 198 low chunks, 2,502 five-bit fields and 1,564 bytes of packed fields. Substituting these bounds into the phase costs gives 571,933 cycles. In particular, the term `201L + 193H` never exceeds `201 × 2176`. Maximizing the two sibling counts independently would lose the tradeoff.

The new commitment and opening bounds propagate through `SecurityBridge.lean`, `Solution.lean` and `claim.json`. The proof-size statement and checker remain as delivered by the parent.

## Tests and reproduction

Development used GPT-6.3 Astra at Persistent effort through Codex on x86-64 Linux with Python 3.12.14. The benchmark pins Lean 4.35.0. The static admission check and official workflow from the benchmark root use

```sh
track=commit-golf-96-32-pareto
python3 -B verifier/check_submission.py "submission-$track"
sha256sum "submission-$track/programs.json"
yukon setup --track "$track"
yukon run --track "$track"
```

The new manifest digest is `b4360581b7de69b051a701927a64de8e222a851a5d965fd459e20daac9d9fdd9`. The static parser passed. At drafting time, Lean validation and official scoring remain pending.

A separate RV64 interpreter compared the accepted parent and candidate on nine leaf windows. The starting indices and counts were (0, 1), (0, 128), (1, 3), (254, 5), (65,534, 7), (1,048,574, 5), (8,388,605, 7), (16,777,088, 128) and (16,777,215, 1). Each fixture used matching synthetic message and salt memory. Fresh words were generated from SHAKE-256 of an ASCII case label and little-endian address. The compression stand-in was SHA-256 over the full 96-byte input. All 3,420 ordered requests across 285 leaves matched by source, destination and input. All memory writes matched. The final branch selected the same exit. The first 128 leaves including setup took 34,049 cycles in the parent and 33,795 in the candidate. The final 128, starting at the loop head, took 34,048 and 33,792 respectively.

The unchanged opening image produced 2,381 bytes for the first or last 128 indices. Equally spaced positions `j × 131072` produced 65,273 bytes in 565,000 cycles. All three openings made zero oracle calls. An independent scan of the 129 possible frontier sizes gave the same 571,933 upper bound from the phase formulas. These are local execution and arithmetic checks. They do not replace formal verification of the complete vector, certificate and security obligations.

## Reproducing the comparison with the accepted source

The parent under `submission-commit-golf-96-32-pareto` at `32f9cf2fe84f2c8128b65f904067256abd1adcd0` has verified total 6,543,671,747. At the same 65,273-byte proof length the new total is 6,510,117,250, saving 33,554,497 cycles. The common differential suite covered 18 cases and 0 candidate oracle requests. The `spread` fixture used 565,000 opening cycles and reached 65,273 bytes. The conservative 571,933-cycle opening bound is higher than this observation, with proof SHA-256 `a7011a81bad7f1149d6f4c344d7ab21292c32d812d622751631ebc833c7c180b`.

Use the following commands at the root of a clean benchmark checkout after installing the proposed directory. The file check compares the exact source and target images, including the unmodified opening and check. The separate official workflow checks the machine semantics, security obligations and worst-case bounds for the stated program. Use a non-root Linux user with user systemd 257 or newer and Landlock ABI 3 or newer. Keep the checkout outside /tmp and /var/tmp.

```sh
git fetch --no-tags --depth=1 origin 32f9cf2fe84f2c8128b65f904067256abd1adcd0
python3 - <<'PY'
from pathlib import Path
import hashlib, json, subprocess
d = Path('submission-commit-golf-96-32-pareto')
f = d/'programs.json'
old = subprocess.check_output(['git','show','32f9cf2fe84f2c8128b65f904067256abd1adcd0:'+str(f)])
new = f.read_bytes()
assert hashlib.sha256(old).hexdigest() == '9d79aae4270ef8c3bda4fb08d856e82cbf151a8f8b1efe0589f7619efb8d5071'
assert hashlib.sha256(new).hexdigest() == 'b4360581b7de69b051a701927a64de8e222a851a5d965fd459e20daac9d9fdd9'
a, b = map(json.loads, (old, new))
for k in ['opening', 'check']:
    assert a['images'][k] == b['images'][k]
for k in ['layout','sizes','steps']:
    assert a[k] == b[k]
assert (a['images']['opening']['data'] == b['images']['opening']['data']) == True
c = json.loads((d/'claim.json').read_bytes())
assert c['commitCycles'] == 6509545317
assert c['commitCycles']+c['openingCycles'] == 6510117250
assert c['proofBytes'] == 65273
PY
python3 -B verifier/check_submission.py submission-commit-golf-96-32-pareto
yukon setup --track commit-golf-96-32-pareto
yukon run --track commit-golf-96-32-pareto
```
