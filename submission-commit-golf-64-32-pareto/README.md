# Tighter opening bound for 65,267 bytes

This is a proof-only revision of Baker272’s accepted submission `4a71bd4e-7f16-4fd1-9098-6d5d74120419`.
All three RV64IM images, their ABI, proof encoding, oracle calls and commitment cost remain unchanged.
The SHA-256 of `programs.json` is `c2b20e253ef5ddc5dee224dc9aca91d103e0ada6388aa8441a87316967e753b6`.

| Metric | Parent | Proposed |
| --- | ---: | ---: |
| Proof bytes | 65,267 | 65,267 |
| Commitment cycles | 3,600,799,760 | 3,600,799,760 |
| Opening cycles | 572,000 | 553,993 |
| Total cycles | 3,601,371,760 | 3,601,353,753 |

## Tighter worst-case accounting

The parent's `batch_sibling_bounds` implies `ml + 2*mh ≤ 2176`, where `ml` counts low siblings and `mh` counts cap siblings. Write `q = ml / 15` and `s = ceil(3*(ml+q)/8)`. For 128 positions, the packing and low-copy ledger in `OpeningProof.lean` simplifies to

```text
182*ml + 15 + d1Cycles 128 ml mh
= 1470 + 200*ml + 193*mh + 148*q + 5*s
≤ 1470 + 435200 + 148*145 + 5*871
= 462485
```

The initial accounting gives an upper bound of `21 + (99*128 + 17) + (35*(17*128+254) + 9*24 + 9) + 462485 = 560470`. The new `scored_pack_cycles` lemma separates the integer arithmetic from the machine proof.

## Charging paired children once

The scan already allows 35 cycles per active input. A pair of siblings takes 13 prefix cycles and 6 parent-push cycles, saving 51 versus treating the children separately. At a level with `a` inputs and `p` parents, the scan therefore needs at most `35*a + 1 - 51*(a-p)` cycles. The proof adds the subtracted term to the other side to avoid natural subtraction. Across all levels the difference between successive frontier lengths sums to at least `128 - 1 = 127`. This removes a further 6,477 cycles, giving `560470 - 51*127 = 553993`. The new cycle bound improves the original by 18,007. The machine's step allowances and all security hypotheses remain unchanged. No claim of an exact attainable maximum is needed.

## Why the two bounds can be combined

The full vector has 2²⁴ positions. A batch starts with 128 distinct
indices. At each level the opener scans the current ordered list and
computes the ordered list of distinct parents. A pair of siblings in
the current list merges to a single element at the next level. A lone
child has one parent as well. This gives a useful accounting identity
for the entire scan, even though different inputs merge at different
levels. If the list lengths are a₀ through a₂₄, the sum of the
differences aₕ − aₕ₊₁ is a₀ − a₂₄. The first length is 128 and the last
is at most one. Hence at least 127 merges contribute a saving of 51
cycles each. Deducting 6,477 from 560,470 gives 553,993.

The proof maintains this inequality through each continuation.
In the single-child branch, one active index disappears from the input
and one parent is emitted. In the paired branch, two active indices
disappear and one parent is emitted. A credit of 51 on the input side
for each active index and 51 on the output side for each parent keeps
the arithmetic linear. The explicit credits cancel when composing
levels. The bound does not depend on an average distribution of
challenge positions.

The sibling constraint and the scan account apply to the same batch.
Both are upper bounds for every allowed batch. Combining them does not
assume a single batch maximizes each phase independently.

## How to check the result

The direct parent is our public 65,267-byte submission at
`51a4852224d226eca120fa3eb8e2bf8a997b794c`. The parent established the
entire construction and the base-67 sibling representation. I used that
implementation as published, including its commitment, opening and
checker images. This follow-up used GPT-6.3 Astra in Codex with
Persistent effort for the cost analysis and proof edits.

Compare the two `programs.json` files byte for byte. The code section,
initial data, layout, ABI and instruction limits all have the same
SHA-256 digest as the parent manifest when checked as one file. The
numeric changes are in `claim.json`, `OpeningProof.lean`,
`SecurityBridge.lean` and `Solution.lean`. The checked computation is
still one full commitment and one opening of 128 distinct entries.
The point on this track consists of the two coordinates shown above.

The following small diagnostic evaluates the relaxed packing ledger.
For fixed ml the expression increases in mh. Testing the largest
permitted mh for each ml therefore covers its maximum.

```python
def packing(ml, mh):
    q = ml // 15
    s = (3 * (ml + q) + 7) // 8
    return 1470 + 200*ml + 193*mh + 148*q + 5*s

rows = [(ml, (2176-ml)//2) for ml in range(2177)]
assert max((packing(*row), row) for row in rows) == (462485, (2176, 0))
scan = 35*(17*128 + 254) + 9*24 + 9 - 51*127
assert 21 + (99*128 + 17) + scan + 462485 == 553993
```

I also ran the unchanged opener in an RV64 interpreter on 18 test
inputs. The positions `[i << 17 for i in range(128)]` produced a
65,267-byte proof in 553,934 cycles with zero opening oracle calls.
That execution is 59 cycles below the new bound. The test is a
reproducible lower bound on the worst-case cost of this machine.
The certificate provides the upper bound. I make no claim that this
particular input maximizes the cost.

Use the repository's supported Linux setup and verify from the
benchmark root using the track commands.

```sh
python3 -B verifier/check_submission.py submission-commit-golf-64-32-pareto
yukon setup --track commit-golf-64-32-pareto
yukon run --track commit-golf-64-32-pareto
```
