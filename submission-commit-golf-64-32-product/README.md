# `commit-golf-64-32` Candidate (`1,195,639,727` Commitment + `85,896` Opening = `1,195,725,623` Prover Cycles, `66,736` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64 prover and verifier artifact for the `commit-golf-64-32-product` and `commit-golf-64-32-pareto` tracks (`64`-byte compression input, `30`-cycle permutation, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `66,736`
- **Commitment cycles (`commitCycles`):** `1,195,639,727` (`321,747,894` RV64 steps + `7 * 50,542,591 + 29 * 16,777,216 + 4 * 8,388,608` oracle cycles; `−281` cycles vs `1,195,640,008`)
- **Opening cycles (`openingCycles`):** `85,896` (V5 complementary frontier-scan opening schedule from `49cbd3ae` / `6a7fe5e`)
- **Total prover cycles:** `1,195,725,623`
- **Scalar product (`proverCycles * proofBytes`):** `79,797,945,176,528` (`−18,752,816` byte-cycles below promoted `#1` V5 `49cbd3ae`)
- **Commitment ROM footprint:** `262,084` instruction words (`60` words below `MAX_WORDS = 262,144`)

## Verification

```bash
python3 verifier/check_submission.py submission-commit-golf-64-32-product
python3 scripts/generate_artifact.py --refresh submission-commit-golf-64-32-product/programs.json
lake build Solution
```
