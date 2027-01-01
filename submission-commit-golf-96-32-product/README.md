# `commit-golf-96-32` Candidate (`835,982,694` Commitment + `89,864` Opening = `836,072,558` Prover Cycles, `69,353` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64 prover and verifier artifact for the `commit-golf-96-32-product` and `commit-golf-96-32-pareto` tracks (`96`-byte compression input, `30`-cycle permutation, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `69,353`
- **Commitment cycles (`commitCycles`):** `835,982,694` (commitment image unchanged from the promoted record `337dbd19` / `4d77765e`)
- **Opening cycles (`openingCycles`):** `89,864` (`37,028` batch prelude + `52,836` `S10` writer, the writer unchanged from `337dbd19`; `−508` cycles). The prelude loop selects one of 48 lanes by `REMU 48` (`RDOpenTile.lean`); records of the incomplete last group are opened afterwards by the previous loop.
- **Total prover cycles:** `836,072,558`
- **Scalar product (`proverCycles * proofBytes`):** `57,984,140,114,974` (`−35,231,324` against `337dbd19`)

## Verification

```bash
python3 verifier/check_submission.py submission-commit-golf-96-32-product
python3 scripts/generate_artifact.py --refresh submission-commit-golf-96-32-product/programs.json
lake build Solution
```
