# `commit-golf-96-32` Candidate (`835,982,694` Commitment + `90,372` Opening = `836,073,066` Prover Cycles, `69,353` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64 prover and verifier artifact for the `commit-golf-96-32-product` and `commit-golf-96-32-pareto` tracks (`96`-byte compression input, `30`-cycle permutation, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `69,353`
- **Commitment cycles (`commitCycles`):** `835,982,694` (inherited from promoted V4 `ea22dba2` / `40f7d3a`)
- **Opening cycles (`openingCycles`):** `90,372` (`37,536` batch prelude from `40f7d3a` + `52,836` `S10` signed-`LD` `x28` cap writer from `783175e8` / `4925a07`; `−3` cycles vs `ea22dba2`)
- **Total prover cycles:** `836,073,066`
- **Scalar product (`proverCycles * proofBytes`):** `57,984,175,346,298` (`−208,059` byte-cycles below promoted `#1` `ea22dba2`)

## Verification

```bash
python3 verifier/check_submission.py submission-commit-golf-96-32-product
python3 scripts/generate_artifact.py --refresh submission-commit-golf-96-32-product/programs.json
lake build Solution
```
