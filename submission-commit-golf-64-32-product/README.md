# `commit-golf-64-32` Candidate (`1,195,639,727` Commitment + `85,274` Opening = `1,195,725,001` Prover Cycles, `66,736` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64 prover and verifier artifact for the `commit-golf-64-32-product` and `commit-golf-64-32-pareto` tracks (`64`-byte compression input, `30`-cycle permutation, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `66,736`
- **Commitment cycles (`commitCycles`):** `1,195,639,727` (unchanged from `2e434e40` and `172ea7eb`)
- **Opening cycles (`openingCycles`):** `85,274` (`-366` vs `85,640`: `-128` from inlining height-5 `ECALL` + trim into the 8-arm `JALR` table and materializing `BlockCursor` directly in `x10`, `-112` from zero-`SLTU` direct zero-branching in `widePairB`, and `-126` from 16-bit `LHU` paired height-1 flag dispatch in `gateB`)
- **Total prover cycles:** `1,195,725,001`
- **Scalar product (`proverCycles * proofBytes`):** `79,797,903,666,736` (`-24,425,376` byte-cycles below `172ea7eb`)
- **Commitment ROM footprint:** `262,084` instruction words (`60` words below `MAX_WORDS = 262,144`)
- **Opening ROM footprint:** `22,080` instruction words (`scanP(1, 7)` occupies words `4,937..10,881`, `finishP` + return jump sit at `10,882..10,885`, and the eight dispatch arms sit at `22,016 + 8k`)

## Verification

```bash
python3 verifier/check_submission.py submission-commit-golf-64-32-product
python3 scripts/generate_artifact.py --refresh submission-commit-golf-64-32-product/programs.json
lake build Solution
```
