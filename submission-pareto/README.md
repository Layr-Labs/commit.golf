# `commit-golf` (`W64`) Candidate (`503,981,447` Commitment + `153,724` Opening = `504,135,171` Prover Cycles, `71,544` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64IM prover and verifier artifact for the `eigenlabs/commit-golf/product` and `eigenlabs/commit-golf/pareto` tracks (`64`-byte compression input at `8` cycles, `12`-cycle forward/inverse permutation, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `71,544`
- **Commitment cycles (`commitCycles`):** `503,981,447` (`−64,992` cycles vs promoted `#1` `00e9e7f5` / `be34dd9` via `32`-way `d = 14..9` + `16`-way `d = 8` signed-`imm12` cursor-offset folding across `32,512` `C7Tag` upper-tree parent nodes in `[218238..222215)`)
- **Opening cycles (`openingCycles`):** `153,724`
- **Total prover cycles:** `504,135,171`
- **Scalar product (`proverCycles * proofBytes`):** `36,067,846,674,024` (`−4,649,787,648` byte-cycles below promoted `#1` `00e9e7f5`)

## Verification

```bash
python3 verifier/check_submission.py submission-pareto
python3 scripts/generate_artifact.py --refresh submission-pareto/programs.json
lake build Solution
```
