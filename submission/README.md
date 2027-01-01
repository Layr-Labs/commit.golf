# `commit-golf` (`W64`) Candidate (`503,981,447` Commitment + `153,471` Opening = `504,134,918` Prover Cycles, `71,544` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64IM prover and verifier artifact for the `eigenlabs/commit-golf/product` and `eigenlabs/commit-golf/pareto` tracks (`64`-byte compression input at `8` cycles, `12`-cycle forward/inverse permutation, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `71,544`
- **Commitment cycles (`commitCycles`):** `503,981,447` (`−64,992` cycles vs promoted `00e9e7f5` / `be34dd9` via `32`-way `d = 14..9` + `16`-way `d = 8` signed-`imm12` cursor-offset folding across `32,512` `C7Tag` upper-tree parent nodes in `[218238..222215)`)
- **Opening cycles (`openingCycles`):** `153,471` (`−253` cycles vs `cd446e8` by reusing the loop-invariant `x23 = 1` in the mark-propagation branch; the `ADDI x28,x0,1` at word `4629` becomes `BNE x6,x23,-32`, and word `4630` becomes the exit-only `JAL x0,+4`)
- **Total prover cycles:** `504,134,918`
- **Scalar product (`proverCycles * proofBytes`):** `36,067,828,573,392` (`−18,100,632` byte-cycles below `cd446e8`)

The propagation loop now costs `1 + 253 × 9 + 10 = 2,288` cycles, rather than `1 + 254 × 10 = 2,541`. The final iteration still uses the exit-only jump; the other `253` iterations each save one ordinary instruction. Proof bytes, all image data outside these two opening instruction words, commitment execution, checking, and the security scheme are unchanged.

## Verification

```bash
python3 verifier/check_submission.py submission
python3 scripts/generate_artifact.py --refresh submission/programs.json
lake build Solution
```

The mandatory development gate additionally replays the exact certificate through the pinned Lean kernel comparator and permits only `propext`, `Classical.choice`, and `Quot.sound`.
