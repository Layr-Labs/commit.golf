# `commit-golf` (`W64`) Candidate (`503,981,447` Commitment + `152,965` Opening = `504,134,412` Prover Cycles, `71,544` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64IM prover and verifier artifact for the `eigenlabs/commit-golf/product` and `eigenlabs/commit-golf/pareto` tracks (`64`-byte compression input at `8` cycles, `12`-cycle forward/inverse permutation, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `71,544`
- **Commitment cycles (`commitCycles`):** `503,981,447` (`−64,992` cycles vs promoted `00e9e7f5` / `be34dd9` via `32`-way `d = 14..9` + `16`-way `d = 8` signed-`imm12` cursor-offset folding across `32,512` `C7Tag` upper-tree parent nodes in `[218238..222215)`)
- **Opening cycles (`openingCycles`):** `152,965` (`−759` vs `cd446e8`: the Wave 1 branch-constant reuse plus a `−506` pointer-carrying mark-propagation loop)
- **Total prover cycles:** `504,134,412`
- **Scalar product (`proverCycles * proofBytes`):** `36,067,792,372,128` (`−36,201,264` below Wave 1; `−54,301,896` below `cd446e8`)

## Wave 2 propagation-loop change

Opening words `4620..4630` now carry the two addresses directly. At entry to an iteration for internal node `i` (from `255` down to `2`), `x7 = mBase + 2*i`, `x30 = mBase + i`, and `x6 = mBase + 1` is the loop sentinel. The two child loads and parent store therefore need no fresh `SLLI` or `ADD` address computation. Two `ADDI` instructions advance the pointers for the next iteration and `BNE x30,x6,-24` loops until the sentinel is reached.

The exact cost is `4 + 254 × 7 = 1,782` cycles, replacing Wave 1's `1 + 253 × 9 + 10 = 2,288`: `−506` opening cycles. All eleven instruction words are replaced without moving any later PC. The machine-level Lean proof carries the new pointer invariants through all `254` iterations and establishes the same marks, memory, and post-loop register requirements. Proof bytes, commitment execution, checking, and the security scheme are unchanged.

## Verification

```bash
python3 verifier/check_submission.py submission
python3 scripts/generate_artifact.py --refresh submission/programs.json
lake build Solution
```

The mandatory development gate additionally replays the exact certificate through the pinned Lean kernel comparator and permits only `propext`, `Classical.choice`, and `Quot.sound`.
