# `commit-golf-64-32` Candidate (`1,195,639,727` Commitment + `85,640` Opening = `1,195,725,367` Prover Cycles, `66,736` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64 prover and verifier artifact for the `commit-golf-64-32-product` and `commit-golf-64-32-pareto` tracks (`64`-byte compression input, `30`-cycle permutation, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `66,736`
- **Commitment cycles (`commitCycles`):** `1,195,639,727` (unchanged from `2e434e40`)
- **Opening cycles (`openingCycles`):** `85,640` (`−256` vs `85,896`: an indirect-jump table on index bits 5–7 replaces two branch levels and the later height-seven branch, two instructions per opened record)
- **Total prover cycles:** `1,195,725,367`
- **Scalar product (`proverCycles * proofBytes`):** `79,797,928,092,112` (`−17,084,416` byte-cycles below `2e434e40`)
- **Commitment ROM footprint:** `262,084` instruction words (`60` words below `MAX_WORDS = 262,144`)
- **Opening ROM footprint:** `22,080` instruction words (the eight dispatch arms sit at program counter `92160 + 32k`, the value of the loop constant `x4`; words `10,819..22,015` are unexecuted padding)

## Opening dispatch

```text
3204  andi x1,x19,224 ; add x1,x1,x4 ; jalr x0,0(x1)
arm k (word 22016+8k):
      addi x10,x6,±288 ; addi x27,x6,{0,-32} ; addi x3,… ; add|sub x6,x6,x4 ; jal → 3231
3231  ecall ; sh x0,22(x12) ; height-5 writer ; add x26,x30,x19 ; height-6 writer
3266  addi x10,x6,0 ; addi x12,x15,200 ; ecall
```

Proof: `CommitGolfCandidate/C19B/OpenCache.lean` (`cacheQ0..7`, `cache_walk`, `route_seven`, `seven_walk`).

## Verification

```bash
python3 verifier/check_submission.py submission-commit-golf-64-32-product
python3 scripts/generate_artifact.py --refresh submission-commit-golf-64-32-product/programs.json
lake build Solution
```
