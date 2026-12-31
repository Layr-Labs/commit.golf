# `commit-golf-64-32` Candidate (`1,195,639,727` Commitment + `85,146` Opening = `1,195,724,873` Prover Cycles, `66,736` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64 prover and verifier artifact for the `commit-golf-64-32-product` and `commit-golf-64-32-pareto` tracks (`64`-byte compression input, `30`-cycle permutation, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `66,736`
- **Commitment cycles (`commitCycles`):** `1,195,639,727` (unchanged from `8de989dc` / `cac822f0` / `2e434e40`)
- **Opening cycles (`openingCycles`):** `85,146` (`−128` vs `85,274` of `8de989dc`: the first cached hash of a record writes into the stream slot `x15+200` that the height-seven hash uses, so `x12` is set once per record instead of twice; `−238` vs `85,384` of `cac822f0`: the paired-flag scan loops of `8de989dc`)
- **Total prover cycles:** `1,195,724,873`
- **Scalar product (`proverCycles * proofBytes`):** `79,797,895,124,528` (`−8,542,208` byte-cycles below `8de989dc`)
- **Commitment ROM footprint:** `262,084` instruction words (`60` words below `MAX_WORDS = 262,144`)
- **Opening ROM footprint:** `22,080` instruction words (the eight dispatch arms sit at program counter `92160 + 32k`, the value of the loop constant `x4`; words `10,819..22,015` are unexecuted padding)

## Opening dispatch

```text
3200  srli x6,x19,7 ; mul x6,x6,x4 ; add x6,x6,x8
3203  addi x12,x15,200               destination of both hashes
3204  andi x1,x19,224 ; add x1,x1,x4 ; jalr x0,0(x1)
arm k (word 22016+8k):
      addi x10,x6,±288 ; addi x27,x6,{0,-32} ; addi x3,…
      ecall ; sh x0,22(x12)            first hash and its trim, into the stream slot
      add|sub x10,x6,x4 ; jal → 3235   x10 := opposite 128-leaf block
3235  height-5 writer ; add x26,x30,x19 ; height-6 writer
3268  ecall                            height-7 hash, same x12
```

Scan loops (`widePairB`, `gateB`): code and proofs of `8de989dc` (`C19B/OpenScanT.lean`, `C20B/DFST.lean`, `C19B/OpenLength.lean`).

Proof: `CommitGolfCandidate/C19B/OpenCache.lean` (`cache_regs`, `cachedB`, `BlockCursor`, `seven_row`), `C20B/Cached.lean` (`cached_emit`), `C20B/FieldCutAB.lean` (`emitB` with a source ahead of the written words).

## Verification

```bash
python3 verifier/check_submission.py submission-commit-golf-64-32-product
python3 scripts/generate_artifact.py --refresh submission-commit-golf-64-32-product/programs.json
lake build Solution
```
