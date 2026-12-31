# `commit-golf-64-32` Candidate (`1,195,639,487` Commitment + `84,250` Opening = `1,195,723,737` Prover Cycles, `66,736` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64 prover and verifier artifact for the `commit-golf-64-32-product` and `commit-golf-64-32-pareto` tracks (`64`-byte compression input, `30`-cycle permutation, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `66,736`
- **Commitment cycles (`commitCycles`):** `1,195,639,487` (the commit image and commit-side proofs of `6bf45d01`, unmodified: shared upper-tree loop bodies, `−240` vs `1,195,639,727`)
- **Opening cycles (`openingCycles`):** `84,250` (`−128` vs `84,378` of `bd2c6bb3` / `93501225`: each level-one variant also copies the height-one sibling and loads the height-three source address as a constant; `−640` before that: each record hashes 15 level-one pairs instead of 16)
- **Total prover cycles:** `1,195,723,737`
- **Scalar product (`proverCycles * proofBytes`):** `79,797,819,312,432` (`−8,542,208` byte-cycles below `bd2c6bb3`)
- **Commitment ROM footprint:** `262,084` instruction words (`60` words below `MAX_WORDS = 262,144`)
- **Opening ROM footprint:** `22,080` instruction words (the eight dispatch arms sit at program counter `92160 + 32k`, the value of the loop constant `x4`; the sixteen level-one variants sit at words `21952 − 64q`; words `10,886..20,991` are unexecuted padding)

## Level-one layer: fifteen hashes

```text
3055  andi x10,x19,-32 ; mul x10,x10,x29 ; add x10,x10,x6 ; addi x11,x0,64 ; addi x13,x0,0
3060  andi x1,x19,30 ; slli x1,x1,7 ; sub x1,x4,x1 ; jalr x0,-256(x1)
variant q (word 21952-64q, q = index bits 1..4):
      fifteen `ecall`s over the level-one pairs other than pair q
      addi x27,x0,1024+32*(q^1)        height-one sibling locator, a constant
      four ld/sd pairs                 copy of the height-one sibling to x15+48
      addi x10,x0,1024+128*((q>>2)^1)  source of the height-three sibling, a constant
      jal -> 3120                      first hash of the height-three sibling
```

Proof: `C19B/OpenFirst.lean` (`select_run`, `variant_run`, `first_level`), `C20B/Low.lean` (`Holed`, `variant_cut`, `holed_stage`), `C20B/Sub.lean` (`built_entry`).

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

Scan loops (`widePairB`, `gateB`): code and proofs of `54d9f462`, which carries the cuts of `8de989dc` (`C19B/OpenScanT.lean`, `C20B/DFST.lean`, `C19B/OpenLength.lean`).

Proof: `CommitGolfCandidate/C19B/OpenCache.lean` (`cache_regs`, `cachedB`, `BlockCursor`, `seven_row`), `C20B/Cached.lean` (`cached_emit`), `C20B/FieldCutAB.lean` (`emitB` with a source ahead of the written words).

## Verification

```bash
python3 verifier/check_submission.py submission-commit-golf-64-32-product
python3 scripts/generate_artifact.py --refresh submission-commit-golf-64-32-product/programs.json
lake build Solution
```
