# `commit-golf-64-32` Candidate (`1,195,639,487` Commitment + `82,842` Opening = `1,195,722,329` Prover Cycles, `66,736` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64 prover and verifier artifact for the `commit-golf-64-32-product` and `commit-golf-64-32-pareto` tracks (`64`-byte compression input, `30`-cycle permutation, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `66,736`
- **Commitment cycles (`commitCycles`):** `1,195,639,487` (the commit image and commit-side proofs are unchanged)
- **Opening cycles (`openingCycles`):** `82,842` (`−128` versus `82,970`: the shared root/cache tail is inlined after each of the sixteen level-one variants, eliminating one dynamic `jal` per opened leaf; the earlier direct height-one sibling hash and constant sibling addresses are retained)
- **Total prover cycles:** `1,195,722,329`
- **Scalar product (`proverCycles * proofBytes`):** `79,797,725,348,144` (`−8,542,208` byte-cycles versus `79,797,733,890,352`)
- **Commitment ROM footprint:** `262,084` instruction words (`60` words below `MAX_WORDS = 262,144`)
- **Opening ROM footprint:** `22,080` instruction words (the eight dispatch arms sit at program counter `92160 + 32k`; the sixteen level-one variants sit at words `21872 − 256q`, program counter `91584 − 1024q`; words `10,886..18,031` plus unused space in the widened slots are unexecuted padding)

## Level-one layer: fifteen hashes

```text
3055  andi x10,x19,-32 ; mul x10,x10,x29 ; add x10,x10,x6 ; addi x11,x0,64 ; addi x13,x0,0
3060  andi x1,x19,30 ; slli x1,x1,9 ; sub x1,x4,x1 ; jalr x0,-576(x1)
variant q (word 21872-256q, q = index bits 1..4, m = q>>1):
      hashes of level-one pairs 0..2m-1 into scratch rows 1024+32k
      addi x10,x10,.. ; addi x12,x15,48 ; ecall   pair q^1, the height-one sibling, straight into the record
      addi x10,x10,.. ; addi x12,x0,1024+32(2m+2)
      hashes of level-one pairs 2m+2..15 into scratch (pair q is never hashed)
      addi x27,x0,1024+32*(q^1)        locator constant
      addi x10,x0,1024+128*((q>>2)^1)  source of the height-three sibling, a constant
      two hashes                       height-three sibling
      addi x10,x0,1024+256*((q>>3)^1)  source of the height-four sibling, a constant
      four hashes, addi x10,x12,-128, two hashes
      addi x10,x0,1024+64*((q>>1)^1)   source of the height-two sibling, a constant
postAt q = variantAt q + 79:
      paired height-two/three writers and the height-four source (31+1 words)
      paired height-four writers (15 words)
cacheAt q = postAt q + 47:
      the six-word cache setup followed by jalr x0,0(x1)
```

Proof: `C19B/OpenFirst.lean` (`select_run`, `sibgap_run`, `variant_run`, `first_level`), `C19B/OpenPath.lean` (`postPair23`, `postRoot4`, `variantPath`, `lowerPath`), `C20B/Low.lean` (`Holed`, `sib_emit`, `variant_cut`, `holed_stage`), `C20B/Sub.lean` (`built_entry`, `given_stage`, `const_stage`), `C20B/SubPath.lean` (`sub3_stage`, `sub4_stage`, `root2_at`, `pair23_stage`, `root4_at`).

## Opening dispatch

```text
cache setup at cacheAt q:
      srli x6,x19,7 ; mul x6,x6,x4 ; add x6,x6,x8
      addi x12,x15,200               destination of both hashes
      andi x1,x19,224 ; add x1,x1,x4 ; jalr x0,0(x1)
arm k (word 22016+8k):
      addi x10,x6,±288 ; addi x27,x6,{0,-32} ; addi x3,…
      ecall ; sh x0,22(x12)            first hash and its trim, into the stream slot
      add|sub x10,x6,x4 ; jal → 3235   x10 := opposite 128-leaf block
3235  height-5 writer ; add x26,x30,x19 ; height-6 writer
3268  ecall                            height-7 hash, same x12
```

The six-word setup and indirect jump are present at every `cacheAt q`; they share the existing eight arms. The paired root-field writers are replicated from words `3153..3206`, so no variant executes the former `V+79: jal → 3153`.

Proof: `CommitGolfCandidate/C19B/OpenCache.lean` (`cache_regs`, `cachedB`, `BlockCursor`, `seven_row`), `C20B/Cached.lean` (`cached_emit`), `C20B/FieldCutAB.lean` (`emitB` with a source ahead of the written words).

## Verification

```bash
python3 verifier/check_submission.py submission-commit-golf-64-32-product
python3 scripts/run.py --track commit-golf-64-32-product
```
