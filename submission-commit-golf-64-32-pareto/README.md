# `commit-golf-64-32` Candidate (`1,195,639,487` Commitment + `81,945` Opening = `1,195,721,432` Prover Cycles, `66,736` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64 prover and verifier artifact for the `commit-golf-64-32-product` and `commit-golf-64-32-pareto` tracks (`64`-byte compression input, `30`-cycle permutation, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `66,736`
- **Commitment cycles (`commitCycles`):** `1,195,639,487` (the commit image and commit-side proofs of `6bf45d01`, unmodified: shared upper-tree loop bodies, `−240` vs `1,195,639,727`)
- **Opening cycles (`openingCycles`):** `81,945` (`−1` vs `81,946` of `90b60c8`, `−1,025` vs `82,970` of `f5d7fc03`, `−1,921` vs `83,866` of `341d7d98`, `−2,049` vs `83,994` of `9358f3d0`):
  1. **32-way `(q, p)` pointer-derived level-1 unrolling (`−6` cycles/record = `−768` cycles):** Eliminates `configureJ`'s `ANDI + MUL(4c) + ADD` row-base recomputation by dispatching 32 straight-line variants at 256-word pitch (`variantAt r = 21760 − 256r`, `r = i % 32 = 2q + p`), deriving the height-one sibling `q^1` (hashed straight into record slot `x15 + 48`) and all 14 remaining level-one pairs (`k ∉ {2m, 2m+1}`) directly via signed immediate offsets from `x27 = rowBase + 416q − 32p` in exact `46` words / `151` cycles with zero NOPs.
  2. **Dead `keyJ` / `padJ` elimination (`−1` cycle/record = `−128` cycles):** Removes the unused `x27` locator constant write (and padding NOP) at the end of every variant.
  3. **Per-variant tail-inlining of the 54-word shared suffix (`−1` cycle/record = `−128` cycles):** Inlines words `3153..3206` (`pair23` + `root4` + `root_emitA` + `cacheCode`) directly at `postAt r = variantAt r + 78` (`+78..+131` inside each 256-word slot), removing `JAL x0 -> 3153`.
  4. **Branch-free `×23` in the one-time length prefix (`−1` cycle):** Replaces `ADDI x3,x0,23` plus four-cycle `MUL x2,x2,x3` with four single-cycle instructions `SLLI x3,x2,1; ADD x3,x3,x2; SLLI x3,x3,3; SUB x2,x3,x2`. Thus `((2a+a)×8)−a = 23a` and the block costs `23` rather than `24` cycles. Old words `2978..2987` move into padding at `2976..2985`; word `10885` enters the new `2976` start and all code from `2990` onward stays at its original address.
- **Total prover cycles:** `1,195,721,432`
- **Scalar product (`proverCycles * proofBytes`):** `79,797,665,485,952` (`−66,736` below `90b60c8`, `−68,404,400` below `f5d7fc03`)
- **Commitment ROM footprint:** `262,084` instruction words (`60` words below `MAX_WORDS = 262,144`)
- **Opening ROM footprint:** `22,080` instruction words (8 cache arms at `22016 + 8k`; 32 variants at `21760 − 256r`, words `13,824..22,015`; words `10,886..13,823` are unexecuted padding)

## Level-one layer: 32 `(q, p)` pointer-derived variants + inlined suffix

```text
3055  addi x11,x0,64 ; addi x13,x0,0
3057  andi x1,x19,31 ; slli x1,x1,10 ; sub x1,x4,x1 ; jalr x0,-1024(x1)
variant r = 2q + p (word 21760-256r, m = q>>1, s = q^1):
      addi x10,x27,416*(s-q)+32*p ; addi x12,x15,48 ; ecall   height-1 sibling straight into record (+0..+2, 10c)
      14 remaining pairs k ∉ {2m, 2m+1} via startUpOff/rowsU/rowsUN + startDownOff/rowsDown (+3..+45, 141c, 0 NOPs)
      addi x10,x0,1024+128*((q>>2)^1)  height-3 source (+46)
      height-3 & height-4 hashes + height-2 source (+47..+77, 31w, 87c)
      inlined 54-word suffix: pair23 + root4 + root_emitA + cacheCode (+78..+131) -> jalr x0,0(x1) to cache arm
```

Length-prefix proof: `C19B/OpenLength.lean` (`lengths`, `tailProduct`, `length_block`, `to_record`), `C19B/OpenScanT.lean`, `C19B/OpenRecords.lean`, `C19B/OpenBound.lean`, `C20B/DFST.lean`, `C20B/Records.lean`, and the independently instantiated `C20B/Layout.lean` fixed-execution proof. The product bound is lowered in `C18/Resources.lean`.

Record proof: `C19B/OpenFirst.lean` (`select_run`, `sib_run`, `startUpOff_run`, `startDownOff_run`, `variant_run`, `first_level`), `C19B/OpenPath.lean` (`postAt`, `pair23At`, `root4At`, `variantPath`, `lowerPath`), `C19B/OpenRecordProof.lean`, `C20B/Low.lean` (`Holed`, `sib_emit_x27`, `variant_cut`, `holed_stage`), `C20B/Cached.lean`, `C20B/SubPath.lean`.

## Verification

```bash
python3 verifier/check_submission.py submission-commit-golf-64-32-product
python3 scripts/generate_artifact.py --refresh submission-commit-golf-64-32-product/programs.json
lake build Solution
```
