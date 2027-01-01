# `commit-golf-64-32` Candidate (`1,195,639,487` Commitment + `78,750` Opening = `1,195,718,237` Prover Cycles, `66,736` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64 prover and verifier artifact for the `commit-golf-64-32-product` and `commit-golf-64-32-pareto` tracks (`64`-byte compression input, `30`-cycle permutation, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `66,736`
- **Commitment cycles (`commitCycles`):** `1,195,639,487` (the commit image and commit-side proofs of `6bf45d01`, unmodified)
- **Opening cycles (`openingCycles`):** `78,750` (`−3,196` vs `81,946` of `90b60c81`: the record tail for heights 6..14 exists in 64 copies specialised by the slow-stream bit position, so the bit packing uses immediate shifts and no position arithmetic or branch; `−13` cycles per record and `−2` per slow word spilled in the tail)
- **Total prover cycles:** `1,195,718,237`
- **Scalar product (`proverCycles * proofBytes`):** `79,797,452,264,432` (`−213,288,256` byte-cycles below `90b60c81`)
- **Commitment ROM footprint:** `262,084` instruction words
- **Opening ROM footprint:** `30,272` instruction words (8 cache arms at `22016 + 8k`; 32 level-one variants at `21760 − 256r`; 64 tail copies at `22080 + 128u`; words `3255..3421` and `10,886..13,823` are unexecuted padding)

## Record tail: 64 copies specialised by the slow-stream position

```text
3251  add x26,x30,x19                      heap index of the leaf
3252  slli x1,x23,9 ; add x1,x1,x4 ; jalr x0,256(x1)     -> word 22080 + 128u, u = x23 (x4 = 92160)
copy u (word 22080+128u):
      ld/sd x3 (x27+32,+40,+56 -> x15+176..) ; ld x1,48(x27) ; put(u,46)        height 6
      ecall                                                                     height-7 node, in place
      ld x1,16(x12) ; ld x3,24(x12) ; sd x3,16(x12) ; and x1,x1,x14 ; put(.,46) height 7
      srli x1,x26,k ; slli x1,x1,5 ; xor x27,x1,x17 ; ld/sd x3 ; ld x1,16(x27) ; and x1,x1,x14 ; put(.,w_k)   k = 8..14
      addi x23,x0,(u+383) mod 64 ; jal x0 -> 3422
put(v,r):  slli x2,x1,v ; or x24,x24,x2          and, exactly when v + r >= 64:
           sd x24,0(x22) ; srli x24,x1,64-v ; addi x22,x22,8
widths w:  46,46,46,43,43,41,41,39,38
```

Proof: `C19B/OpenPath.lean` (`putS`, `slotS`, `PieceS`, `tailAt`, `tail6_code` .. `tail14_code`, `selectS_run`, `tail_endS`, `upperPathS`), `C19B/OpenRecordProof.lean` (`record_body`), `C20B/RetainedK.lean` (`StreamsS`, `withPos`, `EmittedS`, `put_cutS`, `emitSA`, `emitSM`, `emitST`, `StageS`, `pair_stageS`, `high_stageS`, `tail_stageS`, `retained_pathK`), `C20B/CachedPath.lean` (`reload_seven` at any ECALL position).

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

Proof: `C19B/OpenFirst.lean` (`select_run`, `sib_run`, `startUpOff_run`, `startDownOff_run`, `variant_run`, `first_level`), `C19B/OpenPath.lean` (`postAt`, `pair23At`, `root4At`, `variantPath`, `lowerPath`), `C19B/OpenRecordProof.lean`, `C20B/Low.lean` (`Holed`, `sib_emit_x27`, `variant_cut`, `holed_stage`), `C20B/Cached.lean`, `C20B/SubPath.lean`.

## Verification

```bash
python3 verifier/check_submission.py submission-commit-golf-64-32-product
python3 scripts/generate_artifact.py --refresh submission-commit-golf-64-32-product/programs.json
lake build Solution
```
