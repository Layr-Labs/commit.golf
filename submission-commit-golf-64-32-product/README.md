# `commit-golf-64-32` Candidate (`1,195,639,487` Commitment + `76,957` Opening = `1,195,716,444` Prover Cycles, `66,736` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64 prover and verifier artifact for the `commit-golf-64-32-product` and `commit-golf-64-32-pareto` tracks (`64`-byte compression input, `30`-cycle permutation, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `66,736`
- **Commitment cycles (`commitCycles`):** `1,195,639,487` (the commit image and commit-side proofs of `6bf45d01`, unmodified)
- **Opening cycles (`openingCycles`):** `76,957` (`−1,793` vs `78,750` of `4dc81a87`: the dispatch on the slow-stream bit position moves in front of height two, so the four lower fields are packed with immediate shifts as well, `−14` cycles per record; plus the one-cycle length-block change of `af2d34b2`)
- **Total prover cycles:** `1,195,716,444`
- **Scalar product (`proverCycles * proofBytes`):** `79,797,332,606,784` (`−119,657,648` byte-cycles below `4dc81a87`)
- **Commitment ROM footprint:** `262,084` instruction words
- **Opening ROM footprint:** `38,464` instruction words (8 cache arms at `22016 + 8k`; 32 level-one variants at `21760 − 256r`; 64 suffix regions at `22080 + 256u`; words `3153..3421`, `10,886..13,823` and the old suffix inside each variant are unexecuted)

## Record suffix: 64 regions specialised by the slow-stream position

```text
variant r, word 21760-256r+78:
      slli x2,x23,10 ; add x2,x2,x4 ; jalr x0,896(x2)      -> word 22240 + 256u, u = x23 (x4 = 92160)
region u, word 22240+256u (x2 keeps 92160 + 1024u until the arm has returned):
      addi x12,x15,80  ; ecall ; sh x0,22(x12) ; top ; put3(u,48)        height 2
      addi x10,x0,1536 ; addi x12,x15,104 ; ecall ; sh ; top ; put3(u+48,48)    height 3
      addi x10,x0,1728 ; addi x12,x15,128 ; ecall ; sh ; top ; put3(u+96,48)    height 4
      srli x6,x19,7 ; mul x6,x6,x4 ; add x6,x6,x8 ; addi x12,x15,200 ; andi x1,x19,224 ; add x1,x1,x4 ; jalr x0,0(x1)
cache arm k, word 22016+8k (shared):
      addi x10,x6,.. ; addi x27,x6,.. ; addi x3,.. ; ecall ; sh x0,22(x12) ; add|sub x10,x6,x4 ; jalr x0,256(x2)
region u, word 22080+256u:
      ld/sd x1 (x3+0,+8,+24 -> x15+152..) ; ld x1,16(x3) ; put(u+144,48)        height 5 (cached)
      add x26,x30,x19                                                           heap index of the leaf
      ld/sd x1 (x27+32,+40,+56 -> x15+176..) ; ld x1,48(x27) ; put(u,46)        height 6
      ecall                                                                     height-7 node, in place
      ld x1,16(x12) ; ld x3,24(x12) ; sd x3,16(x12) ; and x1,x1,x14 ; put(.,46) height 7
      srli x1,x26,k ; slli x1,x1,5 ; xor x27,x1,x17 ; ld/sd x1 ; ld x1,16(x27) ; and x1,x1,x14 ; put(.,w_k)   k = 8..14
      addi x23,x0,(u+383) mod 64 ; jal x0 -> 3422
top:        ld x1,16(x12) ; ld x3,24(x12) ; sd x3,16(x12)
put(v,r):   slli x2,x1,v ; or x24,x24,x2          and, exactly when v + r >= 64:
            sd x24,0(x22) ; srli x24,x1,64-v ; addi x22,x22,8
put3(v,r):  the same with x3 as the shift temporary
widths w:   48,48,48,48, 46,46,46,43,43,41,41,39,38
```

Proof: `C19B/OpenCache.lean` (`sevenRoute`, `arm_tail`, `contAt`), `C19B/OpenPath.lean` (`putS`, `slotS`, `topT`, `topC`, `field_runG`, `rootS_seg`, `cachedS`, `writerS`, `PieceS`, `suffAt`, `tagAt`, `tailAt`, `suffixS`, `selectU_run`, `tail_endS`, `upperPathW`), `C19B/OpenRecordProof.lean` (`record_body`), `C20B/RetainedK.lean` (`StreamsS`, `withPos`, `EmittedS`, `field_cutG`, `emitSR`, `emitSC`, `emitSA`, `emitSM`, `emitST`, `StageS`, `root_stageS`, `cached_stageS`, `tail_stageS`, `suffix_stageS`, `suffix_pathK`), `C20B/SubPath.lean` (`lower_stage`), `C20B/Record.lean`.

## Level-one layer: 32 `(q, p)` pointer-derived variants

```text
3055  addi x11,x0,64 ; addi x13,x0,0
3057  andi x1,x19,31 ; slli x1,x1,10 ; sub x1,x4,x1 ; jalr x0,-1024(x1)
variant r = 2q + p (word 21760-256r, m = q>>1, s = q^1):
      addi x10,x27,416*(s-q)+32*p ; addi x12,x15,48 ; ecall   height-1 sibling straight into record (+0..+2, 10c)
      14 remaining pairs k ∉ {2m, 2m+1} via startUpOff/rowsU/rowsUN + startDownOff/rowsDown (+3..+45, 141c, 0 NOPs)
      addi x10,x0,1024+128*((q>>2)^1)  height-3 source (+46)
      height-3 & height-4 hashes + height-2 source (+47..+77, 31w, 87c)
      dispatch on the slow position (+78..+80)
```

Proof: `C19B/OpenFirst.lean` (`select_run`, `sib_run`, `startUpOff_run`, `startDownOff_run`, `variant_run`, `first_level`), `C19B/OpenPath.lean` (`postAt`, `variantPath`), `C20B/Low.lean` (`Holed`, `sib_emit_x27`, `variant_cut`, `holed_stage`), `C20B/SubPath.lean`.

The one-time length prefix uses the branch-free `×23` of `af2d34b2` (`C19B/OpenLength.lean`).

## Verification

```bash
python3 verifier/check_submission.py submission-commit-golf-64-32-product
python3 scripts/generate_artifact.py --refresh submission-commit-golf-64-32-product/programs.json
lake build Solution
```
