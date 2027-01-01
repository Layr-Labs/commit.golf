# `commit-golf` (`W64`) Candidate (`503,979,669` Commitment + `148,942` Opening = `504,128,611` Prover Cycles, `71,544` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64IM prover and verifier artifact for `eigenlabs/commit-golf/product` and `eigenlabs/commit-golf/pareto` (`64`-byte compression input at `8` cycles, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `71,544`
- **Commitment cycles (`commitCycles`):** `503,979,669`
- **Opening cycles (`openingCycles`):** `148,942`
- **Total prover cycles:** `504,128,611`
- **Scalar product:** `36,067,377,345,384`
- **Improvement over Wave 7:** `256` opening cycles and `18,315,264` byte-cycles, with proof bytes and commitment cycles unchanged.
- **Improvement over Wave 6:** `1,079` opening cycles and `77,195,976` byte-cycles, with proof bytes and commitment cycles unchanged.
- **Improvement over Wave 5:** `2,615` opening cycles and `187,087,560` byte-cycles, with proof bytes and commitment cycles unchanged.
- **Improvement over Wave 4:** `3,767` opening cycles and `269,506,248` byte-cycles, with proof bytes and commitment cycles unchanged.

## Wave 8 saved residual continuation

The second and third complete cap pushes reuse `x30 = −r` established by the first. Their nonzero branch skips the old subtraction slot and takes six rather than seven cycles, without changing the thirteen-word layout or zero-residue path. The emitted-node bound falls from `46` to `44`; recomputing the cap DP lowers its maximum from `8,182` to `7,926` and opening by `256` cycles. All emitted bytes and external PCs are unchanged.

## Wave 7 paired propagation and cap addressing

The mark-propagation loop now updates two parents per iteration. Two initial `ADDI` instructions establish the cursors; each pair performs the two four-instruction load/or/store sequences, advances both cursors, and executes one back edge. Its exact cost falls from `1,782` to `2 + 127 × 11 = 1,399` cycles (`−383`). The register and byte invariants prove the same complete binary-tree mark table.

Cap processing compares the sibling by complementing the already-computed byte address (`XORI x7,x7,1`), eliminating a separate index xor plus base addition. Evenness of `mBase` certifies `(mBase+n)^1 = mBase+(n^1)`. The cap-loop back edge is rebased for the one-word shorter body, and the fixed-width push schedule lowers flush cost. The emitted-node bound falls from `48` to `46` and the unmarked-pair bound from `9` to `8`; the exhaustive cap DP falls from `8,566` to `8,182` (`−384`). Band-B's exact total falls from `22,156` to `21,844` (`−312`). Together these reduce opening by `1,079` cycles without changing the commitment, proof bytes, output stream, or oracle calls.

## Wave 6 fixed-width opening-push specialization

Each full 64-bit cap push retains its thirteen-word footprint but now dispatches on the residual first. The zero-residue path directly stores `x31`, advances `x20`, and exits in four cycles. The nonzero path computes `-r` once, then performs the usual shift/or/store and residual shift in seven cycles. This lowers the full-push worst-case bound from eight to seven cycles.

The same fixed-width schedule is also used for every sub-64-bit Band-B and cap-tail push. It compares `r` directly with `64-w`, eliminating the temporary residual-length addition and final mask. The five-cycle non-flush path jumps directly to `r += w`; the ten-cycle flush path computes `-r`, shifts the residual, applies `r += w-64`, and jumps to the unchanged continuation. Two unreachable NOP words preserve the thirteen-word tail layout and every downstream PC. Across the eight Band-B pushes and 128 records, `356` non-flushes plus `668` flushes each save one cycle: `bandBTotal 0 128` falls from `23,180` to `22,156`, exactly `1,024` cycles.

The emitted-cap-node worst case falls from `52` to `48`: three cycles from the full-word schedule and one from its tail. Recomputing the kernel-checked tree DP lowers the cap-stage bound from `9,078` to `8,566` (`-512` cycles), and the opening tail bound from `10,930` to `10,418`. Together, the two independent changes reduce opening cost from `151,813` to `150,277`, exactly `1,536` cycles. Commitment execution, oracle calls, emitted proof bytes, and all external instruction PCs are unchanged.

## Wave 5 full-word opening-push specialization

The three full 64-bit pushes in each emitted cap node now use a dedicated eight-cycle instruction schedule. The old generic schedule spent eleven cycles and computed a residual count already present in `x1`. The specialized schedule writes the completed word, advances `x20`, and either clears `x4` when the incoming residual is zero or forms the next residual with `SUB` plus `SRL`. Three unreachable padding words preserve every original cap-loop PC and all unrelated opening instructions.

The per-emitted-node upper bound falls from `61` to `52` cycles (`9` saved across three full-word pushes). Recomputing the kernel-checked tree dynamic program lowers the total cap-stage bound from `10,230` to `9,078`, and the opening tail bound from `12,082` to `10,930`. Total opening cost consequently falls from `152,965` to `151,813`, a reduction of `1,152` cycles. Commitment execution and proof bytes are unchanged.

## Wave 4 upper-tree unrolling change

The `UpperHard` patch expands unrolling from `32` to `64` nodes at depths `14`, `13`, and `12`. Each wide level uses two source cursors: `x24` addresses rows `0..31` and `x28` addresses rows `32..63`. Destination offsets still fit signed 12-bit RV64 immediates across the whole 64-node group. Setup derives the second cursor with one `ADDI`. The group edge advances the two source cursors and the destination cursor before the existing destination-sentinel `BNE`.

Depths `11`, `10`, `9`, and `8` retain their original unroll factors because their longer compression chains exceed the conditional-branch displacement limit at 64 nodes. They use a uniform four-word edge that also maintains the second cursor, preserving one shared operational and content-proof implementation.

The resulting `UpperHard` resource total is `1,503,547` cycles (`417,595` ordinary steps plus `7 × 155,136` oracle overhead), down `761` cycles from Wave 3's `1,504,308`. Total commitment cost falls from `503,980,430` to `503,979,669`. The physical heap, tagged parent values, oracle calls, and all later stages are unchanged. The new cursor relation and group-index arithmetic are kernel checked through `HardLvl`, `stepGrp_x24`, `stepGrp_x28`, and the existing content proofs.

## Wave 3 upper-tree loop-sentinel change

Each `UpperHard` level replaces its decrementing group counter with an invariant destination sentinel. Setup uses a negative `LUI` followed by `ADD x26,x25,x26`; the loop edge compares `BNE x25,x26` after pointer updates. This eliminated `1,017` net commitment cycles relative to Wave 2.

## Waves 1–2 opening-loop changes

Opening remains at `152,965` cycles. Earlier changes reused branch constants and propagated marks using carried pointers, saving `759` opening cycles relative to `cd446e8`.

## Verification

```bash
python3 verifier/check_submission.py submission
python3 scripts/generate_artifact.py --refresh submission/programs.json
lake build Solution
```

The development gate additionally replays the exact certificate through the pinned Lean kernel comparator and permits only `propext`, `Classical.choice`, and `Quot.sound`.
