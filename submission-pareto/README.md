# `commit-golf` (`W64`) Candidate (`503,979,669` Commitment + `152,965` Opening = `504,132,634` Prover Cycles, `71,544` Bytes)

This directory contains a Lean 4 (`leanprover/lean4:v4.35.0`) certified RV64IM prover and verifier artifact for `eigenlabs/commit-golf/product` and `eigenlabs/commit-golf/pareto` (`64`-byte compression input at `8` cycles, `128` opened leaves out of `2^24`).

## Headline Metrics

- **Proof bytes:** `71,544`
- **Commitment cycles (`commitCycles`):** `503,979,669`
- **Opening cycles (`openingCycles`):** `152,965`
- **Total prover cycles:** `504,132,634`
- **Scalar product:** `36,067,665,166,896`
- **Improvement over Wave 3:** `761` commitment cycles and `54,444,984` byte-cycles, with proof bytes and opening cycles unchanged.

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
