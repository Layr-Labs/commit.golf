# Tightened finite-survival binding density (`D = 225 · 2^230`) and 15-call upper-chain schedule

This 96-byte compression candidate certifies commitment in `837,075,765` cycles, 128-position opening in `184,077` cycles, and `69,380` proof bytes. Total prover work is `837,259,842` cycles and the scalar score is `58,089,087,837,960` (`-11,563,409,112` vs `58,100,651,247,072`).

## Key changes over `010f5bdc`

1. **Tightened finite-survival binding density (`ChainedSchedule`, `ChainedWeightedExponent`, `ChainedReserve`, `WeightedAdaptiveSurvival`, `Stage3c*`)**:
   - The previous binding proof required `c_h^2 · 2^{w_h} ≥ 2^{238}` (`α = 2^{240} / (2D) = 2.0`), whereas the finite-survival inequality `1 - exp(-α x^2) ≤ x` on `(0, 1]` holds up to `α_max ≈ 2.4554`.
   - Tightening the denominator from `2^{238}` to `225 · 2^{230} = (225/256) · 2^{238}` (`α = 512/225 ≈ 2.2756`, peak ratio `≈ 0.9615 < 63/64`) preserves 120-bit binding with a `1/64` reserve (`63q / 2^{126} ≤ q / 2^{120}`), verified via a 32-piece exact rational envelope in `ChainedReserve.lean`.
   - This unlocks `calls = 15` at `width = 230` (`15^2 · 2^{230} = 225 · 2^{230}`).

2. **Rebalanced chained upper schedule (`h = 8..15`)**:
   - Call counts change from `[2, 4, 6, 8, 12, 16, 16, 16]` to `[2, 4, 6, 8, 15, 15, 15, 15]` (same sum `80`, same total record queries `100` for non-batch, `77` lower + `15` cap-pair for batch).
   - Wire widths change from `[236, 234, 233, 232, 231, 230, 230, 230]` to `[236, 234, 233, 232, 230, 230, 230, 230]`, trimming 1 bit per batch record (`4,030 → 4,029` bits/record).
   - Total packed proof size drops from `555,170 = 8 · 69,396 + 2` bits to `555,042 = 8 · 69,380 + 2` bits (**`-16` bytes**), retaining the exact 4-trial (`2`-bit) alignment and the `171 × 230`-bit height-15/16 cap.

3. **Uniform register stride in `D2Stream` (`commit` words `171,675..182,536`)**:
   - Because `calls ≤ 15` on all 8 chained layers, tag register `x27` (`tagReg 15`) is freed across the entire `D2Stream` pass and carries the `4032`-byte stride uniformly on all 8 layers (`l = 0..7`), replacing the 3-instruction `ADDI 2016; ADDI 2016; ADDI 2016` close on layers `l = 5..7` with 2 instructions (`ADD x21, x21, x27; ADDI x22, x22, 2016`).
   - Words `0..171,674` of `commit` (Phase 0 salt draws, Phase 1A prehash, 96-leaf postorder `D2CoreFull`/`D2CoreRagged`, levels `6..7`, `D2Init`) are unchanged; the `730`-word `S5` upper tail (`R5Prologue`, levels `16..23`, `S5Exit`, `S5Root`) shifts by `+95` words to `182,536..183,265`.

4. **64-row bit-residue-specialized `S10` batch serializer (`opening`) and in-place `S5` checker patch (`check`)**:
   - Because `4,029` is odd, the 64-bit packing residue repeats with period `64` (`2` tiles of `64` records; `515,712 % 64 = 0`, so the `4,984`-word cap serializer is identical modulo PC relocation).
   - The new `S10` fast path (`fastSetup`, 64-row `tileCode`, `latch` with `ADDI x13, x13, 512`, `capInit`, `capProg`, `flush`, `exitRegs` setting `x11 = 69,380`, `ECALL`) is appended at `opening` word `37,977` (S10-local `19,788`) with a single jump patch at S10-local `144`, preserving all `RDOpen*` and ordinary-mode PCs.
   - `check` updates 13 words in place (same `2,336`-word length): batch proof length `69,396 → 69,380`, level-12 parameters `(12, 231) → (15, 230)` in both batch and ordinary modes, and levels `13..15` call count `16 → 15` (including both cap-pair sites).
