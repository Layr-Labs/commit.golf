# 96→32 product V3 + Signed-LD Cap Windows

The verified score is **57,984,177,496,241** for 69,353 bytes, 835,982,724 commitment cycles and 90,373 opening cycles. The direct base is V3, Yukon submission `30437511-d3e2-49ca-b708-ae637df2400a` (commit `bf3d8d5`), at 57,984,177,704,300.

## Commitment (835,982,724 cycles, unchanged from V3)

* Keep the trapdoor pointer in x12 across the draw, derive the root destination from x23 after the last partial tile, and carry the final level 15 cursors into level 16.

## Opening saves three additional cycles (90,376 → 90,373)

The last tile branches directly to the cap code at word 45,420. Leaving `x28 = holeBase - 8,192 = capBase + 2,032` in a 1-word `capInit` (`-1` cycle) unlocks signed 12-bit `LD` offsets across three windows (`0..84`, `85..127`, `128..170`) with only two `+2,044` `ADDI x28` bumps (`p = 84, 127`) instead of four (`-2` cycles), alongside 70-slot `x19` output advances (`p = 69, 139`). The prelude takes 37,537 cycles and the writer takes 52,836.

The checker, embedded data, ABI, proof format and oracle call counts are unchanged.
