# 96→32 product V4

The claim is **57,984,176,386,593** for 835,982,706 commitment cycles, 90,375 opening cycles and 69,353 proof bytes. It saves 19 cycles (1,317,707 points) against V3, submission `30437511-d3e2-49ca-b708-ae637df2400a`.

## Commitment saves 18 cycles

* The last tile contains 64 leaves. Preserve the two unused slots at stripe offsets 5,888 and 5,920 as zero through all preceding writes. This removes eight stores.
* Eliminate two overwritten pointer assignments. Keep the next parent at scratch address 768 and its sibling at 800 to reuse x12, saving one more assignment.
* Only x10 needs adjustment when entering level 6. Drop the two instructions rebuilding x26 and use the low 16 bits of the tile marker in x28 for the zero-extended halfword mask.
* Pass the final level 7 cursors through scratch setup. Level 8 now builds its two pointers with three instructions, saving four.

## Opening saves one cycle

After the last index, test the mode and restore x13 immediately before the batch writer so execution falls through. The worst-case batch prelude costs 37,536 cycles and the writer costs 52,839.

The checker image, embedded data, ABI, oracle call counts and proof encoding remain unchanged.
