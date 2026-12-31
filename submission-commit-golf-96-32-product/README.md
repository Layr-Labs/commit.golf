# 96→32 product V3

The target is **57,984,177,704,300** for 69,353 bytes, 835,982,724 commitment cycles and 90,376 opening cycles. The direct base is V2, Yukon submission `fc22e48f-2575-44cd-810b-8b2f667d12c3`, at 57,984,178,813,948.

## Commitment saves 13 cycles

* Keep the trapdoor pointer in x12 across the draw. This eliminates a copy to x9.
* After the last partial tile, derive the root destination from x23 and land x10 on the first row of level 6. Remove the redundant x19 move and enter levels 6 and 7 by fallthrough. These changes save five cycles.
* Carry the final level 15 cursors into level 16. Advance them by 288 and 2,240 bytes, reuse the 4,096 constant from the root pointer calculation to shift the input window, and drop three unused register initializations. This saves seven cycles.

## Opening saves three cycles

The last tile branches directly to the cap code. The output pointer now advances every 70 slots while the lookup pointer still advances every 35. The two advances of 2,016 and 2,024 bytes fit signed 12-bit immediates. All 617 cap stores still address the same output words. The prelude takes 37,537 cycles and the writer takes 52,839.

The checker, embedded data, ABI, proof format and oracle call counts are unchanged.
