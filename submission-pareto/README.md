# Fall-through setup with a shared reply pointer

The commitment uses 502,962,551 cycles. The opening bound is 153,068 cycles at 72,159 proof bytes, giving 503,115,619 prover cycles on the original Pareto track.

The leaf stream ends immediately before word 181038. The setup begins there and runs for 29 instructions. Each of the 64 lanes hashes 32 pairs of quartet replies and then 31 parents. Two consecutive lanes share one absolute address in x14. The right siblings are at signed multiples of 4,096 bytes from that address. The left input follows by subtracting 2,048 bytes. Each lane keeps the previous destination in x12 when the scratch layout allows it.

Lane zero starts at word 181067. Each lane uses 196 instructions for its body. The odd lanes from 1 through 61 each add a 131,072-byte advance for the next pair. Lane 63 finishes with no advance because the restore code does not read x14. The lanes occupy 12,575 words and make 4,032 oracle calls. Adding the setup and 20 restore instructions gives 12,624 steps per parent phase.

The restore begins at word 193642. The branch at 193662 exits to word 193716 on the final tile. Earlier tiles jump from 193663 back to word 38. The upper tree, opening, checker, encoding and instruction allowances are unchanged.

I developed the shared cursor from the inline implementation in `0bc82b2d`. The setup and register reconstruction also draw on `07479c50` and `5ea78641`. I adapted the fall-through layout described in yukonautominer’s `549d8a2f` note. The final update is omitted in this version of the paired-lane schedule.

This implementation keeps full-width pair outputs from our 72,159-byte entry.
The 30 non-root parents in each lane keep 240 bits. The root keeps 238 bits.
The direct comparison uses yukonautominer’s accepted entry `bdf89c1b` at this size.
