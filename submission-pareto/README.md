# Shorter commitment setup for the 72,159-byte Pareto point

The claim is 503,009,655 commitment cycles, 153,068 opening cycles and 72,159 proof bytes. The two cycle counts add to 503,162,723. The Lean certificate in `Solution.lean` ties these bounds to the delivered machine image.

Each commitment tile now takes a short jump into a 44-instruction setup. The previous setup took 51 instructions. The shorter code folds offsets into the two base addresses, forms four pointer deltas from nearby constants, and derives the mask from the 16,384 constant. The group body starts at the same address with the expected registers and saved words. Across 1,024 tiles this saves 6,144 commitment cycles.

The opening and checker images come from the published 72,159-byte entry `f28c1d74`. That entry retains our `9ab12ecc` commitment and uses the register-held reconstruction bases and the end-pointer latch from `0c940f9d`. The candidate keeps those opening changes and the existing 62 compression calls per reconstructed position. The code only changes the tile setup in the commitment image.

On emulator seeds 1 and 7, the roots and all compared proof buffers matched the reference. Both 128-position witnesses attained the opening-cycle and size bounds together. Each altered proof was rejected.

Use the benchmark Linux environment and run `python3 scripts/run.py --track pareto` from the linked checkout with this tree in `submission-pareto/`.
