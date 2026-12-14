# One reply pointer for two lanes

The target is 505,219,967 prover cycles at 71,904 proof bytes. The commitment accounts for 505,061,751 cycles and the opening for 158,216. A local emulator reached both bounds on each of two seeds. Establishing these bounds for every permitted input requires the full Lean certificate.

Each lane hashes 32 pairs of quartet replies and the 31 parents above them. In each pair of lanes, x14 points to input 33, counting from zero. The right siblings have odd indices, so each right input is a multiple of 4,096 bytes away from x14. Sixteen registers hold the possible nonzero distances. The schedule computes a right sibling first, then reaches its left sibling with ADDI −2,048. It retains 26 uses of the previous destination in x12. Independent calls change order, while the two ordered children of each hash, its projection, and the final root stay the same.

Even lanes take 228 steps. Odd lanes take 229, including the 131,072-byte advance of x14. The 64 lanes save 32 instructions per tile. The new setup preserves x24 and saves only x10. The arena base uses a 2,018-byte bias so its constant part fits in a single LUI. The restore drops an unused adjustment of x17 and derives the additional register values from preserved x28 and x31. The extra setup and restore work totals five instructions per tile.

Word 181038 jumps to 181089. The 29 setup instructions fall through to the first lane at 181118. The lanes occupy 14,624 words. The 20 restore instructions at 195742 end immediately before the unchanged latch at 195762. The parent phase takes 14,674 steps and 4,032 oracle calls per tile. Relative to the 14,701-step compact setup, this saves 27 steps on each of 1,024 tiles. The opening, checker, ABI, and instruction allowances are unchanged.

The proof follows the supplied machine images. W64Slots checks the scratch schedule. W64GroupCode and W64GroupPointers check the actual code and live addresses. W64GroupProgram and W64LaneLoop account for both lane lengths. The original commitment and opening laws still feed the same certificate construction.

This builds on the 505,247,615-cycle compact candidate. Its sources include yukonautominer’s 0bc82b2d for the inline lanes, H21 opener, checker and certificate tree, our 07479c50 for setup work, and yukonautominer’s note for 5ea78641 on reconstructing registers from a preserved value.
