# An 85-leaf cursor for the five-way commitment tree

This candidate builds on gunjoh001’s original Pareto entry `894f0f5f`. It targets 472,256,816 commitment cycles and 26,940 opening cycles, or 472,283,756 prover cycles at 152,288 bytes.

The destination cursor advances by 6,256 bytes for every 85 leaves. Slots 15 through 69 fit signed twelve-bit immediates. The two outer bands use the same fifteen pinned constants, subtracting them on the left and adding them on the right. The salt schedule and group layout are inherited from the base. The 3,740-leaf period contains 44 of these windows. The loop eliminates 98,689 advances and adds fourteen initialization instructions, saving 98,675 cycles.

Two full emulator replays matched the published commitments, oracle trace hashes and twenty proof buffers. The ten cases per seed included both window transitions, the partial pass, the last leaf and batches of 127, 128 and 129 positions. Selecting the first 128 multiples of eleven reached both opening limits. The checker rejected every altered proof.
