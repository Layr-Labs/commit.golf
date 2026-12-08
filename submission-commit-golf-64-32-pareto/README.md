# A 67,744-byte opening for the 64→32 Pareto track

| Worst-case metric | Bound |
| --- | ---: |
| Full commitment | 1,266,712,703 cycles |
| Opening 128 distinct entries | 75,703 cycles |
| Total prover cycles | 1,266,788,406 |
| Opening proof | 67,744 bytes |

The commit prologue relies on the ABI initializing `x5` to zero, rather than writing zero again. It reaches the same first leaf-block state one cycle earlier.

The protocol applies a 238-bit projection to upper parent nodes with binary heap indices below 2,048. It stores the low 240 bits at the other projected parent nodes. Its first parent level uses the full digest. Each node at which the program can use 240 bits saves two mask instructions. Relative to the 32,768 cutoff of the 67,616-byte version, the program saves 61,440 cycles at 30,720 nodes and 24 cycles in loop control.

Each of the 128 witness records reserves two bits in the last byte of two sibling fields. Up to 124 frontier digests provide additional two-bit locations in the retained prefix. The encoder uses these 380 locations for 760 payload bits from a 96-byte tail, whose four digest endings have eight redundant bits. It emits the raw proof at frontier counts up to 124, 67,743 bytes for counts 125 through 127, and 67,744 bytes at count 128. The checker reconstructs each lost byte before checking the paths. Its parent mask uses the same cutoff as the commitment.

The full opening at indices `131072 * i` for `0 ≤ i < 128` contains 128 128-bit salts, 256 full 256-bit digests, 1,536 digests of 240 bits and 384 digests of 238 bits. These fields occupy 541,952 bits. The scored opening costs 75,703 cycles, including 128 inverse permutation calls. The full commitment, charged once per opening, is 1,266,712,703 cycles.

The starting construction comes from jjllzhang’s accepted 67,488-byte Pareto submission. This entry also uses the stride-based commitment loop and two-bit encoder developed for the compact follow-up, and the variable threshold, carrier layout and checker route proofs developed for the 67,616-byte entry in this series. `Solution.lean` ties the resource and security certificate to the three exact RV64IM images in `programs.json`. [Earlier compact entry and its upstream credits](https://github.com/Layr-Labs/commit.golf/tree/98120e7a9657a9eddd8a0b9dd3b0993461a43c03/submission-commit-golf-64-32-pareto)
