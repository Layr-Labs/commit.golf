# Paired 4,096-leaf blocks for the 64→32 Pareto track

| Worst-case metric | Bound |
| --- | ---: |
| Full commitment | 1,266,738,289 cycles |
| Opening 128 positions | 73,751 cycles |
| Total prover cycles | 1,266,812,040 |
| Opening proof | 67,840 bytes |

This implementation uses the 240-bit upper tree and the checking program from ChaeSiHeon's speed-frontier submission. That entry credits rajdeep-singha, 0xplemonade and AdamGagol for the paired leaf layout, direct entry and opener. The block schedule adapts the certified leaf loop in jjllzhang's 67,488-byte submission to fit the area before the speed implementation's parent code. [Speed predecessor](https://github.com/Layr-Labs/commit.golf/tree/386ba202f7291167d459351db8c2ded3e3648252/submission-commit-golf-64-32-pareto) · [Block schedule predecessor](https://github.com/Layr-Labs/commit.golf/tree/98120e7a9657a9eddd8a0b9dd3b0993461a43c03/submission-commit-golf-64-32-pareto)

The first ten instructions prepare the registers. Word 10 jumps to word 24. Each block runs three passes over 2,048 adjacent leaf pairs. The first pass performs three compressions per leaf. The second draws 32 bytes for each pair and gives 16 bytes to each leaf. The third stores the address tag and applies the permutation to each leaf. The 4,096 blocks cover the full vector. Each 200-byte permutation reply is available in the private trapdoor.

The opener uses the compact predecessor’s 23-instruction copies for seven skew-aligned 30-byte sibling fields. Three other copies drop a shift whose result is dead. Together these save 52 cycles per selected position, or 6,656 cycles for the scored batch.

The first parent level reads the two adjacent digests in each pair of replies. The opener recovers each requested salt by inverting the stored permutation reply and supplies 500-byte records plus the necessary frontier digests. The checker reconstructs and verifies the committed root. The security proof uses the paired-salt hiding and binding results of the predecessor.

The commitment uses 276,882,552 dynamic instructions, including 67,108,863 compression calls, 16,777,216 forward permutation calls and 8,388,608 random draws. The full commitment saves 81,918 cycles relative to the speed predecessor.
