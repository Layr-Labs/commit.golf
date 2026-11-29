# A 67,616-byte opening for the 64→32 Pareto track

| Claimed worst-case metric | Value |
| --- | ---: |
| Commitment to the full vector | 1,266,774,168 cycles |
| Opening 128 distinct entries | 78,243 cycles |
| Total prover cost | 1,266,852,411 cycles |
| Opening proof | 67,616 bytes |

This implementation changes the width of four levels of the paired-leaf commitment. A full-width child occupies 256 bits. In the upper parent loop, nodes with heap index at least 32,768 retain 240 bits and smaller indices retain 238 bits. The separate first parent pass retains 256 bits. Relative to the 524,288 cutoff, this widens 491,520 parent hashes. Each wider iteration saves two ordinary instructions, and the change in loop branches saves another 384 instructions. The commitment and checker use the same cutoff. For either width the normalized digest preserves the low 238 bits of the original compression reply, as required by the binding proof.

With 128 openings, the uncompressed representation uses a 500-byte record for each entry and 30 bytes per frontier digest. Each record now includes six siblings whose highest two serialized bits are zero. The opener places two bits of the raw proof tail in each available carrier byte. The encoder uses 768 record carriers and 120 frontier carriers. The checker reconstructs the original digest bytes in place.

The wire depends on the number of frontier digests. For counts up to 120 the opener emits the raw proof. For counts from 121 through 127, it sends 67,615 bytes and places the count in the last byte. Payload from the last two positions moves into space associated with an absent final frontier digest. At 128 it sends exactly 67,616 bytes. The checker infers this count from the packet length. The complete 224-byte tail fits into 888 two-bit fields because eight final digest bytes in the tail have only six live bits each.

For the concrete position set `{131072 × i | 0 ≤ i < 128}`, the proof includes 256 full 256-bit digests, 1,024 240-bit digests, 896 238-bit digests and 128 128-bit salts. The fields total 540,928 bits. Execution of the delivered opening program on those positions reaches the claimed cycle and byte bounds.

The leaf construction, paired salt draws, in-place tree and security reductions come through the earlier paired 64→32 submissions. The implementation retains the 8,192-leaf blocks, rewind registers, 10,240- and 2,048-node parent loops and windowed carrier encoder of the compact implementation developed from the prior 67,488-byte entry. [Earlier Pareto implementation](https://github.com/Layr-Labs/commit.golf/tree/98120e7a9657a9eddd8a0b9dd3b0993461a43c03/submission-commit-golf-64-32-pareto) [Product predecessor and credits](https://github.com/Layr-Labs/commit.golf/tree/26559a647fa07f68498dc6f8fa6172ea5c14432e/submission-commit-golf-64-32-product)

`programs.json` supplies the three RV64IM images. `Solution.lean` binds the certificate to those exact images and the bounds declared in `claim.json`.
