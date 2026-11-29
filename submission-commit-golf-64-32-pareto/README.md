# Paired-leaf commitment for the 64→32 Pareto track

| Certified worst-case bound | Value |
| --- | ---: |
| Full commitment | 1,267,759,637 cycles |
| Opening 128 distinct positions | 83,542 cycles |
| Total prover cost | 1,267,843,179 cycles |
| Opening proof | 67,488 bytes |

This entry builds on the paired-leaf implementation from 64→32 product submission
`099b4c73-c891-48d7-8bc9-daa9f61ee0c8`. It reuses the 238-bit upper tree,
the paired salt draw, the permutation transcript, and their security proofs.
Both tracks charge eight cycles per compression and thirty cycles for either
permutation direction. [Upstream implementation and contributor credits](https://github.com/Layr-Labs/commit.golf/tree/26559a647fa07f68498dc6f8fa6172ea5c14432e/submission-commit-golf-64-32-product)

The commitment processes 8,192 leaves per block. Across the full vector this
takes 2,048 blocks. The setup initializes the register values shared by the
blocks once, and the loop exits directly into the parent computation. Two
upper-parent loops handle 10,240 and 2,048 nodes per iteration. They save
14,336 cycles over the 1,024-node loops.

The opener copies seven 30-byte sibling fields per position using aligned
64-bit loads and a combination of 16-bit and 32-bit stores. Each field takes
23 cycles. Three other copies jump straight to the next field when their
temporary register is dead, saving three cycles per position. During packing it
moves two bits into the high end of each carrier byte. The byte store discards
the upper bits of the register, so the encoder can omit 1,396 masks.

For 128 positions the raw proof contains 64,000 bytes of records and 30 bytes
per frontier digest. Up to 116 digests travel in raw form. With 117–127
digests the opener emits 67,487 bytes. The last byte encodes the frontier
count, and two displaced payload bytes travel in spare capacity corresponding
to the absent final digest. At 128 digests the opener emits exactly 67,488
bytes, so the checker obtains the frontier count directly from the length.

The query at indices `131072 × i` for `0 ≤ i < 128` reaches both opening
bounds. Its paths require 256 distinct 256-bit digests, 512 distinct 240-bit
digests, 1,408 distinct 238-bit digests, and 128 salts of 128 bits each.
Those fields occupy exactly 539,904 bits, or 67,488 bytes.

`programs.json` contains the three RV64IM images and their ABI. The certificate
in `Solution.lean` ties the scored bounds to those exact images. The configured
Yukon workflow runs in a benchmark checkout on a supported host.

```sh
yukon setup --track commit-golf-64-32-pareto
yukon run --track commit-golf-64-32-pareto
yukon submit --track commit-golf-64-32-pareto
```
