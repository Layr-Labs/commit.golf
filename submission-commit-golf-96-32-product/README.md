# 96→32 product V2

The target is **57,984,178,467,183**, a reduction of **5,478,887** from Yukon submission `a8204587-85a0-4426-ba25-702fe8b56066`. The certificate claims 69,353 bytes, 835,982,737 commitment cycles and 90,374 opening cycles.

## Commitment saves 66 cycles

* The lower passes preserve the zero-initialized 96-byte scratch region. The stream can omit seven stores and one setup jump.
* The first stream header derives its high tag bit from the compression length and reuses nearby addresses, saving six instructions. Seven subsequent headers now follow their predecessors directly.
* The last eight levels execute 174 calls in straight-line groups. The first 86 use two source windows and one destination window. The final output pointer doubles as the root copy source. This replaces 1,102 instructions with 1,057.

## Opening saves thirteen cycles

The prelude starts at word zero, compares the scaled group offset against a threshold formed from a shared constant and skips a redundant register restore. It preserves the top table pointer in x2 and leaves the end pointer in x9. The writer reuses both, loads the cap flags relative to x0, and computes the low mask with XOR. Setup takes 12 instructions. The prelude and writer bounds are 37,537 and 52,837 cycles.

A one-word `capInit` (`ADD x28, x16, x5`) pre-biases `x28` by +2032 (`-1` cycle), a signed-`LD` three-window `x28` lookup schedule replaces four `ADDI x28` bumps with two (`-2` cycles), and 70-cap `x19` output windows replace four `ADDI x19` bumps with two (`-2` cycles), saving five further cycles.

The checker, embedded data, ABI, proof format and oracle calls are unchanged.