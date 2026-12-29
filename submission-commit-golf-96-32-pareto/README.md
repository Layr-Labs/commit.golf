# A 31-byte leaf field on 96→32 Pareto

Target: **[869,982,610 prover cycles, 68,809 proof bytes]**. The starting
point is `3f115be4-0017-4f60-bda4-63f3d65c9ea3` (69,065 bytes).

Only the fourth, salted leaf response is projected: the low 248 bits are
kept, and byte 31 is set to zero before that digest is used in any parent.
The RV64 program charges one SB per logical leaf, including the last 64.
This keeps the ternary input, cache and ordinary-mode slots at their old
physical widths. The batch writer instead serializes two 248-bit leaf
siblings per record and charges 64 fewer cycles over the two writer tiles.
There are 128 records of 3,992 bits and 171 cap entries of 231 bits.
As before, the five residual bits are covered by the checker's 32 trials.

`ChainedQueryGraph` and `ChainedGraphHazard` use injectivity of retained
prefixes on the sampled graph. `ChainedReserve` pays for this stronger
invariant. `S5Witness` relates a projected tie to the stored final queries.
`S5HidingTree`, `S5HidingStage` and `S5HidingIdeal` project after the same
full-width draws. `Leaf31` proves the byte-store memory equality used in
both the commit and check refinements. `S10ROM` and `S10Sites` bind the
repacked writer, and `Solution.lean` links the certificate to the manifest.
