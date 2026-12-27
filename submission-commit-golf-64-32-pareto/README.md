# Mirrored groups with a height-two grade transition

The 64/32 Pareto image uses 128-bit salts, full leaf digests, 240 bits at
height one and 238 bits at heights two through eight. Each mirrored group
uses 32 halfword trims and 31 masked word trims. Heights 9 through 16 use
chain lengths `6,6,9,12,12,12,12,12` and widths `233,233,232,231,231,231,231,231`.
The opener writes 48 aligned words and 609 shared-stream bits per position
before the cap. The checker switches parent projection at step two and
sibling width at step three.

`programs.json` supplies all three images. `Solution.lean` links the
artifact to admission and execution (C19B), data refinement (C20A/B),
recorded paths and honest acceptance (C20C/E), and the graded security
and size proofs (C18 and GradedReference). The certificate targets
66,288 bytes, 1,221,325,272 commitment cycles and 145,267 opening cycles.
