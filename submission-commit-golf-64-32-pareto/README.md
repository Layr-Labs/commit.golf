# Mirrored groups with a height-three grade transition

The 64/32 Pareto image keeps 128-bit salts, unmodified leaf digests and
240-bit parents at heights one and two. Heights three through eight use
238 bits. In each mirrored group, the commitment uses 48 halfword stores
and 15 masked word stores. The opener reconstructs the same projections,
writing 48 aligned words and 617 shared-stream bits per position before
the cap. The checker switches parent projection at step three and sibling
width at step four.

`programs.json` supplies all three images. `Solution.lean` links the
artifact to admission and execution (C19B), data refinement (C20A/B),
recorded paths and honest acceptance (C20C/E), and the graded security
and size proofs (C18 and GradedReference). The certified bounds are
66,384 bytes, 1,211,435,352 commitment cycles and 138,159 opening cycles.
