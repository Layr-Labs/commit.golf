# Mirrored groups with five packed sibling heights

This 64/32 Pareto submission uses the mirrored 128-leaf blocks and a 240-bit
representation for the first five internal heights. Each 64-leaf group
uses 62 halfword projections and one height-six projection. Opening writes
48 whole words and 623 residual bits per position before the shared cap.
The checker reads height one with the same packed reader as heights two to
five. All three machine images are in `programs.json`.

`Solution.lean` imports the artifact admission and execution proofs (C19B),
fixed-oracle commitment and opening refinements (C20A and C20B), recorded
checker paths (C20C), honest checking (C20E), and binding, hiding and size
proofs (C18 and GradedReference). The certificate covers 66,480 bytes,
1,204,095,320 commitment cycles and 132,075 opening cycles.
