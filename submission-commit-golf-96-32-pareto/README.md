# Fixed-size field copies for the 96-32 Pareto track

The claimed point is 808,206,530 prover cycles and 82,560 proof bytes. The commitment takes 808,012,019 cycles. The bound for opening 128 positions is 194,511 cycles. This uses the commitment, checker, record format and source addresses of jjllzhang's accepted 96-32 Pareto entry. [Parent artifact](https://github.com/Layr-Labs/commit.golf/tree/68474a48b538e780776f82fa5f7e3500169f2cee/submission-commit-golf-96-32-pareto)

The batch writer has twenty call sites. One copies three aligned words for a salt. The others copy four aligned words for a sibling digest or the cap. A call now jumps directly to one of two straight-line routines. Each routine loads and stores the words in increasing address order, advances the output pointer once, and returns to the original continuation. Other batch sizes still use their original writer.

Each of the 128 salt fields saves 16 cycles. Each of the 2,484 digest and cap fields saves 21, for a total of 54,212. The proof compares the same memory ranges under the same disjointness and alignment conditions. The 96-byte compression cost, permutation price, code and data for the other two programs, public oracle interface, and polynomial security bounds are inherited.

## Parent implementation

The following description records the starting point and its earlier lineage.

Rot6 uses a full-width tree with six ternary levels followed by fifteen binary levels. Every parent hashes a 96-byte row. Missing children and the third lane of each binary row are zero. The commit fuses the first three parent levels in groups of 27 leaves. The opener reconstructs the low nodes from the retained final leaf-call rows.

A 128-position opening has 128 records of 600 bytes and 180 cap slots of 32 bytes. Each record carries the opened leaf’s own 24-byte salt window. The two leaves in a pair draw overlapping windows from the same 40 random bytes. Other cardinalities use 888-byte records. The checker verifies equality for repeated cap children and hashes the binary cap to the root.

Dadon's 9b8735d7 and d20b53df informed the dense ternary bottom and full-width tree geometry. The shared salt construction and hiding argument derive from b4f31491. The staged hiding game also follows c9b8af82. R4a (19cb7f2a) supplies the leaf prefix. Rung A (308c8198) supplies the fused-kernel and opener frame proofs. The cap reader, writer and checker use team machinery from Stage 5 (5acafa20) and Rung C. The 96-byte input row convention and field-copy routines also draw on R4b (fae1d26d) and its cited aligned writer (6feae4d7). Fable supplied the hiding proof for these exact mixed-radix parent rows.
