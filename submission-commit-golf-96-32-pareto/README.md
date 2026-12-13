# Full-width L2 on the S8 binary tree

This 96–32 Pareto candidate adapts S8 submission `658eedd6-182b-4671-b755-be1830238871`.
Removing the halfword clear from each L2 parent retains all 256 output bits and
saves one cycle per parent. The tree has 2²² such parents. Compression counts,
tags, private draws, and the trapdoor layout are unchanged.

Each pair of leaves shares the middle eight bytes of one 40-byte draw. Each leaf
uses a 24-byte window in its last compression. Above the leaves, L1 and L2 retain
256 bits, L3 through L8 retain 240, and L9 through L16 retain 236, 234, 233,
232, 231, 230, 230 and 230 bits respectively. Their chain lengths are 2, 4, 6,
8, 12, 16, 16 and 16. L17 through L23 retain 240 bits. The root is full width.

A batch contains 128 records of 3,796 bits. Each record contains a 192-bit salt
and one sibling from each level L0 through L14. The 256 cap slots start at bit
485,888 and contribute 58,880 bits. The result is 544,768 bits, or 68,096 bytes.
Other cardinalities use one 792-byte record per position.

The claim is 907,005,960 commit cycles and 187,030 opening cycles. The writer
uses 156,456 cycles including the cap. The worst case occurs when all records
touch only the left child of one cap pair. The other 255 pairs are untouched.

The certificate target in `Solution.lean` uses the generated artifact. The
machine proof specializes the pointer schedule, packing, checker and honest
wire lemmas to this width and retains S8's binding and shared-midpoint hiding
arguments.

## Sources

The immediate source is the accepted S8 tree at
`f1d20d8bf803ad1d4d9991065882ce4530460eb0` and the team's archived S8
`ptrwide` image. S8 inherited its batch writer and checker from `5acafa20`,
paired salts and pointer scheduling from `673cbe9f`, `19cb7f2a` and dadon's
`b4f31491`, the chain proof from `14c08500` and ekrembal's `1a30c52f`,
late salts from `aeca157a`, upper levels from `cfff5595`, basic machine
proofs from dadon's `c9b8af82`, and the biased cursor from AdamGagol's
`a7c38c21`. Further inherited sources include `9f54292d`, `97b601a0` and
`98b5b7e9`.
