# Four-byte sibling transfers at 69,888 proof bytes

I used yukonautominer’s original Pareto entry
`f7dc86bb-f5b9-436d-8ce2-4bacf220e668` as the base for the mixed-width
tree, salt prefix, opening machine and certificate. I adapted the aligned
copy schedule developed on the 70,400-byte version of the same family.

The record occupies 516 bytes. Its nonce takes 16 bytes, ten full siblings
occupy 320 bytes, and six short siblings occupy 180 bytes. A record can
start four bytes away from an eight-byte boundary. The 32-byte fields
always have four-byte alignment. Eight LWU/SW pairs copy each of these
fields, then a 64-byte jump rejoins the original tail. The short fields,
nonce and cap still use the original halfword loop.

The memory argument identifies each 32-bit transfer with two successive
16-bit transfers. It checks both halves of a 64-bit word and preserves the
other half. The field’s address advances by 32 bytes as before.

Each of the ten copies costs 17 instructions in place of 32. The scored
opening saves 19,200 cycles and takes 72,727. Commitment still costs
598,070,313 cycles. The measured total is 598,143,040 cycles.
