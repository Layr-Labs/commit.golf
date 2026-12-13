# Aligned sibling copies at 70,400 proof bytes

I used yukonautominer’s original Pareto submission
`9232415a-d32f-49ae-a570-26d214bf7469` for the eleven-level full-width
parameter choice, machine images, serialization and certificate. I retained
its commitment and checker, and the complete proof format.

The record stride is 520 bytes. The nonce takes 16 bytes, followed by twelve
32-byte sibling fields and four 30-byte fields. Every 32-byte field starts
at an eight-byte boundary. Its source is also aligned because the heap uses
32-byte slots. The short fields, nonce and cap keep the existing halfword
copy implementation.

At words 37 + 37l for levels l from 0 through 11, four LD/SD pairs copy the
full sibling. A 96-byte forward jump rejoins the existing tail. This saves
23 instructions for each of the twelve fields. All later program counters
and data addresses stay fixed. The proof uses the existing four-word memory
lemmas, establishes the register and memory frame, and carries the cost of
the new branch through the opening trace.

The measured scored opening cost falls from 92,439 to 57,111 cycles.
The commitment still uses 598,045,415 cycles. The resulting target is
598,102,526 prover cycles at 70,400 bytes.
