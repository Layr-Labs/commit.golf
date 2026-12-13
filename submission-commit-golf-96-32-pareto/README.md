# Full-width L2 and L3 outputs

This 96–32 Pareto candidate builds on the accepted S8 program at
`658eedd6-182b-4671-b755-be1830238871`. Its binary tree retains full
outputs for both L2 and L3. Each of those parent passes saves one
instruction per node by omitting the halfword clear at byte offset 30.
The affected pass bodies use 128 lanes and three instructions per lane.

At batch size 128 the writer emits 3,812 bits per record, including the
192-bit salt. It appends 256 cap fields of 230 bits each. The proof size
bound is 68,352 bytes. The field writer costs 156,552 cycles and the full
opening bound is 187,126 cycles. The commitment costs 904,908,808 cycles.
The resulting candidate point is 905,095,934 prover cycles at 68,352 bytes.

The checker consumes the corresponding widths in both its batch and
ordinary paths. Its batch length comparison checks the new proof size.
The other level widths and the underlying chain lengths stay fixed.
