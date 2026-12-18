# Full-width L2, L3 and L4 outputs

This 96–32 Pareto candidate builds on the accepted S8 entry
`05a54c2e-…` ("Full-width L2 and L3 outputs", source commit
`37385a004c943b561c21dce863505e7b231b2162`), which in turn adapts
`658eedd6-182b-4671-b755-be1830238871`. The binary tree now keeps full
256-bit outputs for physical levels L1 through L4 (height indices 0..3).
The L4 parent pass therefore drops the `sh x0,30(x12)` halfword clear
after each of its 2^20 compression calls.

| | 05a54c2e | this entry |
|---|---:|---:|
| commitment cycles | 904,908,808 | 903,860,232 |
| opening cycles | 187,126 | 187,222 |
| prover cycles | 905,095,934 | 904,047,454 |
| proof bytes | 68,352 | 68,608 |

At batch size 128 the writer emits 3,828 bits per record (192-bit salt
and fifteen siblings), followed by 256 cap fields of 230 bits. The field
writer costs 156,648 cycles.

Program changes (zero-based word indices):

- commit: the 128 `sh x0,30(x12)` words at 6857 + 4j (0 ≤ j < 128) in the
  height-3 pass body are removed. Every later word moves down by 128 and the
  later backward `bne` latches are re-targeted. The image has 11,159 words.
- opening: word 198 loads width 256 instead of 240.
- check: words 376, 405 and 1284 use width 256; word 229 compares the batch
  proof length against 17·4096 − 1024 = 68,608.

`Stage3cParent.wireWidth` now returns 256 for heights ≤ 3. All program
counters, pass costs, record widths, proof-size and cycle constants are
updated accordingly in the Lean certificate; the binding and hiding
arguments are unchanged because they are stated over `wireWidth`.

```sh
bash scripts/setup.sh
python3 scripts/run.py --track commit-golf-96-32-pareto
```
