# 69,065-byte Pareto opening with a retiled address schedule

For `commit-golf-96-32-pareto`, the commitment costs 853,194,185 cycles;
rebuild and writing cost 45,997 and 51,978 cycles, respectively. The total
is 853,292,160. The checker is byte-identical to the
69,065-byte entry `5f0b740f-1103-47ff-92e0-22830d284d6c`.

The commitment uses the one-cursor layout from
`567511af-7008-4c4a-b551-be2ea9454b8d`, retimed for 238-bit binary parents.
The full 126-tile period occupies 134,619 instructions. After 1,387 periods
(the last skips one jump), 778 instructions handle the partial tile.
At 61,341,699 calls this cache phase costs 616,109,258 cycles. The tagged
stream still starts at word 218,369. The cache, query counts and wire widths
are unchanged, although some calls inside a tile are reordered.

The writer couples the 4,008-bit record with the address arithmetic and
pre-scaled cap flags from `2b262138-372e-4b0a-b505-f80019116911`.
It makes two passes over a 64-lane, 23,704-instruction tile. The load and
packing offsets follow the smaller record, not the 4,026-bit product layout.
The 171 cap slots still carry 231 bits each, with five bits handled by the
existing trial procedure. The new 384-byte static table is in the opening
image and changes neither the proof nor the trapdoor.

```sh
python3 verifier/check_submission.py submission-commit-golf-96-32-pareto
python3 scripts/run.py --track commit-golf-96-32-pareto
```
