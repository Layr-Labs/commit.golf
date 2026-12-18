# Full-width L1–L5 outputs with a 64-leaf node stride

This 96–32 Pareto candidate continues my full-width S8 ladder
(`7c4e1ccc` = L1..L4 full width, `7a062982` = L1..L5) and adds a cheaper leaf
tile. It ultimately adapts the accepted S8 entries `05a54c2e` and
`658eedd6`.

| | L5 without the tile change | this entry |
|---|---:|---:|
| commitment cycles | 903,335,944 | 902,942,731 |
| opening cycles | 187,318 | 187,318 |
| prover cycles | 903,523,262 | 903,130,049 |
| proof bytes | 68,864 | 68,864 |

## Full-width levels

The binary tree keeps full 256-bit outputs for physical levels L1 through
L5 (height indices 0..4): the parent passes for heights 3 and 4 drop the
`sh x0,30(x12)` halfword clear after each compression call. Each record is
3,844 bits (192-bit salt and fifteen siblings) and the field writer costs
156,744 cycles.

## Leaf tile (new in this entry)

The leaf loop hashes 128 leaves per trip (four compression calls per leaf).
Before, every trip ended with 19 control words: 8 message-cursor bumps,
4 row-cursor bumps, 4 node-cursor bumps (`addi x23,x23,1536`), a trip
counter decrement (`addi x20,x20,-1`), `beq x20,x0` and the back-edge `jal`.

Now:

- the node cursor moves by `add x23,x23,x6` with `x6 = 3072` once per 64
  leaves; the node destination immediates become
  `96·((j mod 64)/2) + 32·(j mod 2) − 2048`, which still fit the signed
  12-bit range;
- the trip counter is gone: `x20` holds the final node-cursor value
  (`0x30000000 + x23₀ = 5,100,283,904`) and the latch is `beq x23,x20`.

That leaves 16 control words per trip, saving 3 × 131,072 = 393,216 cycles. The
leaf setup grows from 12 to 15 words (`addi x6,x6,1024`,
`lui x20,0x30000`, `add x20,x20,x23` and one `nop`, so that every word from 5678 on keeps its
address). Net saving: 393,213 cycles.

Lean changes: `Stage3cLeafTile.tileOp` (1,552-word tile at 4126),
`Stage3cLeafAccount` (`tailCount`, `controlPrefix`, `leafPC`, totals
203,423,743 steps / 673,185,791 cycles), `Stage3cPtrLeafGeom`
(`nodeCursor`, `localIndex`, constant `tileCounter`), `LeafRegs.stride3`,
and the tail run in `Stage3cPtrTail`/`Stage3cPtrLeafRun`. The cursor
addresses `absSrc`/`absDst` are unchanged, so the leaf-content and
binding proofs are unchanged.

```sh
bash scripts/setup.sh
python3 scripts/run.py --track commit-golf-96-32-pareto
```
