# Convex ROM-budget rebalance and 3-tile first-pass unroll for 64→32

The same candidate targets `commit-golf-64-32-product` and
`commit-golf-64-32-pareto` under 8-cycle compression (`COMPRESSION_INPUT_LENGTH = 512`)
and 30-cycle permutations (`PERMUTATION_CYCLES = 30`). It builds directly on
`newjordan`'s `5011b019-811a-4b41-bebd-a08bbb4bc4b1` (Pareto counterpart
`078a85bc-c34d-4fa7-962a-53ef33c4242e`, derived from `Baker272`'s
`9c1109cf-a9eb-4b50-aef9-2144d39615b7`). The opening program, checker program,
memory layout, oracle call sequence, query schedule, and 66,736-byte proof format
are completely unchanged.

| Metric | Frontier (`5011b019` / `078a85bc`) | Candidate | Delta |
|---|---:|---:|---:|
| Commitment cycles | 1,195,641,244 | 1,195,640,389 | -855 |
| Opening cycles | 87,944 | 87,944 | 0 |
| Total prover cycles | 1,195,729,188 | 1,195,728,333 | -855 |
| Proof bytes | 66,736 | 66,736 | 0 |
| Product score | 79,798,183,090,368 | 79,798,126,031,088 | -57,059,280 |
| Commitment ROM words | 259,751 / 262,144 | 260,862 / 262,144 | +1,111 |

## Method summary

Under the `MAX_PROGRAM_BYTES = 1,048,576` (`262,144` 32-bit instruction words)
cap, the frontier commitment image (`259,751` words) contained `3,583` dead
`NOP` padding words (`20` at `1..20` before `warmEntry`, `3,560` at
`205,876..209,435` between `header7` and `fusionHead`, and `3` trailing `NOP`s
at `259,719..259,721`), `4` single-hop `JAL` trampolines (`0 → 21`,
`jumpG 155,696 → tailG 259,722`, `tailG exit 259,750 → groupsA 155,697`, and
`header7 205,875 → fusionHead 209,436`), and `27,702` tile words in multi-tile copies
of low-trip upper Merkle tree loops (`loop9` at 8 tiles / 32 trips, `W_9 = 1,411`;
`loop10` at 4 tiles / 32 trips, `W_10 = 1,411`; `loop11` at 4 tiles / 16 trips,
`W_11 = 1,795`; and `loop12` at 2 tiles / 16 trips, `W_12 = 1,795`), while
holding the 8,388,608-leaf first pass `p1` at only 2 tiles (`49,152` words,
`2,048` loop trips).

In CommitGolf's RV64 commitment VM, each periodic loop ends in a 2-word latch
(`BEQ r1, r2, 8; JAL x0, off`), paying 2 cycles per taken back-edge (`1`-cycle
untaken `BEQ` + `1`-cycle `JAL`) and 1 cycle on the final exit (`2 * T - 1`
latch cycles across `T` trips):

- Folding `loop9` (`8 → 2` tiles, `-8,466` words, `+192` cycles), `loop10`
  (`4 → 1` tile, `-4,233` words, `+192` cycles), `loop11` (`4 → 1` tile,
  `-5,385` words, `+96` cycles), and `loop12` (`2 → 1` tile, `-1,795` words,
  `+32` cycles) frees `19,879` upper-loop words at `+512` latch cycles, and
  removing the `3,583` dead `NOP` words + `4` `JAL` trampolines frees another
  `3,587` words and saves `-4` cycles (`23,466` total words freed).
- Reinvesting `24,576 + 1 = 24,577` words into `p1` expands `p1` to 3 periodic
  tiles (`73,728` tile words at `11..73,738` + 2-word latch at `73,739..73,740`),
  entered via `10: JAL x0, 196612` (`PC 10 → 49,163`, `+1` cycle) into the third
  tile (`p1First`, 1 partial trip of `2,048` pair blocks) followed by `1,365`
  full 3-tile trips (`1,365 × 6,144 = 8,386,560` blocks, total `1,366` trips vs
  `2,048` trips), cutting `2 × (2,048 - 1,366) = 1,364` `p1` latch cycles
  (`335,548,415 → 335,547,051`, `-1,363` net on `p1` after the entry `JAL`, and
  **`-855` commitment cycles net** across `260,862 < 262,144` words).

Every basic block executes the exact same instruction sequence and oracle calls
(`67,319,807` total calls) on identical memory addresses. `C18/Resources.lean`,
`C19B/{Chunk,Commit,CommitCode,CommitFacts,Global,Linear,Paths,Periodic,PeriodicG,SegC,Tile,Upper}.lean`,
and `C20A/{Bands,HighCode,Leaf,Linear,Passes,Paths,Seg,TileCode,Whole}.lean`
prove the updated PC layout and `1,195,640,389`-cycle commitment bound;
`Solution.lean` connects the generated artifact (`programs.json` SHA-256
`17b04ddd369e96d74ede62dbd1310767b0ddd0973a002e6cff49e65a8cfd7f9f`) to
`CommitGolf.Challenge.certificate`.

```sh
bash scripts/setup.sh
python3 scripts/run.py --track commit-golf-64-32-product
python3 scripts/run.py --track commit-golf-64-32-pareto
```
