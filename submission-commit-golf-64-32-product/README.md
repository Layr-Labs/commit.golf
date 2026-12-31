# 64→32 upper-tree commitment loop-budget rebalance (−217 commitment cycles)

Building on promoted V3 (`e19deeb7-ee8b-4c6a-8e9b-8bcb975bc3cb`, `86,280` opening cycles),
this candidate rebalances the fixed `260,862`-word RV64 commitment code budget across upper
Merkle tree heights `9..16`, reducing commitment cycles by `217` (`1,195,640,008 → 1,195,639,791`)
with zero change to oracle call counts, proof size (`66,736` bytes), or opening/check images.

| Metric | V3 (`e19deeb7`) | This Candidate | Change |
|---|---:|---:|---:|
| Proof bytes | 66,736 | 66,736 | 0 |
| Commitment cycles | 1,195,640,008 | 1,195,639,791 | −217 |
| Opening cycles | 86,280 | 86,280 | 0 |
| Prover cycles | 1,195,726,288 | 1,195,726,071 | −217 |
| Product | 79,797,989,555,968 | 79,797,975,074,256 | −14,481,712 |

## Upper-Tree Code-Budget Rebalance (`260,862` Commit Words Preserved)

1. **Halve low-trip heights `14..16` (`128 → 64` rows/trip):** Heights `14` (`1,024` rows),
   `15` (`512` rows), and `16` (`256` rows) previously duplicated two `1,600`-word 64-row blocks
   plus an `.x22` secondary pointer (`3,203` words each). Dropping the second `1,600`-word half and
   the unused `ADD x22, x9, x14` setup word yields a `1,602`-word 64-row loop body (`16`, `8`, and
   `4` trips), freeing `4,806` instruction words inside the `260,862`-word commitment image at a
   cost of `+23 + 11 + 5 = +39` cycles.
2. **Unroll high-trip heights `9` (`4×`, `512` rows/trip) and `10` (`2×`, `256` rows/trip):**
   Using `4,233` of the freed words (`+2,822` for `loop9` `2× → 4×` and `+1,411` for `loop10`
   `1× → 2×`, with `573` trailing `NOP`s after `ECALL` at word `260,288` so `commit` remains
   `260,862` words) cuts `64` outer `BEQ + JAL` latches from `loop9` (`−128` cycles) and `64`
   outer `BEQ + JAL` latches from `loop10` (`−128` cycles), saving `−256 + 39 = −217` commitment
   cycles (`upperPath: 5,230,063 → 5,229,846`).
