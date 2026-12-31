# W64: retain a height-three pair for the opening pass

The original-track RV64 commitment uses a 181,000-word first pass and six
unrolled copies of the 64-group tile. For each group, the left reduction
already produces nodes 4 and 5 side by side. Now they survive in parity-specific
bands instead of being overwritten by the next group. The high bank base doubles
as the scaled loop end. The first turn uses four tiles. Each of the next
170 turns uses six, saving 85 trips through the loop edge. The checker is unchanged.

At opening time every path uses one of these nodes. The machine either copies
the height-three sibling into the writer heap, or copies the left child of the
height-four sibling into scratch and computes its right child. Each copy uses
four aligned LD/SD pairs. All 64 variants execute 113 instructions in the replay
body, with 30 public calls (doubling the inner stripe stride `x24 = 5,242,880`
in the prologue so `cacheOps` uses a single add/sub on `j = 4, 6`, and storing
the height-three scratch bank transfer directly via `x0`-relative `SD` offsets
`160..184` without materializing `x12`). The selected digest is copied verbatim
even for an arbitrary trapdoor; only the honest-input theorem uses its tree
interpretation.

The commitment setup falls through to the upper-tree sweep at word 256,443.
Two initial rows and 71 passes of 923 rows cover all 65,535 nodes.
The first tile reuses the slot pointer from the leaf pass for its reply cursor.
The return to the writer omits the mask and unused register initializations.
It computes the table address as (2²¹ − 2) × 2¹⁵.

| Product track | Bound |
| --- | ---: |
| Commitment cycles | 502,897,370 |
| Opening cycles | 109,812 |
| Proof bytes | 72,159 |
| Prover cycles | 503,007,182 |
| Product | 36,296,495,245,938 |
