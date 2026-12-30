# W64: retain a height-three pair for the opening pass

The original-track RV64 commitment uses a 181,000-word first pass and four
unrolled copies of the 64-group tile. For each group, the left reduction
already produces nodes 4 and 5 side by side. Now they survive in parity-specific
bands instead of being overwritten by the next group. The high bank base doubles
as the scaled loop end. One setup word and one shift per 256 groups pay for the
change. The upper tree and the checker are unchanged.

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

Commitment: 262,068 words, 198,601,582 steps (`15 × 4,369 = 65,535` unified upper-tree sweep, `-118` cycles), 43,470,847 public calls,
502,897,514 cycles including private sampling. Opening bound: 109,816 cycles.
With the same 72,159-byte proof bound this gives 503,007,330 prover cycles and
product 36,296,505,925,470. The two track directories are identical.
