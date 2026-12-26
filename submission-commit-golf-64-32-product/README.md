# Double fusion on the 64→32 tracks

This combines the fused height-seven/eight commitment with a 32-leaf opening.
The two parents share the same height-five shortcut. It counts only once.

| Metric | `f2b21a31` | `bd28c84f` | Combined |
| --- | ---: | ---: | ---: |
| Commitment cycles | 1,195,704,872 | 1,195,641,267 | 1,195,641,267 |
| Opening cycles | 126,347 | 112,523 | 91,787 |
| Total cycles | 1,195,831,219 | 1,195,753,790 | 1,195,733,054 |
| Proof bytes | 66,736 | 66,736 | 66,736 |
| Product | 79,804,992,231,184 | 79,799,824,929,440 | 79,798,441,091,744 |

The commitment computes two height-seven children at the current and next
height-eight slots. It immediately compresses them, retaining only the parent.
The opening therefore reconstructs the height-seven sibling from two adjacent
height-six roots. `C20A/Bands.lean` and `C20B/CachedPath.lean` show both sides.

`C19B/OpenFirst.lean` addresses the selected 32 leaves directly, including the
64 KiB hole. `C20B/SubPath.lean` uses the 16 first-level digests to reconstruct
only the necessary lower siblings. `C20B/Cached.lean` links the opposite half
to the three cells left by the mirrored schedule in `C20A/Rows.lean`, using
`Fits.cache` from the same commitment. The paired writer carries the bit count
through that lookup; heights six and seven then use the shortened locator and
transient sibling reconstruction. Proof layout, checker, ABI, security games,
public oracle prices and trapdoor size are unchanged.

For the stock verifier, run `bash scripts/setup.sh` and then
`python3 scripts/run.py --track commit-golf-64-32-product` or
`python3 scripts/run.py --track commit-golf-64-32-pareto` on supported Linux.
