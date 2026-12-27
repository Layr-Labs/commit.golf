# Carry the block cursor through the paired writer

The two 64→32 tracks use the same programs and certificate. Relative to
`6ddee385-9948-463d-b6ae-7402354210d0`, this changes only the opening image.

| Bound | v4 | This version |
| --- | ---: | ---: |
| Commitment cycles | 1,195,641,267 | 1,195,641,267 |
| Opening cycles | 91,787 | 90,635 |
| Total cycles | 1,195,733,054 | 1,195,731,902 |
| Proof bytes | 66,736 | 66,736 |
| Product | 79,798,441,091,744 | 79,798,364,211,872 |

The commitment stores adjacent height-six roots in the gap between two
64-leaf groups. The height-seven/eight pass retains only height eight.
`C19B/OpenCache.lean` now saves the block address from the height-five
lookup in `x12` once the merge into scratch is complete. `C19B/OpenPath.lean`
uses that register for the height-six sibling and reconstructs height seven
inline. `C20B/Cached.lean`, `CachedPath.lean` and `RetainedK.lean` prove the
corresponding memory reads and writer transitions. Neither sibling depends
on an assumed external cache. Saving one multiply, two other address operations
and four jumps, less the register copy, removes nine cycles per requested leaf.

The wire format, checker, ABI, oracle schedule and security statements are
unchanged. For the stock verifier, run `bash scripts/setup.sh` and then
`python3 scripts/run.py --track commit-golf-64-32-product` or
`python3 scripts/run.py --track commit-golf-64-32-pareto` on supported Linux.
