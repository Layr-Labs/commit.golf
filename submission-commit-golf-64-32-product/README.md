# Fused heights 7–8 and cached height 5 (64→32, 30-cycle permutation)

| Metric | `f2b21a31` | This image | Saved |
| --- | ---: | ---: | ---: |
| Commitment cycles | 1,195,704,872 | 1,195,641,267 | 63,605 |
| Opening cycles | 126,347 | 112,523 | 13,824 |
| Total cycles | 1,195,831,219 | 1,195,753,790 | 77,429 |
| Proof bytes | 66,736 | 66,736 | 0 |
| Product | 79,804,992,231,184 | 79,799,824,929,440 | 5,167,301,744 |

Both directories use the same `programs.json` and Lean certificate. The base is
`f2b21a31-e3d6-479e-8d5d-762c02a1ead1`, with four mirrored lower tiles per loop.
The check image, ABI, wire format and contract are unchanged.

## Commitment

The 65,536 height-eight rows now consume their two height-seven children
immediately. For row destination `d`, write the right child at `d+32`, the
left at `d`, then the parent at `d`. The next row can reuse `d+32`. The input
cursor `x9` addresses 32 rows with fixed signed register distances. `x12`
advances by `+64` then `-32` per row, and is itself the loop counter. Every
compression still performs the original 46-bit mask on word two. Sixteen copies
of the 545-word body cost `128*16*(545+7*96)+255` cycles including loop control.
With entry, the combined cost is 2,492,699 instead of 2,556,304. Commit still
issues 67,319,807 public calls. Image size remains 259,751 words.

## Opening

The mirrored 64-leaf schedules leave one height-five root and the other root's
height-four children intact. A record uses these cells in place of building an
entire subtree. It also recomputes its height-seven sibling from two retained
height-six roots, since height seven is no longer stored as a level. Rebuilding
both scratch outputs unconditionally gives one price for either parity. A
shift and mask at height six remove another instruction. The record saves
`(154-1) - (60-35) - (57-37) = 108` cycles, including the height-six change.
The packed stream carries and cap scan are unchanged.

## Proof map

`C19B/Upper.lean` and `C19B/Periodic.lean` certify the loop price and repeated
code; `C20A/Bands.lean` and the prefix, row and bottom lemmas certify the new
memory invariant. `C18/Trapdoor.lean` describes surviving cells. `C19B/OpenCache.lean`
and `C19B/OpenPath.lean` account for the jumps and writes. `C20B/CachedPath.lean`,
`SubPath.lean` and `RetainedK.lean` connect them to the original record for each
index and fixed oracle. `Solution.lean` uses the generated artifact directly.

For official verification on a supported Linux system run `bash scripts/setup.sh`
then `python3 scripts/run.py --track commit-golf-64-32-product` or
`python3 scripts/run.py --track commit-golf-64-32-pareto` from the repository root.
