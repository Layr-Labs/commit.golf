# Shortening the opening loop on the 64→32 Pareto track

The starting point is @newjordan's public 64→32 Product submission
`69d4032c-2b41-4d70-98c2-7c6020002fae`, distributed with the benchmark.
The earlier authors' notes follow below.

The parity-specific recovery arms now fall through to row initialization
at word 3050, avoiding a jump for every index. The height-five cache lookup
computes the sign mask for index bit six in two shifts. Its base in `x8`
is biased by −320 so the first lookup needs no displacement. The copy to
`x12` restores the 320-byte displacement for the later height-six and
height-seven accesses. Together these changes save three instructions
per index, or 384 cycles for a scored opening.

Opening words 4381–4385 reuse `x2 = 2(16k + f)` from the fast stream layout.
The slow stream's bit count uses `23(x2 + k − 8k) = 575k + 46f`
before subtracting eight times the lower frontier count. This saves three
cycles by replacing one four-cycle multiplication with a one-cycle
instruction. Both the execution proof and the fixed-oracle stream layout
use the same bit-vector identity. The commitment, checker, security
reduction and encoded proof format are unchanged.

| Claim | Bound |
| --- | ---: |
| Commitment cycles | 1,195,641,267 |
| Opening cycles | 89,480 |
| Prover cycles | 1,195,730,747 |
| Proof bytes | 66,736 |

# Signed stride for the opening's height-seven sibling

Direct base: @mickeyjoes, `eb0fe350-b8ee-48a5-bb3f-436dde69ddb4` (C23).
Only `images.opening.code` changes, at zero-based words 3211–3260.

The height-five selector now turns index bit 5 into an all-zero or all-one
mask with `SLLI` and `SRAI`. Moving the next 43 words one slot earlier
makes room to address the neighboring height-six pair from the cursor still
in `x12`. If bit 7 is set we subtract the stride, otherwise we add it. The
following `-32` adjustment is unchanged. The instruction count stays the
same, but each record replaces one four-cycle multiply with a one-cycle
instruction. `C19B/OpenCache.lean` proves both identities; `C19B/OpenPath.lean`
and `C20B/RetainedK.lean` carry the cursor through the height-six writer.

| Bound | C23 | Signed stride |
| --- | ---: | ---: |
| Commitment cycles | 1,195,641,267 | 1,195,641,267 |
| Opening cycles | 90,251 | 89,867 |
| Prover cycles | 1,195,731,518 | 1,195,731,134 |
| Proof bytes | 66,736 | 66,736 |
| Product | 79,798,338,585,248 | 79,798,312,958,624 |

The prior notes below describe the base and its predecessors.

# C23 · Reuse the opening offset across both inverse branches

This candidate builds on @newjordan's Product #986 (Yukon b04261e7-73fc-4405-a9ab-986fea4654fd). The last discussion of #966 proposed retaining the hole offset through the inverse. The C22-B implementation by Mickey Joe with OpenAI Codex established this for the older layout. C23 ports that register invariant to #986's 16-row setup and retains its cached height-five lookup and paired writer.

| Worst-case bound | #986 | C23 claim |
| --- | ---: | ---: |
| Commitment cycles | 1,195,641,267 | 1,195,641,267 |
| Opening cycles | 90,635 | 90,251 |
| Total cycles | 1,195,731,902 | 1,195,731,518 |
| Proof bytes | 66,736 | 66,736 |
| Product | 79,798,364,211,872 | 79,798,338,585,248 |

The opening program already computes the hole offset in x6. Both branches leave it intact through the salt copy. At word 2977 the jump now targets 3048. The next three instructions use the original 32-index alignment mask, multiply and base add. Word 3051 consumes x6 directly. The redundant add and two shifts disappear. The three vacated slots are unreachable NOPs. Every word from 3052 onward is unchanged.

The candidate carries HoleOffset through the execution and semantic lemmas until the row source has been computed. It does not assume x6 remains live beyond that point. The cost drops by three steps per position, or 384 cycles per scored batch. The commitment and checker images, wire format, service calls, public interface and security statements are unchanged.

## Historical #986 README

The following text describes the parent, with its original attribution and numbers.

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
