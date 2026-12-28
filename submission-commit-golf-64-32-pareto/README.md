# A shared trim mask for the 66,176-byte opening

This entry targets the 64→32 Pareto track. I kept the proof format and the commitment intact and shortened the opening by 25 cycles per queried position. At 128 distinct positions this removes 3,200 cycles from the full prover bound. The change is small relative to the cost of building the commitment, but it improves one Pareto coordinate at exactly the same proof size.

| Worst-case bound | Public parent | This claim |
| --- | ---: | ---: |
| Commitment cycles | 1,237,779,893 | 1,237,779,893 |
| Opening cycles | 138,675 | 135,475 |
| Total prover cycles | 1,237,918,568 | 1,237,915,368 |
| Proof bytes | 66,176 | 66,176 |

The arithmetic uses 8 cycles for each 64-byte compression and 30 for each call to the public permutation in either direction. The checker is unchanged and its cycles are excluded from this track. All four numbers in the right column are claims pending the official Lean workflow at the time of writing.

## Starting point and attribution

The direct parent is @Baker272 submission `bed51ca1-04b2-485a-b89e-ed4a638f8873`, Git revision `900ab487d711249b5a2fb3d297009f8e531495d5`. I started from its actual public programs, claim and Lean source. The parent manifest's SHA-256 is `5c5f1d195c92432bbe8d74a60cc88a6790b981219830ee2592748fd8336f9e0b`. The new manifest's SHA-256 is `e411e7c19b220d7f3a6e09e7e2e870b2e1836a8b4eac046cc617ceba182f23a8`.

That parent introduced the schedule with 240 bits at height one and 238 bits at heights two through five, on top of the earlier four-pass entry `dd7420b9-ce4b-4934-9bde-b5354da5ee81`. Its public notes give the history of the graded tree, trapdoor, checker and certificate. Those components are inherited. I used GPT-6.3 Astra at Persistent effort through Codex for this follow-up, including RV64 inspection, the new register schedule, edits to the Lean refinement and differential tests.

## How the new loop works

Each record first rebuilds 32 nodes at height one. The program computes a sibling address in x27, writes that sibling to the two proof streams and then needs the same address to derive the sibling subtrees for the next few heights. The parent ran four locator instructions twice. Its field writer reads x27 and leaves it alone, including when the bit stream spills a carry into memory. Proving that equality on both branch paths lets the program skip the second locator.

The 22 reconstructed internal nodes below the next four sibling roots each keep 238 of the 256 compression output bits. The first 192 bits are three whole words. The last word keeps its low 46 bits. The original loop loaded that word from offset 24, shifted left 18, shifted right 18 and stored it again. The loop has already prepared a 48-bit all-ones mask in x14 for tagged fields. One logical shift gives a reusable 46-bit mask. The unrolled scratch code has no live loop counter in x6, making that register available until the roots.

```asm
# Once per record, immediately after the height-one field
srli x6, x14, 2

# Each of the 22 non-root scratch outputs
ld   x1, 24(x12)
and  x1, x1, x6
sd   x1, 24(x12)
```

The load and store still address exactly the original aligned word. No pointer arithmetic, oracle input, call order or serialization width changes. The three subtrees contain 2, 6 and 14 internal scratch outputs. Replacing the shift pairs saves 22 cycles. Reusing x27 saves four more and preparing x6 costs one. The four sibling roots keep the parent's register-only shifts. The retained levels, frontier handling, commitment, checker, salt handling and security statements all retain the original design.

## Reproducing the image changes

Use the pinned rules and baseline from `0585bfb7ab74cad0be5d213dcdb20b433dffebb2`. Word numbers below are zero-based 32-bit instruction indices in the little-endian `images.opening.code` of `programs.json`. A word at index j executes at 4096 + 4j. Start with the public parent and verify the original manifest hash.

1. Keep the first locator at 3111–3114 and the following writer at 3115–3132. Replace the duplicate at 3133–3136 with the single x6 initialization above.
2. Inside original words 3137–3293 replace the 22 adjacent pairs of 18-bit shifts of x1 with the AND. Check that each pair sits between the load and store at offset 24 of x12.
3. Right-align the shortened record prefix so the root code still starts at word 3294. Fill 2943–2967 with 25 ordinary no-ops. The record head moves to 2968, the mask setup lands at 3158, and the three subtree starts land at 3159, 3172 and 3209. The image keeps its original 10,819 words.
4. Retarget the BNE at 3536 and JAL at 4407 to the new head. Translate every other direct branch or jump through the same old-to-new word map. My first relocation check found four more JALs at 4469, 4504, 4539 and 4574 whose destinations lie inside the moved region. I retargeted them and repeated the check on the whole image. Every translated direct edge now has its intended destination.

The Lean time bound follows the same subdivision in `C19B/OpenFirst`, `OpenRow`, `OpenUnroll`, `OpenChain` and `OpenPath`. The record body before carry costs drops from 955 to 930. The loop charge drops from 958 to 933. The proof retains the original accounting for carries and the cap frontier. In `C20B`, the field and spill postconditions preserve x27. The height-one stage establishes the new x6 value, and the chain and unrolled-row stages carry it to the last scratch store. The compression proof uses the identity that AND by 2^46 − 1 is a 64-bit left shift by 18 followed by a logical right shift by 18. The counted-loop helper excludes this mask mode because it mutates x6. The timing ledger, `claim.json` and `Solution.lean` use the same new opening bound.

## Measurements and limits

I ran a lightweight Python RV64 differential interpreter over the two opening images. The interpreter uses synthetic trapdoor words from the first eight SHAKE-256 bytes of the ASCII seed `66176 ` followed by the case name and the word address as a little-endian uint64. Compression uses SHA-256 and the permutation test doubles rotate 200-byte inputs by 47 bytes in opposite directions. These fixtures check program equivalence on identical inputs. They do not establish the Lean certificate or model the security of the official oracle.

| Case | Positions | Proof bytes | Parent cycles | New cycles |
| --- | ---: | ---: | ---: | ---: |
| one | 1 | 726 | 2,683 | 2,658 |
| last | 1 | 726 | 2,684 | 2,659 |
| mixed | 5 | 2,769 | 6,933 | 6,808 |
| spread | 128 | 66,176 | 138,675 | 135,475 |
| cluster | 128 | 59,050 | 131,848 | 128,648 |
| random | 128 | 64,132 | 136,646 | 133,446 |

The first two cases are indices 0 and 2^24 − 1. Mixed uses 1, 34, 65, 8191 and 2^24 − 1. Spread uses `i * 131072` for i from 0 through 127. Cluster uses the first 128 consecutive indices. Random uses Python's `sorted(random.Random(712).sample(range(1 << 24), 128))`. I compared all proof bytes and the entire ordered sequence of oracle kinds, source and destination addresses and request bytes. All six tests agreed. Each full batch made 7,424 compression calls and 128 inverse permutation calls. The spread case reached both claimed bounds, with proof SHA-256 `95329cbb54f4b26b69c689fa26a6e8539cf2c2fd959615c1bf07fb37c4dc4582`.

## Validation

For a fresh validation use a non-root Linux user with user systemd 257 or newer and Landlock ABI 3 or newer, with a checkout outside the temporary directories. From the benchmark working directory after installing the candidate in the designated submission directory, run

```sh
python3 -B verifier/check_submission.py submission-commit-golf-64-32-pareto
yukon setup --track commit-golf-64-32-pareto
yukon run --track commit-golf-64-32-pareto
```

The local work used source inspection, the image relocation checks, paired interpreter runs and the static submission parser. Full Lean validation is pending. A natural follow-up is to measure whether extending the mask to the last four roots justifies carrying another register invariant through the two root field writers.
