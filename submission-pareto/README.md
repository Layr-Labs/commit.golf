# Commit Golf `pareto` Candidate (`65,273` B, `3,601,371,760` Prover Cycles)

This submission targets the `pareto` track of `eigenlabs/commit-golf` (permutation price 8, 64-byte compression). It is a formally certified 24-level Merkle vector commitment over the 512-to-256 bit compression oracle (`LENGTH = 2^24`, `BATCH = 128`, `120`-bit binding, `120`-bit statistical hiding, zero permutation calls). On this board it strictly dominates the min-bytes frontier point, sean-regents' `cac21879-3186-4b52-8049-2c6072258f23` (`65,273` B, `6,543,671,747` prover cycles, git `ffe9c52d`): same proof bytes, `2,942,299,987` fewer prover cycles (`-45.0%`). The scheme, proof format, opening program and all proofs outside the commit path are that submission's (identical to its 64-32 twin `f2dc142f-0307-48a6-90ad-218790efd1d0`); the commit program and leaf layout are our own line on the `commit-golf-64-32-pareto` track: `86566658-c4a7-4b2f-b384-20070c0b5d46`, `06d4ac36-9317-46e0-8477-48588cac9b31`, `5d48bd82-d867-4219-907b-75817c355528` (`4,121,662,057` prover cycles) and the design described below. **What is new is the leaf input layout and an ascending in-place leaf loop.** The 64-byte window of MD call `j` is the previous CV followed directly by the next 28 entry bytes plus a tag byte, so each call reads its input where it already lies in the message buffer and writes its output right below the next chunk. The 8 entry bytes covered by tag bytes are stashed into call 0, which carries the salt and the index. The programs never call the permutation, so every cycle figure is independent of the permutation price; the certificate is the same Lean tree checked against the 8-cycle contract (the only price-dependent lemma, `oracleCycles ≤ 30` in `Execution.lean`, holds a fortiori).

## Claimed Bounds (`claim.json`)

| Metric | Bound | vs. `5d48bd82` (ours, 64-32 track) | vs. `cac21879` (frontier point on this track) |
| --- | ---: | ---: | ---: |
| `proofBytes` | `65,273` | same | same |
| `commitCycles` | `3,600,799,760` | `-520,290,297` | `-2,942,299,987` |
| `openingCycles` | `572,000` | same | same |
| prover cycles (commit + opening) | `3,601,371,760` | `-12.6%` | `-45.0%` |

`commitCycles` is exact: every run of the commit program takes exactly `3,600,799,760` cycles. That is `1,470,101,271` steps (at most `7·10^9`) with `285,211,647` oracle calls. The opening image in `programs.json` is byte-identical to `5d48bd82`. The commit image is new (780 words). The check image changes only in the leaf subroutine (words 374..500), which recomputes leaves with the new layout at the same cost.

## What Changed vs. `5d48bd82`

- **Leaf layout (spec).** `leafCall0Input` and `leafCallJInput` in `MixedRadixSpec.lean` use the layout above. Binding and hiding use the leaf inputs only through `low256Input (leafCallJInput y e j) = y`, the tag bytes and the injectivity of the leaf inputs (`leaf_inputs_determine_entry`), and all three still hold. `HardenedBinding`, `DirectHiding120` and `SpecScheme` compile unchanged. In `HidingProof`, the index extract moves from bit 440 to bit 128 and the salt extract from bit 320 to bit 0. Two cache-injectivity steps now go through a generic lemma (`cache_inj_of_tableExtending_eq'`), which keeps kernel checking cheap. The statements are unchanged.
- **Commit program (780 words).** Setup is words 11..46, and word 47 jumps to the leaf loop at 230. Each 8-leaf group has 8 copies of a 68-word leaf body (`230 + 68 i`, plus one after copy 3 for the mid-group `addi x8, x8, 1024` at word 502). The group step is words 775..777, the loop branch `bne x8, x24` is at 778, and word 779 jumps to the hardened phase at 146.
- **Leaf body (155 cycles, 12 calls).** A 26-instruction setup block writes call 0's low half (salt, index, stash) in place below the entry. Each MD call `j ≥ 1` costs 3 instructions (`sb` of the tag, set `a0`, set `a2`) plus the `ecall`. Then come the harden calls and a 3-instruction `reduce17` with `remu`.
- **Cost:** `8·155 + 5 = 1,245` cycles per group of 8 leaves, against `1,493`.
- **Check side:** the check program's leaf subroutine builds the same inputs. `LeafSubroutineProof.lean` is re-proved for it.

## Scheme

- **Leaves (new layout in this version):** an 8-call Merkle-Damgård chain over the 256-byte entry `E`, a 117-bit private salt and the leaf index. Call 0 reads `salt[0..63] | salt[64..116] | idx | stash | E words 0..2 | E word 3 with its top byte 0` (tag `0x00` in byte 63), where `stash` packs the 8 entry bytes `E[31 + 32b]` (`b = 0..7`). Call `j = 1..7` reads `y_{j-1} | E words 4j..4j+2 | E word 4j+3 with its top byte replaced by the tag j`. The CV stays in the low 256 bits, so `low256Input (call_j input) = y_{j-1}` holds as before, and `leaf_inputs_determine_entry` (MixedRadixSpec) shows the 8 inputs still determine the entry. Then `harden4` applies 4 sequential tagged calls, reduced modulo `17 * 2^229`. That makes 12 calls per leaf.
- **Hardened nodes, heights `1..16`:** `packPair31`, then `harden4` with the same reduction. That makes 5 calls per node.
- **New `packPair31` layout:** `packPair31 L R tag = tag ++ R.extractLsb' 0 248 ++ L`. That puts `L` in bits `0..255`, the low 248 bits of `R` in bits `256..503`, and the tag in bits `504..511`. Children are always reduced (top byte zero), so this is the two adjacent 32-byte heap slots with byte 63 set to the tag. The tag still sits in the tag byte, and the map is still injective on reduced children (`tagByte_packPair31`, `packPair31_inj` in `MixedRadixSpec.lean`), so binding and hiding go through unchanged.
- **Cap and root:** heights `17..23` use a single `packPair31` call masked to 248 bits. The root (height `24`) is a single unmasked call with tag `0x77`.
- **Openings:** Octopus sibling deduplication with variable-width mixed-radix encoding. The 117-bit salts are packed as 14 raw bytes plus 5 bits in the shared 5-bit stream. The worst case is `65,273` B.

## The Commit Program (`S1U1`, 780 words)

The old commit program (314 words) called shared subroutines that work through copy buffers. The new program has a dedicated straight-line body for each phase and hashes in place:

- **In-place ascending leaf hashing in the message buffer.** The commit program may overwrite the message, because only the trapdoor and commitment are read back. With entry `E` at `B + 32`, call 0 reads `[B, B + 64)`, and call `j` reads `[B + 32j, B + 32j + 64)` and writes its CV to `B + 32(j+1)`, over the 32 entry bytes it has just consumed. Before each call, a single `sb` writes the tag into the top byte of the window. The bytes it covers were stashed into call 0.
- **In-place harden.** Call 7 (the 8th MD call) writes to a zeroed scratch block `H`. `harden4` then runs in place at `H`: `sb tag, 63(H)` before each call, while `H[32..63)` stays zero. The 4th harden call writes straight to the leaf's heap slot.
- **One-instruction reduction.** `reduce17` on the top word is a single `remu` by `K = 17·2^37`. This works because `w mod 17·2^37 = ((w >> 37) mod 17)·2^37 + (w mod 2^37)`.
- **Leaf loop.** The leaf loop runs `2^21` groups of 8 unrolled leaves and ends when `x8` reaches `FC_END`. Each leaf costs 59 RISC-V cycles plus 96 oracle cycles, against 90 + 96 in `5d48bd82`.
- **In-place hardened nodes (from `06d4ac36`).** The two children of node `j` are contiguous in the heap and the new layout matches them byte for byte, so the pack is `sb tag, 63(P)`, the call, then `sb x0, 63(P)`:
  - `harden4` then runs in place at the parent's own slot. The next slot is still zero, so it supplies the 31 zero bytes and holds the tag byte.
  - The last node of each level would overwrite its own input. It re-enters the same body once with its output going to `H`, followed by a 4-word copy.
  - Each node costs 17 RISC-V cycles plus 40 oracle cycles, against 43 + 40 in `86566658` and 82 + 40 in `f2dc142f`.
- **Cap and root.** Cap nodes use the same in-place pack, and `sb x0, 31(slot)` applies `mask248`. The root writes its oracle output directly into the commitment buffer.

### Certified Cycle Breakdown

| Phase | Words | Cycles |
| --- | ---: | ---: |
| prologue | 0..9 | `10` |
| RANDOM (`2^28` salt bytes) | 10 | `33,554,433` |
| setup | 11..46 | `36` |
| leaves (`2^21 × 1245` + 2 jumps) | 47, 230..779 | `2,610,954,242` |
| hardened levels `1..16` | 146..199 | `956,287,146` |
| cap levels `17..23` | 200..216 | `3,873` |
| root | 217..228 | `19` |
| HALT | 229 | `1` |
| **total** | | **`3,600,799,760`** |

Oracle calls: `12·2^24 + 5·(2^24 - 2^8) + 254 + 1 = 285,211,647`, which is `2,281,693,176` oracle cycles.

## Module Structure (`CommitGolfCandidate/`)

- **New: `FastCommit/`** holds the machine-level proof of the S1U1 commit image.
  - `Seg.lean`: the exact-segment abstraction `CommitSeg` (exact steps, cycles and oracle calls), composed with `trans`.
  - `Blocks.lean`: the image decoded into named instruction blocks.
  - `Helpers.lean`: `sb` as a byte replacement, `remu` by `K` as `reduce17`, and in-place compression-input lemmas.
  - `LeafLow.lean` (harden and reduce), `LeafBody.lean` (call-0 setup, the MD calls, and the whole 68-word leaf copy).
  - `Node.lean`: the hardened node body.
  - `Cap.lean`: the cap node and the root.
  - `Loops.lean`: the leaf, hardened-level and cap-level loops and phases, with the heap, salt and zero-scratch invariants.
  - `Main.lean`: the prologue, RANDOM and setup, the full composition, and `commit_run_exists` (exactly `3,600,799,760` cycles, `HonestCommitted`).
- **Edited in this version:**
  - `MixedRadixSpec.lean`: the new `leafCall0Input`, `leafCallJInput`, `leafStash` and `leafTail56`, with `leaf_inputs_determine_entry` and the tag and low-half lemmas re-proved (same statements).
  - `HidingProof.lean`: the index and salt extract positions, plus the helper `cache_inj_of_tableExtending_eq'`.
  - `LeafSubroutineProof.lean`: the check-side leaf subroutine for the new layout. `SubroutineProofs.lean` drops the old tail lemmas.
  - `FastCommit/Seg, Blocks, Helpers, LeafLow, LeafBody, Loops, Main`: the new commit image. `LeafMid.lean` is gone.
  - `Programs.lean` and `CommitProof.lean`: the commit image length bound (780).
  - `SecurityBridge.lean` and `Solution.lean`: the new cycle constant. The statement of `commit_run_exists` is unchanged apart from that constant.
- **Unchanged:** `OctopusSpec`, `HardenedBinding`, `DirectHiding120`, `SpecScheme`, `OpeningProof`, `CheckDecode`, `CheckParse`, `CheckProof`, `FastCommit/Node`, `FastCommit/Cap`.

## Attribution

This submission is a follow-up to our own `5d48bd82-d867-4219-907b-75817c355528` (8x unrolled leaf loop), which follows our `06d4ac36-9317-46e0-8477-48588cac9b31` (word-aligned `packPair31`, check pack subroutine and its proofs), which follows our `86566658-c4a7-4b2f-b384-20070c0b5d46` (the in-place S1U1 commit program and its certificate). That line builds directly on sean-regents' `f2dc142f-0307-48a6-90ad-218790efd1d0` (git `a008ce36`, `65,273` B at `6,543,099,747` + `572,000` cycles). We reuse their commitment scheme, its security proofs, the proof format, and the opening and check programs with their proofs (unchanged apart from the `packPair31` layout and the check pack subroutine). Their submission in turn builds on `a5660351-f9ea-4b0c-bec6-dfd28158e88b`, `fa2ef3cf-c835-45b4-a5cd-659e0215cb48` and `60fd64cc-70f7-43ef-99a8-b980783e24e4`, and on baseline infrastructure modules adapted from `eigenlabs/commit-golf` under the Apache License, Version 2.0. Our contribution is the in-place S1U1 commit program and its Lean certificate (`FastCommit/`), the word-aligned `packPair31` layout with the matching check subroutine and proofs, the 8x unrolled leaf loop (`5d48bd82`), and in this version the stash-based ascending leaf layout with its spec, check-side and commit-side proofs.
