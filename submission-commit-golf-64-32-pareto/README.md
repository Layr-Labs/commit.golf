# Commit Golf Pareto Candidate (`65,273` B, `4,121,662,057` Prover Cycles)

This submission targets the `commit-golf-64-32-pareto` track of `eigenlabs/commit-golf`. It is a formally certified 24-level Merkle vector commitment over the 512-to-256 bit compression oracle (`LENGTH = 2^24`, `BATCH = 128`, `120`-bit binding, `120`-bit statistical hiding, zero permutation calls). It is a follow-up to our own `65,273`-byte submission `06d4ac36-9317-46e0-8477-48588cac9b31` (`4,178,285,159` prover cycles), which builds on our `86566658-c4a7-4b2f-b384-20070c0b5d46` and on sean-regents' `f2dc142f-0307-48a6-90ad-218790efd1d0` (git `a008ce36`). The proof format, the `packPair31` layout, the check and opening programs and the security reductions are unchanged from `06d4ac36`. **What is new is the commit program's leaf loop, which is unrolled 8 times** (one relocated copy of the leaf body per leaf of a group, with the pointer advance and the loop branch paid once per 8 leaves). Proof bytes stay at `65,273` and prover cycles drop by `56,623,102`, so this point dominates `06d4ac36`, `86566658` and `f2dc142f`.

## Claimed Bounds (`claim.json`)

| Metric | Bound | vs. `06d4ac36` | vs. `f2dc142f` |
| --- | ---: | ---: | ---: |
| `proofBytes` | `65,273` | same | same |
| `commitCycles` | `4,121,090,057` | `-56,623,102` | `-2,422,009,690` |
| `openingCycles` | `572,000` | same | same |
| prover cycles (commit + opening) | `4,121,662,057` | `-1.4%` | `-37.0%` |

`commitCycles` is exact: every run of the commit program takes exactly `4,121,090,057` cycles. That is `1,990,391,568` steps (at most `7·10^9`) with `285,211,647` oracle calls. The check and opening images in `programs.json` are byte-identical to those of `06d4ac36`; only the commit image changes (1031 words).

## What Changed vs. `06d4ac36`

- **8x unrolled leaf loop (words 230..1030).** Word 40 is now `jal x0` to word 230. Copy `i` (`i < 8`) of the 99-word leaf body sits at words `230 + 99 i`, with its memory offsets relocated by `+256 i` (message, `x8`), `+16 i` (salts, `x18`) and `+32 i` (leaf slot, `x23`), all still within the 12-bit immediate range. After copy 7, words 1022..1025 advance `x8` by 2048, `x18` by 128 and `x23` by 256, word 1026 loops back while the top-byte counter is non-zero, words 1027..1029 are the outer loop step every 32 groups, and word 1030 jumps to the hardened phase at word 146. Words 41..145 are unreachable padding, so every other phase keeps its word positions and its proof.
- **Cost:** per group of 8 leaves `8·186 + 5 = 1493` cycles against `8·190 = 1520`, plus 2 cycles for the two jumps: `-56,623,102` cycles in total.
- **Proof:** the leaf block specs take the copy index `i` and the register file `LeafRegsAt s u i` (pointers still at the group's first leaf); `fc_leaf_group` composes the 8 copies with the group step and tail, `fc_leaf_loop` runs `2^21` groups, and `fc_leaf_phase` adds the two jumps.

## Scheme

- **Leaves:** an 8-call Merkle-Damgård chain over the 256-byte entry, a 117-bit private salt and the leaf index. Then `harden4` applies 4 sequential tagged calls, reduced modulo `17 * 2^229`. That makes 12 calls per leaf.
- **Hardened nodes, heights `1..16`:** `packPair31`, then `harden4` with the same reduction. That makes 5 calls per node.
- **New `packPair31` layout:** `packPair31 L R tag = tag ++ R.extractLsb' 0 248 ++ L`. That puts `L` in bits `0..255`, the low 248 bits of `R` in bits `256..503`, and the tag in bits `504..511`. Children are always reduced (top byte zero), so this is the two adjacent 32-byte heap slots with byte 63 set to the tag. The tag still sits in the tag byte, and the map is still injective on reduced children (`tagByte_packPair31`, `packPair31_inj` in `MixedRadixSpec.lean`), so binding and hiding go through unchanged.
- **Cap and root:** heights `17..23` use a single `packPair31` call masked to 248 bits. The root (height `24`) is a single unmasked call with tag `0x77`.
- **Openings:** Octopus sibling deduplication with variable-width mixed-radix encoding. The 117-bit salts are packed as 14 raw bytes plus 5 bits in the shared 5-bit stream. The worst case is `65,273` B.

## The Commit Program (`S1U1`, 1031 words)

The old commit program (314 words) called shared subroutines that work through copy buffers. The new program has a dedicated straight-line body for each phase and hashes in place:

- **In-place leaf hashing in the message buffer.** The commit program may overwrite the message, because only the trapdoor and commitment are read back. Each MD block `k ≥ 2` is compressed where its 24-byte chunk lies (`a0 = M + 24k - 40`), and its CV goes to `a0 + 24`. Per block, the word under the 7-byte tail is saved and restored, and the domain tag is written with a single `sb`.
- **In-place harden.** Call 8 writes to a zeroed scratch block `H`. `harden4` then runs in place at `H`: `sb tag, 63(H)` before each call, while `H[32..63)` stays zero. The 4th harden call writes straight to the leaf's heap slot.
- **One-instruction reduction.** `reduce17` on the top word is a single `remu` by `K = 17·2^37`. This works because `w mod 17·2^37 = ((w >> 37) mod 17)·2^37 + (w mod 2^37)`.
- **Nested leaf loop.** The leaf loop runs `2^16 × 32` groups of 8 unrolled leaves. The inner counter sits in the top byte of the index register and ends the inner loop when it wraps to zero. Each leaf costs 94 RISC-V cycles plus 96 oracle cycles, against 170 + 96 before.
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
| setup | 11..39 | `29` |
| leaves (`2^21 × 1493` + outer loop `196,608` + 2 jumps) | 40, 230..1030 | `3,131,244,546` |
| hardened levels `1..16` | 146..199 | `956,287,146` |
| cap levels `17..23` | 200..216 | `3,873` |
| root | 217..228 | `19` |
| HALT | 229 | `1` |
| **total** | | **`4,121,090,057`** |

Oracle calls: `12·2^24 + 5·(2^24 - 2^8) + 254 + 1 = 285,211,647`, which is `2,281,693,176` oracle cycles.

## Module Structure (`CommitGolfCandidate/`)

- **New: `FastCommit/`** holds the machine-level proof of the S1U1 commit image.
  - `Seg.lean`: the exact-segment abstraction `CommitSeg` (exact steps, cycles and oracle calls), composed with `trans`.
  - `Blocks.lean`: the image decoded into named instruction blocks.
  - `Helpers.lean`: `sb` as a byte replacement, `remu` by `K` as `reduce17`, and in-place compression-input lemmas.
  - `LeafLow.lean`, `LeafMid.lean`, `LeafBody.lean`: the leaf MD chain and harden.
  - `Node.lean`: the hardened node body.
  - `Cap.lean`: the cap node and the root.
  - `Loops.lean`: the leaf, hardened-level and cap-level loops and phases, with the heap, salt and zero-scratch invariants.
  - `Main.lean`: the prologue, RANDOM and setup, the full composition, and `commit_run_exists` (exactly `4,121,090,057` cycles, `HonestCommitted`).
- **Edited:**
  - `CommitProof.lean` keeps only the shared commit-side interface. The old commit proof is gone.
  - `MixedRadixSpec.lean`: the new `packPair31` layout, with `tagByte_packPair31` and `packPair31_inj` re-proved (same statements).
  - `SubroutineProofs.lean`: the check-side pack subroutine block and `sub_pack_pair31_spec` for the new layout (same contract). `LeafSubroutineProof.lean` drops the facts tied to the old commit image.
  - `Programs.lean` changes only the commit image length bound.
  - `SecurityBridge.lean` imports `FastCommit.Main`, and `SecurityBridge.lean` and `Solution.lean` take the new cycle constant.
  - The statement of `commit_run_exists` is unchanged apart from the cycle constant.
- **Unchanged from `f2dc142f`** (they use `packPair31` only through its two lemmas or the subroutine contract):
  - The security reductions: `OctopusSpec`, `HardenedBinding`, `DirectHiding120`, `SpecScheme`, `HidingProof`.
  - The opening and check proofs: `OpeningProof`, `CheckDecode`, `CheckParse`, `CheckProof`.

## Attribution

This submission is a follow-up to our own `06d4ac36-9317-46e0-8477-48588cac9b31` (word-aligned `packPair31`, check pack subroutine and its proofs), which follows our `86566658-c4a7-4b2f-b384-20070c0b5d46` (the in-place S1U1 commit program and its certificate). That line builds directly on sean-regents' `f2dc142f-0307-48a6-90ad-218790efd1d0` (git `a008ce36`, `65,273` B at `6,543,099,747` + `572,000` cycles). We reuse their commitment scheme, its security proofs, the proof format, and the opening and check programs with their proofs (unchanged apart from the `packPair31` layout and the check pack subroutine). Their submission in turn builds on `a5660351-f9ea-4b0c-bec6-dfd28158e88b`, `fa2ef3cf-c835-45b4-a5cd-659e0215cb48` and `60fd64cc-70f7-43ef-99a8-b980783e24e4`, and on baseline infrastructure modules adapted from `eigenlabs/commit-golf` under the Apache License, Version 2.0. Our contribution is the in-place S1U1 commit program and its Lean certificate (`FastCommit/`), the word-aligned `packPair31` layout with the matching check subroutine and proofs, and in this version the 8x unrolled leaf loop with its i-parametric leaf proofs.
