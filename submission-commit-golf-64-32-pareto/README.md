# Commit Golf Pareto Candidate (`65,273` B, `4,178,285,159` Prover Cycles)

This submission targets the `commit-golf-64-32-pareto` track of `eigenlabs/commit-golf`. It is a formally certified 24-level Merkle vector commitment over the 512-to-256 bit compression oracle (`LENGTH = 2^24`, `BATCH = 128`, `120`-bit binding, `120`-bit statistical hiding, zero permutation calls). It is a follow-up to our own `65,273`-byte submission `86566658-c4a7-4b2f-b384-20070c0b5d46` (`4,614,492,773` prover cycles), which in turn builds on sean-regents' `f2dc142f-0307-48a6-90ad-218790efd1d0` (git `a008ce36`). The proof format, the opening program and the security reductions are unchanged. **What is new is the byte layout of the internal-node input `packPair31`**, which is now word-aligned so the commit program builds it with a single `sb` instead of a 28-instruction shift-and-restore. The check program's pack subroutine is updated to the new layout at the same length and cost, and the commit program and its proof are updated to match. Proof bytes stay at `65,273` and prover cycles drop by `436,207,614` (`-9.5%`), so this point dominates `86566658` and `f2dc142f`.

## Claimed Bounds (`claim.json`)

| Metric | Bound | vs. `86566658` | vs. `f2dc142f` |
| --- | ---: | ---: | ---: |
| `proofBytes` | `65,273` | same | same |
| `commitCycles` | `4,177,713,159` | `-436,207,614` | `-2,365,386,588` |
| `openingCycles` | `572,000` | same | same |
| prover cycles (commit + opening) | `4,178,285,159` | `-9.5%` | `-36.1%` |

`commitCycles` is exact: every run of the commit program takes exactly `4,177,713,159` cycles. That is `2,047,014,670` steps (at most `7·10^9`) with `285,211,647` oracle calls. The opening image in `programs.json` is byte-identical to that of `f2dc142f`. The check image differs only in its pack subroutine (words `533..567`), which keeps the same length, step count and cycle count.

## Scheme

- **Leaves:** an 8-call Merkle-Damgård chain over the 256-byte entry, a 117-bit private salt and the leaf index. Then `harden4` applies 4 sequential tagged calls, reduced modulo `17 * 2^229`. That makes 12 calls per leaf.
- **Hardened nodes, heights `1..16`:** `packPair31`, then `harden4` with the same reduction. That makes 5 calls per node.
- **New `packPair31` layout:** `packPair31 L R tag = tag ++ R.extractLsb' 0 248 ++ L`. That puts `L` in bits `0..255`, the low 248 bits of `R` in bits `256..503`, and the tag in bits `504..511`. Children are always reduced (top byte zero), so this is the two adjacent 32-byte heap slots with byte 63 set to the tag. The tag still sits in the tag byte, and the map is still injective on reduced children (`tagByte_packPair31`, `packPair31_inj` in `MixedRadixSpec.lean`), so binding and hiding go through unchanged.
- **Cap and root:** heights `17..23` use a single `packPair31` call masked to 248 bits. The root (height `24`) is a single unmasked call with tag `0x77`.
- **Openings:** Octopus sibling deduplication with variable-width mixed-radix encoding. The 117-bit salts are packed as 14 raw bytes plus 5 bits in the shared 5-bit stream. The worst case is `65,273` B.

## The Commit Program (`S1U1`, 230 words)

The old commit program (314 words) called shared subroutines that work through copy buffers. The new program has a dedicated straight-line body for each phase and hashes in place:

- **In-place leaf hashing in the message buffer.** The commit program may overwrite the message, because only the trapdoor and commitment are read back. Each MD block `k ≥ 2` is compressed where its 24-byte chunk lies (`a0 = M + 24k - 40`), and its CV goes to `a0 + 24`. Per block, the word under the 7-byte tail is saved and restored, and the domain tag is written with a single `sb`.
- **In-place harden.** Call 8 writes to a zeroed scratch block `H`. `harden4` then runs in place at `H`: `sb tag, 63(H)` before each call, while `H[32..63)` stays zero. The 4th harden call writes straight to the leaf's heap slot.
- **One-instruction reduction.** `reduce17` on the top word is a single `remu` by `K = 17·2^37`. This works because `w mod 17·2^37 = ((w >> 37) mod 17)·2^37 + (w mod 2^37)`.
- **Nested leaf loop.** The leaf loop runs `2^16 × 256` iterations. The inner counter sits in the top byte of the index register and ends the inner loop when it wraps to zero. Each leaf costs 94 RISC-V cycles plus 96 oracle cycles, against 170 + 96 before.
- **In-place hardened nodes (new in this version).** The two children of node `j` are contiguous in the heap and the new layout matches them byte for byte, so the pack is `sb tag, 63(P)`, the call, then `sb x0, 63(P)`:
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
| leaves (`2^24 × 190` + outer loop `196,608`) | 40..145 | `3,187,867,648` |
| hardened levels `1..16` | 146..199 | `956,287,146` |
| cap levels `17..23` | 200..216 | `3,873` |
| root | 217..228 | `19` |
| HALT | 229 | `1` |
| **total** | | **`4,177,713,159`** |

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
  - `Main.lean`: the prologue, RANDOM and setup, the full composition, and `commit_run_exists` (exactly `4,177,713,159` cycles, `HonestCommitted`).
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

This submission is a follow-up to our own `86566658-c4a7-4b2f-b384-20070c0b5d46` (the in-place S1U1 commit program and its certificate). That submission builds directly on sean-regents' `f2dc142f-0307-48a6-90ad-218790efd1d0` (git `a008ce36`, `65,273` B at `6,543,099,747` + `572,000` cycles). We reuse their commitment scheme, its security proofs, the proof format, and the opening and check programs with their proofs (unchanged apart from the `packPair31` layout and the check pack subroutine). Their submission in turn builds on `a5660351-f9ea-4b0c-bec6-dfd28158e88b`, `fa2ef3cf-c835-45b4-a5cd-659e0215cb48` and `60fd64cc-70f7-43ef-99a8-b980783e24e4`, and on baseline infrastructure modules adapted from `eigenlabs/commit-golf` under the Apache License, Version 2.0. Our contribution is the in-place S1U1 commit program and its Lean certificate (`FastCommit/`), and in this version the word-aligned `packPair31` layout with the matching check subroutine and proofs.
