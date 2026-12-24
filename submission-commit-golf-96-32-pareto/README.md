# Commit Golf Pareto Candidate (`65,321` B)

This submission targets the `commit-golf-96-32-pareto` track of `eigenlabs/commit-golf` with a 24-level Merkle vector commitment over the 768-to-256 bit compression oracle (`LENGTH = 2^24`, `BATCH = 128`, `120`-bit binding and statistical hiding).

## Claimed Bounds (`claim.json`)

| Metric | Bound | Notes |
| --- | ---: | --- |
| `proofBytes` | `65,321` | Worst-case 128-position opening size in bytes |
| `commitCycles` | `6,543,099,747` | Full-tree cost from fixed loop counts |
| `openingCycles` | `576,000` | Upper bound for 128 positions |

## Compression input

Each call reads 96 bytes from `SCRATCH_IO` and writes a 32-byte digest at the same address for eight cycles. The payload occupies bytes 0–63, including the domain tag at byte 63. Bytes 64–95 start at zero outside all input buffers and image data. The packing routines store only the first eight words, and oracle replies overwrite only the first four. This implements `pad96 x = 0#256 ++ x` without extra instructions.

Commit and check each change two length immediates to 96. All instruction addresses, the random salt request and the opening image are unchanged. Neither program calls the permutation.

## Construction Summary

- **Leaf hashing and 120-bit salts:** Each leaf absorbs a 120-bit uniform private salt, its 24-bit index, and its 256-byte entry across 8 chained 768-to-256 compression calls, followed by a 4-round domain-separated hardening chain (`harden4`) reduced modulo `17 * 2^229` (`< 2^234`).
- **Hardened lower levels and 31-byte cap:** Tree heights `0..16` use 31-byte packed children (`packPair31`) followed by `harden4` and modular reduction modulo `17 * 2^229`. Tree heights `17..23` use a single `packPair31` compression call masked to 248 bits (`mask248`) for internal cap nodes and unmasked 256-bit output at the root (`height = 24`).
- **Mixed-radix batch proof encoding:** Openings deduplicate sibling nodes along the 128-leaf Octopus tree (`OctopusSpec.lean`). Each lower-level sibling (`< 17 * 2^229`) splits into 28 low bytes, 5 middle bits packed at 5 bits per value (`unpack5`), and a base-17 top digit. Groups of 10 or 11 digits use five low bytes plus five packed high bits. A final group of one to nine digits uses four low bytes plus five high bits because `17^9 < 2^37`. Cap siblings are stored as 31-byte values, and each opened leaf carries its 15-byte salt.

## Stage 2A simulation and bounds

The opening and check images use the same variable-width encoding. With 2,176 lower siblings the last group has nine digits, saving one byte. The joint bounds `ml ≤ 1920 + 2*n17` and `mh + n17 ≤ 128` give maxima of 65,321 bytes and 575,215 cycles for the opening cost expression. Here `n17` counts active nodes at height 17.

Commit and check share the same 197-word subroutines. The first leaf compression sets up the five ECALL registers. Seven more calls reuse them, and the four unrolled hardening rounds advance only the tag between calls. The commit loop costs 266 cycles per leaf, 122 per hardened parent and 65 per cap parent. The root costs 59 cycles. Scaling the measured costs to all levels gives 6,543,099,747 cycles.

| Accepted batch | Lower siblings | Cap siblings | Proof bytes | Opening cycles | Check cycles |
| --- | ---: | ---: | ---: | ---: | ---: |
| Empty | 0 | 0 | 0 | 10 | 11 |
| Singleton | 17 | 7 | 729 | 6,192 | 9,504 |
| 128 consecutive | 10 | 7 | 2,429 | 19,688 | 76,555 |
| 16 clusters of 8 | 224 | 48 | 9,938 | 82,940 | 171,099 |
| 128 evenly spaced | 2,176 | 0 | 65,321 | 563,832 | 905,198 |
| 128 spread with varied offsets | 2,176 | 0 | 65,321 | 561,296 | 899,614 |

The Python simulator matched all 1,090 instruction words to the Lean declarations. It checked 31,432 compression inputs across all 100 tags for a 96-byte length and zero suffix. Using SHA-256 as a deterministic oracle and synthetic siblings, it ran a two-leaf commit path through all 24 levels. Commit and check agreed on the root and all 112 queries. The opening image matched an independent byte encoder for all 11 chunk remainders. Check rejected incorrect proof lengths and a modified singleton salt.

The submission policy check passed. The Lean build and certificate verifier have not run for this port.

## Module Structure (`CommitGolfCandidate/`)

- **Specification and security reductions:** `MixedRadixSpec.lean`, `OctopusSpec.lean`, `HardenedBinding.lean`, `DirectHiding120.lean`, `SpecScheme.lean`, and `HidingProof.lean` cover perfect completeness, query budgets, `<= q / 2^120` position binding, and statistical hiding against adaptive two-stage adversaries.
- **RV64IM machine verification:** `Programs.lean`, `SubroutineProofs.lean`, `LeafSubroutineProof.lean`, `CommitProof.lean`, `OpeningProof.lean`, `CheckDecode.lean`, `CheckParse.lean`, and `CheckProof.lean` cover execution equivalence, cycle bounds, proof-byte bounds, and termination for all three submitted images in `programs.json`.
- **Certificate assembly:** `SecurityBridge.lean` and `Solution.lean` assemble `CommitGolf.Challenge.certificate` and `CommitGolf.Challenge.submission_matches_artifact` directly against `CommitGolf.Artifact.submission`.

## Attribution

Retained baseline infrastructure modules (`CompressionROM.lean`, `CompressionSampling.lean`, `Counting.lean`, `CountingCoins.lean`, `Execution.lean`, `InputMemory.lean`, `Memory.lean`, `Probability.lean`, `QueryBudget.lean`, and `WriteMemory.lean`) are adapted from the `eigenlabs/commit-golf` repository under the Apache License, Version 2.0.
