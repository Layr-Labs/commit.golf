# Commit Golf Pareto Candidate (`65,322` B)

This submission targets the `pareto` track of `eigenlabs/commit-golf` with a formally certified 24-level Merkle vector commitment over the 512-to-256 bit compression oracle (`LENGTH = 2^24`, `BATCH = 128`, `120`-bit binding and statistical hiding).

## Claimed Bounds (`claim.json`)

| Metric | Bound | Notes |
| --- | ---: | --- |
| `proofBytes` | `65,322` | Worst-case 128-position opening size in bytes |
| `commitCycles` | `8,136,927,587` | Exact worst-case commit machine cycles |
| `openingCycles` | `650,000` | Certified worst-case 128-position opening cycles |

## Construction Summary

- **Leaf hashing and 120-bit salts:** Each leaf absorbs a 120-bit uniform private salt, its 24-bit index, and its 256-byte entry across 8 chained 512-to-256 compression calls, followed by a 4-round domain-separated hardening chain (`harden4`) reduced modulo `17 * 2^229` (`< 2^234`).
- **Hardened lower levels and 31-byte cap:** Tree heights `0..16` use 31-byte packed children (`packPair31`) followed by `harden4` and modular reduction modulo `17 * 2^229`. Tree heights `17..23` use a single `packPair31` compression call masked to 248 bits (`mask248`) for internal cap nodes and unmasked 256-bit output at the root (`height = 24`).
- **Mixed-radix batch proof encoding:** Openings deduplicate sibling nodes along the 128-leaf Octopus tree (`OctopusSpec.lean`). Each lower-level sibling (`< 17 * 2^229`) splits into 28 low bytes, 5 middle bits packed at 5 bits per value (`unpack5`), and a base-17 top digit packed 11 digits per 45-bit chunk (`MixedRadixSpec.lean`). Cap siblings are stored as 31-byte values, and each opened leaf carries its 15-byte salt.

## Module Structure (`CommitGolfCandidate/`)

- **Specification and security reductions:** `MixedRadixSpec.lean`, `OctopusSpec.lean`, `HardenedBinding.lean`, `DirectHiding120.lean`, `SpecScheme.lean`, and `HidingProof.lean` prove perfect completeness, query budgets, `<= q / 2^120` position binding, and statistical hiding against adaptive two-stage adversaries.
- **RV64IM machine verification:** `Programs.lean`, `SubroutineProofs.lean`, `LeafSubroutineProof.lean`, `CommitProof.lean`, `OpeningProof.lean`, `CheckDecode.lean`, `CheckParse.lean`, and `CheckProof.lean` prove exact execution equivalence, cycle bounds, proof-byte bounds, and termination for all three submitted images in `programs.json`.
- **Certificate assembly:** `SecurityBridge.lean` and `Solution.lean` assemble `CommitGolf.Challenge.certificate` and `CommitGolf.Challenge.submission_matches_artifact` directly against `CommitGolf.Artifact.submission`.

## Attribution

Retained baseline infrastructure modules (`CompressionROM.lean`, `CompressionSampling.lean`, `Counting.lean`, `CountingCoins.lean`, `Execution.lean`, `InputMemory.lean`, `Memory.lean`, `Probability.lean`, `QueryBudget.lean`, and `WriteMemory.lean`) are adapted from the `eigenlabs/commit-golf` repository under the Apache License, Version 2.0.
