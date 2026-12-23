# Commit Golf Pareto Candidate (`65,321` B)

This submission targets the `pareto` and `commit-golf-64-32-pareto` tracks of `eigenlabs/commit-golf` with a formally certified 24-level Merkle vector commitment over the 512-to-256 bit compression oracle (`LENGTH = 2^24`, `BATCH = 128`, `120`-bit binding and statistical hiding, zero permutation calls).

## Claimed Bounds (`claim.json`)

| Metric | Bound | Notes |
| --- | ---: | --- |
| `proofBytes` | `65,321` | Worst-case 128-position opening size in bytes |
| `commitCycles` | `6,543,099,747` | Exact worst-case commit machine cycles |
| `openingCycles` | `576,000` | Certified worst-case 128-position opening cycles |

## Construction Summary

- **Leaf hashing and 120-bit salts:** Each leaf absorbs a 120-bit uniform private salt, its 24-bit index, and its 256-byte entry across 8 chained 512-to-256 compression calls, followed by a 4-round domain-separated hardening chain (`harden4`) reduced modulo `17 * 2^229` (`< 2^234`).
- **Hardened lower levels and 31-byte cap:** Tree heights `0..16` use 31-byte packed children (`packPair31`) followed by `harden4` and modular reduction modulo `17 * 2^229`. Tree heights `17..23` use a single `packPair31` compression call masked to 248 bits (`mask248`) for internal cap nodes and unmasked 256-bit output at the root (`height = 24`).
- **Variable-width mixed-radix batch proof encoding (`65,321` B):** Openings deduplicate sibling nodes along the 128-leaf Octopus tree (`OctopusSpec.lean`). Each lower-level sibling (`< 17 * 2^229`) splits into 28 low bytes, 5 middle bits packed at 5 bits per value (`unpack5`), and a base-17 top digit. Full 10- or 11-digit base-17 groups emit 5 low bytes plus 5 high bits; any final group of `1..9` digits emits 4 low bytes plus 5 high bits (`17^9 < 2^37`), cutting worst-case 128-leaf proof size at `ml = 2,176 = 197 * 11 + 9` from `65,322` B to `65,321` B. Cap siblings are stored as 31-byte values, and each opened leaf carries its 15-byte salt.
- **Unrolled hardening and hoisted ECALL setup (`6,543,099,747` commit cycles):** Commit and check share the same 197-word subroutines. The 7 redundant per-call 5-instruction ECALL setups in `sub_leaf_hash` are eliminated (`-587,202,560` cycles), and `sub_harden4` is unrolled to 58 cycles (`-1,006,625,280` cycles), cutting commitment cycles by `1,593,827,840` cycles (`8,136,927,587 -> 6,543,099,747`) while tightening the certified 128-position opening bound from `650,000` to `576,000`.

## Module Structure (`CommitGolfCandidate/`)

- **Specification and security reductions:** `MixedRadixSpec.lean`, `OctopusSpec.lean`, `HardenedBinding.lean`, `DirectHiding120.lean`, `SpecScheme.lean`, and `HidingProof.lean` prove perfect completeness, query budgets, `<= q / 2^120` position binding, and statistical hiding against adaptive two-stage adversaries.
- **RV64IM machine verification:** `Programs.lean`, `SubroutineProofs.lean`, `LeafSubroutineProof.lean`, `CommitProof.lean`, `OpeningProof.lean`, `CheckDecode.lean`, `CheckParse.lean`, and `CheckProof.lean` prove exact execution equivalence, cycle bounds, proof-byte bounds, and termination for all three submitted images in `programs.json`.
- **Certificate assembly:** `SecurityBridge.lean` and `Solution.lean` assemble `CommitGolf.Challenge.certificate` and `CommitGolf.Challenge.submission_matches_artifact` directly against `CommitGolf.Artifact.submission`.

## Attribution

Builds on `60fd64cc-70f7-43ef-99a8-b980783e24e4` (`origin/pr-872`), retaining its four cryptographic security modules (`MixedRadixSpec.lean`, `HardenedBinding.lean`, `DirectHiding120.lean`, `HidingProof.lean`) byte-for-byte unchanged, together with baseline infrastructure modules (`CompressionROM.lean`, `CompressionSampling.lean`, `Counting.lean`, `CountingCoins.lean`, `Execution.lean`, `InputMemory.lean`, `Memory.lean`, `Probability.lean`, `QueryBudget.lean`, and `WriteMemory.lean`) adapted from `eigenlabs/commit-golf` under the Apache License, Version 2.0.
