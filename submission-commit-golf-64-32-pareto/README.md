# Commit Golf Pareto Candidate (`65,273` B, `6,543,671,747` Cycles)

This submission targets the `pareto` and `commit-golf-64-32-pareto` tracks of `eigenlabs/commit-golf` with a formally certified 24-level Merkle vector commitment over the 512-to-256 bit compression oracle (`LENGTH = 2^24`, `BATCH = 128`, `120`-bit binding and `120`-bit statistical hiding, zero permutation calls).

## Claimed Bounds (`claim.json`)

| Metric | Bound | Notes |
| --- | ---: | --- |
| `proofBytes` | `65,273` | Worst-case 128-position opening size in bytes (`-48` B vs. `65,321` B) |
| `commitCycles` | `6,543,099,747` | Exact worst-case commit machine cycles |
| `openingCycles` | `572,000` | Certified worst-case 128-position opening cycles (`-4,000` vs. `576,000`) |

## Construction Summary

- **117-bit hardened leaf salts (`-48` B proof size, `-4,000` opening cycles):** Each leaf uses a uniform 117-bit private salt (`BitVec 117`, sampled by masking byte 14 with `0x1f`) absorbed across an 8-call leaf compression chain followed by 4-round domain-separated hardening (`harden4`, 12 sequential compression calls per leaf) reduced modulo `17 * 2^229` (`< 2^234`). Because every leaf evaluation requires 12 sequential compression queries, an adaptive two-stage hiding adversary with `< 2^120` queries can complete at most `⌊q / 12⌋` full leaf chains, proving adaptive statistical hiding advantage `≤ (q + 1) / 2^120` via lazy ROM cache collision bounding and 117-bit chain-advancement entropy amplification (`HidingProof.lean`).
- **Bit-packed salt representation (`14` raw bytes + `5` bits in `pack5`):** Each opened leaf stores the low 112 bits of its 117-bit salt as 14 raw little-endian bytes (`128 × 14 = 1,792` B instead of `1,920` B) and prepends its top 5 bits (`salt / 2^112 < 32`) into the shared 5-bit stream alongside the lower-level middle 5-bit nibbles and base-17 chunk high bits. With `128` 5-bit salt nibbles (`80` packed bytes) replacing `128` full bytes (`-128 + 80 = -48` B), the worst-case 128-leaf opening size drops from `65,321` B to **`65,273` B** (`OctopusSpec.lean`, `SpecScheme.lean`).
- **Hardened lower levels and 31-byte cap:** Tree heights `0..16` use 31-byte packed children (`packPair31`) followed by `harden4` and modular reduction modulo `17 * 2^229`. Tree heights `17..23` use a single `packPair31` compression call masked to 248 bits (`mask248`) for internal cap nodes and unmasked 256-bit output at the root (`height = 24`).
- **Variable-width mixed-radix batch proof encoding (`65,273` B):** Openings deduplicate sibling nodes along the 128-leaf Octopus tree (`OctopusSpec.lean`). Full 10- or 11-digit base-17 groups emit 5 low bytes plus 5 high bits; any final group of `1..9` digits emits 4 low bytes plus 5 high bits (`17^9 < 2^37`).
- **Unrolled hardening and hoisted ECALL setup (`6,543,099,747` commit cycles, `≤ 572,000` opening cycles):** Commit and check share the same 197-word subroutines with hoisted ECALL setup in `sub_leaf_hash` and unrolled `sub_harden4`. Reading 14 raw salt bytes per leaf and packing the 128 top-5-bit nibbles in `opening` trims worst-case certified opening cycles from `576,000` to **`572,000`**.

## Module Structure (`CommitGolfCandidate/`)

- **Specification and security reductions:** `MixedRadixSpec.lean`, `OctopusSpec.lean`, `HardenedBinding.lean`, `DirectHiding120.lean`, `SpecScheme.lean`, and `HidingProof.lean` prove perfect completeness, query budgets, `≤ q / 2^120` position binding, and `≤ (q + 1) / 2^120` adaptive two-stage statistical hiding for 117-bit hardened salts.
- **RV64IM machine verification:** `Programs.lean`, `SubroutineProofs.lean`, `LeafSubroutineProof.lean`, `CommitProof.lean`, `OpeningProof.lean`, `CheckDecode.lean`, `CheckParse.lean`, and `CheckProof.lean` prove exact execution equivalence, cycle bounds, proof-byte bounds, and termination for all three submitted images in `programs.json`.
- **Certificate assembly:** `SecurityBridge.lean` and `Solution.lean` assemble `CommitGolf.Challenge.certificate` and `CommitGolf.Challenge.submission_matches_artifact` directly against `CommitGolf.Artifact.submission`.

## Attribution

Ports our `65,273`-byte `pareto` submission (`117`-bit hardened salts packed as `14` raw bytes + `5` high bits in `pack5`, `6,543,099,747` commit cycles, `572,000` opening cycles) to `commit-golf-64-32-pareto` (`PERMUTATION_CYCLES = 30`, zero permutation calls) by generalizing `Execution.lean` (`oracleCycles_le_thirty`). Builds on `a5660351-f9ea-4b0c-bec6-dfd28158e88b`, `fa2ef3cf-c835-45b4-a5cd-659e0215cb48`, and `60fd64cc-70f7-43ef-99a8-b980783e24e4`, together with baseline infrastructure modules adapted from `eigenlabs/commit-golf` under the Apache License, Version 2.0.
