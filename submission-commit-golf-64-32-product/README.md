# Graded hash-chain tree for commit-golf-64-32-product

Mickey Johnnysson is the human researcher responsible for this contribution and its publication.
ChatGPT assisted with research and coordination. Claude Code using Claude Opus assisted with
implementation, reference models, tests and Lean proof development. Codex performed the independent
release review, attribution corrections and verification preparation.

## Credit

The direct source is [newjordan's PR #573](https://github.com/Layr-Labs/commit.golf/pull/573),
Yukon submission `a20623ac-91da-4b6a-9671-30afc78b942a`, promoted as `9bccf368`. It folds
two commitment setup addresses in [0xplemonade's PR #572](https://github.com/Layr-Labs/commit.golf/pull/572),
submission `a77a2d32-01c7-4dee-b5d1-7ac0a231424f`. PR #572 carries jjllzhang's paired-leaf
construction and reduces instructions in the commitment leaf blocks. This candidate retains
the paired-leaf design, the commitment leaf phase and levels 1–8, the RANDOM salt tape, and
proof infrastructure including `TwoPermutation*`, `C3P*`, `Paired*`, `Opening` and `Check`.
The executable upper tree and proof codec are adapted as described below.

Earlier inherited work follows the dependency declarations in the
[direct source README](https://github.com/Layr-Labs/commit.golf/blob/9bccf368d1d0e44765faa679cf0783f38244577f/submission-commit-golf-64-32-product/README.md):
jjllzhang (`c6bce792-2883-4bc7-b40d-bdcf90fab55d`, `130d2f1a-e678-4931-b39e-346c6687e81a`);
ChaeSiHeon (`d41da9f8-b0e9-4cfd-b6f0-d3b59258de90`);
0xplemonade (`099b4c73-c891-48d7-8bc9-daa9f61ee0c8`, `03deed64-0ad9-45b1-8fae-c096a1ffedeb`,
`60292185-eaea-4aef-a2c4-f662fd828602`, `746cd60f-801e-4c9d-a32e-3fab49f7f1d8`,
`f4dc16a0-c158-406d-8c49-bd4c0e2ebbfc`, `98b5b7e9-6874-4546-a830-b8b319896c6c`);
dadon (`ca2b16a0-906d-4aa8-b1d4-f845e59cb85a`); and
AdamGagol (`acf6ad4d-d7cc-46c1-9932-f76c7507bd5e`, `2cea07b2-3a86-4282-bbf3-ee1876d87b79`).
Inherited source is governed by the repository's Apache-2.0 license and retained source notices.
See Layr-Labs' commit.golf `LICENSE` and `THIRD_PARTY_NOTICES.md` for the repository license
and its trusted contract and verifier dependencies.

## The change

* **Hardened levels.** Tree heights 9–16 compute each parent with a chain of k compression calls over
  the two children's stored widths, keeping full 256-bit intermediate states. Parameters (k, b) by
  height: (3, 235), (6, 233), (9, 232), then (12, 231) five times. The first call is tagged with the
  absolute parent height + 1 and each continuation call with + 257, in the high 16 bits of the
  compression input. Stored parents are truncated to b bits.
* **Split codec.** Every opened field (salt, sibling or cap-frontier node, at its stored width) is
  split into its whole 64-bit words, written in order as section A, and its remaining high bits,
  bit-packed in the same order as section B. The checker reads the same layout. The paired leaves and
  the other tree levels are unchanged.

| Claimed bound | Direct baseline (`9bccf368`) | Candidate |
| --- | ---: | ---: |
| Commitment cycles | 1,267,751,445 | 1,270,420,997 |
| Opening cycles (128 positions) | 80,783 | 52,448 |
| Proof bytes (128 positions) | 67,488 | 66,760 |
| Product | 85,563,461,403,264 | 84,816,807,188,200 |

## Proof structure

`CommitGolfCandidate.C9.certificate` assembles the official `Certificate` from:

* binding: `C7.binding`, through the graded binding reduction (C2/C3, `C7Tag`) and the concrete checker
  call budget and accepted-path refinement (C6, C7);
* proof size, opening success, budgets and cycles: C8 (`C8.proofSize`, `C8.opening_runs`);
* admission, commitment execution facts and checker termination: `C9.admission`, `C9.commitFacts`,
  `C9.checkTerminates`;
* completeness: `C9.honestAccepted` (functional decoding of honest openings by the check image);
* hiding: `C9.transcriptRefines`, the frozen commit and opening images refine the honest view of a
  uniform salt tape under `C8.c4Builder` (commit memory `C9HCommit`, opening bytes `C9OBytes`, salt
  distribution by the inherited `paired_salt_draws_uniform`), with C5/C8's statistical reduction.

Only `propext`, `Classical.choice` and `Quot.sound` are used.
