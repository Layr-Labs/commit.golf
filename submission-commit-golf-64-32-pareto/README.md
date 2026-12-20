# Uniform binary Merkle tree over C18 paired leaves with a shared height-18 layer (Wave 2)

The certificate in `Solution.lean` binds the deployed machine images to
`77,824` proof bytes, `1,218,238,564` commitment cycles, and `106,768` opening cycles
on the `commit-golf-64-32-pareto` track (`1,218,345,332` total prover cycles).

## Construction

- **Leaf layer (`C18`)**: Each leaf index `i ∈ [0, 2^24)` pairs two 64-byte outer
  compression calls (`c3pQ`, `c3pR`) with the middle 1,024 message bits, selected retained
  bits, split 32-bit index tag `(tile i, offset i)`, and 128-bit leaf salt into one
  1,600-bit permutation call (`perm`), masking the low 64 bits of the selected digest
  window by `feed (c3pQ)`. Adjacent indices `2k, 2k+1` share a single 200-byte stored
  permutation output slot (416-byte stride for each pair plus two saved 64-bit `feed`
  words).
- **Opening (`Wave1C`)**: the 18 stored-heap sibling copies (heights 6..23) write at fixed
  displacements `32 * (h - 6)` from one record pointer instead of bumping `x15` after every
  sibling; a single `addi x15, x15, 576` closes the record (`-17` steps per opened position).
- **Opening (`Wave1D`)**: siblings at heights 1..5 are recomputed as just the sibling
  subtree (`2^(h-1)` pair-slot compressions plus in-scratch reductions, `57` compressions per
  position instead of `62`) and the last compression of each writes its digest straight into
  the record at `16 + 32 h`; heights 6..23 are copied from the stored heap at displacement
  `16 + 32 h` from the record base (`openSteps k = 12 + 474 k`, `openCycles k = 12 + 902 k`).
- **Proof format (`Wave2`)**: each opened position (sorted by index) gets a `592`-byte record
  (`16`-byte salt + siblings at heights `0..17`), followed once by the `64` heap nodes at
  height `18` (nodes `64..127`, `2,048` bytes): `592 k + 2048` bytes, `77,824` at `k = 128`.
  The opener copies the layer straight from the stored trapdoor heap
  (`openSteps k = 528 + 402 k`, `openCycles k = 528 + 830 k`). The checker climbs each path
  18 levels, compares against `layer[i >> 18]`, then hashes the layer to the root once
  (`63` compressions) and compares with the commitment (`21 k + 63` oracle calls for `k > 0`,
  none for `k = 0`).
- **Internal tree (`Wave1B`)**: A uniform 256-bit binary compression Merkle tree of
  height `24` over the `2^24` leaf digests replaces the Wave 1A 64-leaf subtree
  reconstruction + graded 16-ary top tree:
  - Commitment computes `2^24 - 1` binary compressions (`16,777,215` calls, dropping
    `671,089` height-1..6 internal compression calls vs the graded tree and
    eliminating height-1..6 subtree scratch).
  - Opening inverts the permutation once per queried leaf, restores its digest via
    `feed`, and emits a direct `784`-byte per-query record (`16`-byte salt + `24 × 32`-byte
    sibling digests) in sorted index order (`784 × 128 = 100,352` bytes worst case; superseded by the Wave 2 format above).
  - Checking recomputes each leaf digest (2 compressions + 1 forward permutation +
    low-64 XOR) and folds the `24` bottom-up binary compressions directly against the
    root commitment (`27` oracle calls per queried position).

## Proof Architecture

- `C19B/CommitFacts.lean`, `C20A/Commit.lean`: exact prover step count, cycle ledger,
  and commitment heap semantics for the deployed commit binary (`1,218,238,564` cycles).
- `Wave1B/BinarySpec.lean`, `Wave1B/Semantics.lean`: binary heap specification
  (`binHeap`, `binBuilder`), local step/replay predicates, and transcript refinement.
- `Wave1B/OpenExec.lean`, `Wave1B/OpenMeaning.lean`: symbolic execution and semantic
  correctness of the opening binary (`106,768` cycles, `77,824` proof bytes, coin-free
  determinism).
- `Wave1B/CheckExec.lean`: symbolic execution of the checker binary proving
  `check_terminates`, `check_calls` (`≤ 21 × |p| + 63·[|p| > 0] ≤ 100 × |p|`),
  `accepted_trace` (per-position 18-level path appended to the 6-level layer path, `path_append`,
  `layer_path`), and `honest_accepted` (`lvl_heap`: the recomputed layer root is `binHeap … 1`).
- `C18/{Binding,Hiding,Masking,Codec,Machines,Resources}.lean` and `Solution.lean`:
  assembles `CommitGolf.Challenge.certificate : CommitGolf.Certificate submission 77824 1218238564 106768`.
