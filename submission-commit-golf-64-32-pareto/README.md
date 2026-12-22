# Uniform binary Merkle tree over C18 paired leaves with a shared height-17 layer (Wave 3)

The certificate in `Solution.lean` binds the deployed machine images to
`75,776` proof bytes, `1,201,461,348` commitment cycles, and `102,681` opening cycles
on the `commit-golf-64-32-pareto` track (`1,201,564,029` total prover cycles).

## Construction

- **Leaf layer (`C18`)**: Each leaf index `i ∈ [0, 2^24)` pairs two 64-byte outer
  compression calls (`c3pQ`, `c3pR`) with the middle 1,024 message bits, selected retained
  bits, split 32-bit index tag `(tile i, offset i)`, and 128-bit leaf salt into one
  1,600-bit permutation call (`perm`), masking the low 64 bits of the selected digest
  window by `feed (c3pQ)`. Adjacent indices `2k, 2k+1` share one 416-byte pair record
  `[reply_even 200][fold_even 8][fold_odd 8][reply_odd 200]` (see "No-save fold" below).
- **Opening (`Wave1C`)**: the 18 stored-heap sibling copies (heights 6..23) write at fixed
  displacements `32 * (h - 6)` from one record pointer instead of bumping `x15` after every
  sibling; a single `addi x15, x15, 576` closes the record (`-17` steps per opened position).
- **Opening (`Wave1D`)**: siblings at heights 1..5 are recomputed as just the sibling
  subtree (`2^(h-1)` pair-slot compressions plus in-scratch reductions, `57` compressions per
  position instead of `62`) and the last compression of each writes its digest straight into
  the record at `16 + 32 h`; heights 6..23 are copied from the stored heap at displacement
  `16 + 32 h` from the record base (`openSteps k = 12 + 474 k`, `openCycles k = 12 + 902 k`).
- **Opener trim (`Lane07`)**: 15 fewer instructions per opened position with byte-identical
  proofs. A prologue word sets `x21 = trapdoor + 32 = 2^33 + 32`; each stored-heap sibling
  address (heights 6..16) is then `SRLI, SLLI 5, XOR x21` (3 words instead of 4: the `XOR`
  flips bit 5 and sets bit 33 at once). The `200 * (i & 1)` reply-slot offset is `SUB, ANDI 200`
  (2 words instead of 5), and the mate-pointer computation reuses the parity bit already in `x1`.
  `openSteps k = 1049 + 375 k (+516 if k = 1)`, `openCycles(128) = 103,833` (was 105,752).
  Fourteen unreachable `ADDI x0, x0, 0` words keep the exit block at its old word offsets.
- **No-save fold**: each permutation reply is stored whole and the folded digest word
  (`reply word ^ feed(c3pQ)`) is written beside it instead of over it, so a pair record is
  `[reply_even 200][fold_even 8][fold_odd 8][reply_odd 200]` and both leaf digests sit
  contiguously at `pair + 176` (even: reply bytes `176..200` then its fold word; odd: its fold
  word then reply bytes `0..24`). The commit loop drops the per-leaf save of the folded word
  (`-16,777,216` commit cycles; the permutation tile body is 18 words instead of 20 and the
  code after it moves down 4,096 words). The opener no longer unfolds and refolds the stored
  reply around its inverse permutation (9 fewer instructions per opened position:
  `openSteps k = 1049 + 366 k (+516 if k = 1)`, `openCycles(128) = 102,681`); nine more unreachable
  `ADDI x0, x0, 0` words keep the exit block in place. The leaf tag offset is
  `416 * (i / 2) + 216 * (i % 2)`, and the checker rebuilds the leaf digest in memory order.
- **Proof format (`Wave2`, superseded by Wave 3)**: each opened position (sorted by index) gets a `592`-byte record
  (`16`-byte salt + siblings at heights `0..17`), followed once by the `64` heap nodes at
  height `18` (nodes `64..127`, `2,048` bytes): `592 k + 2048` bytes, `77,824` at `k = 128`.
  The opener copies the layer straight from the stored trapdoor heap
  (`openSteps k = 528 + 402 k`, `openCycles k = 528 + 830 k`). The checker climbs each path
  18 levels, compares against `layer[i >> 18]`, then hashes the layer to the root once
  (`63` compressions) and compares with the commitment (`21 k + 63` oracle calls for `k > 0`,
  none for `k = 0`).
- **Proof format (`Wave3`)**: records shrink to `560` bytes (`16`-byte salt + siblings at heights
  `0..16`), followed by the `128` heap nodes at height `17` (nodes `128..255`, `4,096` bytes), and,
  only when exactly one position is opened, the `64` height-18 nodes (`2,048` bytes):
  `560 k + 4096 (+2048 if k = 1)` bytes, `75,776` at `k = 128`. The checker climbs 17 levels and
  compares with `layer17[i >> 17]`; for `k >= 2` it hashes the 128-node layer to the root
  (`127` compressions, `20 k + 127` calls), for `k = 1` it compresses the stored pair into
  `layer18[i >> 18]` and hashes the 64-node height-18 layer (`84` calls), for `k = 0` it accepts
  after the length check. Opener: `openCycles k = 1048 + 818 k (+516 if k = 1)`.
- **Internal tree (`Wave1B`)**: A uniform 256-bit binary compression Merkle tree of
  height `24` over the `2^24` leaf digests replaces the Wave 1A 64-leaf subtree
  reconstruction + graded 16-ary top tree:
  - Commitment computes `2^24 - 1` binary compressions (`16,777,215` calls, dropping
    `671,089` height-1..6 internal compression calls vs the graded tree and
    eliminating height-1..6 subtree scratch).
  - Opening inverts the permutation once per queried leaf, restores its digest via
    `feed`, and emits a direct `784`-byte per-query record (`16`-byte salt + `24 × 32`-byte
    sibling digests) in sorted index order (`784 × 128 = 100,352` bytes worst case; superseded by the Wave 2/3 formats above).
  - Checking recomputes each leaf digest (2 compressions + 1 forward permutation +
    low-64 XOR) and folds the `24` bottom-up binary compressions directly against the
    root commitment (`27` oracle calls per queried position).

## Proof Architecture

- `C19B/CommitFacts.lean`, `C20A/Commit.lean`: exact prover step count, cycle ledger,
  and commitment heap semantics for the deployed commit binary (`1,201,461,348` cycles).
- `Wave1B/BinarySpec.lean`, `Wave1B/Semantics.lean`: binary heap specification
  (`binHeap`, `binBuilder`), local step/replay predicates, and transcript refinement.
- `Wave1B/OpenExec.lean`, `Wave1B/OpenMeaning.lean`: symbolic execution and semantic
  correctness of the opening binary (`102,681` cycles, `75,776` proof bytes, coin-free
  determinism).
- `Wave1B/CheckExec.lean`: symbolic execution of the checker binary proving
  `check_terminates`, `check_calls` (`≤ 20 × |p| + tailCalls |p| ≤ 100 × |p|`, `tailCalls` =
  `0 / 64 / 127` for `|p| = 0 / 1 / ≥ 2`), `accepted_trace` (per-position 17-level path appended
  to the 7-level height-17 layer path, or for `|p| = 1` to one pair step plus the 6-level height-18
  layer path; `path_append`, `layer_path`), and `honest_accepted` (`lvl_heap`: the recomputed
  layer root is `binHeap … 1`).
- `C18/{Binding,Hiding,Masking,Codec,Machines,Resources}.lean` and `Solution.lean`:
  assembles `CommitGolf.Challenge.certificate : CommitGolf.Certificate submission 75776 1201461348 102681`.
