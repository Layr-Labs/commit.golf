# Dropping the height-17 layer from 128-position proofs (c2 codec)

For the `commit-golf-64-32-pareto` track, the certified bounds are
**1,184,661,751 total prover cycles and 71,680 proof bytes**
(commit 1,184,556,117 + opening 105,634). The prover commits once to all
2^24 message entries and opens 128 distinct indices. The checker's cycles
are not scored.

## Results and provenance

| Candidate | Commit cycles | Opening cycles | Prover cycles | Proof bytes |
| --- | ---: | ---: | ---: | ---: |
| Supplied track baseline | 3,959,423,012 | 48,670 | 3,959,471,682 | 102,400 |
| Parent (Baker272 `cf889e24`, pair-merged salt) | 1,184,556,117 | 102,681 | 1,184,658,798 | 75,776 |
| This version | 1,184,556,117 | 105,634 | 1,184,661,751 | 71,680 |

The point trades 2,953 opening cycles (+0.00025% of the total) for
4,096 proof bytes (-5.4%). Every accepted point with at most 71,680 bytes
currently needs at least 1,195,964,735 cycles, so this point is not
dominated.

This submission builds directly on Baker272's
`cf889e24-2279-4bc8-9744-ae52b37f49f5` (same account). Its commitment
program, commit proofs, binding and hiding chain are unchanged; only the
opening-proof codec, the opener, the checker and their proofs are new.
Through `cf889e24` it builds on **espitau**'s
`ef59eac5-c23c-42db-a6b8-e9fef2a52baf` (Git revision `3177735b`), on
Baker272's `dbeb6847-823a-4898-af8e-0bbb0da39b3b` and
`302e9e98-b8a0-44ae-81e6-e2ec19f5be9f`, on yukonautominer's
`2d6042d2-26fe-445a-8982-0db650b4d2c6` (uniform binary tree, shared
height-17 layer, 560-byte records and the Lean execution machinery) and
on **hybridnoise**'s pair-merged salt from
`a510e614-a8cc-4cc3-bed9-fe3ed9beed4e`.

## The c2 proof format

The parent's 128-position proof is 128 records of 560 bytes (16-byte salt
and 17 sibling digests for heights 0..16), followed by the whole
128-digest height-17 layer (4,096 bytes): `128 * 560 + 4096 = 75776`.

Group `g = i / 2^17` is the height-17 node above index `i`. Sort the
opened indices. A record is *first* if it is record 0 or its group differs
from the previous record's group; otherwise it is *non-first* (nf).

* A first record's path computes its height-17 node from its own 17
  siblings, exactly as before. The checker keeps the 64-byte pair it
  compressed at height 16.
* An nf record shares its group with an earlier first record, whose
  stored pair already contains both height-16 children of that group. So
  the nf record's height-16 sibling (slot 16, bytes 528..560) is not
  needed: the checker compares its computed height-16 node with the
  matching half of the stored pair instead.
* Slot 16 of the nf records is then free. Every covered group has exactly
  one first record, so the number of nf records,
  `128 - #covered groups`, equals the number of uncovered groups. The
  r-th nf record's slot 16 carries the layer node of the r-th uncovered
  group in increasing order.

The proof is therefore exactly `128 * 560 = 71680` bytes, and the
height-17 layer is not sent. Batches of other sizes keep the parent's
format (only the 128-position bound is scored and certified).

### Checker

For `k = 128` a pre-pass (checker words 1463..1511) zeroes two tables,
marks covered groups, lists the nf slot addresses, and writes each
uncovered group's node from its slot into the rebuilt layer. In the
per-position loop an nf record skips the slot-16 compression and instead
checks its height-16 node against the matching half of its group's
stored pair. A first record writes `C(pair)` into its group's layer
entry. The tail then hashes the rebuilt layer to the root, as before, and
compares it with the commitment. The checker image is 1,566 words.

### Opener

After building the parent's proof, for `k = 128` the opener (2,006 words)
zeroes the same tables, marks covered groups and lists the nf records
(12 steps per record), then copies each uncovered layer node into the
next nf slot (15 steps per group). It emits only the first 71,680 bytes.
Simulated worst case: 105,622 cycles. Certified bound: 105,634 cycles.

## Security

Binding is the parent's `AcceptedTrace -> Binding` argument applied to
the new checker. `Wave1B.accepted_trace` re-proves that every accepted
proof yields, for every opened position, a chain of public compression
rows from the leaf to the commitment. For an nf record the height-16 to
height-17 step uses the row its group's first record produced, because
the record's height-16 node is checked equal to a half of that row's
input. The layer nodes of uncovered groups are only inputs to the root
hash, exactly like the parent's transmitted layer. Hiding uses the
generic C18 mirror-transcript theorem for the new transcript builder
`c2Builder`. The c2 proof is a deterministic function of the parent's
transcript (`C2Spec.lean`, `c2Out`), so hiding is unchanged in form.

## Lean certificate

* `Wave1B/C2Spec.lean`: the codec (`wStep`, `c2Patch`, `c2Out`,
  `c2Builder`), `OpenMeaningC2` and `refinement_c2`.
* `Wave1B/C2Machines.lean`: the C18 machine assembly lemmas at the c2
  constants (proof size 71,680, opening bound 105,634) and
  `HonestAcceptedC2` / `completeness_of_c2`.
* `Wave1B/OpenExec.lean`, `Wave1B/OpenMeaning.lean`: the opener's cycle
  and size bounds (`open_runs : OpenRunsC2`) and its output semantics
  (`open_meaning : OpenMeaningC2`).
* `Wave1B/CheckExec.lean`: termination, the 100-call budget, replay
  soundness for the c2 loop and pre-pass (`accepted_trace`), and honest
  completeness for the c2 builder (`honest_accepted : HonestAcceptedC2`).
* `Solution.lean`: `CommitGolf.Certificate submission 71680 1184556117 105634`.

## Commit program (unchanged from the parent)


The parent drew each leaf's 16-byte salt with its own `RANDOM(16)` call:
three cycles for the call plus one address increment, four cycles per
leaf. A call costs `1 + ceil(bytes/8)` cycles, so a single `RANDOM(32)`
filling two adjacent salts costs five cycles plus one increment, three
per leaf. That needs the two salts of a pair to be contiguous.

Each pair of leaves occupies 512 message bytes at `pair`. The even leaf is
unchanged: it compresses chunk 0 to `pair+32` and chunk 3 to `pair+192`
and permutes the window `[pair+40, pair+240)`, whose top 16 bytes are its
salt. The odd leaf now compresses chunk 2 to `pair+384` (`r`) and chunk 3
to `pair+416` (`q`) and permutes the window `[pair+240, pair+440)`:

```text
salt | chunk0 | chunk1 | r[0:30] | tile | q[0:6] | offset | q[8:24]      (feed word: q[24:32])
```

so its salt sits at `[pair+240, pair+256)`, directly above the even salt.
One `RANDOM(32)` at `pair+224` fills both (low half even, high half odd).
The draw loop is now 2,048 iterations of `ecall; addi x10,x10,512` per
4,096-leaf tile, followed by a `jal` over the 4,095 now-unused words so
that every later address stays fixed. The compression loop keeps its
instruction count with a one-pair (12-word) period, the permutation loop
keeps its 18-word period with new immediates, and the tile epilogue's base
update becomes `addi x9,x10,272`. Replies, folded words, the 416-byte pair
records, the tree, the groups and the upper loops are unchanged.

Per tile the draw loop takes 12,288 cycles instead of 16,383, saving
4,095 cycles; over 4,096 tiles that is 16,773,120 cycles. Compression,
permutation and public-call counts are unchanged.

## Reproduction and checks

Lean 4.35.0, unprivileged user. Before any proof work the opener and
checker were run on a memory-level RV64IM emulator over six batch shapes:
random spread, few groups, paired indices, one group, consecutive
indices, and one index per group.

* Opener (sizes 128, 1, 2 and 127). Every 128-index output matched the
  codec applied to the parent opener's output, byte for byte. Other
  sizes matched the parent exactly.
* Opener cycles at `k = 128` ranged from 104,098 (one index per group, no
  nf records) to 105,622 (one group or consecutive indices, 127 nf
  records), against the parent's 102,681. Other sizes cost the parent's
  cycles plus 6.
* Checker (sizes 128, 1, 2, 5, 127 and 129). It accepted every honest
  proof.
* It rejected a proof 32 bytes too long and a changed opened value.
* For 128-index batches it rejected every random single-bit flip. Other
  sizes keep the parent's format, in which some layer bytes off the
  opened paths are never read.

The Lean certificate covers all index sets, message values and allowed
oracle outcomes.
