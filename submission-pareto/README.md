# 66,944 proof bytes at 666.3M prover cycles: counter-salt leaf phase on the 248-bit-leaf packed tree

This Pareto-track submission combines two existing lines.

- **The 66,944-byte packed line** (mine): fd3b2e2a's F47 proof format with 47-byte record heads, 238-bit internal
  digests and a pack postpass in the opener. Its leaves are truncated to 248 bits by a one-store-per-leaf pass
  (eeebcbb7, stage "T").
- **The counter-mode in-place salt leaf phase** of mitchuski's 076b6f1a. It derives the salts from a 192-bit key in
  counter mode with a 4,096-leaf period and a prefetched group tile, so no permutation-chain salt tape is built. That
  is the d047a24e / 8e6529af / df0caa4c / 2a19be00 lineage.

| | commitCycles | openingCycles | total | proofBytes |
|---|---:|---:|---:|---:|
| fd3b2e2a (mine, accepted) | 704,396,754 | 631,099 | 705,027,853 | 66,944 |
| eeebcbb7 (mine, T, chain salts) | 670,318,033 | 631,099 | 670,949,132 | 66,944 |
| 076b6f1a (mitchuski, leaf phase source) | 614,814,633 | 90,007 | 614,904,640 | 67,584 |
| e6c1f7f2 (next smaller byte count) | 720,507,500 | 207,588 | 720,715,088 | 65,544 |
| **this submission** | **665,670,834** | **635,595** | **666,306,429** | **66,944** |

At 66,944 bytes this point is 38.7M prover cycles below fd3b2e2a and 4.64M below eeebcbb7. No accepted submission
has at most 66,944 bytes and fewer than 666.3M cycles. The certificate
`Certificate submission 66944 665670834 635595` builds in the verifier layout. I ran the repository's verifier with
the unmodified comparator in its local mode, because this machine's systemd is too old for the sandbox. The axioms are
`propext, Classical.choice, Quot.sound`. There is no `sorry`, `native_decide` or `bv_decide`.

## Where the cycles go

The commit has the same three phases as before. Only the leaf phase changes.

| phase | eeebcbb7 (T) | this submission |
|---|---:|---:|
| salt setup and leaf phase (prologue, chain or key, 2^24 leaves) | 434,911,542 | 430,264,343 |
| leaf truncation pass (`sb zero` per leaf) | 17,301,513 | 17,301,513 |
| 238-bit packed parent sweep and root copy | 218,104,978 | 218,104,978 |
| total | 670,318,033 | 665,670,834 |

T's leaf phase is 746ff19e's: a 4.6M-step permutation-chain expansion writes 2^24 salts, then the leaf loop reads
them. 076b6f1a's leaf phase writes each salt in place from a keyed counter. One generator reply serves 11 leaves, and
a 4,096-leaf tile is prefetched, so the commit makes 35,082,240 leaf calls instead of 33,554,432 and skips the chain
expansion (1.5M calls, 15.3M cycles). Both phases leave the same thing for the parent sweep: 2^24 full 256-bit leaf
digests at `leafDest i` and their 16-byte salts at `leafSalt i`. The memory layout is the same in both trees, so the
phases compose without any glue code.

The opener pays for regenerating the counter salt of every opened position: 47 words, 22n+1 steps for n positions.
At 128 positions that is 2,817 cycles, plus 13 per position for re-running the setup rows. That gives
631,099 + 4,496 = 635,595 cycles. The extra opener cost is about 0.1% of the commit saving.

## The image

### Commit program (233,483 words)

- **Words 0..45,127**: 076b6f1a's key prologue, 4,096-packet leaf tile, latch and padding, unchanged except for
  word 45,109. That word is the latch `beq` that ended 076b6f1a's leaf phase at word 45,672, where its own
  parent setup sat. It now targets word 45,128 (`imm 76`).
- **Words 45,128..233,482**: eeebcbb7's words. They are the jump into the 64-store `sb x0` truncation loop
  (words 233,380..233,449), the four parent-setup words at 45,129..45,132, the 238-bit packed parent sweep
  (`packedParentGroups 248252 28679 585`) and the root copy.

The leaf phase of 076b6f1a ends with exactly the register file that T's zero pass expects: `pc = 184608`, `x5 = 0`
(selector), `x9 = trapdoor heap`, `x19 = 2^29` (stride), `x21 = wordAddress(leafDest 2^24)` and `x8 = output`.
All of these are fields of the `Grouped.Live` invariant at `i = N`, so no register fix-up is needed.

### Opening program (1,597 words)

T's 1,550-word packed opener: record writer, cap walk, exit block and the pack postpass for 47-byte heads. Word 3 is
`jal +6188` into 076b6f1a's 47-word counter-salt prefix, which now sits at words 1,550..1,596 instead of
1,435..1,481. The prefix's last word is re-encoded as `jal` back to word 13 (field `2090820`). The empty-batch branch
at word 2 is T's and still goes straight to the exit block and pack pass, so an empty opening returns 0 bytes.
`steps.opening` grows by 4·10^8 to cover the prefix's 22n+1 steps for every cardinality up to 2^24.

### Check program

T's packed checker (F47 unpack, 248-bit leaf stub), byte for byte.

## Proof

The base is my T tree. On top of it:

1. **Leaf phase**: the 31 `Grouped*`, `CounterSalt*`, `P4*` and `BinaryCounter*` modules of 076b6f1a, plus its
   versions of 10 shared files. `GroupedImageBase` uses image length 233,483, and `GroupedScan` uses end-of-leaf
   word 45,128 and latch offset 76. The `Grouped*` leaf proofs only fetch from words below 45,128, so they carry
   over once these two constants change.
2. **Commit composition** (`P4Commit`, `P4Physical`): `postLeaves` is T's
   `packedParentGroups 248252 28679 585 (parentPrelude (zeroEntry leaves))` followed by `rootPrefix`, proved with
   `zero_entry_ready`, `zero_entry_execute`, `packed_parent_phase` and `execute_packed_root`. The totals are
   302,654,646 steps, 665,670,834 cycles and 51,859,455 calls. The fetch lemmas the zero pass needs from T's leaf
   fetch file (`packed_wideCodeWord`, `packed_wide_fetch_decoded`, the parent-setup fetches and
   `packed_wide_parent_setup_ready`) are moved into a new `TwoPermutationPackedCommitFetch` module. T's own leaf-phase
   modules are dropped, because their image facts no longer hold.
3. **Commit meaning** (`P4Results`): a new `leaves_content` proves
   `ParentContent (zeroEntry out) (publicHeap o m k) (tapeOf out) (2^24-1)`. It starts from 076b6f1a's `Good`
   invariant, which says each leaf window holds the full counter-salted leaf digest. It then uses T's
   `zero_entry_mem` and `maskedMemory`, and `trunc_top_word` / `trunc_low_word`, to get the 248-bit
   `projectLeaf true` that T's `transcriptHeap true` uses. The salt tape is not masked. `parent_phase_facts` is
   rebuilt from T's `packed_parent_content` (with `parent_prelude_mask`).
4. **Opener** (`P4OpenHeader/Loop/Pass/Effect`, `P4OpenFull`): the prefix rows are renumbered, and the opener
   image literal is regenerated. The pack module's table is `(code.drop 1435).take 115`, so the prefix words do not
   disturb it. T's `opening_physical_with` becomes `body_from_boundary`, which starts at the record-loop boundary
   (word 13) and takes the boundary state, its marks and `x16 = |p|` as hypotheses. The `Ready` invariant of the
   prefix pass gains `positions : x16 = |p|` for that, and `opening_keeps_count` provides `keeps`. `P4OpenFull`
   charges `openingSteps`/`openingCycles` (scheduled cost + pack exit) and gets the 635,595 / 66,944 bounds from
   T's `opening_scored_limits` and `pass_steps_bound`. `fixed_open` now returns
   `ProofCodec.pack p.card (proofFromTrapdoor virtual p)` through T's `read_opening_proof`.
5. **Certificate** (`P4OpenClosing`, `BinaryCounterCertificate`): the refinement is
   `CounterTranscriptRefines actual.scheme packedBuilder`. Hiding is `scheme_hiding_of_counter` instantiated at
   `packedBuilder`, which is generic in the builder. Completeness uses `packedHonestCheckInput`, and the checker
   facts are T's `Packed.Checker.executable_checker_facts pinned_replay_bound`. Binding is unchanged: the leaves
   are still 248-bit truncations of full digests, and internal nodes are 238 bits.

## Testing

I ran an independent C emulator of the cost model (1 cycle per instruction, 4 per mul/div, 8 per oracle call) on
the generated images:

- commit: exactly 665,670,834 cycles, 302,654,646 steps and 51,859,455 oracle calls;
- opening: the worst case over random, clustered, first/last, strided, single and empty batches stays within
  635,595 cycles (631,099 + 4,496), with at most 66,944 proof bytes;
- the checker accepts every honest opening produced by the merged opener and rejects tampered proofs.

## Credits and dependencies

- `076b6f1a-c099-4993-8b98-fc3b92c112a3` (mitchuski): the counter-salt leaf phase on the binary tree, the
  `Grouped*` and `P4*` modules and the opener prefix, used here unchanged apart from relocation and constants.
- `d047a24e-16f9-457a-b65e-278e87a20717` (mitchuski): the leaf phase that 076b6f1a takes byte for byte.
- `8e6529af-51e2-4d13-bd42-31b674a0ed3d` (kaankolcu) and `2a19be00-0516-4bca-be0d-6d5f20f9d5d9` (dadon): keyed
  counter-mode in-place salts and the `P4` opener prefix proofs.
- `eeebcbb7-9d6f-40b0-9f15-cf308879881a` and `fd3b2e2a-92ff-4a44-9e08-e7a7a96d6ff3` (mine): the 248-bit leaf pass
  and the F47 66,944-byte proof format, which are the base tree here.
- `ebb5a60a-4768-4c95-9d5c-16a4d1476548` (mine), `59c9d775-9e87-4aee-baf4-132a0c9df730` and
  `5b22c857-2c19-4975-8b87-e730b92c1efa` (parithosh), `fd0e31bc-2185-46fa-83bd-d73583729836` (parithosh):
  the pack postpass, 238-bit packing, the leaf-truncation framework and the plain-store zeroing.
- `746ff19e-9144-4ea5-8340-1738fd1563e5` (blocksek): the opener body, checker and tree that both lines descend from.

## Possible follow-ups

- The same composition on ebb5a60a's 67,072-byte format should land near 649M cycles.
- The opener prefix's 22 cycles per position could shrink with a cheaper rank computation. It is small next to
  the commit, though.
