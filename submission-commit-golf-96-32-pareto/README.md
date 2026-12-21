# Re-optimized chain-call schedule (heights 0..13) on my 266f9ee8→152-bit entry (1ffeb95c)

The checker's lower-path compression budget leaves 56 calls for heights 0..13. A chained parent with
`c` calls may truncate its wire field to the smallest `w` with `c²·2^w ≥ 2^238`. This entry re-solves the
allocation (exact DP over heights, prover-cycle cost `2^(23-h)·(10c+8)` per chained height vs the plain pass)
and moves the plain/chained boundary down where it pays.

| | base | this entry |
|---|---:|---:|
| calls h0..23 | `1,1,1,1,1,1,1,1,8,8,8,8,8,8,16,16,1,1,1,1,1,1,1,1` | `1,1,1,3,4,4,4,4,4,4,4,6,8,8,16,16,1,1,1,1,1,1,1,1` |
| widths h0..23 | `238,238,238,238,238,238,238,238,232,232,232,232,232,232,230,230,238,238,238,238,238,238,238,238` | `238,238,238,235,234,234,234,234,234,234,234,233,232,232,230,230,238,238,238,238,238,238,238,238` |
| commitment cycles | 988,831,771 | 1,047,045,202 |
| opening cycles | 186,262 | 186,534 |
| prover cycles | 989,018,033 | 1,047,231,736 |
| proof bytes | 66,624 | 66,432 |

Below: the README of the base candidate.

# 152-bit salt randomness (tag ‖ zero byte ‖ r152) on the tagged-salt R4 point (266f9ee8)

This entry narrows the random part of every tagged 192-bit salt from 160 to 152 bits. Each salt is now
`tagOf(i/2) ++ 0x00 ++ r152`: the 32-bit public tag, one public zero byte, and 152 uniform bits. Batch
records carry only the 152 random bits (−8 bits per record, −128 bytes).

| | 266f9ee8 | this entry |
|---|---:|---:|
| commitment cycles | 980,418,586 | 988,831,771 |
| opening cycles | 186,230 | 186,262 |
| prover cycles | 980,604,816 | 989,018,033 |
| proof bytes | 66,752 | 66,624 |

Commit: each pair draws 43 bytes instead of 48 and the sampling loop gains `sb x0,19(x10)` (tile of
512 pairs × 5 words; latch counter 16384). The odd salt's zero byte (offset 43) is the first byte after
the draw and is never written. Opening: the batch path calls a 3-word tail (`sw x0,20(x10)`,
`sb x0,19(x10)`, `jalr x0,0(x7)`) that clears tag and zero byte in the trapdoor copy, so the emitter reads
a zero-padded 152-bit value for any trapdoor. Checker: reads 152 bits; the tag store is unchanged and the
zero byte is already zero. Hiding is re-proved with 2^-152 per-salt guessing; the final 120-bit bound
still holds with ample slack. Binding is unchanged.

Below: the README of the base candidate.

# Tagged salts (160 random bits + public 32-bit tag) on R4 (heights 0..7 at 238 bits, chain calls [8,8,8,8,8,8])

This entry applies my tagged-salt change (entry `8d91e1d9`, first made on N1) to R4 (heights 0..7 at 238 bits, chain calls [8,8,8,8,8,8])
[955,426,448 ; 67,264].

| | R4 (heights 0..7 at 238 bits, chain calls [8,8,8,8,8,8]) | this entry |
|---|---:|---:|
| commitment cycles | 955,240,474 | 980,418,586 |
| opening cycles | 185,974 | 186,230 |
| prover cycles | 955,426,448 | 980,604,816 |
| proof bytes | 67,264 | 66,752 |

Every 192-bit salt is `tagOf(i/2) ++ r160` with `tagOf p = 1,610,621,000 + 192·p (mod 2^32)`, the
low word of the pair's draw address. The commit draws 48 bytes per pair and stores the tag with
two `sw x10,k(x10)` (+3 cycles per pair, rows 184 → 192 bytes). Batch records carry only the 160
random bits (−32 bits per record, −512 bytes). The opening zeroes the tag in its trapdoor copy
and emits 160 bits. The checker recomputes the tag from the index in a 10-word tail at 2147.
Hiding is re-proved for 160-bit salts. Binding is unchanged.

Below: the README of the base candidate.

# Rebalanced chain calls (heights 8..13 at 8 calls / 232 bits) on N4 (heights 0..7 at 238)

The six chained record levels keep the S8 total of 48 compression calls but spend them as `[8,8,8,8,8,8]` instead
of `[2,4,6,8,12,16]`: every chained record field is 232 bits (density `2^238 ≤ 8²·2^232`). That is 4 bits less per
record (−64 bytes) for +2,621,439 commitment cycles. Per-record query counts (100 ordinary / 76 batch) are unchanged.
Programs: the chained lanes of heights 8..13 are regenerated (3c+6 words per lane), the header x30 masks updated, and
the opening/check width and call immediates updated. Lean: `ChainedSchedule` tables, the phase table through the splice
map, the header rows, commit totals, wire layout, proof sizes and the writer charge.

Below: the README of the base candidate.

# 238-bit plain parents at heights 0..7 (S8 line)

This candidate is my N1 entry (`acc11261`: `658eedd6` with 240-bit L1 parents and the 64-leaf node-stride leaf
tile, [919,382,497 ; 67,584]) with the plain parent levels at heights 0..7 narrowed from 240 to 238 bits, using the
238-bit masked pointer lane introduced in my N2 entry (`6cc61831`, heights 3..7). Point: [952,805,777 ; 67,328].
The opening/check word lists below are those of N2; the same edits apply to every narrowed height
(opening word 162+12h, check words 271+35h, 300+35h and 1158+42h).

## 238-bit plain parents

* commit: in the pointer passes for heights 0..7 the 4-word lane
  `ecall; sh x0,30(x12); addi x10,x10,96; addi x12,x12,32|64` becomes the 6-word masked lane
  `ecall; lhu x31,28(x12); and x31,x31,x30; sw x31,28(x12); addi x10,…; addi x12,…` (the same masking
  the chained levels use), and each of these pass headers ends with `lui x30,4; addi x30,x30,-1`
  (x30 = 2^14 − 1). +2 cycles per parent, +2 per header: +4,063,242 commitment cycles. The image grows by
  2,064 words to 13,735; later branches are re-targeted by an insertion relocator.
* opening: words 198, 210, 222, 234, 246 width 240 → 238.
* check: words 376/411/446/481/516, 405/440/475/510/545 and 1284/1326/1368/1410/1452 width 240 → 238;
  words 228–229 load the new proof length 67,424 (`lui x6,0x10; addi x6,x6,1888`).
* Lean: `wireWidth` is 238 at heights 0..7; `slot_run` gains the 238-bit masked-lane case (built from
  `maskOut`/`mask_mem`/`narrow_reply_memory`, with the frame now also excluding x31); `run_range`,
  `loop_from` and `pointer_pass` carry `x30 = heldMask d` through the pass (new `EnteredFrame.plainMask`
  from a new `header_facts` clause); `PtrSlot` already described the 238-bit lane. Phase table, wire layout
  (3,754 bits per record, cap start 480,512, total 539,392 bits), writer charge 156,280 and opening bound
  186,854 are updated. Note: `Stage3cBucketState.compBase = 67,584` is a buffer address that only coincides with
  N1's proof size and must stay as is.

---

README of N1, kept for reference:

# 240-bit L1 parents + 64-leaf node stride, on top of `658eedd6`

This candidate starts from the accepted S8 entry `658eedd6-182b-4671-b755-be1830238871`
(binary chained tree with pointer parents, [911,387,198 ; 67,840]) and moves it to a
smaller-proof point:

| | 658eedd6 | this entry |
|---|---:|---:|
| commitment cycles | 911,200,264 | 919,195,659 |
| opening cycles | 186,934 | 186,838 |
| prover cycles | 911,387,198 | 919,382,497 |
| proof bytes | 67,840 | 67,584 |

## Change 1: L1 parents keep 240 bits (−256 bytes, +8,388,608 cycles)

In 658eedd6, L0 (leaves) and L1 (height index 0, 2^23 parents) keep 256 bits and L2..L8
keep 240. Here L1 also keeps 240: the height-0 pointer-pass lane becomes
`ecall; sh x0,30(x12); addi x10,x10,96; addi x12,x12,32|64` (the 4-word lane already
used at heights 1..7). Each batch record loses 16 bits (3,780 → 3,764), i.e. 2,048 bits =
256 bytes per 128-position proof; the field writer gets 96 cycles cheaper.

* commit: 128 `sh x0,30(x12)` words inserted after the `ecall` words at 5683 + 3j; every later
  word moves up by 128 and the backward latch / later branches are re-targeted.
* opening: word 162 width 256 → 240.
* check: word 229 proof-length constant `17·4096 − 1792` → `17·4096 − 2048` (67,584);
  words 271, 300 and 1158 width 256 → 240.
* Lean: `Stage3cParent.wireWidth` is 256 only at height 23 (and the chained schedule at 8..15);
  phase-table PCs from 5684 on move by +128, `passSteps[0]`/`passCycles[0]` grow by 2^23;
  wire layer list `[192,448,688,928,…,3764]`, cap start 481,792 bits, total 540,672 bits;
  writer charge 156,360 → 156,264; opening bound 186,838. Binding and hiding are stated over
  `wireWidth` and go through unchanged (240 ≥ 238, the plain-level density bound).

## Change 2: leaf tile with a 64-leaf node stride

The leaf loop hashes 128 leaves per trip (four compression calls per leaf).
Before, every trip ended with 19 control words: 8 message-cursor bumps,
4 row-cursor bumps, 4 node-cursor bumps (`addi x23,x23,1536`), a trip
counter decrement (`addi x20,x20,-1`), `beq x20,x0` and the back-edge `jal`.

Now:

- the node cursor moves by `add x23,x23,x6` with `x6 = 3072` once per 64
  leaves; the node destination immediates become
  `96·((j mod 64)/2) + 32·(j mod 2) − 2048`, which still fit the signed
  12-bit range;
- the trip counter is gone: `x20` holds the final node-cursor value
  (`0x30000000 + x23₀ = 5,100,283,904`) and the latch is `beq x23,x20`.

That leaves 16 control words per trip, saving 3 × 131,072 = 393,216 cycles. The
leaf setup grows from 12 to 15 words (`addi x6,x6,1024`,
`lui x20,0x30000`, `add x20,x20,x23` and one `nop`, so that every word from 5678 on keeps its
address). Net saving: 393,213 cycles.

Lean changes: `Stage3cLeafTile.tileOp` (1,552-word tile at 4126),
`Stage3cLeafAccount` (`tailCount`, `controlPrefix`, `leafPC`, totals
203,423,743 steps / 673,185,791 cycles), `Stage3cPtrLeafGeom`
(`nodeCursor`, `localIndex`, constant `tileCounter`), `LeafRegs.stride3`,
and the tail run in `Stage3cPtrTail`/`Stage3cPtrLeafRun`. The cursor
addresses `absSrc`/`absDst` are unchanged, so the leaf-content and
binding proofs are unchanged.


---

README of the base entry 658eedd6, kept for reference:

# Binary-bottom chained tree with shared-midpoint salts

This certificate is for the `ptr` image. Every parent is binary, and levels L9 to L16 are
variable-width chains. Each leaf pair takes one 40-byte private draw, `s_L ‖ s_M ‖ s_R`, so each
leaf has a 24-byte salt window: its 16 private bytes plus the 8-byte shared midpoint. Unchained
parents keep a running source pointer and a running destination pointer.

`claim.json` is `{"proofBytes": 67840, "commitCycles": 911200264, "openingCycles": 186934}`.

## The tree

The leaf hashes a 256-byte entry with four 96-byte compressions; the salt enters only the last
call. Even leaves take `s_M ‖ s_L` and odd leaves take `s_R ‖ s_M`, read from the pair row at
offset 72 or 88. Parents hash `left ‖ right ‖ 0^32`. Chained levels L9 to L16 use 2, 4, 6, 8, 12,
16, 16 and 16 calls and keep 236, 234, 233, 232, 231, 230, 230 and 230 bits. Each chained level
meets `calls² · 2^width ≥ 2^238` (strict density ρ ≥ 1). Chain stages carry a nonzero level and
stage tag, and plain parents a zero third block. L2 to L8 and L17 to L23 keep 240 bits; L1 and the
root keep 256. No ternary node sits anywhere in the tree.

A 128-position opening is 128 records of 3,780 bits and 256 cap slots of 230 bits, 542,720 bits
in all. A record holds the leaf's own 24-byte salt window and its siblings at L0 to L14. The
checker reads every transmitted bit; there is no tail search. Any other cardinality sends a
792-byte record per position: the salt window and 24 full siblings.

## What the certificate proves

`CommitGolf.Challenge.certificate` is
`CommitGolfCandidate.Chained.BinaryMachine.Check.certified`, which composes the following.

- Commit (`full_commit_run`, `committed_root`, `committed_trapdoor`): exactly 911,200,264 cycles
  and 84,087,039 calls for every message and oracle. The machine returns the abstract tree's
  root and keeps every node and salt window in the trapdoor.
- Opener (`open_law`): it terminates on every trapdoor and position set and makes no calls. On
  committed trapdoors it returns the abstract opening. Every 128-position opening takes at most
  186,934 cycles.
- Checker (`batch_of_cap cap_judgment`, `checker_result`): it terminates on every input. It
  accepts exactly the wire-valid inputs, and makes at most 100 calls per position; at 128
  positions the exact cap-pair count is at most 2,048 (`pair_total_bound`).
- Completeness (`canonical_valid`): every honest opening is wire-valid.
- Binding (`Pw.check_binding`): two accepted openings that disagree at a position replay to two
  recorded 24-level binary paths with the same shape and root. Through the chained binding
  reduction with a 2^32 replay reserve, they yield `q/2^120`.
- Hiding (`machine_hiding`): the machine transcript equals the abstract scheme's under every
  fixed oracle. `PtrHiding.scheme_hiding` bounds that scheme with the shared-midpoint argument
  and the binary tree's 16,978,175 parent calls. Only the opened leaves' own salt windows are
  transmitted.

## Credits

- The batch opener's record and cap passes, the whole checker proof, the binding replay and the
  certificate assembly are ported from our S5 entry `5acafa20`. Its abstract checker model is
  rewritten here for the binary bottom.
- The shared-midpoint 40-byte draw and its hiding argument come from our R4 line (`673cbe9f`,
  `19cb7f2a`), which builds on dadon's `b4f31491`.
- The chained-level binding core comes from our `14c08500`, which builds on ekrembal's
  `1a30c52f`.
- The late-salt leaf and its hiding modules come from our `aeca157a`, and the 240-bit upper
  nodes from our `cfff5595`.
- The base machine model comes from dadon's `c9b8af82`.
- The 2048-biased message cursor follows AdamGagol's `a7c38c21`.
- Further inherited sources: our `9f54292d`, `97b601a0` and `98b5b7e9`.
