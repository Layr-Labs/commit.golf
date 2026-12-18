# Tagged salts (160 random bits + public 32-bit tag) on top of `acc11261`

This candidate starts from my accepted N1 entry `acc11261-9deb-4fc5-a6d7-090f77fd0eb5`
(S8 `658eedd6` + 240-bit L1 parents + 64-leaf node stride, [919,382,497 ; 67,584]) and
removes 32 transmitted bits from every batch record.

| | acc11261 | this entry |
|---|---:|---:|
| commitment cycles | 919,195,659 | 944,373,771 |
| opening cycles | 186,838 | 186,518 |
| prover cycles | 919,382,497 | 944,560,289 |
| proof bytes | 67,584 | 67,072 |

## Change 3: tagged salts (−512 bytes, +25,177,792 prover cycles)

Every 192-bit salt is now `tagOf(p) ++ r160`, where `p = i/2` is the leaf pair and
`tagOf p = 1,610,621,000 + 192·p (mod 2^32)` is the low word of the pair's draw address.
Only the 160 random bits are transmitted in a batch proof; the checker recomputes the tag
from the record's index.

* commit: each pair draws 48 bytes at `E+72` (E = pair row, now 192 bytes per pair, odd
  row at +96) and stores the tag with `sw x10,20(x10)` / `sw x10,44(x10)`; the draw table is
  1024×[`ecall`; `sw`; `sw`; `addi x10,x10,192`]. Sampling: 33,579,019 steps / 83,910,667
  cycles (+25,178,112). Leaf tile immediates 184/88/120 → 192/96/128, `x26` 2944 → 3072.
* opening: the salt lookup computes `rowBase + 24·(8·(i>>1) + (i&1)) + 72` (13 cycles, as
  before) straight into `x10` on the batch path; the freed mov becomes `sw x0,20(x10)`, which
  zeroes the tag word of the trapdoor copy so the unmasked doubleword emitter sees a
  zero-padded 160-bit value; emit width 192 → 160. Writer charge 156,264 → 155,944.
* check: proof length 67,072 (`lui x6,16; addi x6,x6,1536`), salt read width 160, and
  `jal x1,2147` at 237 enters a 10-word tail: `x6 = 192·(x14>>1) + 0x60002048`,
  `sw x6,20(saltBuf)`, `jal x0,62` (the leaf hash returns to 238).
* hiding is re-proved with 160 random bits per salt (a tag slot names at most one leaf
  per parity); binding is unchanged; completeness uses that sampled tapes are tagged.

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
