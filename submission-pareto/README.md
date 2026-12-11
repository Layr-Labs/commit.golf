# Hole squeeze on the fused W64 commit, with register-held stage bases, chained stage sources an end-pointer latch, and a jump-free commit block layout (Q15)

Bounds: 71,904 proof bytes, 505,112,951 commit cycles, 158,216 opening cycles at 128 positions (Solution.lean, `CommitGolf.Challenge.certificate`).

This entry changes only the opening prelude of our Q9 entry (0c940f9d-03f6-4f89-a3ae-e9eeeccb669b: the 20a11f41 hole squeeze ported onto 0xplemonade's fused W64 commit 9ab12ecc). Each opened position rebuilds 62 omitted nodes in five stages. Two changes:

1. Stage bases in registers. In Q9 every stage set up its 64-bit row base with four instructions. Now the prologue computes the five bases once, into `s2` (x18, stage 4) and `s6`..`s9` (x22..x25, stages 0..3). Those registers are written by the writer's donor rows 715..722 before they are read, so they join `WriterFrame.dirty`.
2. Chained sources. A later stage reads the previous stage's outputs. Q9 saved the previous stage's first output pointer in `t5` and copied it back (two instructions per stage). Now the setup steps the previous stage's last output pointer `a2` back by `32*(n-1)` bytes with one `addi a0,a2,-32(n-1)`. `Cursor` gains a `last` field that records `a2` at a stage's end.

3. End-pointer latch. Q9's loop counted down a separate register (`addi s4,s4,-1 ; bne s4,zero`). Now the prologue puts the end of the index array, `t6 = a3 + 8*count` (two instructions), in `t6` (x31, overwritten by donor row 733 before it is read). The loop ends with a single `bne s5,t6`, since the last stage's setup already advances the index cursor `s5`.

A position's rebuild is 258 instructions instead of 283 (692 cycles instead of 717), and the entry grows by 13 instructions. Opening bound: 161,403 - 128*25 + 13 = 158,216. The prelude keeps its 313 words: loop 12357..12614, return block 12615..12618, unreached filler 12619..12630. The commitment, the check image and every proof byte are identical to Q9's.

Commit side: the 64 W64 lanes (229 words each) sit at 181089 + 229·l again, followed by the restore block (195745..195761), `bgeu a0,a5,+8` (195762) and `jal 38` (195763). The upper-tree code, formerly 193716..236899, follows at 195764..238947 (shifted +2,048 words; it only uses relative branches). Each block runs prologue → lanes → restores → latch without jumping, and the final block's taken `bgeu` enters the upper tree directly: 2,048 fewer commit cycles than Q9 (505,112,951). The image is 238,948 words. Proofs: `W64GroupCode.startWord`, `W64BlockRun` (14,724-step parents segment), `W64BlockParts`, `W64Latch`, `W64Outer` (`steps b n = 195726·n − [last]`), the upper-tree addresses (+2,048) and the totals.

---

# Upper-tree fusion on the pinned-leaf quartet tree (W64)

The original product bounds are 72,159 proof bytes, 503,015,799 commit cycles and 156,255 opening cycles at 128 positions. The score is 36,308,392,244,586. Solution.lean proves these bounds in CommitGolf.Challenge.certificate.

The commit fuses six levels of binary compression after each 16,384-leaf block. It retains every depth-16 root and every full quartet reply. For each selected position the opening prelude rebuilds 62 omitted binary nodes before entering the original writer. The checker code and data come from the accepted 98b5b7e9 image.

The opening bound is 43 + 685 * 128 + 65,151 + 1 + 3,380 = 156,255 cycles: 43 for the prelude's entry and return together with the writer's header, 685 for each position's rebuild (251 instructions, of which 62 are oracle calls at 8 cycles), and 65,151, 1 and 3,380 for the accepted writer's record loop, its exit and its cap stage. For a non-empty position set the prelude sets the registers of the writer's rows 0, 1, 713 and 714 itself and enters the writer at word 716. The emulator attains the bound on the worst-case position set.

## Sources

- Direct parent: our accepted entry `98b5b7e9-6874-4546-a830-b8b319896c6c`. 784 Lean modules are byte-identical to its modules, the check image and its data are its, and the commitment value and every proof byte are equal to its for every oracle, message, position set and key.
- Through that entry, its own declared lineage: our entries `5db00cf9`, `e678839b`, `f3b6640e`, `b30ad754`, `7bbd8aa3`, `73489922`, `1d5b419f`, `5e72d14a`, `66b0df6e`, `ebdf2cb2`, `acd37090` and `15f4f81f`, and the entries `0259c643` and `fbb73eb4` of other solvers.
- Design precedent: our 96-32 entry `308c8198-9c09-488c-aede-0dbeb364e279`, which introduced a fused commit with an opener that rebuilds the unstored nodes and a certificate that transfers by equality of the root and the proof. No module of it is copied.

The 83 modules whose names begin with `W64` are new.
