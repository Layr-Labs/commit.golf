import CommitGolfCandidate.GradedReference.TwoPermutationPackedLeafFetch
import CommitGolfCandidate.GradedReference.R1bParentRun

/-! # C9: the hardened commit code, checked word by word against the official artifact

Our commit image is the pinned leader's commit image with three control words changed (40988,
53277, 53279) and the hardened-chain code written into the leader's never-executed words
258576..260770 (`C4/gen/mkcommit.py`). Every other word is the leader's: the leader's own fetch
lemmas (stated for `packedWideCommitImage`, which is `GradedReferenceImage.submission.image .commit` of whatever
artifact the project holds) compile unchanged against our artifact, except `R1bParentControl`,
which reads the three changed words.

This module states the changed and new words as structured instruction lists and has the kernel
check each against `packed_wideCodeWord`, the official artifact's word:

* `T1` (258576..258578): `lui s2,0x200; add s2,s2,s1; j 40995`, entered from word 40988 at the end
  of the wide lane: it sets `s2 := TD + 2^21` (the slot of node 65536), the narrow lane's new stop.
* `DISPATCH` (258579..258580): `bne s2,s1,H; j 262060`, entered from word 53279.
* `H` (258581..258594): node 65536 as a leader narrow slot, `s9 := a0, s10 := a2`, then the height-9
  tags and end pointer.
* per height `h ∈ 9..16`: `glue h` (tags `h+1`, `h+257`, the end pointer `s11`), and the block of
  32 nodes (`nodeCode`), each a chain of `k` compressions, with the loop branch.
* the exit (260091..260094) and the shared height-12..16 subroutine (`L12`). -/

namespace GradedParent.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 GradedTwoPermutation GradedTwoPermutation.RV64

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
attribute [local irreducible] ArtifactEncoding.decode

/-- The 12-bit immediate of an integer offset. -/
def off (x : Int) : BitVec 12 := BitVec.ofInt 12 x

/-- Calls per parent at height `h` (9..16): 3, 6, 9, then 12. -/
def kOf (h : Nat) : Nat := if h = 9 then 3 else if h = 10 then 6 else if h = 11 then 9 else 12

/-- The `andi` mask that keeps bits `224..b-1` of the stored word's top 32 bits: `b` = 235, 233, 232,
then 231. -/
def mOf (h : Nat) : BitVec 12 := if h = 9 then 2047 else if h = 10 then 511 else if h = 11 then 255 else 127

/-- Parent `j` of a 32-parent block: tag the child window, `k` chained compressions (the first on
the window into the scratch at address 0, the middle ones on the scratch, the last into the node
slot), keep the low bits of the stored node, clear the tag. -/
def nodeCode (k : Nat) (m : BitVec 12) (j : Nat) : List Instr :=
  [.ADDI .x10 .x25 (off (-(64 * (j : Int)))), .SH .x10 .x28 62, .ADDI .x12 .x0 0, .ECALL,
   .ADDI .x10 .x0 0] ++
  List.replicate (k - 2) .ECALL ++
  [.ADDI .x12 .x26 (off (-(32 * (j : Int)))), .ECALL, .LWU .x7 .x12 28, .ANDI .x7 .x7 m,
   .SW .x12 .x7 28, .SH .x25 .x0 (off (62 - 64 * (j : Int)))]

theorem nodeCode_length (k : Nat) (m : BitVec 12) (j : Nat) (hk : 2 ≤ k) :
    (nodeCode k m j).length = k + 9 := by
  simp only [nodeCode, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

/-- Word index of the first instruction of a height's block. -/
def blockAt (h : Nat) : Nat :=
  if h = 9 then 258595 else if h = 10 then 258988 else if h = 11 then 259477 else 260095

/-- Word index of a height's glue (tags and end pointer). -/
def glueAt (h : Nat) : Nat :=
  if h = 9 then 258589 else if h = 10 then 258982 else if h = 11 then 259471
  else 260056 + 7 * (h - 12)

/-- The height glue: first tag `h+1` in `t3`, continuation tag `h+257` in `t4` and at scratch byte
62, and the end pointer `s11 := s1 + 32 (2^(24-h) - 1)`. -/
def glue (h : Nat) : List Instr :=
  [.ADDI .x28 .x0 (BitVec.ofNat 12 (h + 1)), .ADDI .x29 .x0 (BitVec.ofNat 12 (h + 257)),
   .SH .x0 .x29 62, .LUI .x27 (BitVec.ofNat 20 (2 ^ (17 - h))), .ADDI .x27 .x27 (off (-32)),
   .ADD .x27 .x27 .x9]

/-- Word `i` of the official commit image decodes to `op`. -/
def At (i : Nat) (op : Instr) : Prop := Manifest.decodeBase (packed_wideCodeWord i) = some op

/-- A list of instructions at consecutive words. -/
def CodeAt (start : Nat) (ops : List Instr) : Prop :=
  ∀ i : Fin ops.length, At (start + i.val) ops[i]

/-- The parts of parent `j`'s code. -/
def seg1 (j : Nat) : List Instr :=
  [.ADDI .x10 .x25 (off (-(64 * (j : Int)))), .SH .x10 .x28 62, .ADDI .x12 .x0 0]
def seg2 : List Instr := [.ADDI .x10 .x0 0]
def seg3 (j : Nat) : List Instr := [.ADDI .x12 .x26 (off (-(32 * (j : Int))))]
def seg4 (m : BitVec 12) (j : Nat) : List Instr :=
  [.LWU .x7 .x12 28, .ANDI .x7 .x7 m, .SW .x12 .x7 28, .SH .x25 .x0 (off (62 - 64 * (j : Int)))]

/-- Parent `j` of the block at `L`, part by part. -/
def NodeOK (L k : Nat) (m : BitVec 12) (j : Nat) : Prop :=
  CodeAt (L + (k + 9) * j) (seg1 j) ∧ At (L + (k + 9) * j + 3) .ECALL ∧
  CodeAt (L + (k + 9) * j + 4) seg2 ∧ (∀ i : Fin (k - 2), At (L + (k + 9) * j + 5 + i.val) .ECALL) ∧
  CodeAt (L + (k + 9) * j + (k + 3)) (seg3 j) ∧ At (L + (k + 9) * j + (k + 4)) .ECALL ∧
  CodeAt (L + (k + 9) * j + (k + 5)) (seg4 m j)

theorem nodes9 : ∀ j : Fin 32, NodeOK 258595 3 2047 j.val := by
  unfold NodeOK CodeAt At; decide +kernel
theorem nodes10 : ∀ j : Fin 32, NodeOK 258988 6 511 j.val := by
  unfold NodeOK CodeAt At; decide +kernel
theorem nodes11 : ∀ j : Fin 32, NodeOK 259477 9 255 j.val := by
  unfold NodeOK CodeAt At; decide +kernel
theorem nodes12 : ∀ j : Fin 32, NodeOK 260095 12 127 j.val := by
  unfold NodeOK CodeAt At; decide +kernel

/-- The block tail: advance the window and node cursors by 32 parents. The loop branch follows. -/
def blockTail : List Instr := [.ADDI .x25 .x25 (off (-2048)), .ADDI .x26 .x26 (off (-1024))]

theorem tail9 : CodeAt (258595 + 32 * 12) blockTail := by unfold CodeAt At; decide +kernel
theorem tail10 : CodeAt (258988 + 32 * 15) blockTail := by unfold CodeAt At; decide +kernel
theorem tail11 : CodeAt (259477 + 32 * 18) blockTail := by unfold CodeAt At; decide +kernel
theorem tail12 : CodeAt (260095 + 32 * 21) blockTail := by unfold CodeAt At; decide +kernel

/-- The loop branches `bne s10, s11, L_h` (back by the block's length). -/
theorem loop9 : At 258981 (.BNE .x26 .x27 (BitVec.ofInt 13 (-(4 * 386)))) := by unfold At; decide +kernel
theorem loop10 : At 259470 (.BNE .x26 .x27 (BitVec.ofInt 13 (-(4 * 482)))) := by unfold At; decide +kernel
theorem loop11 : At 260055 (.BNE .x26 .x27 (BitVec.ofInt 13 (-(4 * 578)))) := by unfold At; decide +kernel
theorem loop12 : At 260769 (.BNE .x26 .x27 (BitVec.ofInt 13 (-(4 * 674)))) := by unfold At; decide +kernel
theorem ret12 : At 260770 (.JALR .x0 .x1 0) := by unfold At; decide +kernel

theorem glue9 : CodeAt 258589 (glue 9) := by unfold CodeAt At; decide +kernel
theorem glue10 : CodeAt 258982 (glue 10) := by unfold CodeAt At; decide +kernel
theorem glue11 : CodeAt 259471 (glue 11) := by unfold CodeAt At; decide +kernel
theorem glue12 : CodeAt 260056 (glue 12) := by unfold CodeAt At; decide +kernel
theorem glue13 : CodeAt 260063 (glue 13) := by unfold CodeAt At; decide +kernel
theorem glue14 : CodeAt 260070 (glue 14) := by unfold CodeAt At; decide +kernel
theorem glue15 : CodeAt 260077 (glue 15) := by unfold CodeAt At; decide +kernel
theorem glue16 : CodeAt 260084 (glue 16) := by unfold CodeAt At; decide +kernel

/-- Heights 12..16 call the shared block at `L12` (`jal ra, L12`). -/
theorem call12 : At 260062 (.JAL .x1 (BitVec.ofInt 21 (4 * (260095 - 260062)))) := by unfold At; decide +kernel
theorem call13 : At 260069 (.JAL .x1 (BitVec.ofInt 21 (4 * (260095 - 260069)))) := by unfold At; decide +kernel
theorem call14 : At 260076 (.JAL .x1 (BitVec.ofInt 21 (4 * (260095 - 260076)))) := by unfold At; decide +kernel
theorem call15 : At 260083 (.JAL .x1 (BitVec.ofInt 21 (4 * (260095 - 260083)))) := by unfold At; decide +kernel
theorem call16 : At 260090 (.JAL .x1 (BitVec.ofInt 21 (4 * (260095 - 260090)))) := by unfold At; decide +kernel

/-- `T1`, `DISPATCH`, node 65536 and the cursor copies. -/
def entryCode : List Instr :=
  [.LUI .x18 512, .ADD .x18 .x18 .x9, .JAL .x0 (BitVec.ofInt 21 (4 * (40995 - 258578 : Int))),
   .BNE .x18 .x9 8, .JAL .x0 (BitVec.ofInt 21 (4 * (262060 - 258580 : Int))),
   .ECALL, .LHU .x7 .x12 28, .AND .x7 .x7 .x6, .SW .x12 .x7 28, .ADDI .x10 .x10 4032,
   .ADDI .x12 .x12 4064, .ADDI .x25 .x10 0, .ADDI .x26 .x12 0]

theorem entry : CodeAt 258576 entryCode := by unfold CodeAt At; decide +kernel

/-- The exit: `a0 := s9, a2 := s10, s2 := s1`, then re-enter the leader's narrow lane at the slot of
node 255 (word 51747). -/
def exitCode : List Instr :=
  [.ADDI .x10 .x25 0, .ADDI .x12 .x26 0, .ADDI .x18 .x9 0,
   .JAL .x0 (BitVec.ofInt 21 (4 * (51747 - 260094 : Int)))]

theorem exit : CodeAt 260091 exitCode := by unfold CodeAt At; decide +kernel

/-- The three changed leader words. -/
theorem patch40988 : At 40988 (.JAL .x0 (BitVec.ofInt 21 (4 * (258576 - 40988 : Int)))) := by
  unfold At; decide +kernel
theorem patch53277 : At 53277 (.BEQ .x12 .x18 8) := by unfold At; decide +kernel
theorem patch53279 : At 53279 (.JAL .x0 (BitVec.ofInt 21 (4 * (258579 - 53279 : Int)))) := by
  unfold At; decide +kernel

/-- The unchanged leader words this development reads besides the narrow and wide lane blocks
(which `R1bParentSites` checks): the wide-lane latch and its back jump, and the narrow back jump. -/
theorem latch40986 : At 40986 (.BEQ .x12 .x18 8) := by unfold At; decide +kernel
theorem back40987 : At 40987 (.JAL .x0 (BitVec.ofInt 21 (-163844))) := by unfold At; decide +kernel
theorem back53278 : At 53278 (.JAL .x0 (BitVec.ofInt 21 (-49156))) := by unfold At; decide +kernel

/-- Fetch at a checked word. -/
theorem fetch_at (s : MachineState) (i : Nat) (op : Instr) (bound : i < 262071)
    (pc : s.pc = R1bParents.ip i) (word : At i op) :
    fetch packedWideCommitImage s = some (.base op) :=
  packed_wide_fetch_decoded s i bound pc op word

end GradedParent.C9
