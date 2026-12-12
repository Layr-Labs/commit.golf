import CommitGolfCandidate.GradedReference.TwoPermutationPackedLeafFetch

/-! # The paired commit loop in the delivered image

Words 0..10 set up the commitment, heap, stride and leaf reply pointers (`t0` is already 0 at entry, so no
setup word writes it). Word 11 jumps directly to word 152,065. A block (8,192 leaves, 4,096 pairs) is
the prologue (152065..152066), pass 1 (16 words per pair at 152067), the pass-2 setup (217603..217604),
pass 2 (2 words per pair at 217605), the pass-3 setup (225797..225799), pass 3 (8 words per pair at
225800) and the epilogue (258568), followed by the latch `beq s4,s5,<258571>` (258569) and
`jal zero,<152065>` (258570). The exit (258571..258575) sets up parent loop 1 and jumps to 53369.
The first pair of pass 2 is `add a0,a0,s6 ; ecall`: the rewind `s6` includes the pair's 512-byte advance. The
first pair of pass 3 starts `add a0,a0,s7 ; sd a0,168(a0) ; addi a2,s4,200`: the rewind `s7` includes the pair's
312-byte advance and the reply pointer comes straight from `s4`. Every other pair is uniform (`p2OpAt`,
`p3OpAt`). Every decoded instruction below is checked against the artifact by the kernel. -/
namespace GradedTwoPermutation.RV64.C3P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
attribute [local irreducible] ArtifactEncoding.decode

def cpc (index : Nat) : Word := BitVec.ofNat 64 (4096 + 4 * index)

def blockStart : Nat := 152065
def p1Index (p : Nat) : Nat := 152067 + 16 * p
def p2Setup : Nat := 217603
def p2Index (p : Nat) : Nat := 217605 + 2 * p
def p3Setup : Nat := 225797
def p3Index (p : Nat) : Nat := 225800 + 8 * p
def epilogue : Nat := 258568

/-- `s0` is the commitment buffer, 32 bytes before the heap in `s1`. -/
def setupOps : List Instr :=
  [.ADDI .x8 .x11 0, .ADDI .x9 .x12 0, .LUI .x19 0x20000, .ADD .x20 .x8 .x19,
   .ADDI .x6 .x0 200, .SLLI .x6 .x6 24, .ADD .x21 .x20 .x6,
   .ADDI .x10 .x10 3840,
   .LUI .x22 0xffe00, .ADDI .x23 .x22 328, .ADDI .x22 .x22 496]

def prologueOps : List Instr :=
  [.ADDI .x11 .x0 64, .ADDI .x13 .x0 0]

def p1Ops : List Instr :=
  [.ADDI .x10 .x10 448, .ADDI .x12 .x10 32, .ECALL, .ADDI .x10 .x10 3904, .ADDI .x12 .x10 192, .ECALL,
   .ADDI .x10 .x10 192, .ECALL, .ADDI .x10 .x10 64, .ADDI .x12 .x10 0, .ECALL,
   .ADDI .x10 .x10 192, .ADDI .x12 .x10 3936, .ECALL, .ADDI .x10 .x10 3904, .ECALL]

def p2SetupOps : List Instr := [.ADDI .x5 .x0 2, .ADDI .x11 .x0 32]

def p2Ops : List Instr := [.ADDI .x10 .x10 512, .ECALL]

def p3SetupOps : List Instr :=
  [.ADDI .x5 .x0 0, .ADDI .x11 .x0 200, .ADDI .x13 .x0 1]

def p3Ops : List Instr :=
  [.ADDI .x10 .x10 312, .SD .x10 .x10 168, .ADDI .x12 .x12 200, .ECALL,
   .ADDI .x10 .x10 200, .SD .x10 .x10 16, .ADDI .x12 .x12 200, .ECALL]

def epilogueOps : List Instr := [.ADDI .x20 .x12 0]

/-- The parent output begins at the commitment base plus the heap stride. -/
def exitOps : List Instr :=
  [.ADDI .x10 .x21 4064, .ADD .x12 .x8 .x19, .ADDI .x11 .x0 64, .ADDI .x13 .x0 0]

def opAt (ops : List Instr) (offset : Nat) : Instr := (ops[offset]?).getD .EBREAK

/-- Pass 2's words: pair 0 starts with the rewind `add a0,a0,s6` instead of `addi a0,a0,512`. -/
def p2OpAt (p offset : Nat) : Instr := if p = 0 ∧ offset = 0 then .ADD .x10 .x10 .x22 else opAt p2Ops offset

/-- Pass 3's words: pair 0 starts with the rewind `add a0,a0,s7` instead of `addi a0,a0,312`, and its first reply
pointer is `addi a2,s4,200` instead of `addi a2,a2,200`. -/
def p3OpAt (p offset : Nat) : Instr :=
  if p = 0 ∧ offset = 0 then .ADD .x10 .x10 .x23
  else if p = 0 ∧ offset = 2 then .ADDI .x12 .x20 200 else opAt p3Ops offset

theorem fetch_word (state : MachineState) (index : Nat) (inCode : index < 262071)
    (pc : state.pc = cpc index) (instruction : Instr)
    (decoded : Manifest.decodeBase (packed_wideCodeWord index) = some instruction) :
    fetch packedWideCommitImage state = some (.base instruction) :=
  packed_wide_fetch_decoded state index inCode pc instruction decoded

private def P1TileDecodes (tile : Nat) : Prop :=
  ∀ slot : Fin 32, ∀ offset : Fin 16,
    Manifest.decodeBase (packed_wideCodeWord (p1Index (32 * tile + slot.val) + offset.val)) =
      some (opAt p1Ops offset.val)

private def P2TileDecodes (tile : Nat) : Prop :=
  ∀ slot : Fin 256, ∀ offset : Fin 2,
    Manifest.decodeBase (packed_wideCodeWord (p2Index (256 * tile + slot.val) + offset.val)) =
      some (p2OpAt (256 * tile + slot.val) offset.val)

private def P3TileDecodes (tile : Nat) : Prop :=
  ∀ slot : Fin 64, ∀ offset : Fin 8,
    Manifest.decodeBase (packed_wideCodeWord (p3Index (64 * tile + slot.val) + offset.val)) =
      some (p3OpAt (64 * tile + slot.val) offset.val)

private theorem p1_tile0 : P1TileDecodes 0 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile1 : P1TileDecodes 1 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile2 : P1TileDecodes 2 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile3 : P1TileDecodes 3 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile4 : P1TileDecodes 4 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile5 : P1TileDecodes 5 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile6 : P1TileDecodes 6 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile7 : P1TileDecodes 7 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile8 : P1TileDecodes 8 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile9 : P1TileDecodes 9 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile10 : P1TileDecodes 10 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile11 : P1TileDecodes 11 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile12 : P1TileDecodes 12 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile13 : P1TileDecodes 13 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile14 : P1TileDecodes 14 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile15 : P1TileDecodes 15 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile16 : P1TileDecodes 16 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile17 : P1TileDecodes 17 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile18 : P1TileDecodes 18 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile19 : P1TileDecodes 19 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile20 : P1TileDecodes 20 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile21 : P1TileDecodes 21 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile22 : P1TileDecodes 22 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile23 : P1TileDecodes 23 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile24 : P1TileDecodes 24 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile25 : P1TileDecodes 25 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile26 : P1TileDecodes 26 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile27 : P1TileDecodes 27 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile28 : P1TileDecodes 28 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile29 : P1TileDecodes 29 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile30 : P1TileDecodes 30 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile31 : P1TileDecodes 31 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile32 : P1TileDecodes 32 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile33 : P1TileDecodes 33 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile34 : P1TileDecodes 34 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile35 : P1TileDecodes 35 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile36 : P1TileDecodes 36 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile37 : P1TileDecodes 37 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile38 : P1TileDecodes 38 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile39 : P1TileDecodes 39 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile40 : P1TileDecodes 40 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile41 : P1TileDecodes 41 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile42 : P1TileDecodes 42 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile43 : P1TileDecodes 43 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile44 : P1TileDecodes 44 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile45 : P1TileDecodes 45 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile46 : P1TileDecodes 46 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile47 : P1TileDecodes 47 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile48 : P1TileDecodes 48 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile49 : P1TileDecodes 49 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile50 : P1TileDecodes 50 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile51 : P1TileDecodes 51 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile52 : P1TileDecodes 52 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile53 : P1TileDecodes 53 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile54 : P1TileDecodes 54 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile55 : P1TileDecodes 55 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile56 : P1TileDecodes 56 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile57 : P1TileDecodes 57 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile58 : P1TileDecodes 58 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile59 : P1TileDecodes 59 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile60 : P1TileDecodes 60 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile61 : P1TileDecodes 61 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile62 : P1TileDecodes 62 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile63 : P1TileDecodes 63 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile64 : P1TileDecodes 64 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile65 : P1TileDecodes 65 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile66 : P1TileDecodes 66 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile67 : P1TileDecodes 67 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile68 : P1TileDecodes 68 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile69 : P1TileDecodes 69 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile70 : P1TileDecodes 70 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile71 : P1TileDecodes 71 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile72 : P1TileDecodes 72 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile73 : P1TileDecodes 73 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile74 : P1TileDecodes 74 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile75 : P1TileDecodes 75 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile76 : P1TileDecodes 76 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile77 : P1TileDecodes 77 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile78 : P1TileDecodes 78 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile79 : P1TileDecodes 79 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile80 : P1TileDecodes 80 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile81 : P1TileDecodes 81 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile82 : P1TileDecodes 82 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile83 : P1TileDecodes 83 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile84 : P1TileDecodes 84 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile85 : P1TileDecodes 85 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile86 : P1TileDecodes 86 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile87 : P1TileDecodes 87 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile88 : P1TileDecodes 88 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile89 : P1TileDecodes 89 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile90 : P1TileDecodes 90 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile91 : P1TileDecodes 91 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile92 : P1TileDecodes 92 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile93 : P1TileDecodes 93 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile94 : P1TileDecodes 94 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile95 : P1TileDecodes 95 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile96 : P1TileDecodes 96 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile97 : P1TileDecodes 97 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile98 : P1TileDecodes 98 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile99 : P1TileDecodes 99 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile100 : P1TileDecodes 100 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile101 : P1TileDecodes 101 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile102 : P1TileDecodes 102 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile103 : P1TileDecodes 103 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile104 : P1TileDecodes 104 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile105 : P1TileDecodes 105 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile106 : P1TileDecodes 106 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile107 : P1TileDecodes 107 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile108 : P1TileDecodes 108 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile109 : P1TileDecodes 109 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile110 : P1TileDecodes 110 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile111 : P1TileDecodes 111 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile112 : P1TileDecodes 112 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile113 : P1TileDecodes 113 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile114 : P1TileDecodes 114 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile115 : P1TileDecodes 115 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile116 : P1TileDecodes 116 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile117 : P1TileDecodes 117 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile118 : P1TileDecodes 118 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile119 : P1TileDecodes 119 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile120 : P1TileDecodes 120 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile121 : P1TileDecodes 121 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile122 : P1TileDecodes 122 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile123 : P1TileDecodes 123 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile124 : P1TileDecodes 124 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile125 : P1TileDecodes 125 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile126 : P1TileDecodes 126 := by unfold P1TileDecodes; decide +kernel
private theorem p1_tile127 : P1TileDecodes 127 := by unfold P1TileDecodes; decide +kernel

private theorem p1_tiles (tile : Nat) (bound : tile < 128) : P1TileDecodes tile := by
  interval_cases tile
  exacts [p1_tile0, p1_tile1, p1_tile2, p1_tile3, p1_tile4, p1_tile5, p1_tile6, p1_tile7, p1_tile8, p1_tile9, p1_tile10, p1_tile11, p1_tile12, p1_tile13, p1_tile14, p1_tile15, p1_tile16, p1_tile17, p1_tile18, p1_tile19, p1_tile20, p1_tile21, p1_tile22, p1_tile23, p1_tile24, p1_tile25, p1_tile26, p1_tile27, p1_tile28, p1_tile29, p1_tile30, p1_tile31, p1_tile32, p1_tile33, p1_tile34, p1_tile35, p1_tile36, p1_tile37, p1_tile38, p1_tile39, p1_tile40, p1_tile41, p1_tile42, p1_tile43, p1_tile44, p1_tile45, p1_tile46, p1_tile47, p1_tile48, p1_tile49, p1_tile50, p1_tile51, p1_tile52, p1_tile53, p1_tile54, p1_tile55, p1_tile56, p1_tile57, p1_tile58, p1_tile59, p1_tile60, p1_tile61, p1_tile62, p1_tile63, p1_tile64, p1_tile65, p1_tile66, p1_tile67, p1_tile68, p1_tile69, p1_tile70, p1_tile71, p1_tile72, p1_tile73, p1_tile74, p1_tile75, p1_tile76, p1_tile77, p1_tile78, p1_tile79, p1_tile80, p1_tile81, p1_tile82, p1_tile83, p1_tile84, p1_tile85, p1_tile86, p1_tile87, p1_tile88, p1_tile89, p1_tile90, p1_tile91, p1_tile92, p1_tile93, p1_tile94, p1_tile95, p1_tile96, p1_tile97, p1_tile98, p1_tile99, p1_tile100, p1_tile101, p1_tile102, p1_tile103, p1_tile104, p1_tile105, p1_tile106, p1_tile107, p1_tile108, p1_tile109, p1_tile110, p1_tile111, p1_tile112, p1_tile113, p1_tile114, p1_tile115, p1_tile116, p1_tile117, p1_tile118, p1_tile119, p1_tile120, p1_tile121, p1_tile122, p1_tile123, p1_tile124, p1_tile125, p1_tile126, p1_tile127]

private theorem p2_tile0 : P2TileDecodes 0 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile1 : P2TileDecodes 1 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile2 : P2TileDecodes 2 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile3 : P2TileDecodes 3 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile4 : P2TileDecodes 4 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile5 : P2TileDecodes 5 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile6 : P2TileDecodes 6 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile7 : P2TileDecodes 7 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile8 : P2TileDecodes 8 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile9 : P2TileDecodes 9 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile10 : P2TileDecodes 10 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile11 : P2TileDecodes 11 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile12 : P2TileDecodes 12 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile13 : P2TileDecodes 13 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile14 : P2TileDecodes 14 := by unfold P2TileDecodes; decide +kernel
private theorem p2_tile15 : P2TileDecodes 15 := by unfold P2TileDecodes; decide +kernel

private theorem p2_tiles (tile : Nat) (bound : tile < 16) : P2TileDecodes tile := by
  interval_cases tile
  exacts [p2_tile0, p2_tile1, p2_tile2, p2_tile3, p2_tile4, p2_tile5, p2_tile6, p2_tile7, p2_tile8, p2_tile9, p2_tile10, p2_tile11, p2_tile12, p2_tile13, p2_tile14, p2_tile15]

private theorem p3_tile0 : P3TileDecodes 0 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile1 : P3TileDecodes 1 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile2 : P3TileDecodes 2 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile3 : P3TileDecodes 3 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile4 : P3TileDecodes 4 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile5 : P3TileDecodes 5 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile6 : P3TileDecodes 6 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile7 : P3TileDecodes 7 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile8 : P3TileDecodes 8 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile9 : P3TileDecodes 9 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile10 : P3TileDecodes 10 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile11 : P3TileDecodes 11 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile12 : P3TileDecodes 12 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile13 : P3TileDecodes 13 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile14 : P3TileDecodes 14 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile15 : P3TileDecodes 15 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile16 : P3TileDecodes 16 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile17 : P3TileDecodes 17 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile18 : P3TileDecodes 18 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile19 : P3TileDecodes 19 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile20 : P3TileDecodes 20 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile21 : P3TileDecodes 21 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile22 : P3TileDecodes 22 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile23 : P3TileDecodes 23 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile24 : P3TileDecodes 24 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile25 : P3TileDecodes 25 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile26 : P3TileDecodes 26 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile27 : P3TileDecodes 27 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile28 : P3TileDecodes 28 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile29 : P3TileDecodes 29 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile30 : P3TileDecodes 30 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile31 : P3TileDecodes 31 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile32 : P3TileDecodes 32 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile33 : P3TileDecodes 33 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile34 : P3TileDecodes 34 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile35 : P3TileDecodes 35 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile36 : P3TileDecodes 36 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile37 : P3TileDecodes 37 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile38 : P3TileDecodes 38 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile39 : P3TileDecodes 39 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile40 : P3TileDecodes 40 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile41 : P3TileDecodes 41 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile42 : P3TileDecodes 42 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile43 : P3TileDecodes 43 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile44 : P3TileDecodes 44 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile45 : P3TileDecodes 45 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile46 : P3TileDecodes 46 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile47 : P3TileDecodes 47 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile48 : P3TileDecodes 48 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile49 : P3TileDecodes 49 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile50 : P3TileDecodes 50 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile51 : P3TileDecodes 51 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile52 : P3TileDecodes 52 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile53 : P3TileDecodes 53 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile54 : P3TileDecodes 54 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile55 : P3TileDecodes 55 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile56 : P3TileDecodes 56 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile57 : P3TileDecodes 57 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile58 : P3TileDecodes 58 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile59 : P3TileDecodes 59 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile60 : P3TileDecodes 60 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile61 : P3TileDecodes 61 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile62 : P3TileDecodes 62 := by unfold P3TileDecodes; decide +kernel
private theorem p3_tile63 : P3TileDecodes 63 := by unfold P3TileDecodes; decide +kernel

private theorem p3_tiles (tile : Nat) (bound : tile < 64) : P3TileDecodes tile := by
  interval_cases tile
  exacts [p3_tile0, p3_tile1, p3_tile2, p3_tile3, p3_tile4, p3_tile5, p3_tile6, p3_tile7, p3_tile8, p3_tile9, p3_tile10, p3_tile11, p3_tile12, p3_tile13, p3_tile14, p3_tile15, p3_tile16, p3_tile17, p3_tile18, p3_tile19, p3_tile20, p3_tile21, p3_tile22, p3_tile23, p3_tile24, p3_tile25, p3_tile26, p3_tile27, p3_tile28, p3_tile29, p3_tile30, p3_tile31, p3_tile32, p3_tile33, p3_tile34, p3_tile35, p3_tile36, p3_tile37, p3_tile38, p3_tile39, p3_tile40, p3_tile41, p3_tile42, p3_tile43, p3_tile44, p3_tile45, p3_tile46, p3_tile47, p3_tile48, p3_tile49, p3_tile50, p3_tile51, p3_tile52, p3_tile53, p3_tile54, p3_tile55, p3_tile56, p3_tile57, p3_tile58, p3_tile59, p3_tile60, p3_tile61, p3_tile62, p3_tile63]

theorem fetch_p1 (p : Nat) (bound : p < 4096) (offset : Nat) (inside : offset < 16) (state : MachineState)
    (pc : state.pc = cpc (p1Index p + offset)) :
    fetch packedWideCommitImage state = some (.base (opAt p1Ops offset)) := by
  have tile := p1_tiles (p / 32) (by omega) ⟨p % 32, by omega⟩ ⟨offset, inside⟩
  have pos : 32 * (p / 32) + p % 32 = p := by omega
  simp only [Fin.val_mk, pos] at tile
  exact fetch_word state _ (by unfold p1Index; omega) pc _ tile

theorem fetch_p2_at (p : Nat) (bound : p < 4096) (offset : Nat) (inside : offset < 2) (state : MachineState)
    (pc : state.pc = cpc (p2Index p + offset)) :
    fetch packedWideCommitImage state = some (.base (p2OpAt p offset)) := by
  have tile := p2_tiles (p / 256) (by omega) ⟨p % 256, by omega⟩ ⟨offset, inside⟩
  have pos : 256 * (p / 256) + p % 256 = p := by omega
  simp only [Fin.val_mk, pos] at tile
  exact fetch_word state _ (by unfold p2Index; omega) pc _ tile

/-- A uniform word of pass 2 (every word except the first of pair 0). -/
theorem fetch_p2 (p : Nat) (bound : p < 4096) (offset : Nat) (inside : offset < 2) (uniform : 0 < p ∨ 0 < offset)
    (state : MachineState) (pc : state.pc = cpc (p2Index p + offset)) :
    fetch packedWideCommitImage state = some (.base (opAt p2Ops offset)) := by
  have op : p2OpAt p offset = opAt p2Ops offset := by unfold p2OpAt; rw [if_neg (by omega)]
  rw [← op]
  exact fetch_p2_at p bound offset inside state pc

/-- The first word of pass 2's pair 0: the rewind `add a0,a0,s6`. -/
theorem fetch_p2_first (state : MachineState) (pc : state.pc = cpc (p2Index 0)) :
    fetch packedWideCommitImage state = some (.base (.ADD .x10 .x10 .x22)) :=
  fetch_p2_at 0 (by decide) 0 (by decide) state (by simpa using pc)

theorem fetch_p3_at (p : Nat) (bound : p < 4096) (offset : Nat) (inside : offset < 8) (state : MachineState)
    (pc : state.pc = cpc (p3Index p + offset)) :
    fetch packedWideCommitImage state = some (.base (p3OpAt p offset)) := by
  have tile := p3_tiles (p / 64) (by omega) ⟨p % 64, by omega⟩ ⟨offset, inside⟩
  have pos : 64 * (p / 64) + p % 64 = p := by omega
  simp only [Fin.val_mk, pos] at tile
  exact fetch_word state _ (by unfold p3Index; omega) pc _ tile

/-- A uniform word of pass 3 (every word except words 0 and 2 of pair 0). -/
theorem fetch_p3 (p : Nat) (bound : p < 4096) (offset : Nat) (inside : offset < 8)
    (uniform : 0 < p ∨ (offset ≠ 0 ∧ offset ≠ 2)) (state : MachineState) (pc : state.pc = cpc (p3Index p + offset)) :
    fetch packedWideCommitImage state = some (.base (opAt p3Ops offset)) := by
  have op : p3OpAt p offset = opAt p3Ops offset := by unfold p3OpAt; rw [if_neg (by omega), if_neg (by omega)]
  rw [← op]
  exact fetch_p3_at p bound offset inside state pc

/-- Word 0 of pass 3's pair 0: the rewind `add a0,a0,s7`. -/
theorem fetch_p3_first0 (state : MachineState) (pc : state.pc = cpc (p3Index 0)) :
    fetch packedWideCommitImage state = some (.base (.ADD .x10 .x10 .x23)) :=
  fetch_p3_at 0 (by decide) 0 (by decide) state (by simpa using pc)

/-- Word 2 of pass 3's pair 0: the first reply pointer `addi a2,s4,200`. -/
theorem fetch_p3_first2 (state : MachineState) (pc : state.pc = cpc (p3Index 0 + 2)) :
    fetch packedWideCommitImage state = some (.base (.ADDI .x12 .x20 200)) :=
  fetch_p3_at 0 (by decide) 2 (by decide) state pc

private theorem setup_decoded : ∀ i : Fin 11,
    Manifest.decodeBase (packed_wideCodeWord i.val) = some (opAt setupOps i.val) := by decide +kernel
private theorem prologue_decoded : ∀ i : Fin 2,
    Manifest.decodeBase (packed_wideCodeWord (blockStart + i.val)) = some (opAt prologueOps i.val) := by
  decide +kernel
private theorem p2_setup_decoded : ∀ i : Fin 2,
    Manifest.decodeBase (packed_wideCodeWord (p2Setup + i.val)) = some (opAt p2SetupOps i.val) := by
  decide +kernel
private theorem p3_setup_decoded : ∀ i : Fin 3,
    Manifest.decodeBase (packed_wideCodeWord (p3Setup + i.val)) = some (opAt p3SetupOps i.val) := by
  decide +kernel
private theorem epilogue_decoded : ∀ i : Fin 1,
    Manifest.decodeBase (packed_wideCodeWord (epilogue + i.val)) = some (opAt epilogueOps i.val) := by
  decide +kernel
private theorem exit_decoded : ∀ i : Fin 4,
    Manifest.decodeBase (packed_wideCodeWord (258571 + i.val)) = some (opAt exitOps i.val) := by
  decide +kernel

theorem fetch_setup (i : Nat) (inside : i < 11) (state : MachineState) (pc : state.pc = cpc i) :
    fetch packedWideCommitImage state = some (.base (opAt setupOps i)) :=
  fetch_word state _ (by omega) pc _ (setup_decoded ⟨i, inside⟩)

theorem fetch_prologue (i : Nat) (inside : i < 2) (state : MachineState) (pc : state.pc = cpc (blockStart + i)) :
    fetch packedWideCommitImage state = some (.base (opAt prologueOps i)) :=
  fetch_word state _ (by unfold blockStart; omega) pc _ (prologue_decoded ⟨i, inside⟩)

theorem fetch_p2_setup (i : Nat) (inside : i < 2) (state : MachineState) (pc : state.pc = cpc (p2Setup + i)) :
    fetch packedWideCommitImage state = some (.base (opAt p2SetupOps i)) :=
  fetch_word state _ (by unfold p2Setup; omega) pc _ (p2_setup_decoded ⟨i, inside⟩)

theorem fetch_p3_setup (i : Nat) (inside : i < 3) (state : MachineState) (pc : state.pc = cpc (p3Setup + i)) :
    fetch packedWideCommitImage state = some (.base (opAt p3SetupOps i)) :=
  fetch_word state _ (by unfold p3Setup; omega) pc _ (p3_setup_decoded ⟨i, inside⟩)

theorem fetch_epilogue (i : Nat) (inside : i < 1) (state : MachineState) (pc : state.pc = cpc (epilogue + i)) :
    fetch packedWideCommitImage state = some (.base (opAt epilogueOps i)) :=
  fetch_word state _ (by unfold epilogue; omega) pc _ (epilogue_decoded ⟨i, inside⟩)

theorem fetch_exit (i : Nat) (inside : i < 4) (state : MachineState) (pc : state.pc = cpc (258571 + i)) :
    fetch packedWideCommitImage state = some (.base (opAt exitOps i)) :=
  fetch_word state _ (by omega) pc _ (exit_decoded ⟨i, inside⟩)

theorem fetch_first_jump (state : MachineState) (pc : state.pc = cpc 11) :
    fetch packedWideCommitImage state = some (.base (.JAL .x0 608216)) :=
  fetch_word state 11 (by decide) pc _ (by decide +kernel)

theorem fetch_latch (state : MachineState) (pc : state.pc = cpc 258569) :
    fetch packedWideCommitImage state = some (.base (.BEQ .x20 .x21 8)) :=
  fetch_word state 258569 (by decide) pc _ (by decide +kernel)

theorem fetch_loop_jump (state : MachineState) (pc : state.pc = cpc 258570) :
    fetch packedWideCommitImage state = some (.base (.JAL .x0 1671132)) :=
  fetch_word state 258570 (by decide) pc _ (by decide +kernel)

theorem fetch_exit_jump (state : MachineState) (pc : state.pc = cpc 258575) :
    fetch packedWideCommitImage state = some (.base (.JAL .x0 1276328)) :=
  fetch_word state 258575 (by decide) pc _ (by decide +kernel)

end GradedTwoPermutation.RV64.C3P
