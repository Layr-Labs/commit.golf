import CommitGolfCandidate.GroupOpenStep
import CommitGolfCandidate.GroupOpenVirtual
import CommitGolfCandidate.GroupOpenInitial
import CommitGolfCandidate.GroupOpenTableInit

namespace TwoPermutationPrototype.GroupedOpening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64
open Opening (RecordMarks)
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

def layoutRows : List Row :=
  [(0,.ADDI .x20 .x15 0),(1,.ADDI .x21 .x15 0),(2,.BNE .x16 .x0 2844),
   (713,.ADDI .x8 .x13 0),(714,.ADDI .x9 .x12 0),(715,.LUI .x18 2),(716,.LUI .x19 1024),
   (717,.LUI .x6 131072),(718,.ADD .x24 .x9 .x6),(719,.SLLI .x6 .x6 3),(720,.ADD .x22 .x24 .x6),
   (721,.ADDI .x23 .x0 1),(722,.SLLI .x25 .x16 3),(723,.LUI .x26 1),(724,.ADDI .x27 .x0 256)]
def configRows : List Row :=
  [(725,.ADDI .x10 .x0 1024),(726,.ADDI .x12 .x0 1536),(727,.ADDI .x11 .x0 200),(728,.ADDI .x13 .x0 1),
   (729,.ADDI .x4 .x0 (-1)),(730,.ADDI .x14 .x8 0),(731,.ADD .x17 .x8 .x25),(732,.SRLI .x1 .x4 48)]
def keyRows : List Row :=
  [(733,.LD .x31 .x22 8),(734,.SD .x10 .x31 8),(735,.LD .x31 .x22 16),(736,.SD .x10 .x31 16),
   (737,.LD .x31 .x22 24),(738,.SD .x10 .x31 24)]
/-- Row 739 jumps to the fused loop's entry (4096, `addi x25,x9,0`, then phase 0 at 4097). Row 732 already set the
table-entry mask `x1 = (2^64 - 1) >>> 48 = 65535` from `x4 = -1`; `x2` keeps the ABI's `sp`, the table base. -/
def markRows : List Row := [(739,.JAL .x0 13428)]
def headerRows := layoutRows++configRows++keyRows++markRows
def header (s : MachineState) := walkRows s headerRows

/-! The delivered header executes three rows fewer than `headerRows`, which stays as the reference the proofs start
from. Row 715 (`s2 = 8192`) and the configuration rows 726 (`a2 = 1536`) and 728 (`a3 = 1`) wrote registers that
are overwritten before they are read. Row 2 now branches to 716, row 716 does `s1 = a2` (old row 714), row 726
`s3 = 1024 << 12` (old row 716) and row 728 `s0 = a3` (old row 713); words 713..715 are no longer reached. -/
def liveLayoutRows : List Row :=
  [(0,.ADDI .x20 .x15 0),(1,.ADDI .x21 .x15 0),(2,.BNE .x16 .x0 2856),(716,.ADDI .x9 .x12 0)]
/-- Rows 717..725, executed by both headers. -/
def sharedRows : List Row :=
  [(717,.LUI .x6 131072),(718,.ADD .x24 .x9 .x6),(719,.SLLI .x6 .x6 3),(720,.ADD .x22 .x24 .x6),
   (721,.ADDI .x23 .x0 1),(722,.SLLI .x25 .x16 3),(723,.LUI .x26 1),(724,.ADDI .x27 .x0 256),(725,.ADDI .x10 .x0 1024)]
def liveMidRows : List Row := [(726,.LUI .x19 1024),(727,.ADDI .x11 .x0 200),(728,.ADDI .x8 .x13 0)]
/-- Rows 729..732, executed by both headers. -/
def lateRows : List Row := [(729,.ADDI .x4 .x0 (-1)),(730,.ADDI .x14 .x8 0),(731,.ADD .x17 .x8 .x25),(732,.SRLI .x1 .x4 48)]
/-- Rows 729..732 of the delivered header: the dead `addi x14,x8,0` (old 730) is gone, `x17 = x8 + x25` moves to 730 and
the cap stage's heap base `x25 = x9`, which the reference sets at word 4096, is set at 731. -/
def liveLateRows : List Row := [(729,.ADDI .x4 .x0 (-1)),(730,.ADD .x17 .x8 .x25),(731,.ADDI .x25 .x9 0),(732,.SRLI .x1 .x4 48)]
/-- Row 739 of the delivered header jumps straight to the fused loop's first phase at 4097. -/
def liveMarkRows : List Row := [(739,.JAL .x0 13432)]
def liveHeaderRows := liveLayoutRows++sharedRows++liveMidRows++liveLateRows++keyRows++liveMarkRows

/-- The reference header in the same pieces. -/
def oldLeadRows : List Row :=
  [(0,.ADDI .x20 .x15 0),(1,.ADDI .x21 .x15 0),(2,.BNE .x16 .x0 2844),
   (713,.ADDI .x8 .x13 0),(714,.ADDI .x9 .x12 0),(715,.LUI .x18 2),(716,.LUI .x19 1024)]
def oldMidRows : List Row := [(726,.ADDI .x12 .x0 1536),(727,.ADDI .x11 .x0 200),(728,.ADDI .x13 .x0 1)]
theorem header_pieces : headerRows=oldLeadRows++sharedRows++oldMidRows++lateRows++keyRows++markRows := rfl
theorem layout_pieces : layoutRows++[(725,.ADDI .x10 .x0 1024)]=oldLeadRows++sharedRows := rfl

def keyOf (td : BitVec (8*actual.sizes.trapdoor)) := td.extractLsb' (8*4831838216) 192

theorem nested_slice {n outer width start len : Nat} (word : BitVec n) (bound : start+len≤width) :
    (word.extractLsb' outer width).extractLsb' start len=word.extractLsb' (outer+start) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have mid : start+j<width := by omega
  simp [mid,hj,Nat.add_assoc]

end TwoPermutationPrototype.GroupedOpening
