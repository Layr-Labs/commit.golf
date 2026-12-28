import CommitGolfCandidate.RDStep
import CommitGolfCandidate.D2HeaderStart
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
def advance (_j : Nat) : List Instr := [.ADD .x23 .x23 .x15]
def wrap42Ops (j : Nat) : List Instr :=
  if j = 83 then [.ADDI .x22 .x12 2032] else if j = 125 then [.ADDI .x22 .x22 2016] else []
def rotate (j : Nat) : List Instr := advance j ++ wrap42Ops j
def rowsBefore (j : Nat) := if j<120 then j/4 else 30+(j-120)/3
def lineBefore (j : Nat) := 1008*j + rowsBefore j + j/42 + j/84
def refPC (j : Fin 126) : Nat := 81989 + lineBefore j.val
def tilePC (t : Nat) : Nat :=
  if t < 174762 then 81989 + lineBefore (t%126) else 210032
def incAt (j : Nat) := 1+(if j=83 ∨ j=125 then 1 else 0)
def incrLength (t : Nat) := incAt (t%126)
theorem widthLaw : ∀ j : Fin 126,
    lineBefore j.val + (bodySteps j.val + incAt j.val) =
      if j.val=125 then 127045 else lineBefore (j.val+1) := by decide +kernel
private theorem bumpSite : ∀ j : Fin 126,
    let p := refPC j + bodySteps j.val
    (rotate j.val).all setupOp = true ∧ listed p (rotate j.val) = true ∧
    (rotate j.val).length = incAt j.val := by decide +kernel
theorem loopSite : hasOp 209034 (.BGEU .x23 .x28 3992) ∧
    hasOp 209035 (.JAL .x0 (BitVec.ofInt 21 (4 * (81989 - 209035 : Int)))) := by decide +kernel
attribute [local irreducible] R4.getOp R4.listed rotate
theorem bumps (t : Nat) (bt : t < 174762) :
    (rotate (t % 126)).all setupOp = true ∧ listed (tilePC t + bodySteps (t%126)) (rotate (t % 126)) = true ∧
    (rotate (t % 126)).length = incrLength t := by
  have q := bumpSite ⟨t % 126, Nat.mod_lt t (by decide)⟩
  simpa only [Fin.val_mk, refPC, tilePC, if_pos bt, incrLength] using q
end CommitGolfCandidate.RungD.Tile
