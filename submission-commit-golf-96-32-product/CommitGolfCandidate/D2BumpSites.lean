import CommitGolfCandidate.D2HeaderStart
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
def msgBump : List Instr := [
  .ADD .x21 .x21 .x15, .ADD .x23 .x23 .x15, .ADD .x1 .x1 .x15,
  .ADD .x3 .x3 .x15, .ADD .x4 .x4 .x15, .ADD .x14 .x14 .x15]
def rowRegs (j : Nat) : List Reg :=
  if j = 125 then [.x24, .x25, .x27, .x2]
  else (List.range (rowWin (j + 1) - rowWin j)).map fun i => rowRegOf ((rowWin j + i) % 4)
def rowStepReg (j : Nat) : Reg := if j = 125 then .x19 else .x16
def rowBumps (j : Nat) : List Instr := (rowRegs j).map fun r => .ADD r r (rowStepReg j)
def wrap42Ops (j : Nat) : List Instr :=
  if j % 42 = 41 then [.ADDI .x22 .x22 2016, .ADD .x29 .x29 .x30] else []
def rotate (j : Nat) : List Instr := msgBump ++ rowBumps j ++ wrap42Ops j
def refPC (j : Fin 126) : Nat := 81981 + 1013 * j.val + rowWin j.val + 2 * (j.val / 42)
def tilePC (t : Nat) : Nat :=
  if t < 174762 then 81981 + 1013 * (t % 126) + rowWin (t % 126) + 2 * ((t % 126) / 42) else 210064
def incrLength (t : Nat) : Nat :=
  6 + (if t % 126 = 125 then 4 else rowWin (t % 126 + 1) - rowWin (t % 126)) + (if t % 42 = 41 then 2 else 0)
private theorem bumpSite : ∀ j : Fin 126,
    let p := refPC j + 1007
    (rotate j.val).all setupOp = true ∧ listed p (rotate j.val) = true ∧
    (rotate j.val).length = 6 + (if j.val = 125 then 4 else rowWin (j.val + 1) - rowWin j.val) + (if j.val % 42 = 41 then 2 else 0) := by
  decide +kernel
theorem loopSite : hasOp 209897 (.BEQ .x22 .x20 668) ∧
    hasOp 209898 (.JAL .x0 (BitVec.ofInt 21 (4 * (81981 - 209898 : Int)))) := by decide +kernel
attribute [local irreducible] R4.getOp R4.listed rotate
theorem bumps (t : Nat) (bt : t < 174762) :
    (rotate (t % 126)).all setupOp = true ∧ listed (tilePC t + 1007) (rotate (t % 126)) = true ∧
    (rotate (t % 126)).length = incrLength t := by
  have q := bumpSite ⟨t % 126, Nat.mod_lt t (by decide)⟩
  have m42 : (t % 126) % 42 = t % 42 := by omega
  simpa only [Fin.val_mk, refPC, tilePC, if_pos bt, incrLength, m42] using q
end CommitGolfCandidate.RungD.Tile
