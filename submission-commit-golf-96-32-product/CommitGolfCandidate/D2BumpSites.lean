import CommitGolfCandidate.D2HeaderStart
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
def advance (j : Nat) : List Instr :=
  [.ADD .x21 .x21 .x15, .ADD .x23 .x23 .x15] ++
    (if j % 3 = 2 then [.ADD .x24 .x24 .x16] else [])
def wrap42Ops (j : Nat) : List Instr :=
  if j % 42 = 41 then [.ADDI .x22 .x22 2016, .ADDI .x29 .x10 2032] else []
def rotate (j : Nat) : List Instr := advance j ++ wrap42Ops j
def refPC (j : Fin 126) : Nat := 81987 + 1009 * j.val + j.val / 3 + 2 * (j.val / 42)
def tilePC (t : Nat) : Nat :=
  if t < 174762 then 81987 + 1009 * (t % 126) + (t % 126) / 3 + 2 * ((t % 126) / 42) else 210049
def incrLength (t : Nat) : Nat :=
  2 + (if t % 3 = 2 then 1 else 0) + (if t % 42 = 41 then 2 else 0)
private theorem bumpSite : ∀ j : Fin 126,
    let p := refPC j + 1007
    (rotate j.val).all setupOp = true ∧ listed p (rotate j.val) = true ∧
    (rotate j.val).length = 2 + (if j.val % 3 = 2 then 1 else 0) + (if j.val % 42 = 41 then 2 else 0) := by
  decide +kernel
theorem loopSite : hasOp 209169 (.BGEU .x23 .x26 3520) ∧
    hasOp 209170 (.JAL .x0 (BitVec.ofInt 21 (4 * (81987 - 209170 : Int)))) := by decide +kernel
attribute [local irreducible] R4.getOp R4.listed rotate
theorem bumps (t : Nat) (bt : t < 174762) :
    (rotate (t % 126)).all setupOp = true ∧ listed (tilePC t + 1007) (rotate (t % 126)) = true ∧
    (rotate (t % 126)).length = incrLength t := by
  have q := bumpSite ⟨t % 126, Nat.mod_lt t (by decide)⟩
  have m3 : (t % 126) % 3 = t % 3 := by omega
  have m42 : (t % 126) % 42 = t % 42 := by omega
  simpa only [Fin.val_mk, refPC, tilePC, if_pos bt, incrLength, m3, m42] using q
end CommitGolfCandidate.RungD.Tile
