import CommitGolfCandidate.D2HeaderStart
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def bump : List Instr := [
.ADD .x21 .x21 .x15,.ADD .x23 .x23 .x15,.ADD .x1 .x1 .x15,.ADD .x3 .x3 .x15,.ADD .x4 .x4 .x15,.ADD .x14 .x14 .x15,.ADD .x24 .x24 .x16,.ADD .x25 .x25 .x16,.ADD .x27 .x27 .x16]
def rotate (full : Bool) := bump++(if full then [.ADDI .x22 .x22 2016,.ADD .x29 .x29 .x30] else [])
def tilePC (t : Nat) := if t<174762 then 81981+1016*(t%126)+2*((t%126)/42) else 210064
def wrap (t : Nat) := decide (t%42=41)
def incrLength (t : Nat) := if wrap t then 11 else 9
private theorem bumpSite : ∀ j:Fin 126,
    let p:=81981+1016*j.val+2*(j.val/42)+1007
    let full:=decide (j.val%42=41)
    (rotate full).all setupOp=true ∧ listed p (rotate full)=true := by decide +kernel
theorem loopSite : hasOp 210003 (.BEQ .x22 .x20 244) ∧ hasOp 210004 (.JAL .x0 (BitVec.ofInt 21 (4*(81981-210004 : Int)))) := by decide +kernel
attribute [local irreducible] R4.getOp R4.listed rotate
theorem bumps (t : Nat) (bt:t<174762) :
    (rotate (wrap t)).all setupOp=true ∧ listed (tilePC t+1007) (rotate (wrap t))=true := by
  have q:=bumpSite ⟨t%126,by omega⟩
  have m42 : (t%126)%42=t%42:=by omega
  simpa only [Fin.val_mk,tilePC,if_pos bt,wrap,m42] using q
end CommitGolfCandidate.RungD.Tile
