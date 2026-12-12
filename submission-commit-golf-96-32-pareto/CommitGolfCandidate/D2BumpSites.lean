import CommitGolfCandidate.D2HeaderStart
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
def bump : List Instr := [
.ADD .x21 .x21 .x15,.ADD .x23 .x23 .x15,.ADD .x1 .x1 .x15,.ADD .x3 .x3 .x15,.ADD .x4 .x4 .x15,.ADD .x14 .x14 .x15,.ADD .x24 .x24 .x16,.ADD .x25 .x25 .x16,.ADD .x27 .x27 .x16]
def rotate (full : Bool) := bump++(if full then [.ADDI .x22 .x22 768] else [])
def tilePC (t : Nat) := (if t<174752 then 81994 else 98253)+1016*(t%16)
def wrap (t : Nat) := decide (t%16=15)
def incrLength (t : Nat) := if wrap t then 10 else 9
private theorem bumpSite : ∀ j:Fin 26,
    let p:=(if j.val<16 then 81994+1016*j.val else 98253+1016*(j.val-16))+1007
    let full:=decide (j.val=15)
    (rotate full).all setupOp=true ∧ listed p (rotate full)=true := by decide +kernel
theorem loopSite : hasOp 98251 (.BEQ .x22 .x20 8) ∧ hasOp 98252 (.JAL .x0 (BitVec.ofInt 21 (4*(81994-98252 : Int)))) := by decide +kernel
attribute [local irreducible] R4.getOp R4.listed rotate
theorem bumps (t : Nat) (bt:t<174762) :
    (rotate (wrap t)).all setupOp=true ∧ listed (tilePC t+1007) (rotate (wrap t))=true := by
  by_cases early:t<174752
  · have q:=bumpSite ⟨t%16,by omega⟩
    simpa only [Fin.val_mk,if_pos (by omega : t%16<16),tilePC,if_pos early,wrap] using q
  · let j:Fin 26:=⟨16+t%16,by omega⟩
    have q:=bumpSite j
    have hi:j.val≥16:=by dsimp [j];omega
    have eq:j.val-16=t%16:=by dsimp [j];omega
    have nz:j.val≠15:=by omega
    have no:t%16≠15:=by omega
    simpa only [if_neg (Nat.not_lt.mpr hi),eq,tilePC,if_neg early,wrap,decide_eq_false nz,decide_eq_false no] using q
end CommitGolfCandidate.RungD.Tile
