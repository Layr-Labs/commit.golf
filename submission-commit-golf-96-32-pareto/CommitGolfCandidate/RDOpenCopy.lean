import CommitGolfCandidate.RungAArithmetic
import CommitGolfCandidate.RDOpenView
import CommitGolfCandidate.S4WideMove
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
namespace CommitGolfCandidate.RungD.Opener
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W Code Runs Safe Moved byte copyDword)
open RungA (DetRun image liftRun)
open Late (pcAt)
def copyLoad (j : Nat) := Instr.LD .x29 .x20 (BitVec.ofNat 12 (120+8*j))
def copyStore (j : Nat) := Instr.SD .x21 .x29 (BitVec.ofNat 12 (8*j))
private theorem rom : ∀ j : Fin 12,
    S4.Machine.stands .opening (37379+2*j.val) (copyLoad j) ∧ S4.Machine.stands .opening (37379+2*j.val+1) (copyStore j) ∧
    signExtend12 (BitVec.ofNat 12 (120+8*j.val))=W (120+8*j.val) ∧ signExtend12 (BitVec.ofNat 12 (8*j.val))=W (8*j.val) := by decide +kernel
private theorem wordRun (s : MachineState) (j : Fin 12) (src dst : Nat)
    (ip:s.pc=pcAt (37379+2*j.val)) (rp:s.getReg .x20=W src) (wp:s.getReg .x21=W dst)
    (sr:Safe (src+120+8*j.val) 8) (dr:Safe (dst+8*j.val) 8) :
    ∃ u,Runs .opening s u 2 2 ∧ u.pc=pcAt (37379+2*(j.val+1)) ∧ (∀ q,q≠.x29 → u.getReg q=s.getReg q) ∧
      Moved s u (src+120+8*j.val) (dst+8*j.val) 8 := by
  obtain ⟨enc1,enc2,ia,ib⟩:=rom j
  let t:=execInstrBr s (copyLoad j)
  let u:=execInstrBr t (copyStore j)
  have a:s.getReg .x20+signExtend12 (BitVec.ofNat 12 (120+8*j.val))=W (src+120+8*j.val):=by
    rw [rp,ia,←BitVec.ofNat_add,Nat.add_assoc]
  have b:t.getReg .x21+signExtend12 (BitVec.ofNat 12 (8*j.val))=W (dst+8*j.val):=by
    change s.getReg .x21+_=_
    rw [wp,ib,←BitVec.ofNat_add]
  have first:Runs .opening s t 1 1:=by
    apply S4.Machine.one (by change 37379+2*j.val<37977;have:=j.isLt;omega) ip _ (S4.Machine.stood enc1)
    have safe:memoryArgumentsValid s (copyLoad j)=true:=by change accessValid _ 8=true;rw [a];exact sr.valid
    change (if memoryArgumentsValid s _ then some t else none)=some t
    rw [if_pos safe]
  have pc1:t.pc=pcAt (37379+2*j.val+1):=(congrArg (·+4) ip).trans (Late.pc_succ _).symm
  have last:Runs .opening t u 1 1:=by
    apply S4.Machine.one (by change 37379+2*j.val+1<37977;have:=j.isLt;omega) pc1 _ (S4.Machine.stood enc2)
    have safe:memoryArgumentsValid t (copyStore j)=true:=by change accessValid _ 8=true;rw [b];exact dr.valid
    change (if memoryArgumentsValid t _ then some u else none)=some u
    rw [if_pos safe]
  have data:t.getReg .x29=s.getMem (W (src+120+8*j.val)):=by
    change (s.setReg .x29 (s.getMem _)).getReg .x29=_
    rw [MachineState.getReg_setReg_eq (by decide : Reg.x29≠.x0),a]
  have mem:u.mem=(copyDword s (src+120+8*j.val) (dst+8*j.val)).mem:=by
    change (t.setMem (t.getReg .x21+_) (t.getReg .x29)).mem=_
    rw [data,b];rfl
  have inc:u.pc=pcAt (37379+2*j.val+1+1):=(congrArg (·+4) pc1).trans (Late.pc_succ _).symm
  refine ⟨u,first.trans last,inc.trans (congrArg pcAt (by omega)),?_,
    (S4.Machine.movedDword s _ _ (dr.1.trans (by decide)) sr.2 dr.2).congr rfl mem⟩
  intro q ne
  dsimp only [u,t,copyStore,copyLoad,execInstrBr,MachineState.getReg_setPC]
  cases q <;> first | rfl | contradiction
theorem copyRun (o : Oracle) (s : MachineState) (i : Index)
    (pc:s.pc=pcAt 37379) (src:s.getReg .x20=W (triple (i.val/3)-120)) (dst:s.getReg .x21=W (RungA.tdAddress+96*(i.val/3))) :
    ∃ u,DetRun o image s 24 u 24 0 ∧ u.pc=pcAt 37403 ∧ (∀ q,q≠.x29 → u.getReg q=s.getReg q) ∧
      Moved s u (triple (i.val/3)) (RungA.tdAddress+96*(i.val/3)) 96 := by
  let a:=triple (i.val/3)
  let b:=RungA.tdAddress+96*(i.val/3)
  have bound:i.val<16777216:=i.isLt
  have ra:5905584160≤a ∧ a+96≤7650410528 ∧ a%8=0:=by dsimp [a,triple,Late.rowBase];omega
  have rb:4294971424≤b ∧ b+96≤4831842400 ∧ b%8=0:=by dsimp [b,RungA.tdAddress];omega
  have eq:a-120+120=a:=by omega
  have chain (k : Nat) (bk:k≤12) : ∃ u,Runs .opening s u (2*k) (2*k) ∧
      u.pc=pcAt (37379+2*k) ∧ (∀ q,q≠.x29 → u.getReg q=s.getReg q) ∧ Moved s u a b (8*k) := by
    induction k with
    | zero=>exact ⟨s,Runs.refl .opening s,pc,fun _ _=>rfl,Moved.empty s a b⟩
    | succ k ih=>
      obtain ⟨v,go,ip,regs,prior⟩:=ih (by omega)
      let j : Fin 12:=⟨k,by omega⟩
      have sr:Safe (a-120+120+8*j.val) 8:=⟨by change _≤68719476736;dsimp [j];omega,by dsimp [j];omega⟩
      have dr:Safe (b+8*j.val) 8:=⟨by change _≤68719476736;dsimp [j];omega,by dsimp [j];omega⟩
      obtain ⟨u,step,ip',r,m⟩:=wordRun v j (a-120) b ip ((regs _ (by decide)).trans src) ((regs _ (by decide)).trans dst) sr dr
      rw [eq] at m
      have together:=prior.append m (by dsimp [j] at *;omega) (Or.inr (by dsimp [j] at *;omega))
      exact ⟨u,by simpa only [Nat.mul_succ] using go.trans step,ip',fun q n=>(r q n).trans (regs q n),by simpa only [Nat.mul_succ] using together⟩
  obtain ⟨u,go,ip,ag,m⟩:=chain 12 le_rfl
  exact ⟨u,liftRun o go,ip,ag,m⟩
end CommitGolfCandidate.RungD.Opener
