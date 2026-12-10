import CommitGolfCandidate.RDHeader
import CommitGolfCandidate.RDPrehash
import CommitGolfCandidate.RDCut
import CommitGolfCandidate.D2ROMSites
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
attribute [local irreducible] R4.DetRun readBuffer Late.treeNode
def bulkSteps (k : Nat) := 1016*k+3*(k/16)-(if 174752≤k then 1 else 0)
def bulkCycles (k : Nat) := 3473*k+3*(k/16)-(if 174752≤k then 1 else 0)
private theorem clocks (t : Nat) (b:t<174762) :
    bulkSteps t+(1007+backCost t)=bulkSteps (t+1) ∧ bulkCycles t+(3464+backCost t)=bulkCycles (t+1) := by
  unfold bulkSteps bulkCycles backCost;split_ifs <;> omega
private theorem here (t : Nat) (b:t<174762) :
    listed (tilePC t) (instructions fullCore) ∧ listed (tilePC t+(instructions fullCore).length) (instructions (finishOps (t%16))) := by
  have len:(instructions fullCore).length=1002:=fullFacts.2.2.2.2.1
  let j:Fin 26:=⟨if t<174752 then t%16 else 16+t%16,by split <;> omega⟩
  have matchPC:refPC j=tilePC t:=by
    by_cases e:t<174752
    · simp [j,e,refPC,tilePC,Nat.mod_lt t (by decide : 0<16)]
    · simp [j,e,refPC,tilePC]
  have mod_:j.val%16=t%16:=by by_cases e:t<174752 <;> simp [j,e]
  rw [len,←matchPC,←mod_]
  exact ⟨bulkListed j,finishListed j⟩
theorem tiles (o : Oracle) (m : Message) (r : Tape) (s : MachineState) (ip:s.pc=Late.pcAt 81994) (fx:Fixed 0 s)
    (st:State o m r 0 s) (k : Nat) (bk:k≤174762) :
    ∃ u,MRun o s (bulkSteps k) u (bulkCycles k) (351*k) ∧ u.pc=Late.pcAt (tilePC k) ∧ Fixed k u ∧ State o m r k u := by
  induction k with
  | zero=>exact ⟨s,DetRun.refl o (R4.submission.image .commit) s,ip,fx,st⟩
  | succ k ih=>
    have bound:k<174762:=by omega
    obtain ⟨a,pre,pa,fa,sa⟩:=ih bound.le
    let d:=inputs o m r k
    have count:d.count=96:=by change min 96 (16777216-96*k)=96;omega
    obtain ⟨site,end_⟩:=here k bound
    obtain ⟨u,body,pos,f,data,out⟩:=groupRun o d k _ bound.le (Or.inr count) a fa pa fullCore (by rw [count];exact fullFacts) site end_ (startGroup sa)
    simp only [count,show ¬96=64 by decide,ite_false] at body pos
    have next:=finishGroup bound.le sa out data
    obtain ⟨v,latch_,vp,mem,vf⟩:=latch o u k bound pos f
    obtain ⟨steps,cycles⟩:=clocks k bound
    have run:=pre.trans (body.trans latch_)
    change MRun o s (bulkSteps k+(1007+backCost k)) v (bulkCycles k+(3464+backCost k)) (351*k+(351+0)) at run
    rw [steps,cycles] at run
    exact ⟨v,by simpa only [Nat.mul_succ] using run,vp,vf,next.same mem⟩
theorem cacheLoop (o : Oracle) (m : Message) (r : Tape) (s : MachineState) (ip:s.pc=Late.pcAt 81952) (e:Env s)
    (st:State o m r 0 s) : ∃ u,MRun o s 177591700 u 606983593 61341699 ∧ u.pc=Late.pcAt 109114 ∧ Env u ∧
      u.getReg .x28=16383 ∧ State o m r 174763 u := by
  obtain ⟨v,head,pc,mem,fx⟩:=setup o s ip e
  obtain ⟨a,bulk,pa,fa,sa⟩:=tiles o m r v pc fx (st.same mem) 174762 le_rfl
  obtain ⟨site,tail⟩:=raggedListed
  have len:(instructions raggedCore).length=694:=raggedFacts.2.2.2.2.1
  have end_:listed (108413+(instructions raggedCore).length) (instructions (finishOps (174762%16))):=by rw [len];exact tail
  obtain ⟨b,body,pb,fb,data,out⟩:=groupRun o (inputs o m r 174762) 174762 108413 le_rfl (Or.inl rfl) a fa pa raggedCore raggedFacts site end_ (startGroup sa)
  obtain ⟨u,last,pos,mem',env,mask⟩:=finish o b pb fb.env
  exact ⟨u,((head.trans bulk).trans body).trans last,pos,env,mask,(finishGroup le_rfl sa out data).same mem'⟩
theorem lowPhase : RungD.LowPhase := by
  intro o m r s draw
  obtain ⟨a,pre,pc,env,initial⟩:=prehash o m r s draw
  obtain ⟨u,run,pos,env',mask,st⟩:=cacheLoop o m r a pc env initial
  refine ⟨u,pre.trans run,pos,env',mask,⟨?_,st.salts,st.omitted,st.gaps⟩,?_,st.blank⟩
  · intro i b
    have e:=st.leaves i b (by change i<16777218 at b;omega)
    exact e.trans ((R5.low_node _ _ 0 i (by decide)).trans (RungC.refNode o m r 0 i (by decide)).symm)
  · intro h l b j ok;have eq:h=6:=by omega
    subst h;exact st.roots j ok
end CommitGolfCandidate.RungD.Tile
