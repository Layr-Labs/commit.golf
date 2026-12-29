import CommitGolfCandidate.D2Rounds
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Chained (Height Output calls storeReply)
open S5Machine (pcAt dstAddr srcAddr tagWord count)
open S4.Machine (W)
theorem node (o : Oracle) (l : Layer) (nz:l.val≠0) (tail : Bool) (b j : Nat) (lastBank:tail=true → b=count (height l)/42) (bj:j<validLanes l tail)
    (s salt : MachineState) (base : Nat→Output) (hp:42*b+j<count (height l))
    (regs:LaneRegs (height l) b s) (pos:s.pc=pcAt (lanePC l tail b j)) (state:State o base salt (height l) (42*b+j) s) :
    let d:=height l;let p:=42*b+j;let n:=6+2*calls d+j%2
    ∃ u,Run o s u n (n+7*calls d) (calls d) ∧ u.pc=pcAt (lanePC l tail b (j+1)) ∧ LaneRegs d b u ∧
      State o base salt d (p+1) u ∧ u.getReg .x12=W (dstAddr d p) := by
  intro d p n
  have cut:=chained l
  have n42:j<42:=by unfold validLanes at bj;split at bj <;> omega
  have lb:2≤calls d:=(shape l).2.2.2.1
  have ub:calls d≤16:=(shape l).2.2.2.2
  let P:=lanePC l tail b j
  let a:=dstAddr d p
  obtain ⟨g,last,tree,built,empty,model⟩:=state.witness
  obtain ⟨hs,steps⟩:=roundsROM l nz tail b lastBank ⟨j,n42⟩ bj
  obtain ⟨v,pre,ip,z,x,y,mem⟩:=first o d b j P cut n42 hp s g salt base last regs pos tree model empty hs
  let f:=tagged d p g
  let size (k : Nat):=useSize (firstSize j) k (decide (k+1=calls d))
  let value (k : Nat):=projected d (decide (k+1=calls d)) (reply o d p g k)
  have phase (k : Nat) (bound:k<calls d) :
      ∃ t,Run o s t (size k) (size k+7*(k+1)) (k+1) ∧ t.pc=pcAt (P+size k) ∧ LaneRegs d b t ∧
        t.getReg .x10=W a ∧ t.getReg .x12=W a ∧ Models t (rawWords f a (value k) (priorTag d k)) := by
    induction k with
    | zero=>
      have cost:size 0=firstSize j:=by simp [size,useSize,show ¬0+1=calls d by omega]
      have rv:value 0=reply o d p g 0:=by simp [value,projected,show ¬0+1=calls d by omega]
      rw [cost,rv];exact ⟨v,pre,ip,z,x,y,mem⟩
    | succ k ih=>
      obtain ⟨t,go,pt,r,tx,ty,tm⟩:=ih (by omega)
      have plain:¬k+1=calls d:=by omega
      have cost:size k=firstSize j+2*k:=by simp [size,useSize,plain]
      have same:value k=reply o d p g k:=by simp [value,projected,plain]
      rw [same] at tm
      have atP:t.pc=pcAt (P+firstSize j+2*k):=by rw [pt,cost,Nat.add_assoc]
      let fin:=decide (k+2=calls d)
      have bj':k<15:=by omega
      obtain ⟨v',step,end_,fr,xx,yy,bytes⟩:=another o d b p k _ cut bj' bound hp t g fin r atP tx ty empty tm (steps ⟨k,bj'⟩ bound)
      have len: (replyOps fin).length=1+(if fin then 3 else 0):=by cases z:fin <;> simp [replyOps,z]
      have priced:size k+(1+(replyOps fin).length)=size (k+1):=by rw [len,cost];unfold size useSize;change _=firstSize j+2*(k+1)+(if fin then 3 else 0);omega
      refine ⟨v',?_,?_,fr,xx,yy,bytes⟩
      · have path:=S5Machine.runs_comp go step
        convert path using 1 <;> omega
      · apply end_.trans;apply congrArg pcAt;omega
  let lastStage:=calls d-1
  obtain ⟨u,go,up,ur,_,dest,actual⟩:=phase lastStage (by dsimp [lastStage];omega)
  have eq:lastStage+1=calls d:=by dsimp [lastStage];omega
  have price:size lastStage=n:=by
    simp only [size,useSize,eq,decide_true,ite_true,firstSize,n]
    dsimp [lastStage];split <;> omega
  rw [price,eq] at go;rw [price] at up
  have slot:lanePC l tail b j+n=lanePC l tail b (j+1):=by
    dsimp [lanePC,span,n,d];ring_nf;omega
  refine ⟨u,go,up.trans (congrArg pcAt slot),ur,?_,dest⟩
  let v:=nextGhost o d p g
  let idx:Fin 16:=⟨lastStage%16,by omega⟩
  have pm:priorTag d lastStage=some (tagWord d idx):=if_neg (by dsimp [lastStage];omega)
  have keep:value lastStage=storeReply d (reply o d p g lastStage):=by simp [value,eq,projected]
  rw [pm,keep] at actual
  have ghost:=ghostModel o d p g cut hp
  have eff:=ghostEffect o d p g cut hp
  refine ⟨⟨v,tagWord d idx,S5Machine.node_frame tree eff hp,S5Machine.grow_row tree built eff hp,ghostFresh o d p g cut hp empty,?_⟩⟩
  intro i bi
  have z:=actual i bi
  change words u i=put (words v) (floorAt d p+64) (tagWord d idx) i
  change words u i=put (digest (tagged d p g) a (storeReply d (reply o d p g lastStage))) (a+64) (tagWord d idx) i at z
  rw [z];unfold put
  rw [show a=floorAt d p from dst_floor d p]
  split
  · rfl
  · rw [←dst_floor d p];exact (ghost i bi).symm
end CommitGolfCandidate.RungD.Stream
