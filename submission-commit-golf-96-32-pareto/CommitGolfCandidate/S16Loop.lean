import CommitGolfCandidate.S16Group
import CommitGolfCandidate.S16Latch
import CommitGolfCandidate.S16FusionROM
namespace CommitGolfCandidate.S16.Fusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 RungA.Kernel
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
attribute [local irreducible] reference readBuffer DetRun full tail before
theorem GroupState.mem {o m r a g s t} (h : GroupState o m r a g s) (same : t.mem=s.mem) (env : Env t) :
    GroupState o m r a g t :=
  ⟨env,fun i hi=>(readBuffer_of_mem_eq same _ _).trans (h.roots i hi),
   fun x n lo hi sep=>(readBuffer_of_mem_eq same _ _).trans (h.frame x n lo hi sep)⟩

private theorem retime {o s n t c q n' c' q'} (run : MRun o s n t c q) (hn : n=n') (hc : c=c') (hq : q=q') : MRun o s n' t c' q' := by
  subst n';subst c';subst q';exact run

theorem oneGroup {o m r a} (inputs : RungA.Inputs o m r a) (p : Nat→Nat) (tile : Nat) (j : Fin 132)
    (last many : Bool) (shape : localSize j last=if many then 27 else 10)
    (count : size (132*tile+j)=localSize j last) (fits : 132*tile+j<621379)
    (sites : Sites p j (localSize j last) (if many then full else tail))
    (s : MachineState) (pc : s.pc=pcAt (p j)) (start : GroupState o m r a (132*tile+j) s)
    (cur : agrees tile (before j) s) :
    let q:=if many then 40 else 17
    ∃ t,p j≤p (j.val+1) ∧ MRun o s (p (j.val+1)-p j) t (p (j.val+1)-p j+7*q) q ∧
      t.pc=pcAt (p (j.val+1)) ∧ GroupState o m r a (132*tile+j+1) t ∧ agrees tile (before (j.val+1)) t := by
  let plan:=if many then full else tail
  let pre:=prep j (localSize j last)
  let bodyOps:=plan.flatMap (body j)
  obtain ⟨enc,length⟩:=sites
  change listed (p j) (pre++bodyOps)=true at enc
  change p j+(pre++bodyOps).length=p (j.val+1) at length
  rw [List.length_append] at length
  obtain ⟨hpre,hbody⟩:=listed_take enc
  obtain ⟨u,prepRun,entry,mem,advanced,prepared⟩:=prepare o s (p j) tile j last pc cur hpre
  have ready : Prepared tile j (size (132*tile+j)) u := count.symm ▸ prepared
  obtain ⟨t,run,ip,done,keep⟩:=groupBody o m r a inputs tile j _ fits rfl u _ (start.mem mem (envOf advanced)) ready entry many (count.trans shape) hbody
  change MRun o s pre.length u pre.length 0 at prepRun
  change MRun o u bodyOps.length t (bodyOps.length+7*(if many then 40 else 17)) (if many then 40 else 17) at run
  change t.pc=pcAt (p j+pre.length+bodyOps.length) at ip
  exact ⟨t,by omega,retime (prepRun.trans run) (by omega) (by omega) (by omega),
    ip.trans (congrArg pcAt (by omega)),done,keeps advanced keep⟩

theorem walkFull {o m r a} (inputs : RungA.Inputs o m r a) (s : MachineState) (tile span : Nat) (p : Nat→Nat)
    (limit : 132*tile+span≤621378) (low : span≤132) (sites : ∀ j,j<span → Sites p j 27 full)
    (pc : s.pc=pcAt (p 0)) (begin_ : GroupState o m r a (132*tile) s) (reg : agrees tile (before 0) s)
    (k : Nat) (upto : k≤span) :
    ∃ t,p 0≤p k ∧ MRun o s (p k-p 0) t (p k-p 0+7*(40*k)) (40*k) ∧ t.pc=pcAt (p k) ∧
      GroupState o m r a (132*tile+k) t ∧ agrees tile (before k) t := by
  induction k with
  | zero=>exact ⟨s,le_rfl,by rw [Nat.sub_self];exact DetRun.refl o (R4.submission.image .commit) s,pc,begin_,reg⟩
  | succ k ih=>
    obtain ⟨u,lt,pre,ip,start,cursor⟩:=ih (by omega)
    let j : Fin 132:=⟨k,by omega⟩
    have count : size (132*tile+j)=27:=by change min 27 (16777216-27*(132*tile+k))=27;omega
    obtain ⟨t,step,last,tp,st,rr⟩:=oneGroup inputs p tile j false true rfl count (by dsimp [j];omega)
      (sites k (by omega)) u ip start cursor
    change MRun o u (p (k+1)-p k) t (p (k+1)-p k+7*40) 40 at last
    change p k≤p (k+1) at step
    exact ⟨t,by omega,retime (pre.trans last) (by omega) (by omega) (by omega),tp,st,rr⟩

def bulkCost (n : Nat) := 14606*n - (if n=4707 then 1 else 0)

theorem tiles {o m r a} (inputs : RungA.Inputs o m r a) (s : MachineState)
    (pc : s.pc=pcAt 131153) (data : GroupState o m r a 0 s) (cur : agrees 0 (before 0) s) (b : Nat) (sz : b≤4707) :
    ∃ t,MRun o s (bulkCost b) t (bulkCost b+7*(5280*b)) (5280*b) ∧ t.pc=pcAt (branchPC b) ∧
      GroupState o m r a (132*b) t ∧ agrees b (before 0) t := by
  induction b with
  | zero=>exact ⟨s,DetRun.refl o (R4.submission.image .commit) s,pc,data,cur⟩
  | succ b ih=>
    obtain ⟨u,pre,ip,start,cursor⟩:=ih (by omega)
    rw [branchPC,if_pos (by omega : b<4707)] at ip
    obtain ⟨v,_,inner,vp,d,next⟩:=walkFull inputs u b 132 bulkAt (by omega) le_rfl bulkSites ip start cursor 132 le_rfl
    obtain ⟨t,br,ep,mem,rt⟩:=latch o v b (by omega) vp next
    have st:=d.mem mem (envOf rt)
    rw [show 132*b+132=132*(b+1) by omega] at st
    change MRun o u 14600 v (14600+7*5280) 5280 at inner
    have cost : bulkCost b=14606*b:=by unfold bulkCost;rw [if_neg (by omega : b≠4707),Nat.sub_zero]
    refine ⟨t,?_,ep,st,rt⟩
    have composed:=(pre.trans inner).trans br
    rw [cost] at composed
    by_cases more:b+1<4707
    · rw [if_pos more] at composed
      unfold bulkCost;rw [if_neg (by omega : b+1≠4707),Nat.sub_zero]
      exact retime composed (by omega) (by omega) (by omega)
    · rw [if_neg more] at composed
      unfold bulkCost;rw [if_pos (by omega : b+1=4707)]
      exact retime composed (by omega) (by omega) (by omega)

theorem kernel (o : Oracle) (m : Message) (r : RungA.Tape) (s : MachineState) (entry : s.pc=pcAt 131123)
    (env : Env s) (inputs : RungA.Inputs o m r s) :
    ∃ t,MRun o s 68756508 t 242742467 24855137 ∧ t.pc=pcAt 151796 ∧ GroupState o m r s 621379 t := by
  obtain ⟨u,head,up,um,uc⟩:=header o s entry env
  have start : GroupState o m r s 0 u:=⟨envOf uc,fun _ hi=>by omega,fun x n _ _ _=>readBuffer_of_mem_eq um x n⟩
  obtain ⟨v,bulk,vp,groups,curs⟩:=tiles inputs u up start uc 4707 le_rfl
  obtain ⟨w,_,part,wp,state,cursor⟩:=walkFull inputs v 4707 54 tailAt (by decide) (by decide) tailSites vp groups curs 54 le_rfl
  let j : Fin 132:=⟨54,by decide⟩
  obtain ⟨z,_,last,zp,done,_⟩:=oneGroup inputs tailAt 4707 j true false rfl (by decide) (by decide) t54 w wp state cursor
  change MRun o u 68750441 v 242721161 24852960 at bulk
  change MRun o v 5971 w 21091 2160 at part
  have lastRun : MRun o w 66 z 185 17 :=
    retime last (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨z,retime (((head.trans bulk).trans part).trans lastRun) (by decide +kernel) (by decide +kernel) (by decide +kernel),zp,done⟩
end CommitGolfCandidate.S16.Fusion
