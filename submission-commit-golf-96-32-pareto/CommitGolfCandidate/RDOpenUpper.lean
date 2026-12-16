import CommitGolfCandidate.RDOpenSetup
import CommitGolfCandidate.RDOpenHash
import CommitGolfCandidate.RungALevels
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
namespace CommitGolfCandidate.RungD.Opener
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open S4.Machine (W Code indexBase proofBase valueBase)
open Late (levelCount pcAt)
open R4b (Agree NRegs number)
def headUp (h : Nat) := if h=2 then 37675 else if h=3 then 37803 else if h=4 then 37875 else 37919
def firstUp (h : Nat) := headUp h+16
def cellUp (h n : Nat) := firstUp h+7*n
private def Sites (h n : Nat) : Prop :=
  let p:=cellUp h n
  Site p (testOps h n) 1 1 ∧ S4.Machine.stands .opening (p+1) (.BLTU (testReg h) (limReg h) 8) ∧
    S4.Machine.directs .opening (p+2) (cellUp h (n+1)) ∧ Site (p+3) (pointers h n) 2 2 ∧ hashSite (p+5) h ∧
    p+5+hashLength h=cellUp h (n+1)
private instance (h n : Nat) : Decidable (Sites h n):=inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))
private theorem sites : ∀ h:Fin 6, 2≤h.val → ∀ n:Fin 16,n.val<sizeAt h → Sites h n := by decide +kernel
private theorem headSite : ∀ h:Fin 6, 2≤h.val → Site (headUp h) (headOps h) 16 16 := by decide +kernel
private theorem tailSite : ∀ h:Fin 6, 2≤h.val → cellUp h (sizeAt h)=(if h.val<5 then headUp (h.val+1) else 37949) := by decide
theorem upperCell (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (k r g h n : Nat)
    (bg:g≤174762) (bl:2≤h) (bh:h<6) (bn:n<sizeAt h) (s : MachineState)
    (pc:s.pc=pcAt (cellUp h n)) (ag : Agree (stageRegs k r g h) s)
    (mem : Opener.View o td ps (bank C g h n) s) :
    ∃ t,DetRun o image s (cellSteps g h n) t (cellCycles g h n) (cellCalls g h n) ∧
      t.pc=pcAt (cellUp h (n+1)) ∧ Agree (stageRegs k r g h) t ∧ Opener.View o td ps (bank C g h (n+1)) t := by
  let p:=cellUp h n
  have small : n<16:=by interval_cases h <;> simp [sizeAt] at bn <;> omega
  obtain ⟨ts,cmp,jump,pp,hashSiteOK,last⟩:=sites ⟨h,bh⟩ bl ⟨n,small⟩ bn
  obtain ⟨ok,kept,idx,limit,ptrs,back,a,b⟩:=cellFacts k r g h n bg bl bh bn
  obtain ⟨u,test,ip,mu,regs,_⟩:=arithRun o _ 1 1 _ _ s pc ag ok ts
  let j:=baseIndex g h+n
  have max : j<2^64:=by
    have bound:sizeAt h≤96:=(show ∀ d : Fin 6,sizeAt d≤96 by decide) ⟨h,bh⟩
    have low:=Nat.mul_le_mul bound bg
    change sizeAt h*g+n<2^64;omega
  have bv:levelCount h<2^64:=(Late.level_count_le _).trans_lt (by decide)
  have edge:=branchLT o u (p+1) (cellUp h (n+1)) j (levelCount h) (testReg h) (limReg h) ip
    (by have room : p+3+2≤Code.opening.count:=pp.2.2.2;omega) cmp jump (regs _ _ idx) (regs _ _ limit) max bv
  have restored : Agree (stageRegs k r g h) u:=Agree.weaken regs kept
  by_cases real:j<levelCount h
  · simp only [if_pos real] at edge
    let v:=u.setPC (pcAt (p+3))
    have agV : Agree (finalRegs (stageRegs k r g h) (testOps h n)) v:=regs
    obtain ⟨w,setup,wp,mw,all,_⟩:=arithRun o (p+3) 2 2 _ _ v rfl agV ptrs pp
    have st : Agree (stageRegs k r g h) w:=Agree.weaken all back
    have core (reg : Reg) (v : Nat) (hold : ∀ d : Fin 6,stageRegs k r g d reg=some v) := st _ _ (hold ⟨h,bh⟩)
    obtain ⟨z,call,ipz,rz,endMem⟩:=Opener.hash g h n (p+5) (by omega) bh bn real ((mem.same mu).same (show w.mem=u.mem from mw)) wp hashSiteOK
      (core .x5 0 (fun _=>rfl)) (core .x11 96 (fun _=>rfl)) (core .x13 0 (fun _=>rfl)) (by have x:=all _ _ a;simpa [source,inputAddr,show h≠1 by omega,show h≠0 by omega] using x) (all _ _ b)
    have yes : keepCell g h n=true:=decide_eq_true real
    simp only [cellSteps,cellCycles,cellCalls,yes,ite_true]
    exact ⟨z,((test.trans edge).trans setup).trans call,ipz.trans (congrArg pcAt last),
      fun reg v eq=>(rz _).trans (st _ _ eq),endMem⟩
  · simp only [if_neg real] at edge
    have no : keepCell g h n=false:=decide_eq_false real
    simp only [cellSteps,cellCycles,cellCalls,no,Bool.false_eq_true,ite_false]
    exact ⟨_,test.trans edge,rfl,restored,((mem.same mu).equiv (skipped (Nat.le_of_not_gt real))).same rfl⟩

theorem upperBank (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (k r g h : Nat)
    (bg:g≤174762) (bl:2≤h) (bh:h<6) (s : MachineState) (pc:s.pc=pcAt (firstUp h)) (ag : Agree (stageRegs k r g h) s)
    (mem : Opener.View o td ps (bank C g h 0) s) :
    let n:=sizeAt h
    ∃ t,DetRun o image s (sumN (cellSteps g h) n) t (sumN (cellCycles g h) n) (sumN (cellCalls g h) n) ∧
      t.pc=pcAt (cellUp h n) ∧ Agree (stageRegs k r g h) t ∧ Opener.View o td ps (bank C g (h+1) 0) t := by
  have ind (n : Nat) (lim:n≤sizeAt h) :
      ∃ t,DetRun o image s (sumN (cellSteps g h) n) t (sumN (cellCycles g h) n) (sumN (cellCalls g h) n) ∧
        t.pc=pcAt (cellUp h n) ∧ Agree (stageRegs k r g h) t ∧ Opener.View o td ps (bank C g h n) t := by
    induction n with
    | zero=>exact ⟨s,DetRun.refl o image s,by simpa [cellUp] using pc,ag,mem⟩
    | succ n ih=>
      obtain ⟨u,pre,atN,ready,seen⟩:=ih (by omega)
      obtain ⟨v,last,next,done,view⟩:=upperCell o td ps C k r g h n bg bl bh (by omega) u atN ready seen
      exact ⟨v,pre.trans last,next,done,view⟩
  obtain ⟨t,path,ip,j,v⟩:=ind (sizeAt h) le_rfl
  exact ⟨t,path,ip,j,v.equiv (fun _ _=>nextBank)⟩

def priorUp (k r g h : Nat) := if h=2 then endOnes k r g else stageRegs k r g (h-1)
private theorem startFacts (k r i h : Nat) (bk:k≤16777216) (bi:i<16777216) (bl:2≤h) (bh:h<6) :
    okList (priorUp k r (i/96) h) (headOps h) ∧ Includes (stageRegs k r (i/96) h) (finalRegs (priorUp k r (i/96) h) (headOps h)) := by
  interval_cases h
  · constructor
    · simp [priorUp,endOnes,twoHeadOps,okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number, baseRegs,zeroRegs,abi,finishRegs,loaded,stageRegs,headOps,headPC,baseIndex,sizeAt,slots,depth,leaves,beforeHead, tdAddress,indexBase,proofBase,valueBase,Late.rowBase,Late.nodeAddress,Late.levelOffset,Late.rowAddress,Late.levelCount,Late.gapOffset,S4.layerOffset,S4.rowCount,S4.radix,S4.width,S4.span,LENGTH,LOG_LENGTH] <;> omega
    · intro reg x e;cases reg <;> simp [priorUp,endOnes,twoHeadOps,okList,Op.ok,Op.inputs,Op.dst,Op.put,Op.val,finalRegs,number, baseRegs,zeroRegs,abi,finishRegs,loaded,stageRegs,headOps,headPC,baseIndex,sizeAt,slots,depth,leaves,beforeHead, tdAddress,indexBase,proofBase,valueBase,Late.rowBase,Late.nodeAddress,Late.levelOffset,Late.rowAddress,Late.levelCount,Late.gapOffset,S4.layerOffset,S4.rowCount,S4.radix,S4.width,S4.span,LENGTH,LOG_LENGTH] at e ⊢ <;> omega

  · exact head3 k r i bk bi
  · exact head4 k r i bk bi
  · exact head5 k r i bk bi
theorem upperPhase (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (k r i h : Nat)
    (bk:k≤16777216) (bi:i<16777216) (bl:2≤h) (bh:h<6) (s : MachineState) (ip:s.pc=pcAt (headUp h))
    (a:Agree (priorUp k r (i/96) h) s) (v:Opener.View o td ps (bank C (i/96) h 0) s) :
    let g:=i/96
    ∃ t,DetRun o image s (16+sumN (cellSteps g h) (sizeAt h)) t (16+sumN (cellCycles g h) (sizeAt h)) (levelCalls g h) ∧
      t.pc=pcAt (if h<5 then headUp (h+1) else 37949) ∧ Agree (stageRegs k r g h) t ∧ Opener.View o td ps (bank C g (h+1) 0) t := by
  intro g
  obtain ⟨ok,forms⟩:=startFacts k r i h bk bi bl bh
  obtain ⟨u,pre,p,m,reg,_⟩:=arithRun o _ _ _ _ _ s ip a ok (headSite ⟨h,bh⟩ bl)
  obtain ⟨t,body,ed,ag,v'⟩:=upperBank o td ps C k r g h (by dsimp [g];omega) bl bh u p (Agree.weaken reg forms) (v.same m)
  exact ⟨t,by simpa only [Nat.zero_add,levelCalls] using pre.trans body,ed.trans (congrArg pcAt (tailSite ⟨h,bh⟩ bl)),ag,v'⟩
end CommitGolfCandidate.RungD.Opener
