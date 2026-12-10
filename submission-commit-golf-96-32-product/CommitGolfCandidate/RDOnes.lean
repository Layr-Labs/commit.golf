import CommitGolfCandidate.RDOpenSetup
import CommitGolfCandidate.RDOpenHash
import CommitGolfCandidate.RungACells
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
namespace CommitGolfCandidate.RungD.Opener
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open Late (pcAt nodeAddress levelCount rowBase)
open S4.Machine (W Code indexBase proofBase valueBase)
open R4b (Agree NRegs number)
def onePC (n : Nat) := 37419+8*n
def testOne (n : Nat) : List Op := [.pos .x7 .x22 n]
def ptrOne : List Op := [.pos .x10 .x20 120,.pos .x12 .x21 0]
def incOne (n : Nat) : List Op := [.pos .x20 .x20 (if n%2=0 then 216 else 336),.pos .x21 .x21 (if n%2=0 then 32 else 64)]
private def Sites (n : Nat) : Prop :=
  let p:=onePC n
  Site p (testOne n) 1 1 ∧ S4.Machine.stands .opening (p+1) (.BLTU .x7 .x6 8) ∧
    S4.Machine.directs .opening (p+2) 37675 ∧ Site (p+3) ptrOne 2 2 ∧ hashSite (p+5) 1 ∧ Site (p+6) (incOne n) 2 2
private instance (n : Nat) : Decidable (Sites n):=inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
private theorem sites : ∀ n:Fin 32,Sites n:=by decide +kernel
def onesCount (g : Nat) := min 32 (5592406-32*g)
theorem oneRegFacts (k r g n : Nat) (bn:n<32) :
    let v:=onesRegs k r g n
    let a:=finalRegs v (testOne n)
    let b:=finalRegs a ptrOne
    okList v (testOne n) ∧ Includes v a ∧ a .x7=some (32*g+n) ∧ a .x6=some 5592406 ∧
    okList a ptrOne ∧ Includes v b ∧ b .x10=some (triple (32*g+n)) ∧ b .x12=some (nodeAddress 1 (32*g+n)) ∧
    okList v (incOne n) ∧ Includes (onesRegs k r g (n+1)) (finalRegs v (incOne n)) := by
  intro v a b
  refine ⟨?_,?_,rfl,rfl,?_,?_,?_,rfl,?_,?_⟩
  all_goals first
    | (intro q x e;cases q <;> simp [v,a,b,testOne,ptrOne,incOne,finalRegs,Op.put,Op.val,Op.dst,onesRegs,endOnes,baseRegs,zeroRegs,number,triple,Late.nodeAddress,Late.gapOffset] at e ⊢ <;> (try split_ifs at *) <;> omega)
    | (simp [v,a,b,testOne,ptrOne,incOne,okList,finalRegs,Op.ok,Op.put,Op.inputs,Op.val,Op.dst,onesRegs,endOnes,baseRegs,zeroRegs,number,triple,rowBase] <;> (try split_ifs at *) <;> omega)
private theorem testRun (o : Oracle) (s : MachineState) (k r g n : Nat) (bg:g≤174762) (bn:n<32)
    (pc:s.pc=pcAt (onePC n)) (ag:Agree (onesRegs k r g n) s) :
    let valid:=32*g+n<5592406
    ∃ u,DetRun o image s (if valid then 2 else 3) u (if valid then 2 else 3) 0 ∧ u.mem=s.mem ∧
      u.pc=pcAt (if valid then onePC n+3 else 37675) ∧ Agree (finalRegs (onesRegs k r g n) (testOne n)) u := by
  obtain ⟨ts,branch,far,_,_,_⟩:=sites ⟨n,bn⟩
  obtain ⟨ok,_,idx,lim,_⟩:=oneRegFacts k r g n bn
  obtain ⟨a,go,ip,mem,regs,_⟩:=arithRun o _ 1 1 _ _ s pc ag ok ts
  have edge:=branchLT o a (onePC n+1) 37675 (32*g+n) 5592406 .x7 .x6 ip
    (by change 37419+8*n+1<37977;omega) branch far (regs _ _ idx) (regs _ _ lim) (by omega) (by decide)
  by_cases e:32*g+n<5592406 <;> simp only [e,ite_true,ite_false] at edge ⊢ <;> exact ⟨_,go.trans edge,mem,rfl,regs⟩
theorem oneCell (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (s : MachineState)
    (k r g n : Nat) (bg:g≤174762) (bn:n<32) (real:32*g+n<5592406) (pc:s.pc=pcAt (onePC n))
    (ag:Agree (onesRegs k r g n) s) (v:Opener.View o td ps (bank C g 1 n) s) :
    ∃ u,DetRun o image s 7 u 14 1 ∧ u.pc=pcAt (onePC (n+1)) ∧ Agree (onesRegs k r g (n+1)) u ∧
      Opener.View o td ps (bank C g 1 (n+1)) u := by
  obtain ⟨a,test,ma,pa,ra⟩:=testRun o s k r g n bg bn pc ag
  simp only [if_pos real] at test pa
  obtain ⟨_,_,_,site,call,bump⟩:=sites ⟨n,bn⟩
  obtain ⟨_,_,_,_,ok,keep,src,dst,inc,after⟩:=oneRegFacts k r g n bn
  obtain ⟨b,ptr,pb,mb,rb,_⟩:=arithRun o _ 2 2 _ _ a pa ra ok site
  have fixed:=Agree.weaken rb keep
  obtain ⟨c,go,ip,regs,vc⟩:=Opener.hash g 1 n (onePC n+5) (by decide) (by decide) bn real (v.same (mb.trans ma)) pb call
    (fixed .x5 0 rfl) (fixed .x11 96 rfl) (fixed .x13 0 rfl) (rb _ _ src) (rb _ _ dst)
  have rc:Agree (onesRegs k r g n) c:=fun q x eq=>(regs q).trans (fixed _ _ eq)
  obtain ⟨u,step,fin,mem,ru,_⟩:=arithRun o _ 2 2 _ _ c ip rc inc bump
  exact ⟨u,((test.trans ptr).trans go).trans step,fin.trans (congrArg pcAt (by change 37419+8*n+5+1+2=37419+8*(n+1);omega)),Agree.weaken ru after,vc.same mem⟩
theorem doneOnes (k r g n : Nat) : Includes (endOnes k r g) (onesRegs k r g n) := by
  intro q x e;cases q <;> first | exact e | contradiction
private theorem cut (C : Cover) (g : Nat) (n : Nat) (eq:n=onesCount g) :
    ∀ h j,bank C g 1 n h j ↔ bank C g 2 0 h j := by
  intro h j;rw [←nextBank (h:=1)]
  by_cases full:n=32
  · rw [full];rfl
  · change _ ↔ bank C g 1 32 h j
    unfold bank RungA.frontier RungA.inGroup
    simp only [false_or]
    have missing:5592406≤32*g+n:=by unfold onesCount at eq;omega
    have rang (h1:h=1) (bj:j<levelCount h) (group:j/sizeAt h=g) : j%sizeAt h<n := by
      subst h;change j<5592406 at bj;change j/32=g at group;change j%32<n;omega
    constructor
    · rintro (old|⟨b,grp,prev|⟨rfl,lt⟩⟩);exact Or.inl old;exact Or.inr ⟨b,grp,Or.inl prev⟩;exact Or.inr ⟨b,grp,Or.inr ⟨rfl,by dsimp [onesCount] at eq;omega⟩⟩
    · rintro (old|⟨b,grp,prev|⟨e,_⟩⟩);exact Or.inl old;exact Or.inr ⟨b,grp,Or.inl prev⟩;exact Or.inr ⟨b,grp,Or.inr ⟨e,rang e grp.2.1 grp.2.2⟩⟩
theorem onesBank (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (s : MachineState)
    (k r g : Nat) (bg:g≤174762) (pc:s.pc=pcAt 37419) (ag:Agree (onesRegs k r g 0) s) (v:Opener.View o td ps (bank C g 1 0) s) :
    let n:=onesCount g;let skip:=if n=32 then 0 else 3
    ∃ u,DetRun o image s (7*n+skip) u (14*n+skip) n ∧ u.pc=pcAt 37675 ∧ Agree (endOnes k r g) u ∧ Opener.View o td ps (bank C g 2 0) u := by
  intro n skip
  have loop (j : Nat) (lim:j≤n) : ∃ u,DetRun o image s (7*j) u (14*j) j ∧ u.pc=pcAt (onePC j) ∧
      Agree (onesRegs k r g j) u ∧ Opener.View o td ps (bank C g 1 j) u := by
    induction j with
    | zero=>exact ⟨s,DetRun.refl o image s,pc,ag,v⟩
    | succ j ih=>
      have small:j<32:=by dsimp [n,onesCount] at lim;omega
      have real:32*g+j<5592406:=by dsimp [n,onesCount] at lim;omega
      obtain ⟨a,x,pa,ra,va⟩:=ih (by omega)
      obtain ⟨u,y,ip,reg,vu⟩:=oneCell o td ps C a k r g j bg small real pa ra va
      exact ⟨u,by simpa only [Nat.mul_succ] using x.trans y,ip,reg,vu⟩
  obtain ⟨t,go,pt,rt,view⟩:=loop n le_rfl
  have ready:=view.equiv (cut C g n rfl)
  by_cases full:n=32
  · have z:skip=0:=if_pos full
    have there:=pt.trans (congrArg (fun j=>pcAt (onePC j)) full)
    rw [z];exact ⟨t,go,there,Agree.weaken rt (doneOnes k r g n),ready⟩
  · have bn:n<32:=by dsimp [n,onesCount] at *;omega
    have bad:¬32*g+n<5592406:=by dsimp [n,onesCount] at *;omega
    obtain ⟨u,last,mem,pos,regs⟩:=testRun o t k r g n bg bn pt rt
    rw [if_neg bad] at last pos
    have kept:=Agree.weaken regs (oneRegFacts k r g n bn).2.1
    rw [show skip=3 from if_neg full]
    exact ⟨u,go.trans last,pos,Agree.weaken kept (doneOnes k r g n),ready.same mem⟩
end CommitGolfCandidate.RungD.Opener
