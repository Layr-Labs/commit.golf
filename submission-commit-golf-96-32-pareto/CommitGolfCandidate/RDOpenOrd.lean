import CommitGolfCandidate.RDOpenUpper
import CommitGolfCandidate.RDOnes
import CommitGolfCandidate.RungAIteration
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
namespace CommitGolfCandidate.RungD.Opener
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open R4b (Agree alu aluGet aluKeep)
open S4.Machine (W indexBase)
open S4.Open (indices)
open Late (pcAt)
def per (i : Index) := 62-(if i.val≥16777152 then 18 else 0)
def bodySteps (g : Nat) := if g=174762 then 430 else 521
def bodyCycles (g : Nat) := if g=174762 then 747 else 964
private theorem costs (g : Nat) (bg:g≤174762) :
    let n:=onesCount g;let skip:=if n=32 then 0 else 3
    37+16+(7*n+skip)+levelSteps g 2+levelSteps g 3+levelSteps g 4+levelSteps g 5=bodySteps g ∧
    46+16+(14*n+skip)+levelCycles g 2+levelCycles g 3+levelCycles g 4+levelCycles g 5=bodyCycles g ∧
    n+levelCalls g 2+levelCalls g 3+levelCalls g 4+levelCalls g 5=(if g=174762 then 44 else 62) := by
  by_cases last:g=174762
  · subst g;decide +kernel
  · have real (h n : Nat) (bh:h<6) (bn:n<sizeAt h):keepCell g h n=keepCell 0 h n:=by
      interval_cases h <;> simp [keepCell,baseIndex,sizeAt,slots,depth,leaves,Late.levelCount,S4.width,S4.span,LENGTH,LOG_LENGTH] at bn ⊢ <;> omega
    have steps (h : Nat) (bh:h<6):levelSteps g h=levelSteps 0 h:=by
      unfold levelSteps;rw [sumEq _ (cellSteps 0 h) _ (fun n hn=>by simp only [cellSteps,real h n bh hn])]
    have cycles (h : Nat) (bh:h<6):levelCycles g h=levelCycles 0 h:=by
      unfold levelCycles;rw [sumEq _ (cellCycles 0 h) _ (fun n hn=>by simp only [cellCycles,real h n bh hn])]
    have calls (h : Nat) (bh:h<6):levelCalls g h=levelCalls 0 h:=by
      apply sumEq;intro j bj;simp only [cellCalls,real h j bh bj]
    have full:onesCount g=32:=by unfold onesCount;omega
    simp only [full,ite_true,steps 2 (by decide),steps 3 (by decide),steps 4 (by decide),steps 5 (by decide),cycles 2 (by decide),cycles 3 (by decide),cycles 4 (by decide),cycles 5 (by decide),calls 2 (by decide),calls 3 (by decide),calls 4 (by decide),calls 5 (by decide),bodySteps,bodyCycles,if_neg last]
    decide +kernel
theorem body (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (xs : List Index)
    (r : Nat) (i : Index) (s : MachineState) (pc:s.pc=pcAt 37366)
    (ag:Agree (loaded ps.card r i.val) s) (view:Opener.View o td ps (Opener.seen xs) s) :
    let g:=i.val/96
    ∃ u,DetRun o image s (bodySteps g) u (bodyCycles g) (per i) ∧ u.pc=pcAt 37949 ∧
      Agree (stageRegs ps.card r g 5) u ∧ Opener.View o td ps (Opener.seen (xs++[i])) u := by
  intro g
  let C:=Opener.copied (Opener.seen xs) i
  have bi:i.val<16777216:=i.isLt
  have bk:ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have bg:g≤174762:=by dsimp [g];omega
  obtain ⟨a,copy,pa,ra,va⟩:=copyHead o td ps i _ r s pc ag view
  obtain ⟨ok,forms⟩:=oneHeadFacts ps.card r i.val bi bk
  obtain ⟨b,head,pb,mb,rb,_⟩:=arithRun o _ _ _ _ _ a pa ra ok Opener.oneHeadSite
  obtain ⟨c,ones,pc',rc,vc⟩:=onesBank o td ps C b _ _ g bg pb (Agree.weaken rb forms) ((va.same mb).equiv (fun _ _=>before))
  obtain ⟨d,two,pd,rd,vd⟩:=upperPhase o td ps C _ r i.val 2 bk bi (by decide) (by decide) c pc' rc vc
  obtain ⟨e,three,pe,re,ve⟩:=upperPhase o td ps C _ r i.val 3 bk bi (by decide) (by decide) d pd rd vd
  obtain ⟨f,four,pf,rf,vf⟩:=upperPhase o td ps C _ r i.val 4 bk bi (by decide) (by decide) e pe re ve
  obtain ⟨u,five,up,ru,vu⟩:=upperPhase o td ps C _ r i.val 5 bk bi (by decide) (by decide) f pf rf vf
  have run:=(((((copy.trans head).trans ones).trans two).trans three).trans four).trans five
  obtain ⟨steps,cycles,calls⟩:=costs g bg
  have p:(if g=174762 then 44 else 62)=per i:=by unfold per;dsimp [g];split_ifs <;> omega
  simp only [Nat.zero_add] at run
  change DetRun o image s (37+16+_+levelSteps g 2+levelSteps g 3+levelSteps g 4+levelSteps g 5) u (46+16+_+levelCycles g 2+levelCycles g 3+levelCycles g 4+levelCycles g 5) (onesCount g+levelCalls g 2+levelCalls g 3+levelCalls g 4+levelCalls g 5) at run
  rw [steps,cycles,calls,p] at run
  exact ⟨u,run,up,ru,vu.equiv (allDone xs i)⟩
def edgePC (k r : Nat) := if r=k then 37951 else 37365
private theorem indexLoad (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (r : Nat) (br:r<ps.card)
    (s : MachineState) (C : Cover) (mem : Opener.View o td ps C s) (ag : Agree (baseRegs ps.card r) s) (pc:s.pc=pcAt 37365) :
    let i:=S4.recordIndex ps r
    let t:=alu s .x19 (W i.val)
    DetRun o image s 1 t 1 0 ∧ t.pc=pcAt 37366 ∧ t.mem=s.mem ∧ Agree (loaded ps.card r i.val) t := by
  intro i t
  have len:ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have ptr:=ag .x9 (indexBase+8*r) rfl
  have ld:=R4b.justLoad s .x19 .x9 0 (indexBase+8*r) (by rw [ptr];exact BitVec.add_zero _)
    ⟨by unfold indexBase;change _≤68719476736;omega,by unfold indexBase;omega⟩
  rw [mem.index r br] at ld
  have got:=ld.exec 37365 pc (by decide) (S4.Machine.matchesListed (by decide : S4.Machine.listed .opening 37365 [.LD .x19 .x9 0]))
  refine ⟨liftRun o got.1,got.2,rfl,?_⟩
  intro reg n h;unfold loaded at h;split at h
  next eq=>subst reg;cases h;exact aluGet _ _ _ (by decide)
  next ne=>exact (aluKeep _ _ _ _ (Ne.symm ne)).trans (ag _ _ h)

theorem iteration (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (r : Nat) (br:r<ps.card) (s : MachineState)
    (pc:s.pc=pcAt 37365) (ag : Agree (baseRegs ps.card r) s) (mem : Opener.View o td ps (Opener.seen ((indices ps).take r)) s) :
    let i:=S4.recordIndex ps r
    ∃ t,DetRun o image s (1+bodySteps (i.val/96)+1+1) t (1+bodyCycles (i.val/96)+1+1) (per i) ∧
      t.pc=pcAt (Opener.edgePC ps.card (r+1)) ∧ Agree (baseRegs ps.card (r+1)) t ∧ Opener.View o td ps (Opener.seen ((indices ps).take (r+1))) t := by
  intro i
  let u:=alu s .x19 (W i.val)
  obtain ⟨first,ip,same,loaded⟩:=indexLoad o td ps r br s _ mem ag pc
  obtain ⟨v,body,atEnd,state,updated⟩:=body o td ps ((indices ps).take r) r i u ip loaded (mem.same same)
  obtain ⟨ok,forms⟩:=nextOK ps.card r (i.val/96) br
  obtain ⟨w,inc,edge,nm,post,_⟩:=arithRun o 37949 1 1 updateOps _ v atEnd state ok (by decide +kernel : Site 37949 updateOps 1 1)
  have ready:=Agree.weaken post forms
  have ctrl:=S4.Machine.branch .opening 37950 37365 .x9 .x18 false (by decide) w edge
  have len : ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have cur:=ready .x9 (indexBase+8*(r+1)) rfl
  have fin:=ready .x18 (ps.card*2^3+indexBase) rfl
  rw [show ps.card*2^3+indexBase=indexBase+8*ps.card by rw [show (2:Nat)^3=8 from rfl];omega] at fin
  have cmp : ((w.getReg .x9==w.getReg .x18)==false)=decide (r+1≠ps.card):=by
    rw [cur,fin,S4.Machine.eqNatural _ _ (by unfold indexBase;omega) (by unfold indexBase;omega)]
    by_cases last:r+1=ps.card
    · rw [decide_eq_true (show indexBase+8*(r+1)=indexBase+8*ps.card by omega)];simp [last]
    · rw [decide_eq_false (show ¬indexBase+8*(r+1)=indexBase+8*ps.card by omega)];simp [last]
  rw [cmp] at ctrl
  let z:=w.setPC (pcAt (Opener.edgePC ps.card (r+1)))
  have last : DetRun o image w 1 z 1 0:=by
    apply liftRun
    by_cases e:r+1=ps.card <;> simp [z,Opener.edgePC,e] at ctrl ⊢ <;> exact ctrl
  have hr:r<(indices ps).length:=by simpa [indices] using br
  have xs : ((indices ps).take r)++[i]=(indices ps).take (r+1):=by
    rw [List.take_succ_eq_append_getElem hr];change _++[(indices ps)[r]?.getD _]=_
    rw [List.getElem?_eq_getElem hr];rfl
  rw [xs] at updated
  refine ⟨z,?_,rfl,ready,updated.same nm⟩
  have all:=((first.trans body).trans inc).trans last
  simpa only [Nat.zero_add,Nat.add_zero] using all
end CommitGolfCandidate.RungD.Opener
