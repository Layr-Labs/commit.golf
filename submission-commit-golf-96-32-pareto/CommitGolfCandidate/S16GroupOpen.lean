import CommitGolfCandidate.S16Cells
import CommitGolfCandidate.S16HeadFacts
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open R4b (Agree)
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 450000
attribute [local irreducible] readBuffer RungA.DetRun
def groupCalls (g : Nat) := if g=310689 then 16 else 78
theorem sumCalls (g : Nat) (fit : g≤310689) : hits g 0 0 44+hits g 0 44 10+hits g 1 0 18+hits g 2 0 6=groupCalls g := by
  by_cases tail:g=310689
  · subst g;decide
  · simp [groupCalls,tail,hits,width,members,baseIndex,radix,LENGTH,LOG_LENGTH];omega

private theorem retime {o img s n u c q n' c' q'} (v : RungA.DetRun o img s n u c q)
    (a:n=n') (b:c=c') (f:q=q') : RungA.DetRun o img s n' u c' q' := by subst n';subst c';subst q';exact v

theorem rebuildGroup {o td ps} (xs : List Index) (k r : Nat) (i : Index) (s : MachineState)
    (pc : s.pc=pcAt 17) (ag : Agree (loaded k r i.val) s) (mem : View o td ps (seenList xs) s) :
    let g:=i.val/54
    let q:=groupCalls g
    ∃ t,RungA.DetRun o image s (281+2*q) t (302+9*q) q ∧ t.pc=pcAt 532 ∧
      Agree (loopRegs k r) t ∧ View o td ps (seenList (xs++[i])) t := by
  let g:=i.val/54
  have bound:i.val<16777216:=i.isLt
  have fit : g≤310689:=by dsimp [g];omega
  obtain ⟨a,head,ap,am,ra,_⟩:=arithRun o _ _ _ _ _ s pc ag (leafFacts k r i bound).1 leafHeadSite
  have va := (mem.ofMem am).equiv (frontierZero (seenList xs) g)
  have ca:=forget ra (leafFacts k r i bound).2
  obtain ⟨b,first,bp,rb,vb⟩:=bank k r g 0 0 44 false fit (by decide) (by decide)
    (by intro j hj;simp [shifted,hj]) a ap ca va 44 le_rfl
  obtain ⟨c,slide,cp,cm,rc,_⟩:=arithRun o _ _ _ _ _ b bp rb (slideFacts k r g).1 slideSite
  obtain ⟨e,second,ep,re,ve⟩:=bank k r g 0 44 10 true fit (by decide) (by decide)
    (by intro j hj;simp [shifted]) c cp (forget rc (slideFacts k r g).2) (vb.ofMem cm) 10 le_rfl
  obtain ⟨f,one,fp,fm,rf,_⟩:=arithRun o _ _ _ _ _ e ep re (oneFacts k r g).1 oneHeadSite
  have vf := (ve.ofMem fm).equiv (frontierEnd (seenList xs) g 0)
  obtain ⟨u,parents,up,ru,vu⟩:=bank k r g 1 0 18 false fit (by decide) (by decide)
    (by intro j hj;rfl) f fp (forget rf (oneFacts k r g).2) vf 18 le_rfl
  obtain ⟨w,two,wp,wm,rw_,_⟩:=arithRun o _ _ _ _ _ u up ru (twoFacts k r g).1 twoHeadSite
  have vw := (vu.ofMem wm).equiv (frontierEnd (seenList xs) g 1)
  obtain ⟨z,upper,zp,rz,vz⟩:=bank k r g 2 0 6 false fit (by decide) (by decide)
    (by intro j hj;rfl) w wp (forget rw_ (twoFacts k r g).2) vw 6 le_rfl
  have end_ := (vz.equiv (frontierEnd (seenList xs) g 2)).equiv (finishGroup xs i)
  have back : Includes (loopRegs k r) (stageRegs k r g 2 false):=by
    intro q val h;cases q <;> simp [stageRegs,loopRegs,keptRegs] at h ⊢ <;> assumption
  have sum:=sumCalls g fit
  have all:=((((((head.trans first).trans slide).trans second).trans one).trans parents).trans two).trans upper
  refine ⟨z,?_,zp,forget rz back,end_⟩
  change RungA.DetRun o image s (281+2*groupCalls g) z (302+9*groupCalls g) (groupCalls g)
  exact retime all (by omega) (by omega) (by omega)
end CommitGolfCandidate.S16.Open
