import CommitGolfCandidate.S16Cells
import CommitGolfCandidate.S16HeadFacts
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open R4b (Agree)
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 1250000
attribute [local irreducible] readBuffer RungA.DetRun
def groupCalls (g : Nat) := if g=310689 then 16 else 78
theorem sumCalls (g : Nat) :
    bankCount g 44 10+bankCount g 10 0+bankCount g 18 4+bankCount g 6 2=groupCalls g := by
  by_cases tail:g=310689 <;> simp [groupCalls,tail,bankCount]

private theorem retime {o img s n u c q n' c' q'} (v : RungA.DetRun o img s n u c q)
    (a:n=n') (b:c=c') (f:q=q') : RungA.DetRun o img s n' u c' q' := by subst n';subst c';subst q';exact v

theorem rebuildGroup {o td ps} (xs : List Index) (k r : Nat) (i : Index) (s : MachineState)
    (pc : s.pc=pcAt 283) (ag : Agree (loaded k r i.val) s) (mem : View o td ps (seenList xs) s) :
    let g:=i.val/54
    let q:=groupCalls g
    ∃ t,RungA.DetRun o image s (16+3*q) t (31+10*q) q ∧ t.pc=pcAt 533 ∧
      Agree (loopRegs k r) t ∧ View o td ps (seenList (xs++[i])) t := by
  let g:=i.val/54
  have bound:i.val<16777216:=i.isLt
  have fit : g≤310689:=by dsimp [g];omega
  obtain ⟨a,head,ap,am,ra,_⟩:=arithRun o _ _ _ _ _ s pc ag (leafFacts k r i bound).1 leafHeadSite
  have va := (mem.ofMem am).equiv (frontierZero (seenList xs) g)
  have ca:=forget ra (leafFacts k r i bound).2
  obtain ⟨b,first,bp,rb,vb⟩:=bank k r g 0 0 44 10 288 false fit
    (by decide +kernel) a ap ca va
  obtain ⟨c,slide,cp,cm,rc,_⟩:=arithRun o _ _ _ _ _ b bp rb (slideFacts k r g).1 slideSite
  obtain ⟨e,second,ep,re,ve⟩:=bank k r g 0 44 10 0 422 true fit
    (by decide +kernel) c cp (forget rc (slideFacts k r g).2) (vb.ofMem cm)
  obtain ⟨f,one,fp,fm,rf,_⟩:=arithRun o _ _ _ _ _ e ep re (oneFacts k r g).1 oneHeadSite
  have vf := (ve.ofMem fm).equiv (frontierEnd (seenList xs) g 0)
  obtain ⟨u,parents,up,ru,vu⟩:=bank k r g 1 0 18 4 456 false fit
    (by decide +kernel) f fp (forget rf (oneFacts k r g).2) vf
  obtain ⟨w,two,wp,wm,rw_,_⟩:=arithRun o _ _ _ _ _ u up ru (twoFacts k r g).1 twoHeadSite
  have vw := (vu.ofMem wm).equiv (frontierEnd (seenList xs) g 1)
  obtain ⟨z,upper,zp,rz,vz⟩:=bank k r g 2 0 6 2 514 false fit
    (by decide +kernel) w wp (forget rw_ (twoFacts k r g).2) vw
  have end_ := (vz.equiv (frontierEnd (seenList xs) g 2)).equiv (finishGroup xs i)
  have back : Includes (loopRegs k r) (stageRegs k r g 2 false):=by
    intro q val h;cases q <;> simp [stageRegs,loopRegs,keptRegs] at h ⊢ <;> assumption
  have sum:=sumCalls g
  have all:=((((((head.trans first).trans slide).trans second).trans one).trans parents).trans two).trans upper
  refine ⟨z,?_,zp,forget rz back,end_⟩
  change RungA.DetRun o image s (16+3*groupCalls g) z (31+10*groupCalls g) (groupCalls g)
  exact retime all (by omega) (by omega) (by omega)
end CommitGolfCandidate.S16.Open
