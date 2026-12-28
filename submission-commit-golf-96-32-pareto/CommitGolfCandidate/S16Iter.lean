import CommitGolfCandidate.S16GroupOpen
import CommitGolfCandidate.S16Boundary
import CommitGolfCandidate.RungCWord
set_option Elab.async false
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open R4b (Agree alu aluGet aluKeep)
open S4.Machine (W indexBase wordAt)
open S4.Open (indices)
open Late (pcAt)
set_option maxHeartbeats 400000
attribute [local irreducible] readBuffer RungA.DetRun
def edgePC (k r : Nat) := if r=k then 536 else 282

theorem wordExact (s : MachineState) (a : Nat) (al : a%8=0) : wordAt s a=readBuffer s a 8 :=
  (read_digest_word s a 0 al (by decide)).symm.trans (read_buffer_slice s a 32 0 8 (by decide))
theorem View.index {o td ps C s} (v : View o td ps C s) (r : Nat) (br : r<ps.card) :
    s.getMem (W (indexBase+8*r))=W (S4.recordIndex ps r).val := by
  let a:=indexBase+8*r
  have len : ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have al : a%8=0:=by dsimp [a,indexBase];omega
  have same:=v.frame a 8 (by dsimp [a,indexBase];omega) (Or.inr (by dsimp [a,indexBase];omega))
  change wordAt s a=_
  rw [wordExact _ _ al,same,←wordExact _ _ al]
  exact S4.Open.index_loaded td ps r (by simpa only [indices,Finset.length_sort] using br)

private theorem indexLoad (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (r : Nat) (br:r<ps.card)
    (s : MachineState) (C : Cover) (mem : View o td ps C s) (ag : Agree (loopRegs ps.card r) s) (pc:s.pc=pcAt 282) :
    let i:=S4.recordIndex ps r
    let t:=alu s .x6 (W i.val)
    DetRun o image s 1 t 1 0 ∧ t.pc=pcAt 283 ∧ t.mem=s.mem ∧ Agree (loaded ps.card r i.val) t := by
  intro i t
  have len:ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have ptr:=ag .x9 (indexBase+8*r) rfl
  have ld:=R4b.justLoad s .x6 .x9 0 (indexBase+8*r) (by rw [ptr];exact BitVec.add_zero _)
    ⟨by unfold indexBase;change _≤68719476736;omega,by unfold indexBase;omega⟩
  rw [mem.index r br] at ld
  have got:=ld.exec 282 pc (by decide) (S4.Machine.matchesListed (by decide : S4.Machine.listed .opening 282 [.LD .x6 .x9 0]))
  refine ⟨liftRun o got.1,got.2,rfl,?_⟩
  intro reg n h;unfold loaded at h;split at h
  next eq=>subst reg;cases h;exact aluGet _ _ _ (by decide)
  next ne=>exact (aluKeep _ _ _ _ (Ne.symm ne)).trans (ag _ _ h)


theorem iteration (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (r : Nat) (br:r<ps.card) (s : MachineState)
    (pc:s.pc=pcAt 282) (ag : Agree (loopRegs ps.card r) s) (mem : View o td ps (seenList ((indices ps).take r)) s) :
    let i:=S4.recordIndex ps r
    let q:=groupCalls (i.val/54)
    ∃ t,RungA.DetRun o RungA.image s (20+3*q) t (35+10*q) q ∧ t.pc=pcAt (edgePC ps.card (r+1)) ∧
      Agree (loopRegs ps.card (r+1)) t ∧ View o td ps (seenList ((indices ps).take (r+1))) t := by
  let i:=S4.recordIndex ps r
  let u:=alu s .x6 (W i.val)
  obtain ⟨first,up,um,loaded⟩:=indexLoad o td ps r br s _ mem ag pc
  obtain ⟨v,body,vp,vr,view⟩:=rebuildGroup ((indices ps).take r) ps.card r i u up loaded (mem.ofMem um)
  obtain ⟨w,inc,wp,wm,wr,_⟩:=arithRun o _ _ _ _ _ v vp vr (nextFacts ps.card r br).1 nextRecordSite
  have ready:=forget wr (nextFacts ps.card r br).2
  have ctrl:=S4.Machine.branch .opening 535 282 .x18 .x0 false (by decide +kernel) w wp
  have len:ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have cnt:=ready .x18 (ps.card-(r+1)) rfl
  have cmp : ((w.getReg .x18==w.getReg .x0)==false)=decide (r+1≠ps.card):=by
    rw [cnt];change ((W _==W 0)==false)=_
    rw [S4.Machine.eqNatural _ _ (by omega) (by decide)]
    by_cases last:r+1=ps.card
    · simp [last]
    · simp [last,show ps.card-(r+1)≠0 by omega]
  rw [cmp] at ctrl
  let z:=w.setPC (pcAt (edgePC ps.card (r+1)))
  have last : RungA.DetRun o RungA.image w 1 z 1 0 := by
    apply liftRun
    by_cases eq:r+1=ps.card <;> simpa [z,edgePC,eq] using ctrl
  have hr:r<(indices ps).length:=by simpa [indices] using br
  have xs : ((indices ps).take r)++[i]=(indices ps).take (r+1):=by
    rw [List.take_succ_eq_append_getElem hr];change _++[(indices ps)[r]?.getD _]=_
    rw [List.getElem?_eq_getElem hr];rfl
  rw [xs] at view
  let q:=groupCalls (i.val/54)
  change RungA.DetRun o image u (16+3*q) v (31+10*q) q at body
  refine ⟨z,?_,rfl,ready,view.ofMem wm⟩
  change RungA.DetRun o image s (20+3*q) z (35+10*q) q
  have run:=((first.trans body).trans inc).trans last
  convert run using 1 <;> omega
end CommitGolfCandidate.S16.Open
