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
def edgePC (k r : Nat) := if r=k then 536 else 16
def edgeCost (k r : Nat) := if r+1=k then 1 else 2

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
    (s : MachineState) (C : Cover) (mem : View o td ps C s) (ag : Agree (loopRegs ps.card r) s) (pc:s.pc=pcAt 16) :
    let i:=S4.recordIndex ps r
    let t:=alu s .x6 (W i.val)
    DetRun o image s 1 t 1 0 ∧ t.pc=pcAt 17 ∧ t.mem=s.mem ∧ Agree (loaded ps.card r i.val) t := by
  intro i t
  have len:ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have ptr:=ag .x9 (indexBase+8*r) rfl
  have ld:=R4b.justLoad s .x6 .x9 0 (indexBase+8*r) (by rw [ptr];exact BitVec.add_zero _)
    ⟨by unfold indexBase;change _≤68719476736;omega,by unfold indexBase;omega⟩
  rw [mem.index r br] at ld
  have got:=ld.exec 16 pc (by decide) (S4.Machine.matchesListed (by decide : S4.Machine.listed .opening 16 [.LD .x6 .x9 0]))
  refine ⟨liftRun o got.1,got.2,rfl,?_⟩
  intro reg n h;unfold loaded at h;split at h
  next eq=>subst reg;cases h;exact aluGet _ _ _ (by decide)
  next ne=>exact (aluKeep _ _ _ _ (Ne.symm ne)).trans (ag _ _ h)


theorem iteration (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (r : Nat) (br:r<ps.card) (s : MachineState)
    (pc:s.pc=pcAt 16) (ag : Agree (loopRegs ps.card r) s) (mem : View o td ps (seenList ((indices ps).take r)) s) :
    let i:=S4.recordIndex ps r
    let q:=groupCalls (i.val/54)
    let e:=edgeCost ps.card r
    ∃ t,RungA.DetRun o RungA.image s (284+2*q+e) t (305+9*q+e) q ∧ t.pc=pcAt (edgePC ps.card (r+1)) ∧
      Agree (loopRegs ps.card (r+1)) t ∧ View o td ps (seenList ((indices ps).take (r+1))) t := by
  let i:=S4.recordIndex ps r
  let u:=alu s .x6 (W i.val)
  obtain ⟨first,up,um,loaded⟩:=indexLoad o td ps r br s _ mem ag pc
  obtain ⟨v,body,vp,vr,view⟩:=rebuildGroup ((indices ps).take r) ps.card r i u up loaded (mem.ofMem um)
  obtain ⟨w,inc,wp,wm,wr,_⟩:=arithRun o _ _ _ _ _ v vp vr (nextFacts ps.card r br).1 nextRecordSite
  have ready:=forget wr (nextFacts ps.card r br).2
  have ctrl:=S4.Machine.alternate .opening 534 536 16 .x18 .x0 true (by decide +kernel) (by decide +kernel) rfl w wp
  have len:ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have cnt:=ready .x18 (ps.card-(r+1)) rfl
  have cmp : ((w.getReg .x18==w.getReg .x0)==true)=decide (r+1=ps.card):=by
    rw [cnt];change ((W _==W 0)==true)=_
    rw [S4.Machine.eqNatural _ _ (by omega) (by decide)]
    by_cases last:r+1=ps.card
    · simp only [decide_eq_true last,decide_eq_true (by omega : ps.card-(r+1)=0)];rfl
    · simp only [decide_eq_false last,decide_eq_false (by omega : ¬ps.card-(r+1)=0)];rfl
  rw [cmp] at ctrl
  let z:=w.setPC (pcAt (edgePC ps.card (r+1)))
  have last : RungA.DetRun o RungA.image w (edgeCost ps.card r) z (edgeCost ps.card r) 0 := by
    apply liftRun
    by_cases eq:r+1=ps.card <;> simpa [z,edgePC,edgeCost,eq] using ctrl
  have hr:r<(indices ps).length:=by simpa [indices] using br
  have xs : ((indices ps).take r)++[i]=(indices ps).take (r+1):=by
    rw [List.take_succ_eq_append_getElem hr];change _++[(indices ps)[r]?.getD _]=_
    rw [List.getElem?_eq_getElem hr];rfl
  rw [xs] at view
  let q:=groupCalls (i.val/54)
  let e:=edgeCost ps.card r
  change RungA.DetRun o image u (281+2*q) v (302+9*q) q at body
  change RungA.DetRun o image w e z e 0 at last
  refine ⟨z,?_,rfl,ready,view.ofMem wm⟩
  change RungA.DetRun o image s (284+2*q+e) z (305+9*q+e) q
  have run:=((first.trans body).trans inc).trans last
  convert run using 1 <;> omega
end CommitGolfCandidate.S16.Open
