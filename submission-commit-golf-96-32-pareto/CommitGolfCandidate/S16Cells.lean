import CommitGolfCandidate.RungCWord
import CommitGolfCandidate.S16CellFacts
import CommitGolfCandidate.S16RebuildHash
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 RungA
open R4b (Agree)
open S4.Machine (W Code)
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 850000
attribute [local irreducible] readBuffer RungA.DetRun
/-- Ordinary cell with validated bounds. The bank guard discharges validity. -/
theorem cellRun {o td ps C} (k r g h n : Nat) (bg : g≤310689) (low : h<3) (fit : n<members h)
    (kept : baseIndex g h+n<width h) (s : MachineState) (pc : s.pc=pcAt (cellPC h n))
    (ag : Agree (stageRegs k r g h (shifted h n)) s) (v : View o td ps (frontier C g h n) s) :
    ∃ t,RungA.DetRun o RungA.image s 3 t 10 1 ∧ t.pc=pcAt (cellPC h n+3) ∧
      Agree (stageRegs k r g h (shifted h n)) t ∧ View o td ps (frontier C g h (n+1)) t := by
  let p:=cellPC h n
  let regs:=stageRegs k r g h (shifted h n)
  let i:=baseIndex g h+n
  have msmall : members h≤54:=(by decide : ∀ d : Fin 3,members d≤54) ⟨h,low⟩
  obtain ⟨ptr,ec⟩:=allCells ⟨h,low⟩ ⟨n,by omega⟩ fit
  obtain ⟨ok,hold,src,dst⟩:=cellFacts k r g h n bg low fit
  obtain ⟨w,ptrRun,wp,wm,wb,_⟩:=arithRun o p 2 2 _ regs s pc ag ok ptr
  have stage : Agree regs w:=forget wb hold
  have sys := hashRun g h n (p+2) low fit kept (v.ofMem wm) wp
    (by have bound : ∀ a : Fin 3,∀ b : Fin 54,b.val<members a → cellPC a b+2<1570:=by decide +kernel
        exact bound ⟨h,low⟩ ⟨n,by omega⟩ fit) ec
    (stage .x5 _ rfl) (stage .x11 _ rfl) (stage .x13 _ rfl)
    (wb .x10 _ src) ((wb .x12 _ dst).trans (congrArg W (dense h low i).symm))
  obtain ⟨t,call,tp,rs,cache⟩:=sys
  exact ⟨t,ptrRun.trans call,tp,fun q val h=>(rs _).trans (stage q val h),cache⟩

private theorem straightBank {o td ps C} (k r g h b span p : Nat) (slide : Bool) (bg : g≤310689) (low : h<3)
    (room : b+span≤members h) (align : ∀ j,j<span → shifted h (b+j)=slide)
    (loc : ∀ j,j<span → cellPC h (b+j)=p+3*j) (valid : ∀ j,j<span → baseIndex g h+(b+j)<width h)
    (s : MachineState) (pc : s.pc=pcAt p)
    (ag : Agree (stageRegs k r g h slide) s) (cache : View o td ps (frontier C g h b) s)
    (n : Nat) (bn : n≤span) :
    ∃ t,RungA.DetRun o RungA.image s (3*n) t (10*n) n ∧ t.pc=pcAt (p+3*n) ∧
      Agree (stageRegs k r g h slide) t ∧ View o td ps (frontier C g h (b+n)) t := by
  induction n with
  | zero=>exact ⟨s,DetRun.refl o RungA.image s,pc,ag,cache⟩
  | succ n ih=>
    obtain ⟨u,before,ip,au,vu⟩:=ih (by omega)
    have tag:=align n (by omega)
    have here:=loc n (by omega)
    obtain ⟨t,step,tp,at_,vt⟩:=cellRun k r g h (b+n) bg low (by omega) (valid n (by omega))
      u (here.symm ▸ ip) (tag.symm ▸ au) vu
    rw [tag] at at_
    rw [here] at tp
    refine ⟨t,?_,tp.trans (congrArg pcAt (by omega)),at_,vt⟩
    convert before.trans step using 1 <;> omega

private theorem skipMany (C : Cover) (g h b n : Nat) (missing : width h≤baseIndex g h+b) :
    ∀ u v,frontier C g h b u v ↔ frontier C g h (b+n) u v := by
  intro u v
  induction n with
  | zero=>exact Iff.rfl
  | succ n ih=>exact ih.trans (frontierSkip C g h (b+n) (by omega) u v)

/-- In each bank, lead cells are always real. The suffix is either entirely
    real (through group 310688) or entirely outside the level (group 310689). -/
def BankShape (h b span lead p : Nat) (slide : Bool) : Prop :=
  h<3 ∧ b+span≤members h ∧ lead≤span ∧
  (∀ j : Fin span,shifted h (b+j.val)=slide ∧
    cellPC h (b+j.val)=p+3*j.val+(if j.val<lead then 0 else 1)) ∧
  S4.Machine.conditional .opening (p+3*lead) (p+3*span+1) .x19 .x26 true ∧
  (lead=0 ∨ baseIndex 310689 h+b+lead≤width h) ∧
  baseIndex 310688 h+b+span≤width h ∧ width h≤baseIndex 310689 h+b+lead
instance (h b span lead p : Nat) (slide : Bool) : Decidable (BankShape h b span lead p slide) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def bankCount (g span lead : Nat) := if g=310689 then lead else span

theorem bank {o td ps C} (k r g h b span lead p : Nat) (slide : Bool) (bg : g≤310689)
    (shape : BankShape h b span lead p slide) (s : MachineState) (pc : s.pc=pcAt p)
    (ag : Agree (stageRegs k r g h slide) s) (cache : View o td ps (frontier C g h b) s) :
    let m:=bankCount g span lead
    ∃ t,RungA.DetRun o RungA.image s (1+3*m) t (1+10*m) m ∧ t.pc=pcAt (p+3*span+1) ∧
      Agree (stageRegs k r g h slide) t ∧ View o td ps (frontier C g h (b+span)) t := by
  obtain ⟨low,room,cap,sites,enc,real,lastFull,missing⟩:=shape
  have align (j : Nat) (hj : j<span) : shifted h (b+j)=slide:=(sites ⟨j,hj⟩).1
  have loc (j : Nat) (hj : j<span) : cellPC h (b+j)=p+3*j+(if j<lead then 0 else 1):=(sites ⟨j,hj⟩).2
  obtain ⟨u,first,up,au,vu⟩:=straightBank k r g h b lead p slide bg low (by omega)
    (by intro j hj;exact align j (by omega))
    (by intro j hj;rw [loc j (by omega),if_pos hj,Nat.add_zero])
    (by intro j hj
        have mono : baseIndex g h≤baseIndex 310689 h:=Nat.mul_le_mul_left (members h) bg
        omega) s pc ag cache lead le_rfl
  have br:=S4.Machine.branch .opening (p+3*lead) (p+3*span+1) .x19 .x26 true enc u up
  have test : ((u.getReg .x19==u.getReg .x26)==true)=decide (g=310689):=by
    rw [au .x19 g rfl,au .x26 310689 rfl,S4.Machine.eqNatural _ _ (by omega) (by decide)]
    cases decide (g=310689) <;> rfl
  rw [test] at br
  by_cases tail : g=310689
  · let t:=u.setPC (pcAt (p+3*span+1))
    have jump : DetRun o image u 1 t 1 0:=liftRun o (by simpa [tail,t] using br)
    have missed : width h≤baseIndex g h+(b+lead):=by rw [tail];omega
    have cover:=skipMany C g h (b+lead) (span-lead) missed
    rw [show b+lead+(span-lead)=b+span by omega] at cover
    have touch : bankCount g span lead=lead:=if_pos tail
    rw [touch]
    refine ⟨t,?_,rfl,au,(vu.ofMem (show t.mem=u.mem from rfl)).equiv cover⟩
    convert first.trans jump using 1 <;> omega
  · let v:=u.setPC (pcAt (p+3*lead+1))
    have jump : DetRun o image u 1 v 1 0:=liftRun o (by simpa [tail,v] using br)
    have mono : baseIndex g h≤baseIndex 310688 h:=Nat.mul_le_mul_left (members h) (by omega)
    obtain ⟨t,rest,tp,at_,vt⟩:=straightBank k r g h (b+lead) (span-lead) (p+3*lead+1) slide bg low (by omega)
      (by intro j hj;rw [show b+lead+j=b+(lead+j) by omega];exact align (lead+j) (by omega))
      (by intro j hj;rw [show b+lead+j=b+(lead+j) by omega,loc (lead+j) (by omega),if_neg (by omega)];omega)
      (by intro j hj;omega) v rfl au (vu.ofMem (show v.mem=u.mem from rfl)) (span-lead) le_rfl
    rw [show b+lead+(span-lead)=b+span by omega] at vt
    have touch : bankCount g span lead=span:=if_neg tail
    rw [touch]
    refine ⟨t,?_,tp.trans (congrArg pcAt (by omega)),at_,vt⟩
    convert (first.trans jump).trans rest using 1 <;> omega
end CommitGolfCandidate.S16.Open
