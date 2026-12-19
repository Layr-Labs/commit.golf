import CommitGolfCandidate.S10Rows
import CommitGolfCandidate.S10Sites
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Late (Levels SaltTape)
open Machine (W Runs proofBase indexBase)
def nextSite (t : Nat) := if t=2 then 47090 else 21019
def edgeSteps (t : Nat) := if t+1=2 then 3 else 4
private theorem fixedOther (t : Nat) (r : Reg) (ne : r≠.x13) : fixed t r=fixed (t+1) r := by
  cases r <;> first | exact False.elim (ne rfl) | rfl
theorem latch (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (t : Nat) (bt : t<2) (s : MachineState)
    (ip : s.pc=pcAt 46236) (f : Frame td ps tree salt t 64 s) :
    ∃ z,Runs .opening s z (edgeSteps t) (edgeSteps t) ∧ z.pc=pcAt (nextSite (t+1)) ∧ Frame td ps tree salt (t+1) 0 z := by
  let u:=execInstrBr s (.ADDI .x13 .x13 512)
  let w:=execInstrBr u (.ADDI .x9 .x9 4095)
  let z:=w.setPC (pcAt (nextSite (t+1)))
  have a:=Machine.stepAdd .opening s 46236 .x13 .x13 512 (by decide) ip (by rfl)
  have iu : u.pc=pcAt 46237:=Machine.addPC _ _ _ ip
  have b:=Machine.stepAdd .opening u 46237 .x9 .x9 4095 (by decide) iu (by rfl)
  have iw : w.pc=pcAt 46238:=Machine.addPC _ _ _ iu
  have ix : u.getReg .x13=W (indexBase+512*(t+1)):=by
    have e:=Machine.getAfterAdd s .x13 .x13 512 (by decide)
    rw [f.consts .x13 (indexBase+512*t) rfl] at e
    exact e.trans ((BitVec.ofNat_add (indexBase+512*t) 512).symm.trans (congrArg W (by omega)))
  have cnt : w.getReg .x9=W (2-(t+1)):=by
    have e:=Machine.getAfterAdd u .x9 .x9 4095 (by decide)
    rw [Machine.keepAdd s .x13 .x13 .x9 512 (by decide),f.count] at e
    exact e.trans ((Machine.prev (2-t) (by omega)).trans (congrArg W (by omega)))
  have branch:=Machine.alternateFar .opening 46238 47090 21019 .x9 .x0 true (by decide) (by decide) w iw
  have test : ((w.getReg .x9==w.getReg .x0)==true)=decide (2-(t+1)=0):=by
    rw [cnt];exact (show ∀ j : Fin 2,((W (2-(j.val+1))==W 0)==true)=decide (2-(j.val+1)=0) by decide) ⟨t,bt⟩
  rw [test] at branch
  have last : Runs .opening s z (edgeSteps t) (edgeSteps t):=by
    by_cases endTile:t+1=2
    · rw [decide_eq_true (by omega : 2-(t+1)=0)] at branch
      simpa only [z,nextSite,edgeSteps,if_pos endTile,ite_true] using (a.trans b).trans branch
    · rw [decide_eq_false (by omega : ¬2-(t+1)=0)] at branch
      simpa only [z,nextSite,edgeSteps,if_neg endTile,Bool.false_eq_true,ite_false] using (a.trans b).trans branch
  have same : z.mem=s.mem:=rfl
  have keep (r : Reg) (i : .x13≠r) (c : .x9≠r) : z.getReg r=s.getReg r:=
    MachineState.getReg_setPC.trans ((Machine.keepAdd u .x9 .x9 r 4095 c).trans (Machine.keepAdd s .x13 .x13 r 512 i))
  have constants : Agree (fixed (t+1)) z:=by
    intro r n e
    by_cases i:r=.x13
    · subst r;cases e;exact MachineState.getReg_setPC.trans ((Machine.keepAdd u .x9 .x9 .x13 4095 (by decide)).trans ix)
    · have c:r≠.x9:=by rintro rfl;cases e
      exact (keep r (Ne.symm i) (Ne.symm c)).trans (f.consts _ _ ((fixedOther t r i).trans e))
  have rr : 64*(t+1)+0=64*t+64:=by omega
  refine ⟨z,last,rfl,⟨constants,?_,MachineState.getReg_setPC.trans cnt,
    (keep _ (by decide) (by decide)).trans f.flagBase,(keep _ (by decide) (by decide)).trans f.one,
    (keep _ (by decide) (by decide)).trans f.buffer,(Protect.ofMem same).sources f.sources,
    (Protect.ofMem same).table f.table,?_,?_⟩⟩
  · rw [show 64*(t+1)+lead 0=64*t+lead 64 by unfold lead;omega];exact (keep _ (by decide) (by decide)).trans f.out
  · rw [rr];exact protectMarks (Protect.ofMem same) f.flags
  · rw [rr];exact fun g=>(f.cursor g).mem same (keep _ (by decide) (by decide))

def edges : Nat→Nat | 0=>0 | n+1=>edges n+edgeSteps n

theorem runTiles (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (store : Storage td tree salt)
    (batch : ps.card=128) (s : MachineState) (ip : s.pc=pcAt 21019) (f : Frame td ps tree salt 0 0 s) :
    ∃ v,Runs .opening s v 50441 51593 ∧ v.pc=pcAt 47090 ∧ Frame td ps tree salt 2 0 v := by
  have loop (t : Nat) (bound : t≤2) :
      ∃ v,Runs .opening s v (25217*t+edges t) (25793*t+edges t) ∧ v.pc=pcAt (nextSite t) ∧ Frame td ps tree salt t 0 v:=by
    induction t with
    | zero=>exact ⟨s,Runs.refl .opening s,ip,f⟩
    | succ t ih=>
      obtain ⟨u,pre,site,cur⟩:=ih (by omega)
      rw [nextSite,if_neg (by omega)] at site
      obtain ⟨a,body,after⟩:=tileRun td ps tree salt store batch t (by omega) u cur
      obtain ⟨run,endAt⟩:=body.exec 21019 site (by rw [tileShape.1];decide) tileShape.2.2
      rw [tileShape.1,tileShape.2.1] at run
      rw [tileShape.1] at endAt
      obtain ⟨z,branch,edge,done⟩:=latch td ps tree salt t (by omega) a endAt after
      refine ⟨z,?_,edge,done⟩
      have e:=(pre.trans run).trans branch
      simpa only [Nat.mul_succ,edges,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using e
  exact loop 2 le_rfl
end CommitGolfCandidate.S10
