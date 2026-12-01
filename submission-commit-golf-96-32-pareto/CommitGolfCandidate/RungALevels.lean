import CommitGolfCandidate.RungACells
import CommitGolfCandidate.RungAHeadFacts
import CommitGolfCandidate.S4Header
set_option Elab.async false
namespace CommitGolfCandidate.RungA
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open R4b (Agree)
open S4.Machine (W indexBase)
open Late (pcAt)

private theorem recount {o : Oracle} {s t : MachineState} {n c q n' c' q' : Nat} (h : DetRun o image s n t c q)
    (a : n=n') (b : c=c') (d : q=q') : DetRun o image s n' t c' q' := by subst a b d;exact h

/-- Which cells a group hashes: all of them (regular group) or the final group's in-range ones. -/
theorem keptFacts (g h : Nat) (bg:g≤699050) (bh:h<4) :
    Kept (decide (g=699050)) g h ∧
      (count (decide (g=699050)) h=sizeAt h ∨ Late.levelCount h≤baseIndex g h+count (decide (g=699050)) h) := by
  by_cases e:g=699050
  · subst e
    refine ⟨fun n hn=>?_,Or.inr ?_⟩ <;> interval_cases h <;>
      simp [count,baseIndex,sizeAt,slots,depth,leaves,Late.levelCount,S4.width,S4.span,LENGTH,LOG_LENGTH] at * <;> omega
  · rw [decide_eq_false e]
    refine ⟨fun n hn=>?_,Or.inl rfl⟩ <;> interval_cases h <;>
      simp [count,baseIndex,sizeAt,slots,depth,leaves,Late.levelCount,S4.width,S4.span,LENGTH,LOG_LENGTH] at * <;> omega

/-- A stage head (h ≥ 1) and its bank. -/
theorem upper (hash : HashLaw) (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (fin : Bool) (k r i h : Nat)
    (bk:k≤16777216) (bi:i<16777216) (bh:h<4) (pos:0<h)
    (kept : Kept fin (i/24) h) (done : count fin h=sizeAt h ∨ Late.levelCount h≤baseIndex (i/24) h+count fin h)
    (s : MachineState) (pc:s.pc=pcAt (headPC fin h)) (ag : Agree (stageRegs k r (i/24) (h-1)) s)
    (mem : View o.compression td ps (frontier C (i/24) h 0) s) :
    ∃ t,DetRun o image s (headSteps h+count fin h*cellSteps h) t (headCycles h+count fin h*cellCycles h) (count fin h) ∧
      t.pc=pcAt (bankEnd fin h) ∧ Agree (stageRegs k r (i/24) h) t ∧ View o.compression td ps (frontier C (i/24) (h+1) 0) t := by
  have bg:i/24≤699050:=by omega
  have before : beforeHead k r i h=stageRegs k r (i/24) (h-1):=by simp [beforeHead,show h≠0 by omega]
  rw [←before] at ag
  obtain ⟨ok,forms⟩:=headFacts k r i h bk bi bh
  obtain ⟨u,pre,entry0,same,regs,_⟩:=arithRun o _ _ _ _ _ s pc ag ok (allHead fin ⟨h,bh⟩)
  have first : headPC fin h+headSteps h=firstCell fin h:=by interval_cases h <;> cases fin <;> rfl
  have entry:=entry0.trans (congrArg pcAt first)
  obtain ⟨t,body,ip,ready,v⟩:=bankRun hash o td ps C fin k r (i/24) h bg bh kept done u entry (Agree.weaken regs forms) (mem.ofMem same)
  exact ⟨t,recount (pre.trans body) rfl rfl (Nat.zero_add _),ip,ready,v⟩

def pathSteps (fin : Bool) := if fin then 93 else 126
def pathCycles (fin : Bool) := if fin then 282 else 392
def pathCalls (fin : Bool) := if fin then 27 else 38

/-- The four banks of one group, from the first leaf cell to the update at 18016. -/
theorem path (hash : HashLaw) (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (fin : Bool) (k r i : Nat)
    (bk:k≤16777216) (bi:i<16777216)
    (kf : ∀ h,h<4 → Kept fin (i/24) h ∧ (count fin h=sizeAt h ∨ Late.levelCount h≤baseIndex (i/24) h+count fin h))
    (s : MachineState) (pc:s.pc=pcAt (firstCell fin 0)) (ag : Agree (stageRegs k r (i/24) 0) s)
    (mem : View o.compression td ps (frontier C (i/24) 0 0) s) :
    ∃ t,DetRun o image s (pathSteps fin) t (pathCycles fin) (pathCalls fin) ∧
      t.pc=pcAt 18016 ∧ Agree (stageRegs k r (i/24) 3) t ∧ View o.compression td ps (frontier C (i/24) 4 0) t := by
  have bg:i/24≤699050:=by omega
  obtain ⟨t0,r0,p0,a0,v0⟩:=bankRun hash o td ps C fin k r (i/24) 0 bg (by decide) (kf 0 (by decide)).1 (kf 0 (by decide)).2 s pc ag mem
  have e0 : bankEnd fin 0=headPC fin 1:=by cases fin <;> rfl
  rw [e0] at p0
  obtain ⟨t1,r1,p1,a1,v1⟩:=upper hash o td ps C fin k r i 1 bk bi (by decide) (by decide) (kf 1 (by decide)).1 (kf 1 (by decide)).2 t0 p0 a0 v0
  have e1 : bankEnd fin 1=headPC fin 2:=by cases fin <;> rfl
  rw [e1] at p1
  obtain ⟨t2,r2,p2,a2,v2⟩:=upper hash o td ps C fin k r i 2 bk bi (by decide) (by decide) (kf 2 (by decide)).1 (kf 2 (by decide)).2 t1 p1 a1 v1
  have e2 : bankEnd fin 2=headPC fin 3:=by cases fin <;> rfl
  rw [e2] at p2
  obtain ⟨t3,r3,p3,a3,v3⟩:=upper hash o td ps C fin k r i 3 bk bi (by decide) (by decide) (kf 3 (by decide)).1 (kf 3 (by decide)).2 t2 p2 a2 v2
  have run:=((r0.trans r1).trans r2).trans r3
  cases fin
  · exact ⟨t3,recount run (by decide) (by decide) (by decide),p3,a3,v3⟩
  · let z:=t3.setPC (pcAt 18016)
    have back : DetRun o image t3 1 z 1 0:=liftRun o (S4.Machine.jump .opening 18116 18016 t3 p3 backJump)
    exact ⟨z,recount (run.trans back) (by decide) (by decide) (by decide),rfl,a3,v3.ofMem rfl⟩

theorem groupBody (hash : HashLaw) (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (xs : List Index)
    (r : Nat) (i : Index) (s : MachineState) (pc:s.pc=pcAt 17882)
    (ag : Agree (loaded ps.card r i.val) s) (v : View o.compression td ps (seen xs) s) :
    let g:=i.val/24
    ∃ t,DetRun o image s (if g=699050 then 101 else 134) t (if g=699050 then 296 else 406) (if g=699050 then 27 else 38) ∧
      t.pc=pcAt 18016 ∧ Agree (stageRegs ps.card r g 3) t ∧ View o.compression td ps (seen (xs++[i])) t := by
  intro g
  have bi:i.val<16777216:=i.isLt
  have bk:ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  obtain ⟨ok,forms⟩:=headFacts ps.card r i.val 0 bk bi (by decide)
  obtain ⟨u,pre,ip,same,regs,_⟩:=arithRun o _ _ _ _ _ s pc ag ok (allHead false ⟨0,by decide⟩)
  have st : Agree (stageRegs ps.card r g 0) u:=Agree.weaken regs forms
  have ctrl:=S4.Machine.branch .opening 17889 18024 .x22 .x26 true finalSite u ip
  have cmp : ((u.getReg .x22==u.getReg .x26)==true)=decide (g=699050):=by
    rw [st .x22 g rfl,st .x26 699050 rfl,S4.Machine.eqNatural _ _ (show i.val/24<2^64 by omega) (by decide)];simp [g]
  rw [cmp] at ctrl
  let w:=u.setPC (pcAt (firstCell (decide (g=699050)) 0))
  have br : DetRun o image u 1 w 1 0:=by
    apply liftRun
    by_cases e:g=699050 <;> simpa [w,e,firstCell] using ctrl
  have start : View o.compression td ps (frontier (seen xs) g 0 0) w:=((v.ofMem same).ofMem (rfl : w.mem=u.mem)).equiv (frontierZero _ _)
  obtain ⟨t,body,tp,ready,view⟩:=path hash o td ps (seen xs) (decide (g=699050)) ps.card r i.val bk bi
    (fun h bh=>keptFacts g h (show i.val/24≤699050 by omega) bh) w rfl st start
  have all:=(pre.trans br).trans body
  refine ⟨t,recount all ?_ ?_ ?_,tp,ready,view.equiv (finishGroup xs i)⟩ <;>
    by_cases e:g=699050 <;> simp [e,pathSteps,pathCycles,pathCalls,headSteps,headCycles]
end CommitGolfCandidate.RungA
