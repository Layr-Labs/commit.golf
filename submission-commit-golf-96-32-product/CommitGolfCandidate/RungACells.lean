import CommitGolfCandidate.RungACellFacts
import CommitGolfCandidate.RungAHashSpec
set_option Elab.async false
namespace CommitGolfCandidate.RungA
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open S4.Machine (W Code Runs)
open R4b (NRegs Agree)
open Late (pcAt levelCount nodeAddress)

def cellSteps (h : Nat) := 2+hashLength h
def cellCycles (h : Nat) := 2+hashCycles h

/-- One cell: set the oracle pointers and hash (the cell is in range; there is no test). -/
theorem cellRun (hash : HashLaw) (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (fin : Bool) (k r g h n : Nat)
    (bg:g≤699050) (bh:h<4) (bn:n<count fin h) (real:baseIndex g h+n<levelCount h) (s : MachineState)
    (pc:s.pc=pcAt (cellPC fin h n)) (ag : Agree (stageRegs k r g h) s)
    (mem : View o.compression td ps (frontier C g h n) s) :
    ∃ t,DetRun o image s (cellSteps h) t (cellCycles h) 1 ∧
      t.pc=pcAt (cellPC fin h (n+1)) ∧ Agree (stageRegs k r g h) t ∧ View o.compression td ps (frontier C g h (n+1)) t := by
  let p:=cellPC fin h n
  have le:count fin h≤sizeAt h:=countLe fin ⟨h,bh⟩
  have bs:n<sizeAt h:=by omega
  have small : n<24:=by let u:Fin 4:=⟨h,bh⟩;have: sizeAt h≤24:=(show ∀ i : Fin 4,sizeAt i≤24 by decide) u;omega
  obtain ⟨pp,hashSiteOK,last⟩:=cellSite fin ⟨h,bh⟩ ⟨n,small⟩ bn
  obtain ⟨ptrs,back,a,b⟩:=cellFacts k r g h n bg bh bs
  obtain ⟨w,setup,wp,mw,all,_⟩:=arithRun o p 2 2 _ _ s pc ag ptrs pp
  have st : Agree (stageRegs k r g h) w:=Agree.weaken all back
  obtain ⟨z,call,ipz,rz,endMem⟩:=hash.runHash g h n (p+2) bh bs real (mem.ofMem mw) wp hashSiteOK
    (st .x5 0 rfl) (st .x11 96 rfl) (st .x13 0 rfl) (all _ _ a) (all _ _ b)
  exact ⟨z,setup.trans call,ipz.trans (congrArg pcAt last),fun reg v eq=>(rz _).trans (st _ _ eq),endMem⟩

/-- Every cell of the bank hashes. -/
def Kept (fin : Bool) (g h : Nat) := ∀ n<count fin h,baseIndex g h+n<levelCount h

/-- The final group's missing cells change nothing. -/
theorem skipTail (C : Cover) (g h m : Nat) (hm:m≤sizeAt h) (miss:levelCount h≤baseIndex g h+m) :
    ∀ u v,frontier C g h m u v ↔ frontier C g h (sizeAt h) u v := by
  have ind (d : Nat) : ∀ m,m+d=sizeAt h → levelCount h≤baseIndex g h+m →
      ∀ u v,frontier C g h m u v ↔ frontier C g h (sizeAt h) u v := by
    induction d with
    | zero=>intro m e _ u v;rw [show m=sizeAt h by omega]
    | succ d ih=>
      intro m e miss u v
      exact (frontierSkip C g h m miss u v).trans (ih (m+1) (by omega) (by omega) u v)
  exact ind (sizeAt h-m) m (by omega) miss

theorem bankRun (hash : HashLaw) (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (C : Cover) (fin : Bool) (k r g h : Nat)
    (bg:g≤699050) (bh:h<4) (kept : Kept fin g h)
    (done : count fin h=sizeAt h ∨ levelCount h≤baseIndex g h+count fin h)
    (s : MachineState) (pc:s.pc=pcAt (firstCell fin h)) (ag : Agree (stageRegs k r g h) s)
    (mem : View o.compression td ps (frontier C g h 0) s) :
    let n:=count fin h
    ∃ t,DetRun o image s (n*cellSteps h) t (n*cellCycles h) n ∧
      t.pc=pcAt (bankEnd fin h) ∧ Agree (stageRegs k r g h) t ∧ View o.compression td ps (frontier C g (h+1) 0) t := by
  have ind (n : Nat) (lim:n≤count fin h) :
      ∃ t,DetRun o image s (n*cellSteps h) t (n*cellCycles h) n ∧
        t.pc=pcAt (cellPC fin h n) ∧ Agree (stageRegs k r g h) t ∧ View o.compression td ps (frontier C g h n) t := by
    induction n with
    | zero=>exact ⟨s,by simpa only [Nat.zero_mul] using DetRun.refl o image s,by simpa [cellPC] using pc,ag,mem⟩
    | succ n ih=>
      obtain ⟨u,pre,atN,ready,seen⟩:=ih (by omega)
      obtain ⟨v,last,next,fin',view⟩:=cellRun hash o td ps C fin k r g h n bg bh (by omega) (kept n (by omega)) u atN ready seen
      exact ⟨v,by rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul];exact pre.trans last,next,fin',view⟩
  obtain ⟨t,path,ip,j,v⟩:=ind (count fin h) le_rfl
  have le:count fin h≤sizeAt h:=countLe fin ⟨h,bh⟩
  have whole : ∀ u w,frontier C g h (count fin h) u w ↔ frontier C g (h+1) 0 u w:=by
    intro u w
    rcases done with e|miss
    · rw [e];exact frontierEnd C g h u w
    · exact (skipTail C g h _ le miss u w).trans (frontierEnd C g h u w)
  exact ⟨t,path,ip.trans (congrArg pcAt (lastCell fin ⟨h,bh⟩)),j,v.equiv whole⟩
end CommitGolfCandidate.RungA
