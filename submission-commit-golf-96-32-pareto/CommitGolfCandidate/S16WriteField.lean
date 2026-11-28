import CommitGolfCandidate.S16WriteWord
namespace CommitGolfCandidate.S16.Machine.Writer
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W Safe Moved)
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] readBuffer RungA.DetRun
private theorem allWords (o : Oracle) (n : Nat) (small:n≤4) (s : MachineState) (a d : Nat)
    (args : Buffer s a d n) (al : a%8=0 ∧ d%8=0) (src : a+8*n≤MEMORY_BYTES) (dst : d+8*n≤MEMORY_BYTES) (sep : a+8*n≤d) :
    ∃ t,RungA.DetRun o RungA.image s (16*n) t (16*n) 0 ∧ Buffer t (a+8*n) (d+8*n) 0 ∧ Moved s t a d (8*n) ∧
      ∀ r,stable r → t.getReg r=s.getReg r := by
  induction n generalizing s a d with
  | zero=>exact ⟨s,RungA.DetRun.refl o RungA.image s,args,Moved.empty s a d,fun _ _=>rfl⟩
  | succ n ih=>
    obtain ⟨u,head,fields,move,stay⟩:=pushWord o s a d n (by omega) args ⟨by omega,al.1⟩ ⟨by omega,al.2⟩
    obtain ⟨t,rest,end_,tail,keep⟩:=ih (by omega) u (a+8) (d+8) fields ⟨by omega,by omega⟩ (by omega) (by omega) (by omega)
    have copied:=move.append tail (by dsimp [MEMORY_BYTES] at src;omega) (Or.inl (by omega))
    have final : Buffer t (a+8*(n+1)) (d+8*(n+1)) 0:=by
      rw [show a+8*(n+1)=a+8+8*n by omega,show d+8*(n+1)=d+8+8*n by omega];exact end_
    rw [show 8+8*n=8*(n+1) by omega] at copied
    exact ⟨t,by rw [show 16*(n+1)=16+16*n by omega];exact head.trans rest,final,copied,
      fun r hr=>(keep r hr).trans (stay r hr)⟩

def retAddress (pc : Nat) := (pcAt pc &&& ~~~1#64)
theorem return_at (pc : Fin 1571) : retAddress pc=pcAt pc :=by revert pc;decide +kernel
structure After (s t : MachineState) (a d n pc : Nat) : Prop where
  control : t.pc=pcAt pc
  next : t.getReg .x19=W (d+8*n)
  bits : t.getReg .x24=0
  held : t.getReg .x23=0
  memory : Moved s t a d (8*n)
  keeps : ∀ r,stable r → t.getReg r=s.getReg r

theorem field (o : Oracle) (s : MachineState) (a d n : Nat) (pc : Fin 1571) (small : n≤4)
    (args : Buffer s a d n) (ret : s.getReg .x1=pcAt pc) (al : a%8=0 ∧ d%8=0)
    (src : a+8*n≤MEMORY_BYTES) (dst : d+8*n≤MEMORY_BYTES) (sep : a+8*n≤d) :
    ∃ t,RungA.DetRun o RungA.image s (16*n+2) t (16*n+2) 0 ∧ After s t a d n pc := by
  obtain ⟨u,run,done_,move,keep⟩:=allWords o n small s a d args al src dst sep
  let t:=pathEnd u finish
  obtain ⟨ready,ip,mem,regs⟩:=finished u done_.pc done_.todo
  have same (r : Reg) : t.getReg r=u.getReg r:=by change (pathEnd u finish).getReg r=u.getReg r;unfold MachineState.getReg;rw [regs]
  have eps:=runPc o u finish finish_sites ready
  have dest : t.pc=pcAt pc:=by
    rw [ip,keep .x1 (by unfold stable;decide),ret];exact return_at pc
  exact ⟨t,run.trans eps,⟨dest,(same _).trans done_.dst,(same _).trans done_.count,(same _).trans done_.held,
      move.congr rfl mem,fun r hr=>(same r).trans (keep r hr)⟩⟩

def callOffset (p : Nat) := BitVec.ofInt 21 (4*((588:Int)-p))
def Calls (p : Nat) : Prop := p+1<1571 ∧ S4.Machine.stands .opening p (.JAL .x1 (callOffset p))=true ∧
  pcAt p+signExtend21 (callOffset p)=pcAt 588
instance (p : Nat) : Decidable (Calls p) := inferInstanceAs (Decidable (_ ∧ _))
theorem call (o : Oracle) (s : MachineState) (p : Nat) (enc : Calls p) (entry : s.pc=pcAt p) :
    let t:=(s.setReg .x1 (pcAt (p+1))).setPC (pcAt 588)
    RungA.DetRun o RungA.image s 1 t 1 0 := by
  obtain ⟨room,op,addr⟩:=enc
  apply RungA.DetRun.step1 ((S4.Machine.fetched .opening p (by change p<1570;omega) s entry).trans (S4.Machine.stood op))
  change some ((s.setReg .x1 (s.pc+4)).setPC (s.pc+_))=_
  rw [entry,←S16.Machine.pc_succ,addr]

end CommitGolfCandidate.S16.Machine.Writer
