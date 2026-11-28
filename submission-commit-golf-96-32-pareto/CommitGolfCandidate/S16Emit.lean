import CommitGolfCandidate.S16Inline
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W Safe Moved)
open Late (pcAt)
open R4b (alu aluGet aluKeep imm12)
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] readBuffer RungA.DetRun
def emitSize (batch : Bool) (n : Nat) := if batch then 2 else 2*n+1
def emitCost (batch : Bool) (n : Nat) := if batch then 16*n+4 else 2*n+1
def inReg (batch : Bool) : Reg := if batch then .x10 else .x6
def emitSites (batch : Bool) (p n : Nat) : Prop :=
  p+emitSize batch n≤1570 ∧ (if batch then S4.Machine.stands .opening p (.ADDI .x11 .x0 (imm12 (64*n)))=true ∧
    Machine.Writer.Calls (p+1) else PairSites p n ∧ S4.Machine.stands .opening (p+2*n) (.ADDI .x19 .x19 (imm12 (8*n)))=true)
instance (b : Bool) (p n : Nat) : Decidable (emitSites b p n) := by unfold emitSites;cases b <;> exact inferInstanceAs (Decidable (_ ∧ _))
def saved (r : Reg) := Machine.Writer.stable r ∧ r≠.x1
structure Emitted (batch : Bool) (s t : MachineState) (p a d n : Nat) : Prop where
  pc : t.pc=pcAt (p+emitSize batch n)
  dst : t.getReg .x19=W (d+8*n)
  held : batch=true → t.getReg .x23=0
  count : batch=true → t.getReg .x24=0
  moved : Moved s t a d (8*n)
  stable : ∀ r,saved r → t.getReg r=s.getReg r

theorem addI (o : Oracle) (s : MachineState) (p : Nat) (d r : Reg) (k : Nat) (v : Word)
    (small:p<1570) (entry:s.pc=pcAt p) (enc:S4.Machine.stands .opening p (.ADDI d r (imm12 k))=true)
    (eq:s.getReg r+signExtend12 (imm12 k)=v) :
    RungA.DetRun o RungA.image s 1 (alu s d v) 1 0 ∧ (alu s d v).pc=pcAt (p+1) := by
  refine ⟨?_,(congrArg (·+4) entry).trans (Late.pc_succ _).symm⟩
  apply RungA.DetRun.step1 ((S4.Machine.fetched .opening p small s entry).trans (S4.Machine.stood enc))
  change some (alu s d (s.getReg r+_))=some _;rw [eq]

theorem emit (o : Oracle) (b : Bool) (p n a d : Nat) (s : MachineState) (pc:s.pc=pcAt p)
    (enc:emitSites b p n) (small:n≤4)
    (src:s.getReg (inReg b)=W a) (dst:s.getReg .x19=W d) (buf:b=true → s.getReg .x23=0 ∧ s.getReg .x24=0 ∧ s.getReg .x27=64)
    (al:a%8=0 ∧ d%8=0) (sa:a+8*n≤MEMORY_BYTES) (sd:d+8*n≤MEMORY_BYTES) (sep:a+8*n≤d) :
    ∃ t,RungA.DetRun o RungA.image s (emitCost b n) t (emitCost b n) 0 ∧ Emitted b s t p a d n := by
  cases b with
  | false=>
    obtain ⟨space,pairs,inc⟩:=enc
    change p+(2*n+1)≤1570 at space
    obtain ⟨u,copy,up,move,keep⟩:=inlineWords o s p a d n small pairs pc src dst al sa sd sep
    let t:=alu u .x19 (W (d+8*n))
    obtain ⟨go,ip⟩:=addI o u _ .x19 .x19 _ _ (by omega) up inc (R4b.smallAddr _ _ _ _ ((keep _ (by decide)).trans dst) (by omega))
    refine ⟨t,copy.trans go,⟨ip.trans (congrArg pcAt (by unfold emitSize;simp;omega)),aluGet _ _ _ (by decide),
      by simp,by simp,move.congr rfl rfl,?_⟩⟩
    intro q good
    have h19:q≠.x19:=by intro e;subst q;exact good.1 (by decide)
    have h28:q≠.x28:=by intro e;subst q;exact good.1 (by decide)
    exact (aluKeep _ _ _ _ h19.symm).trans (keep q h28)
  | true=>
    obtain ⟨space,load,call⟩:=enc
    change p+2≤1570 at space
    let u:=alu s .x11 (W (64*n))
    obtain ⟨go,up⟩:=addI o s p .x11 .x0 (64*n) (W (64*n)) (by omega) pc load
      (by change 0+signExtend12 (imm12 (64*n))=W (64*n);exact (BitVec.zero_add _).trans (R4b.sextSmall ⟨64*n,by omega⟩))
    let w:=(u.setReg .x1 (Machine.pcAt (p+2))).setPC (Machine.pcAt 588)
    have jump:=Machine.Writer.call o u (p+1) call up
    have same (q : Reg) (one:q≠.x1) (eleven:q≠.x11) : w.getReg q=s.getReg q :=
      (MachineState.getReg_setReg_ne _ _ _ _ one.symm).trans (aluKeep _ _ _ _ eleven.symm)
    have args : Machine.Writer.Buffer w a d n :=
      ⟨rfl,(same _ (by decide) (by decide)).trans src,
        (MachineState.getReg_setReg_ne u .x1 .x11 (Machine.pcAt (p+2)) (by decide)).trans (aluGet s .x11 (W (64*n)) (by decide)),
        (same _ (by decide) (by decide)).trans dst,(same _ (by decide) (by decide)).trans (buf rfl).1,
        (same _ (by decide) (by decide)).trans (buf rfl).2.1,(same _ (by decide) (by decide)).trans (buf rfl).2.2⟩
    obtain ⟨t,code,out⟩:=Machine.Writer.field o w a d n ⟨p+2,by omega⟩ small args (by change (u.setReg .x1 (Machine.pcAt (p+2))).getReg .x1=_;exact MachineState.getReg_setReg_eq (by decide : Reg.x1≠.x0)) al sa sd sep
    have cost : 1+1+(16*n+2)=emitCost true n:=by unfold emitCost;simp;omega
    have both:=(go.trans jump).trans code
    refine ⟨t,(congrArg (fun k=>RungA.DetRun o RungA.image s k t k 0) cost).mp both,
      ⟨out.control,out.next,fun _=>out.held,fun _=>out.bits,out.memory.congr rfl rfl,?_⟩⟩
    intro q good;exact (out.keeps q good.1).trans (same q good.2 (by intro e;subst q;exact good.1 (by decide)))
end CommitGolfCandidate.S16.Open
