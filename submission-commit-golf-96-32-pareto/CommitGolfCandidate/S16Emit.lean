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
def emitCost (batch : Bool) (n : Nat) := if batch then 2*n+3 else 2*n+1
def inReg (batch : Bool) : Reg := if batch then .x10 else .x6
def emitSites (batch : Bool) (p n : Nat) : Prop :=
  p+emitSize batch n≤1570 ∧ (if batch then
    Machine.Writer.Calls p n ∧ PairSites (Machine.Writer.stub n) n .x10 ∧
    S4.Machine.stands .opening (Machine.Writer.stub n+2*n) (.ADDI .x19 .x19 (imm12 (8*n)))=true ∧
    S4.Machine.stands .opening (Machine.Writer.stub n+2*n+1) (.JALR .x0 .x1 4)=true ∧
    Machine.Writer.stub n+2*n+1<1570
  else PairSites p n ∧ S4.Machine.stands .opening (p+2*n) (.ADDI .x19 .x19 (imm12 (8*n)))=true)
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
    obtain ⟨u,copy,up,move,keep⟩:=inlineWords .x6 (by decide) o s p a d n small pairs pc src dst al sa sd sep
    let t:=alu u .x19 (W (d+8*n))
    obtain ⟨go,ip⟩:=addI o u _ .x19 .x19 _ _ (by omega) up inc (R4b.smallAddr _ _ _ _ ((keep _ (by decide)).trans dst) (by omega))
    refine ⟨t,copy.trans go,⟨ip.trans (congrArg pcAt (by unfold emitSize;simp;omega)),aluGet _ _ _ (by decide),
      by simp,by simp,move.congr rfl rfl,?_⟩⟩
    intro q good
    have h19:q≠.x19:=by intro e;subst q;exact good.1 (by decide)
    have h28:q≠.x28:=by intro e;subst q;exact good.1 (by decide)
    exact (aluKeep _ _ _ _ h19.symm).trans (keep q h28)
  | true=>
    obtain ⟨space, callSite, pairs, bumpSite, retSite, room⟩ := enc
    change p+2≤1570 at space
    let start := Machine.Writer.stub n
    let w := (s.setReg .x1 (pcAt (p+1))).setPC (pcAt start)
    have jump := Machine.Writer.call o s p n callSite pc
    have same (r : Reg) (other : r ≠ .x1) : w.getReg r = s.getReg r :=
      MachineState.getReg_setReg_ne _ _ _ _ other.symm
    obtain ⟨u,copy,up,move,keep⟩ := inlineWords .x10 (by decide) o w start a d n small pairs rfl
      ((same _ (by decide)).trans src) ((same _ (by decide)).trans dst) al sa sd sep
    let v := alu u .x19 (W (d+8*n))
    have oldDst := (keep .x19 (by decide)).trans ((same _ (by decide)).trans dst)
    obtain ⟨bump,vp⟩ := addI o u _ .x19 .x19 (8*n) _ (by dsimp [start]; omega) up bumpSite
      (R4b.smallAddr _ _ _ _ oldDst (by omega))
    have stayed (r : Reg) (h19 : r ≠ .x19) (h28 : r ≠ .x28) : v.getReg r = w.getReg r :=
      (aluKeep _ _ _ _ h19.symm).trans (keep r h28)
    have link : w.getReg .x1 = pcAt (p+1) := by
      change (s.setReg .x1 (pcAt (p+1))).getReg .x1 = pcAt (p+1)
      exact MachineState.getReg_setReg_eq (s := s) (by decide : Reg.x1 ≠ .x0)
    have ret := Machine.Writer.returnToCaller o v (start+2*n+1) p room (by omega) vp retSite
      ((stayed _ (by decide) (by decide)).trans link)
    have run := ((jump.trans copy).trans bump).trans ret
    have cost : 1+2*n+1+1=emitCost true n := by simp [emitCost]; omega
    have output : (v.setPC (pcAt (p+2))).getReg .x19 = W (d+8*n) := by
      change (alu u .x19 (W (d+8*n))).getReg .x19 = W (d+8*n)
      exact aluGet u .x19 (W (d+8*n)) (by decide)
    refine ⟨v.setPC (pcAt (p+2)), (congrArg (fun k => RungA.DetRun o RungA.image s k _ k 0) cost).mp run,
      ⟨rfl, output, ?_, ?_, move.congr rfl rfl, ?_⟩⟩
    · intro _
      exact (stayed _ (by decide) (by decide)).trans ((same _ (by decide)).trans (buf rfl).1)
    · intro _
      exact (stayed _ (by decide) (by decide)).trans ((same _ (by decide)).trans (buf rfl).2.1)
    · intro r hr
      have h19 : r≠.x19 := by intro e; subst r; exact hr.1 (by decide)
      have h28 : r≠.x28 := by intro e; subst r; exact hr.1 (by decide)
      exact (stayed r h19 h28).trans (same r hr.2)
end CommitGolfCandidate.S16.Open
