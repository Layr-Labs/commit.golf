import CommitGolfCandidate.RungAPointers
namespace CommitGolfCandidate.S16
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
set_option Elab.async false
attribute [local irreducible] R4.submission DetRun execute
/-- A far BNE expands into BEQ +8 and a JAL. Taken falls through the BEQ. -/
theorem farBranch (o : Oracle) (s : MachineState) (pc next : Nat) (a b : Reg) (target : BitVec 21)
    (p : s.pc=pcAt pc) (br : Site pc (.BEQ a b 8)) (jmp : Site (pc+1) (.JAL .x0 target))
    (offset : pcAt (pc+1)+signExtend21 target=pcAt next) (back : Bool)
    (decision : (s.getReg a≠s.getReg b) ↔ back=true) :
    let k:=if back then 2 else 1
    ∃ u,MRun o s k u k 0 ∧ u.pc=pcAt (if back then next else pc+2) ∧ u.mem=s.mem ∧ ∀ q,u.getReg q=s.getReg q := by
  let v:=execInstrBr s (.BEQ a b 8)
  have test : MRun o s 1 v 1 0:=DetRun.step1 (br s p) rfl
  have regs (q : Reg) : v.getReg q=s.getReg q:=by dsimp [v,execInstrBr];split <;> rfl
  have mem : v.mem=s.mem:=by dsimp [v,execInstrBr];split <;> rfl
  cases back with
  | false=>
    have eq : s.getReg a=s.getReg b:=by by_contra ne;exact Bool.false_ne_true (decision.mp ne)
    have ip : v.pc=pcAt (pc+2):=by
      dsimp only [v,execInstrBr];simp only [beq_iff_eq,if_pos eq];rw [p]
      change BitVec.ofNat 64 _+BitVec.ofNat 64 8=BitVec.ofNat 64 _
      rw [←BitVec.ofNat_add];apply congrArg Z;omega
    exact ⟨v,test,ip,mem,regs⟩
  | true=>
    have ne:=decision.mpr rfl
    have ip : v.pc=pcAt (pc+1):=by dsimp only [v,execInstrBr];simp only [beq_iff_eq,if_neg ne];exact pc_step_idx _ _ p
    let w:=v.setPC (pcAt next)
    have go : MRun o v 1 w 1 0 := by
      apply DetRun.step1 (jmp v ip)
      change some (v.setPC (v.pc+_))=some w
      rw [ip,offset]
    exact ⟨w,test.trans go,rfl,mem,regs⟩
end CommitGolfCandidate.S16
