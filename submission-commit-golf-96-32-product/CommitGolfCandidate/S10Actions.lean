import CommitGolfCandidate.S10ALU
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine (W)
theorem addImm (s : MachineState) (d : Reg) (n k : Nat) (hk : k<2048) (d0 : d≠.x0) (val : s.getReg d=W n) :
    let t:=alu s d (W (n+k))
    Straight s [.ADDI d d (imm12 k)] t ∧ t.mem=s.mem ∧ t.getReg d=W (n+k) ∧
      ∀ r,r≠d → t.getReg r=s.getReg r := by
  have e:=smallAddr s d n k val hk
  refine ⟨Straight.one ?_ rfl,?_,aluGet _ _ _ d0,fun r ne=>aluKeep _ _ _ _ ne.symm⟩
  · change some (alu s d (s.getReg d+signExtend12 (imm12 k)))=_;rw [e]
  · cases d <;> rfl
end CommitGolfCandidate.S10
