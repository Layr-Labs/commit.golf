import CommitGolfCandidate.S10Trace
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine (W Safe)
def alu (s : MachineState) (d : Reg) (v : Word) := (s.setReg d v).setPC (s.pc+4)
theorem aluGet (s : MachineState) (d : Reg) (v : Word) (nz : d≠.x0) : (alu s d v).getReg d=v :=
  MachineState.getReg_setPC.trans (MachineState.getReg_setReg_eq nz)
theorem aluKeep (s : MachineState) (d : Reg) (v : Word) (r : Reg) (ne : d≠r) :
    (alu s d v).getReg r=s.getReg r := MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ ne)
theorem shiftL (s : MachineState) (d r : Reg) (n : Nat) (h : n<64) :
    Straight s [.SLLI d r (imm6 n)] (alu s d (s.getReg r <<< n)) := by
  apply Straight.one _ rfl
  change some (alu s d (s.getReg r <<< (imm6 n).toNat))=_
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
theorem shiftR (s : MachineState) (d r : Reg) (n : Nat) (h : n<64) :
    Straight s [.SRLI d r (imm6 n)] (alu s d (s.getReg r >>> n)) := by
  apply Straight.one _ rfl
  change some (alu s d (s.getReg r >>> (imm6 n).toNat))=_
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

end CommitGolfCandidate.S10
