import CommitGolfCandidate.S16VMFrame
import CommitGolfCandidate.RungAArithmetic
namespace CommitGolfCandidate.S16.Machine.Writer
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

def stable (r : Reg) := r∉([.x0,.x10,.x11,.x19,.x23,.x24,.x28,.x29,.x30,.x31] : List Reg)
def stub (n : Nat) := if n = 3 then 588 else 596
def callOffset (p n : Nat) := BitVec.ofInt 21 (4 * ((stub n : Int) - p))
def Calls (p n : Nat) : Prop :=
  p < 1570 ∧ S4.Machine.stands .opening p (.JAL .x1 (callOffset p n)) = true ∧
  pcAt p + signExtend21 (callOffset p n) = pcAt (stub n)
instance (p n : Nat) : Decidable (Calls p n) := inferInstanceAs (Decidable (_ ∧ _))

theorem call (o : Oracle) (s : MachineState) (p n : Nat) (enc : Calls p n) (entry : s.pc = pcAt p) :
    let t := (s.setReg .x1 (pcAt (p+1))).setPC (pcAt (stub n))
    RungA.DetRun o RungA.image s 1 t 1 0 := by
  obtain ⟨room, op, addr⟩ := enc
  apply RungA.DetRun.step1 ((S4.Machine.fetched .opening p room s entry).trans (S4.Machine.stood op))
  change some ((s.setReg .x1 (s.pc+4)).setPC (s.pc+_)) = _
  rw [entry, ←S16.Machine.pc_succ, addr]

private theorem returnAddress (p : Fin 1570) :
    ((pcAt (p.val+1) + 4) &&& ~~~1#64) = pcAt (p.val+2) := by
  revert p
  decide +kernel

theorem returnToCaller (o : Oracle) (s : MachineState) (atPC p : Nat)
    (room : atPC < 1570) (callerRoom : p < 1570) (entry : s.pc = pcAt atPC)
    (op : S4.Machine.stands .opening atPC (.JALR .x0 .x1 4) = true)
    (link : s.getReg .x1 = pcAt (p+1)) :
    RungA.DetRun o RungA.image s 1 (s.setPC (pcAt (p+2))) 1 0 := by
  apply RungA.DetRun.step1 ((S4.Machine.fetched .opening atPC room s entry).trans (S4.Machine.stood op))
  change some (s.setPC ((s.getReg .x1 + 4) &&& ~~~1#64)) = _
  rw [link, returnAddress ⟨p,callerRoom⟩]

end CommitGolfCandidate.S16.Machine.Writer
