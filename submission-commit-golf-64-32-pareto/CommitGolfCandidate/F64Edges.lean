import CommitGolfCandidate.F64Locality

set_option Elab.async false
namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 2000000

def admissibleEdge (P : Word → Bool) (pc : Word) : Instr → Bool
  | .BEQ _ _ v | .BNE _ _ v | .BLT _ _ v | .BGE _ _ v | .BLTU _ _ v | .BGEU _ _ v =>
    P (pc+4) && P (pc+signExtend13 v)
  | .JAL _ v => P (pc+signExtend21 v)
  | .JALR .. => false
  | _ => P (pc+4)

theorem edge_exec {P : Word → Bool} {s : MachineState} {op : Instr}
    (edge : admissibleEdge P s.pc op=true) : P (execInstrBr s op).pc=true := by
  cases op <;> simp only [admissibleEdge,Bool.and_eq_true_iff] at edge <;>
    first | exact edge | contradiction | (simp only [execInstrBr];split <;> first | exact edge.1 | exact edge.2)

theorem edge_ordinary {P : Word → Bool} {s t : MachineState} {op : Instr}
    (edge : admissibleEdge P s.pc op=true) (step : ordinaryStep s (.base op)=some t) : P t.pc=true := by
  suffices eq : t=execInstrBr s op by rw [eq];exact edge_exec edge
  cases op <;> simp only [ordinaryStep] at step <;> first
    | contradiction
    | (split at step <;> simp_all)

end CommitGolfCandidate.F64
