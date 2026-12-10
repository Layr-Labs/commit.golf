import CommitGolfCandidate.F64Relocate
import CommitGolfCandidate.C3PCommitBlock

set_option Elab.async false
namespace CommitGolfCandidate.F64.Relocate
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option maxHeartbeats 500000
attribute [local irreducible] execute readBuffer writeBits

def cutoff (cy q : Nat) (s : MachineState) : Execution := ⟨.unfinished,s,cy,q⟩

/-- A donor proof ending at a known instruction boundary supplies the actual
machine continuation for the relocated image, including the independent coins. -/
theorem transferPass (old new_ : Image) (d : Word) (s : MachineState) (ops : List Plain)
    (src : Listed old s.pc ops) (dst : Listed new_ (s.pc+d) ops)
    (trace : OracleComp World MachineState) (cy q fuel : Nat)
    (body : execute old ops.length s true = cutoff cy q <$> trace) :
    execute new_ (ops.length+fuel) (shift d s) true =
      (do let u ← trace
          let e ← execute new_ fuel (shift d u) true
          pure (e.charge cy q)) := by
  rw [execute_add,prefixRun old new_ d true ops s src dst,body,Functor.map_map,bind_map_left]
  apply bind_congr
  intro u
  rfl

end CommitGolfCandidate.F64.Relocate
