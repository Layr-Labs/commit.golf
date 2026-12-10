import CommitGolf.Riscv

namespace CommitGolfCandidate.F64.BFirstPairs
open RiscvZkvm.Rv64
set_option Elab.async false
set_option autoImplicit false

def chunkState {α : Type} (step : Nat → α → α) (initial : α) : Nat → α
  | 0 => initial
  | n+1 => step n (chunkState step initial n)

def endTiles (op : Nat → MachineState → MachineState) (base : Nat)
    (oldPC finalPC : Word) (initial : MachineState) : MachineState :=
  (chunkState (fun k st => (op (base+k) st).setPC oldPC) initial 4).setPC finalPC

theorem endTiles_four (op : Nat → MachineState → MachineState) (base : Nat)
    (oldPC finalPC : Word) (initial : MachineState) :
    endTiles op base oldPC finalPC initial =
      let a := op base initial
      let b := op (base+1) (a.setPC oldPC)
      let c := op (base+2) (b.setPC oldPC)
      let d := op (base+3) (c.setPC oldPC)
      d.setPC finalPC := by
  simp only [endTiles, chunkState, Nat.add_zero] <;> rfl

end CommitGolfCandidate.F64.BFirstPairs
