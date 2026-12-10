import CommitGolfCandidate.F64Exec
import CommitGolfCandidate.F64Entry

namespace CommitGolfCandidate.F64.Straight
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64.C3P (cpc cpc_next)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 500000
attribute [local irreducible] execute readBuffer

def states (s : MachineState) (ops : List Instr) (j : Nat) := (ops.take j).foldl execInstrBr s
def price (ops : List Instr) := (ops.map fun i=>instructionCycles (.base i)).sum

private theorem succState (s : MachineState) (ops : List Instr) (i : Nat) (h : i<ops.length) :
    states s ops (i+1) = execInstrBr (states s ops i) ops[i] := by
  simp only [states,List.take_add_one,List.getElem?_eq_getElem h,Option.toList_some,List.foldl_append,
    List.foldl_cons,List.foldl_nil]

theorem linear (o : Oracle) (im : Image) (s : MachineState) (ops : List Instr)
    (site : ∀ i (h : i<ops.length),fetch im (states s ops i)=some (.base ops[i]))
    (valid : ∀ i (h : i<ops.length),
      ordinaryStep (states s ops i) (.base ops[i])=some (execInstrBr (states s ops i) ops[i])) :
    DetRun o im s ops.length (states s ops ops.length) (price ops) 0 := by
  have runPrefix : ∀ i (h : i≤ops.length), DetRun o im s i (states s ops i) (price (ops.take i)) 0 := by
    intro i
    induction i with
    | zero => intro _; exact DetRun.refl o im s
    | succ i ih =>
      intro hi
      have h : i<ops.length := by omega
      have last := DetRun.step (oracle:=o) (site i h) (valid i h)
      have joined:=(ih (by omega)).trans last
      rw [succState _ _ _ h]
      have amounts : price (ops.take (i+1))=price (ops.take i)+instructionCycles (.base ops[i]) := by
        rw [List.take_add_one, List.getElem?_eq_getElem h]
        simp only [price, Option.toList_some, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [amounts];exact joined
  simpa only [List.take_length] using runPrefix ops.length le_rfl

end CommitGolfCandidate.F64.Straight
