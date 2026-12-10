import CommitGolfCandidate.F64Exec
import CommitGolfCandidate.C3PCommitPass1

set_option Elab.async false
namespace CommitGolfCandidate.F64.Entry
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64.C3P (cpc cpc_next)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
attribute [local irreducible] execute

def runOpsC (s : MachineState) (ops : List Instr) : MachineState := ops.foldl execInstrBr s

theorem run_ops_c_append (s : MachineState) (a b : List Instr) : runOpsC s (a ++ b) = runOpsC (runOpsC s a) b := by
  simp [runOpsC, List.foldl_append]

theorem alu_run_c (im : Image) (s : MachineState) (start : Nat) (ops : List Instr) (fuel : Nat)
    (pc : s.pc = cpc start)
    (code : ∀ j (h : j < ops.length) (u : MachineState), u.pc = cpc (start + j) →
      fetch im u = some (.base ops[j]))
    (plain : ∀ j (h : j + 1 < ops.length) (t : MachineState), (execInstrBr t ops[j]).pc = t.pc + 4)
    (alu : ∀ j (h : j < ops.length) (t : MachineState), ordinaryStep t (.base ops[j]) = some (execInstrBr t ops[j]))
    (unit : ∀ j (h : j < ops.length), instructionCycles (.base ops[j]) = 1) :
    execute im (ops.length + fuel) s true =
      (do let r ← execute im fuel (runOpsC s ops) true; return r.charge ops.length 0) := by
  have pcs : ∀ j, j < ops.length → (runOpsC s (ops.take j)).pc = cpc (start + j) := by
    intro j
    induction j with
    | zero => intro _; simpa [runOpsC] using pc
    | succ j ih =>
      intro h
      rw [List.take_succ, List.getElem?_eq_getElem (by omega), Option.toList_some, run_ops_c_append]
      change (execInstrBr (runOpsC s (ops.take j)) ops[j]).pc = _
      rw [plain j h, ih (by omega), cpc_next, Nat.add_assoc]
  have final : runOpsC s ops = runOpsC s (ops.take ops.length) := by rw [List.take_length]
  rw [final]
  apply CommitGolfCandidate.execute_unit_steps (states := fun j => runOpsC s (ops.take j))
  intro j h
  refine ⟨.base ops[j], code j h _ (pcs j h), ?_, unit j h⟩
  rw [List.take_succ, List.getElem?_eq_getElem h, Option.toList_some, run_ops_c_append]
  exact alu j h _


def ops : List Instr :=
  [.ADDI .x8 .x11 0,.ADDI .x9 .x12 0,
   .LUI .x20 288,.ADDI .x20 .x20 1,.SLLI .x20 .x20 12,
   .LUI .x21 488,.ADDI .x21 .x21 1,.SLLI .x21 .x21 12,
   .LUI .x22 257,.ADDI .x22 .x22 2049,.SLLI .x22 .x22 12,.ADDI .x22 .x22 32,
   .LUI .x28 3,.ADDI .x28 .x28 512,.LUI .x29 1,.ADDI .x29 .x29 3200,
   .LUI .x27 4,.ADDI .x27 .x27 4095,.LUI .x17 512]

def Source (im : Image) (start : Nat) : Prop :=
  ∀ j (hj : j<ops.length) (u : MachineState), u.pc=cpc (start+j) → fetch im u=some (.base ops[j])

theorem executeHeader (im : Image) (start : Nat) (s : MachineState) (pc : s.pc=cpc start)
    (code : Source im start) (fuel : Nat) :
    execute im (19+fuel) s true =
      (do let e ← execute im fuel (runOpsC s ops) true
          return e.charge 19 0) := by
  apply alu_run_c im s start ops fuel pc code
  · intro j hj t;change j+1<19 at hj;have h : j<18 := by omega
    interval_cases j <;> rfl
  · intro j hj t;change j<19 at hj;interval_cases j <;> rfl
  · intro j hj;change j<19 at hj;interval_cases j <;> rfl

theorem headerMemory (s : MachineState) : (runOpsC s ops).mem=s.mem := rfl

theorem headerRegs (s : MachineState) (a : s.getReg .x11=4294971392) (b : s.getReg .x12=4294971424) :
    let t:=runOpsC s ops
    t.getReg .x8=4294971392 ∧ t.getReg .x9=4294971424 ∧
    t.getReg .x20=4831842304 ∧ t.getReg .x21=8187285504 ∧ t.getReg .x22=4303360032 ∧
    t.getReg .x27=16383 ∧ t.getReg .x17=2097152 ∧ t.getReg .x10=s.getReg .x10 := by
  simp only [runOpsC,ops,List.foldl,execInstrBr,TwoPermutationPrototype.Opening.getReg_setReg,
    MachineState.getReg_setPC,reduceCtorEq,false_and,true_and,ne_eq,not_false_eq_true,
    ite_true,ite_false,and_self,a,b]
  decide

end CommitGolfCandidate.F64.Entry
