import CommitGolfCandidate.W64GroupPointers
import CommitGolfCandidate.W64RootMask
import CommitGolfCandidate.W64Cells

namespace CommitGolfCandidate.W64.Seg
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
attribute [local irreducible] execute ArtifactEncoding.decode readBuffer writeBits

abbrev Trace := OracleComp World MachineState

/-- A machine interval with only ordinary one-cycle instructions and eight-cycle public calls. -/
def Runs (im : Image) (s : MachineState) (tr : Trace) (steps calls : Nat) : Prop :=
  ∀ fuel, execute im (steps+fuel) s true = (do
    let t ← tr
    let z ← execute im fuel t true
    return z.charge (steps+7*calls) calls)

theorem compose {im s tr steps calls} {next : MachineState → Trace} {n q : Nat}
    (a : Runs im s tr steps calls) (b : ∀ t ∈ support tr, Runs im t (next t) n q) :
    Runs im s (tr >>= next) (steps+n) (calls+q) := by
  intro fuel
  rw [Nat.add_assoc,a]
  simp only [bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro t ht
  rw [b t ht fuel]
  simp only [bind_assoc,pure_bind]
  apply bind_congr;intro u;apply bind_congr;intro e;apply congrArg pure
  cases e;simp [Execution.charge,Nat.mul_add] <;> omega

theorem deterministic {im s t steps} (p : ∀ fuel, execute im (steps+fuel) s true =
    (do let z ← execute im fuel t true; return z.charge steps 0)) :
    Runs im s (pure t) steps 0 := by simpa [Runs] using p

def Listed (im : Image) (pc : Word) (ops : List Instr) :=
  ∀ j (h : j<ops.length) (s : MachineState), s.pc=pc+BitVec.ofNat 64 (4*j) →
    fetch im s=some (.base ops[j])

theorem listed_cons {im pc op ops} (h : Listed im pc (op::ops)) :
    (∀ s : MachineState, s.pc=pc → fetch im s=some (.base op)) ∧ Listed im (pc+4) ops := by
  constructor
  · intro s p;exact h 0 (by simp) s (by simpa using p)
  · intro j hj s p
    apply h (j+1) (by simp;omega)
    rw [p,Nat.mul_add,BitVec.ofNat_add]
    rw [BitVec.add_assoc]
    congr 1
    exact BitVec.add_comm ..

theorem listed_append {im pc xs ys} (h : Listed im pc (xs++ys)) :
    Listed im pc xs ∧ Listed im (pc+BitVec.ofNat 64 (4*xs.length)) ys := by
  constructor
  · intro j hj s p
    have all : j<(xs++ys).length := by simp;omega
    exact (h j all s p).trans (congrArg (fun i => some (Instruction.base i))
      (List.getElem_append_left (as:=xs) (bs:=ys) (h':=all) hj))
  · intro j hj s p
    have f := h (xs.length+j) (by simp;omega) s (by
      rw [p,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc])
    simpa only [List.getElem_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left] using f

theorem move {im pc} (s : MachineState) (p : s.pc=pc) (m : Pointers.Move) (rd : Reg)
    (f : ∀ t : MachineState, t.pc=pc → fetch im t=some (.base (m.instr rd))) :
    Runs im s (pure (execInstrBr s (m.instr rd))) 1 0 := by
  apply deterministic;intro fuel;rw [Nat.add_comm 1 fuel]
  have step : ordinaryStep s (.base (m.instr rd)) = some (execInstrBr s (m.instr rd)) := by
    cases m with
    | imm => rfl
    | regs _ _ sub => cases sub <;> rfl
    | logic _ sub => cases sub <;> rfl
  have cost : instructionCycles (.base (m.instr rd))=1 := by
    cases m with
    | imm => rfl
    | regs _ _ sub => cases sub <;> rfl
    | logic _ sub => cases sub <;> rfl
  rw [execute_ordinary_step im _ s _ fuel true (f s p) step,cost]

theorem move_pc (s : MachineState) (m : Pointers.Move) (rd : Reg) :
    (execInstrBr s (m.instr rd)).pc=s.pc+4 := by
  cases m with | imm => rfl | regs _ _ sub => cases sub <;> rfl | logic _ up => cases up <;> rfl

theorem move_mem (s : MachineState) (m : Pointers.Move) (rd : Reg) :
    (execInstrBr s (m.instr rd)).mem=s.mem := by
  cases m with
  | imm => cases rd <;> rfl
  | regs _ _ sub => cases sub <;> cases rd <;> rfl
  | logic _ sub => cases sub <;> cases rd <;> rfl

theorem move_keep (s : MachineState) (m : Pointers.Move) (rd r : Reg) (keep : rd≠r) :
    (execInstrBr s (m.instr rd)).getReg r=s.getReg r := by
  cases m with
  | imm => exact MachineState.getReg_setReg_ne _ _ _ _ keep
  | regs _ _ sub => cases sub <;> exact MachineState.getReg_setReg_ne _ _ _ _ keep
  | logic _ sub => cases sub <;> exact MachineState.getReg_setReg_ne _ _ _ _ keep

end CommitGolfCandidate.W64.Seg
