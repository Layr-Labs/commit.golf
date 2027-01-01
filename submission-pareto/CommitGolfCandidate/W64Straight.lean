import CommitGolfCandidate.W64Segments

namespace CommitGolfCandidate.W64.Straight
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.RV64 Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000

inductive Cmd
  | add (d a b : Reg)
  | sub (d a b : Reg)
  | band (d a b : Reg)
  | addi (d a : Reg) (k : BitVec 12)
  | lui (d : Reg) (k : BitVec 20)
  | slli (d a : Reg) (k : BitVec 6)
  | srli (d a : Reg) (k : BitVec 6)
  | save (r : Reg) (slot : Fin 32)
  | load (r : Reg) (slot : Fin 32)

def Cmd.instr : Cmd → Instr
  | .add d a b => .ADD d a b
  | .sub d a b => .SUB d a b
  | .band d a b => .AND d a b
  | .addi d a k => .ADDI d a k
  | .lui d k => .LUI d k
  | .slli d a k => .SLLI d a k
  | .srli d a k => .SRLI d a k
  | .save r j => .SD .x0 r (BitVec.ofNat 12 (8*j.val))
  | .load r j => .LD r .x0 (BitVec.ofNat 12 (8*j.val))

def step (s : MachineState) (c : Cmd) := execInstrBr s c.instr
def seq (s : MachineState) (cs : List Cmd) := cs.foldl step s
def ops (cs : List Cmd) := cs.map Cmd.instr

theorem lowAddr : ∀ i : Fin 32, signExtend12 (BitVec.ofNat 12 (8*i.val))=wordAddress i.val := by decide +kernel
theorem lowValid : ∀ i : Fin 32, accessValid (wordAddress i.val) 8=true := by decide +kernel

theorem legal (s : MachineState) (c : Cmd) : ordinaryStep s (.base c.instr)=some (step s c) := by
  cases c <;> first | rfl | (simp [step,Cmd.instr,ordinaryStep,memoryArgumentsValid,memAccess,
    show s.getReg .x0=0 from rfl,lowAddr,lowValid])

theorem pc (s : MachineState) (c : Cmd) : (step s c).pc=s.pc+4 := by cases c <;> rfl
theorem cost (c : Cmd) : instructionCycles (.base c.instr)=1 := by cases c <;> rfl

theorem run (im : Image) (s : MachineState) (cs : List Cmd) (cells : Listed im s.pc (ops cs)) :
    Runs im s (pure (seq s cs)) cs.length 0 := by
  induction cs generalizing s with
  | nil => simp [seq,Runs,Execution.charge]
  | cons c cs ih =>
    have h := listed_cons (show Listed im s.pc (c.instr :: ops cs) from cells)
    let t := step s c
    have tail := ih t ((pc s c) ▸ h.2)
    apply deterministic;intro fuel
    rw [List.length_cons,show cs.length+1+fuel=(cs.length+fuel)+1 by omega,
      execute_ordinary_step im _ s t _ true (h.1 s rfl) (legal s c),cost]
    have last := tail fuel
    simp only [pure_bind,Nat.mul_zero,Nat.add_zero] at last
    rw [last];simp only [bind_assoc,pure_bind];apply bind_congr;intro z;apply congrArg Pure.pure
    cases z;simp [seq,Execution.charge];omega

theorem seq_pc (s : MachineState) (cs : List Cmd) : (seq s cs).pc=s.pc+BitVec.ofNat 64 (4*cs.length) := by
  induction cs generalizing s with
  | nil => simp [seq]
  | cons c cs ih =>
    change (seq (step s c) cs).pc=_
    rw [ih,pc,List.length_cons,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]
    congr 1
    exact BitVec.add_comm ..

def dest : Cmd → Option Reg
  | .save .. => none
  | .add d .. | .sub d .. | .band d .. | .addi d .. | .lui d .. | .slli d .. | .srli d .. | .load d .. => some d

theorem keep (s : MachineState) (cs : List Cmd) (r : Reg) (h : ∀ c∈cs, dest c≠some r) :
    (seq s cs).getReg r=s.getReg r := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    change (seq (step s c) cs).getReg r=_
    rw [ih _ (fun c m => h c (by simp [m]))]
    have ne := h c (List.mem_cons_self ..)
    cases c <;> first
      | (apply MachineState.getReg_setReg_ne;intro eq;subst_vars;exact ne rfl)
      | (cases r <;> rfl)

theorem seq_append (s : MachineState) (a b : List Cmd) : seq s (a++b)=seq (seq s a) b := List.foldl_append

end CommitGolfCandidate.W64.Straight
