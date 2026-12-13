import CommitGolfCandidate.W64NodeOp

namespace CommitGolfCandidate.W64.Node
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Slots Pointers Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
attribute [local irreducible] execute readBuffer writeBits

def narrow (t : MachineState) :=
  execInstrBr (execInstrBr (execInstrBr t (.LHU .x10 .x12 28)) (.AND .x10 .x10 .x1)) (.SW .x12 .x10 28)

def finish (op : Op) (s : MachineState) (dst : Nat) (y : BitVec 256) : MachineState :=
  match op with
  | .pair .. => Hash.maskedState s dst y
  | .parent 1 .. => narrow (writeBits s (wordAddress dst) y)
  | .parent .. => Hash.maskedState s dst y

def project (op : Op) (y : BitVec 256) := match op with
  | .pair .. => projectReply y
  | .parent 1 .. => pad238 y
  | .parent .. => projectReply y

theorem finish_mem (op : Op) (s : MachineState) (node : Nat) (y : BitVec 256)
    (target : s.getReg .x12=wordAddress (treeWord node)) (mask : s.getReg .x1=16383) (bound : node<2^24) :
    (finish op s (treeWord node) y).mem=(parentWritten s node (project op y)).mem := by
  cases op with
  | pair => exact Hash.masked_memory _ _ _ target (by unfold treeWord;omega)
  | parent n r d =>
    cases n with
    | zero => exact Hash.masked_memory _ _ _ target (by unfold treeWord;omega)
    | succ n =>
      cases n with
      | zero => exact Hash.root_mask_memory s node y target mask bound
      | succ => exact Hash.masked_memory _ _ _ target (by unfold treeWord;omega)

theorem finish_pc (op : Op) (s : MachineState) (d : Nat) (y : BitVec 256) :
    (finish op s d y).pc=s.pc+BitVec.ofNat 64 (4*(hashOps op).length) := by
  have w := written_pc s (wordAddress d) y
  cases op with
  | pair => change (writeBits s _ y).pc+4=_;rw [w,BitVec.add_assoc];rfl
  | parent n r k =>
    cases n with
    | zero => change (writeBits s _ y).pc+4=_;rw [w,BitVec.add_assoc];rfl
    | succ n =>
      cases n with
      | zero => change (writeBits s _ y).pc+4+4+4=_;rw [w];simp only [BitVec.add_assoc];rfl
      | succ => change (writeBits s _ y).pc+4=_;rw [w,BitVec.add_assoc];rfl

private theorem narrow_keep (t : MachineState) (r : Reg) (keep : Reg.x10≠r) :
    (narrow t).getReg r=t.getReg r := by
  unfold narrow
  rw [show ∀ u : MachineState, (execInstrBr u (.SW .x12 .x10 28)).getReg r=u.getReg r by intro u;cases r <;> rfl]
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ keep]

private theorem short_keep (s : MachineState) (d : Nat) (y : BitVec 256) (r : Reg) :
    (Hash.maskedState s d y).getReg r=s.getReg r := by
  have k : ∀ t : MachineState, (execInstrBr t (.SH .x12 .x0 30)).getReg r=t.getReg r := by intro t;cases r <;> rfl
  rw [Hash.maskedState,k,writeBits_register]

theorem finish_keep (op : Op) (s : MachineState) (d : Nat) (y : BitVec 256) (r : Reg)
    (keep : node op=1 → Reg.x10≠r) : (finish op s d y).getReg r=s.getReg r := by
  cases op with
  | pair => exact short_keep ..
  | parent n a b =>
    cases n with
    | zero => exact short_keep ..
    | succ n =>
      cases n with
      | zero => exact (narrow_keep _ r (keep rfl)).trans (writeBits_register ..)
      | succ => exact short_keep ..

private theorem narrow_rest (im : Image) (s : MachineState) (node : Nat) (fuel : Nat)
    (target : s.getReg .x12=wordAddress (treeWord node)) (bound : node<2^24)
    (code : Listed im s.pc [.LHU .x10 .x12 28,.AND .x10 .x10 .x1,.SW .x12 .x10 28]) :
    execute im (3+fuel) s true = (do let z ← execute im fuel (narrow s) true;return z.charge 3 0) := by
  let u := execInstrBr s (.LHU .x10 .x12 28)
  let v := execInstrBr u (.AND .x10 .x10 .x1)
  have va : v.getReg .x12=s.getReg .x12 := by
    simp [v,u,execInstrBr,Opening.getReg_setReg]
  have ea := node_address s node 28 28 rfl target
  have eb := node_address v node 28 28 rfl (va.trans target)
  have load : ordinaryStep s (.base (.LHU .x10 .x12 28))=some u := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,ea,node_valid node 28 2 bound (by decide) (by decide) (by decide),ite_true];rfl
  have store : ordinaryStep v (.base (.SW .x12 .x10 28))=some (narrow s) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,eb,node_valid node 28 4 bound (by decide) (by decide) (by decide),ite_true];rfl
  have ca := code 0 (by simp [hashOps]) s (by simp)
  have cb := code 1 (by decide) u rfl
  have cc := code 2 (by decide) v (by change s.pc+4+4=_;rw [BitVec.add_assoc];rfl)
  rw [show 3+fuel=((fuel+1)+1)+1 by omega,execute_ordinary_step im _ s u _ true ca load,
    execute_ordinary_step im _ u v _ true cb (show ordinaryStep _ _=some v from rfl),
    execute_ordinary_step im _ v _ fuel true cc store]
  simp [instructionCycles,Execution.charge,←Nat.add_assoc]

def hashTrace (op : Op) (s : MachineState) (src dst : Nat) : Trace := do
  let y ← World.query (.inr (.inl (readBuffer s (8*src) 64)))
  return finish op s dst y

theorem hash_run (im : Image) (op : Op) (s : MachineState) (src n : Nat) (r : Hash.Inputs s src (treeWord n))
    (bound : n<2^24) (code : Listed im s.pc (hashOps op)) :
    Runs im s (hashTrace op s src (treeWord n)) (hashOps op).length 1 := by
  intro fuel
  simp only [hashTrace,bind_assoc,pure_bind]
  have call : fetch im s=some (.base .ECALL) := by
    cases op with
    | pair => exact code 0 (by simp [hashOps]) _ (by simp)
    | parent i a b =>
      cases i with
      | zero => exact code 0 (by simp [hashOps]) _ (by simp)
      | succ i => cases i <;> exact code 0 (by simp [hashOps]) _ (by simp)
  cases op with
  | pair =>
    have short : ∀ y : BitVec 256, fetch im (writeBits s (wordAddress (treeWord n)) y)=some (.base (.SH .x12 .x0 30)) := by
      intro y;exact code 1 (by simp [hashOps]) _ (written_pc ..)
    change execute im (2+fuel) s true=_
    rw [Nat.add_comm];exact Hash.short im s src _ fuel r call short
  | parent i a b =>
    have short (eqn : hashOps (.parent i a b)=[.ECALL,.SH .x12 .x0 30]) :
        ∀ y : BitVec 256, fetch im (writeBits s (wordAddress (treeWord n)) y)=some (.base (.SH .x12 .x0 30)) := by
      rw [eqn] at code
      intro y;exact code 1 (by decide) _ (written_pc ..)
    cases i with
    | zero =>
      change execute im (2+fuel) s true=_
      rw [Nat.add_comm];exact Hash.short im s src _ fuel r call (short rfl)
    | succ i =>
      cases i with
      | succ =>
        change execute im (2+fuel) s true=_
        rw [Nat.add_comm];exact Hash.short im s src _ fuel r call (short rfl)
      | zero =>
        change execute im (4+fuel) s true=_
        rw [show 4+fuel=(3+fuel)+1 by omega,Hash.plain im s src _ _ r call]
        apply bind_congr;intro y
        change BitVec 256 at y
        let t := writeBits s (wordAddress (treeWord n)) y
        have tp : t.pc=s.pc+4 := written_pc ..
        have tc : Listed im t.pc [.LHU .x10 .x12 28,.AND .x10 .x10 .x1,.SW .x12 .x10 28] := by
          rw [tp];exact (listed_cons code).2
        have reg : t.getReg .x12=wordAddress (treeWord n) := (writeBits_register ..).trans r.target
        erw [narrow_rest im t n fuel reg bound tc]
        simp only [bind_assoc,pure_bind];apply bind_congr;intro z;apply congrArg pure
        cases z;simp [Execution.charge,hashOps];omega

end CommitGolfCandidate.W64.Node
