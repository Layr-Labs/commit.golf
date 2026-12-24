import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.W64Straight
import CommitGolfCandidate.GroupedSeed

namespace CommitGolfCandidate.W64.Setup
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped
open TwoPermutationPrototype.QuartetCommit (qSource qSalt)
open Straight
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
private abbrev candidate := Artifact.submission.image .commit

private def SameCore (a b : MachineState) : Prop := a.setPC 0 = b.setPC 0

private theorem sameCore_setPC {a b : MachineState} (h : SameCore a b) (p : Word) : a.setPC p = b.setPC p := by
  cases a; cases b; simp [SameCore, MachineState.setPC] at h ⊢; exact h

private theorem sameCore_regs {a b : MachineState} (h : SameCore a b) : a.regs = b.regs := by
  cases a; cases b; simpa [SameCore, MachineState.setPC] using congrArg MachineState.regs h

private theorem sameCore_mem {a b : MachineState} (h : SameCore a b) : a.mem = b.mem := by
  cases a; cases b; simpa [SameCore, MachineState.setPC] using congrArg MachineState.mem h

private theorem writeBits_sameCore {bits : Nat} {a b : MachineState} (h : SameCore a b) (addr : Word) (v : BitVec bits) :
    SameCore (CommitGolf.Riscv.writeBits a addr v) (CommitGolf.Riscv.writeBits b addr v) := by
  unfold CommitGolf.Riscv.writeBits
  have step_byte (x y : MachineState) (hx : SameCore x y) (ad : Word) (bt : Byte) :
      SameCore (x.setByte ad bt) (y.setByte ad bt) := by
    cases x; cases y; simp [SameCore, MachineState.setPC, MachineState.setByte, MachineState.setMem, MachineState.getMem] at hx ⊢
    rcases hx with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; simp
  have go : ∀ (xs : List Nat) (x y : MachineState), SameCore x y →
      SameCore (xs.foldl (fun state i => state.setByte (addr + BitVec.ofNat 64 i) (BitVec.ofNat 8 (v.toNat / 2 ^ (8 * i)))) x)
               (xs.foldl (fun state i => state.setByte (addr + BitVec.ofNat 64 i) (BitVec.ofNat 8 (v.toNat / 2 ^ (8 * i)))) y) := by
    intro xs; induction xs with
    | nil => intro x y hxy; exact hxy
    | cons i rest ih => intro x y hxy; exact ih _ _ (step_byte x y hxy _ _)
  have folded := go (List.range ((bits+7)/8)) a b h
  exact sameCore_setPC folded 0

attribute [local irreducible] execute writeBits ArtifactEncoding.decode

def bootState (s : MachineState) (key : Key) : MachineState :=
  (TwoPermutationPrototype.Grouped.readyState s key).setPC (wordPC 38)

private theorem decodeBaseOf (w : BitVec 32) (op : Instr) (h : Manifest.decodeBase w=some op) :
    decodeInstruction w=some (.base op) := by
  unfold Manifest.decodeBase at h
  cases e : decodeInstruction w with
  | none => simp [e] at h
  | some v => cases v <;> simp_all

private theorem boot_setup_words : ∀ i : Fin 38,
    Manifest.decodeBase (Artifact.commitCode.get 32 ⟨i.val,by have:=i.isLt;omega⟩) =
      some ((setupOps[i.val]?).getD .EBREAK) := by decide +kernel

private theorem fetchBootSetup (s : MachineState) (i : Fin 38) (pc : s.pc=wordPC i.val) :
    fetch candidate s=some (.base ((setupOps[i.val]?).getD .EBREAK)) :=
  (W64.fetched candidate Artifact.commitCode rfl s i.val (by have:=i.isLt;omega) (by have:=i.isLt;omega) pc).trans
    (decodeBaseOf _ _ (boot_setup_words i))

private theorem pre_run (s : MachineState) (pc : s.pc=wordPC 0) (fuel : Nat) :
    execute candidate (13+fuel) s true = (do
      let e ← execute candidate fuel (prePrefix s 13) true; return e.charge 13 0) := by
  apply CommitGolfCandidate.execute_unit_steps (states := prePrefix s)
  intro i hi
  refine ⟨.base ((setupOps[i]?).getD .EBREAK),?_,?_,?_⟩
  · have here : (prePrefix s i).pc=wordPC i := by
      interval_cases i <;> simp only [prePrefix,setupOps,List.take,List.foldl,execInstrBr,MachineState.setPC,pc] <;> rfl
    have cell := fetchBootSetup (prePrefix s i) ⟨i,by omega⟩ here
    interval_cases i <;> exact cell
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

private theorem post_run (s : MachineState) (pc : s.pc=wordPC 14) (fuel : Nat) :
    execute candidate (24+fuel) s true = (do
      let e ← execute candidate fuel (postPrefix s 24) true; return e.charge 24 0) := by
  apply CommitGolfCandidate.execute_unit_steps (states := postPrefix s)
  intro i hi
  refine ⟨.base ((postOps[i]?).getD .EBREAK),?_,?_,?_⟩
  · have here : (postPrefix s i).pc=wordPC (14+i) := by
      interval_cases i <;> simp only [postPrefix,postOps,setupOps,List.drop,List.take,List.foldl,execInstrBr,MachineState.setPC,pc] <;> rfl
    have cell := fetchBootSetup (postPrefix s i) ⟨14+i,by omega⟩ here
    interval_cases i <;> exact cell
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

private def nonPC (op : Instr) : Bool := match op with
  | .ADDI .. | .ADD .. | .SUB .. | .LUI .. | .SLLI .. | .SRLI .. => true
  | _ => false

private theorem exec_nonpc (s t : MachineState) (op : Instr) (ok : nonPC op=true) (hc : SameCore s t) :
    SameCore (execInstrBr s op) (execInstrBr t op) := by
  cases s; cases t
  simp [SameCore, MachineState.setPC] at hc
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases op with
  | LUI rd _ =>
    cases rd <;> simp [SameCore, execInstrBr, MachineState.setPC, MachineState.setReg]
  | ADDI rd _ _ | ADD rd _ _ | SUB rd _ _ | SLLI rd _ _ | SRLI rd _ _ =>
    cases rd <;> simp [SameCore, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]
  | _ => simp [nonPC] at ok

private theorem fold_nonpc (ops_ : List Instr) (ok : ops_.all nonPC=true) (s t : MachineState) (hc : SameCore s t) :
    SameCore (ops_.foldl execInstrBr s) (ops_.foldl execInstrBr t) := by
  induction ops_ generalizing s t with
  | nil => exact hc
  | cons a rest ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    exact ih ok.2 _ _ (exec_nonpc s t a ok.1 hc)

private theorem cmd_nonpc (c : Cmd) (s t : MachineState) (hc : SameCore s t) :
    SameCore (Straight.step s c) (Straight.step t c) := by
  cases s; cases t
  simp [SameCore, MachineState.setPC] at hc
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases c with
  | save r j =>
    simp [SameCore,Straight.step,Cmd.instr,execInstrBr,MachineState.setPC,MachineState.setMem,MachineState.getReg]
  | load d j =>
    cases d <;> simp [SameCore,Straight.step,Cmd.instr,execInstrBr,MachineState.setPC,MachineState.setReg,MachineState.getReg,MachineState.getMem]
  | add d _ _ | sub d _ _ | band d _ _ | addi d _ _ | lui d _ | slli d _ _ | srli d _ _ =>
    cases d <;> simp [SameCore,Straight.step,Cmd.instr,execInstrBr,MachineState.setPC,MachineState.setReg,MachineState.getReg]

private theorem seq_nonpc (cs : List Cmd) (s t : MachineState) (hc : SameCore s t) :
    SameCore (seq s cs) (seq t cs) := by
  induction cs generalizing s t with
  | nil => exact hc
  | cons c cs ih => exact ih _ _ (cmd_nonpc c s t hc)

private theorem draw_run (pre : MachineState) (pc : pre.pc=wordPC 13)
    (sel : pre.getReg .x5=2) (src : pre.getReg .x10=wordAddress (qSalt 0)+8) (sz : pre.getReg .x11=24) (n : Nat) :
    execute candidate (1+n) pre true = (do
      let k ← liftM ($ᵗ Key : ProbComp Key)
      let z ← execute candidate n (writeBits pre (wordAddress (qSalt 0)+8) k) true
      return z.charge 4 0) := by
  have valid : randomArgumentsValid pre=true := by rw [randomArgumentsValid,src,sz];decide
  have cell : fetch candidate pre=some (.base .ECALL) := fetchBootSetup pre ⟨13,by decide⟩ pc
  have raw : execute candidate (1+n) pre true = (do
      let k ← liftM ($ᵗ BitVec (8*(pre.getReg .x11).toNat) : ProbComp (BitVec (8*(pre.getReg .x11).toNat)))
      let z ← execute candidate n (writeBits pre (pre.getReg .x10) k) true
      return z.charge (1+((pre.getReg .x11).toNat+7)/8) 0) := by
    rw [Nat.add_comm 1 n,execute,cell]
    simp only [sel,valid];rfl
  rw [sz,src] at raw;exact raw

theorem setup_run (s : MachineState) (e : CommitEntry s) (fuel : Nat) :
    execute candidate (38+fuel) s true = (do
      let key ← liftM ($ᵗ Key : ProbComp Key)
      let z ← execute candidate fuel (bootState s key) true
      return z.charge 41 0) := by
  have r := seed_registers s e
  have pre_pc : (prePrefix s 13).pc=wordPC 13 := r.pc
  rw [show 38+fuel=13+(1+(24+fuel)) by omega,
      pre_run s e.pc,
      draw_run (prePrefix s 13) pre_pc r.selector r.target r.size]
  simp only [bind_assoc,pure_bind];apply bind_congr;intro k
  let w0 := writeBits (prePrefix s 13) (wordAddress (qSalt 0)+8) k
  have w_pc : w0.pc=wordPC 14 := by dsimp [w0];rw [written_pc,pre_pc];rfl
  rw [post_run w0 w_pc]
  have p_pc : (postPrefix w0 24).pc=wordPC 38 := by
    simp [postPrefix,postOps,setupOps,List.drop,List.take,List.foldl,execInstrBr,MachineState.setPC,w_pc];rfl
  have state_eq : postPrefix w0 24=bootState s k := by
    change postPrefix w0 24=(postPrefix w0 24).setPC (wordPC 38)
    generalize hp : postPrefix w0 24 = st at p_pc ⊢
    cases st
    simp [MachineState.setPC] at p_pc ⊢
    exact p_pc
  rw [state_eq]
  simp only [bind_assoc,pure_bind,Execution.charge,instructionCycles,List.length]
  apply bind_congr;intro z;cases z;simp <;> omega

end CommitGolfCandidate.W64.Setup
