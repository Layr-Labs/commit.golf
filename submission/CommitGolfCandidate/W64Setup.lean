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

def biasInitOps : List Cmd := [
  .lui .x14 130065, .addi .x14 .x14 2160, .add .x14 .x14 .x15, .save .x14 11,
  .lui .x16 513, .add .x16 .x16 .x15, .slli .x16 .x16 11, .save .x16 12]

def bootState (s : MachineState) (key : Key) : MachineState :=
  (seq (TwoPermutationPrototype.Grouped.readyState s key) biasInitOps).setPC (wordPC 38)

private theorem decodeBaseOf (w : BitVec 32) (op : Instr) (h : Manifest.decodeBase w=some op) :
    decodeInstruction w=some (.base op) := by
  unfold Manifest.decodeBase at h
  cases e : decodeInstruction w with
  | none => simp [e] at h
  | some v => cases v <;> simp_all

private theorem boot_entry_fetch (s : MachineState) (pc : s.pc=wordPC 0) :
    fetch candidate s=some (.base (.JAL .x0 1045312)) := by
  have w : Manifest.decodeBase (Artifact.commitCode.get 32 ⟨0,by decide⟩)=some (.JAL .x0 1045312) := by decide +kernel
  exact (W64.fetched candidate Artifact.commitCode rfl s 0 (by decide) (by decide) pc).trans (decodeBaseOf _ _ w)

private theorem boot_entry_step (s : MachineState) (pc : s.pc=wordPC 0) :
    ordinaryStep s (.base (.JAL .x0 1045312))=some (s.setPC (wordPC 261328)) := by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc,wordPC,signExtend21]

private theorem boot_setup_words : ∀ i : Fin 38,
    Manifest.decodeBase (Artifact.commitCode.get 32 ⟨261328+i.val,by have:=i.isLt;omega⟩) =
      some ((setupOps[i.val]?).getD .EBREAK) := by decide +kernel

private theorem fetchBootSetup (s : MachineState) (i : Fin 38) (pc : s.pc=wordPC (261328+i.val)) :
    fetch candidate s=some (.base ((setupOps[i.val]?).getD .EBREAK)) :=
  (W64.fetched candidate Artifact.commitCode rfl s (261328+i.val) (by have:=i.isLt;omega) (by have:=i.isLt;omega) pc).trans
    (decodeBaseOf _ _ (boot_setup_words i))

private theorem pre_run (s : MachineState) (pc : s.pc=wordPC 261328) (fuel : Nat) :
    execute candidate (13+fuel) s true = (do
      let e ← execute candidate fuel (prePrefix s 13) true; return e.charge 13 0) := by
  apply CommitGolfCandidate.execute_unit_steps (states := prePrefix s)
  intro i hi
  refine ⟨.base ((setupOps[i]?).getD .EBREAK),?_,?_,?_⟩
  · have here : (prePrefix s i).pc=wordPC (261328+i) := by
      interval_cases i <;> simp only [prePrefix,setupOps,List.take,List.foldl,execInstrBr,MachineState.setPC,pc] <;> rfl
    have cell := fetchBootSetup (prePrefix s i) ⟨i,by omega⟩ here
    interval_cases i <;> exact cell
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

private theorem post_run (s : MachineState) (pc : s.pc=wordPC 261342) (fuel : Nat) :
    execute candidate (24+fuel) s true = (do
      let e ← execute candidate fuel (postPrefix s 24) true; return e.charge 24 0) := by
  apply CommitGolfCandidate.execute_unit_steps (states := postPrefix s)
  intro i hi
  refine ⟨.base ((postOps[i]?).getD .EBREAK),?_,?_,?_⟩
  · have here : (postPrefix s i).pc=wordPC (261342+i) := by
      interval_cases i <;> simp only [postPrefix,postOps,setupOps,List.drop,List.take,List.foldl,execInstrBr,MachineState.setPC,pc] <;> rfl
    have cell := fetchBootSetup (postPrefix s i) ⟨14+i,by omega⟩ (by simpa only [show 261328+(14+i)=261342+i by omega] using here)
    interval_cases i <;> exact cell
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

private theorem bias_words : ∀ j : Fin 8,
    Manifest.decodeBase (Artifact.commitCode.get 32 ⟨261366+j.val,by have:=j.isLt;omega⟩) =
      some ((ops biasInitOps)[j.val]?.getD .EBREAK) := by decide +kernel

private theorem bias_listed : Seg.Listed candidate (wordPC 261366) (ops biasInitOps) := by
  intro j hj s p
  have small : j < 8 := by simpa [ops,biasInitOps] using hj
  have pc : s.pc=wordPC (261366+j) := by rw [p,wordPC,wordPC,←BitVec.ofNat_add];apply congrArg;omega
  have d := bias_words ⟨j,small⟩
  simp only [List.getElem?_eq_getElem hj,Option.getD_some] at d
  exact (W64.fetched candidate Artifact.commitCode rfl s (261366+j) (by omega) (by omega) pc).trans (decodeBaseOf _ _ d)

private theorem boot_exit_fetch (s : MachineState) (pc : s.pc=wordPC 261374) :
    fetch candidate s=some (.base (.JAL .x0 1051808)) := by
  have w : Manifest.decodeBase (Artifact.commitCode.get 32 ⟨261374,by decide⟩)=some (.JAL .x0 1051808) := by decide +kernel
  exact (W64.fetched candidate Artifact.commitCode rfl s 261374 (by decide) (by decide) pc).trans (decodeBaseOf _ _ w)

private theorem boot_exit_step (s : MachineState) (pc : s.pc=wordPC 261374) :
    ordinaryStep s (.base (.JAL .x0 1051808))=some (s.setPC (wordPC 38)) := by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc,wordPC,signExtend21]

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

private theorem draw_run (pre : MachineState) (pc : pre.pc=wordPC 261341)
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
    execute candidate (48+fuel) s true = (do
      let key ← liftM ($ᵗ Key : ProbComp Key)
      let z ← execute candidate fuel (bootState s key) true
      return z.charge 51 0) := by
  have r := seed_registers s e
  let s1 := s.setPC (wordPC 261328)
  have e0 := boot_entry_fetch s e.pc
  have e1 := boot_entry_step s e.pc
  have pre_eq := fold_nonpc (setupOps.take 13) (by decide) s1 s rfl
  have pre_regs := sameCore_regs pre_eq
  have pre_pc : (prePrefix s1 13).pc=wordPC 261341 := by
    simp [prePrefix,s1,setupOps,List.take,List.foldl,execInstrBr,MachineState.setPC];rfl
  have p_sel : (prePrefix s1 13).getReg .x5=2 := by
    unfold prePrefix; simp only [MachineState.getReg,pre_regs]; exact r.selector
  have p_src : (prePrefix s1 13).getReg .x10=wordAddress (qSalt 0)+8 := by
    unfold prePrefix; simp only [MachineState.getReg,pre_regs]; exact r.target
  have p_sz : (prePrefix s1 13).getReg .x11=24 := by
    unfold prePrefix; simp only [MachineState.getReg,pre_regs]; exact r.size
  rw [show 48+fuel=(13+(1+(24+(8+(1+fuel)))))+1 by omega,
      CommitGolfCandidate.execute_ordinary_step candidate _ s s1 _ true e0 e1,
      pre_run s1 rfl,
      draw_run (prePrefix s1 13) pre_pc p_sel p_src p_sz]
  simp only [bind_assoc,pure_bind];apply bind_congr;intro k
  let w1 := writeBits (prePrefix s1 13) (wordAddress (qSalt 0)+8) k
  let w0 := writeBits (prePrefix s 13) (wordAddress (qSalt 0)+8) k
  have w_pc : w1.pc=wordPC 261342 := by dsimp [w1];rw [written_pc,pre_pc];rfl
  have w_eq : SameCore w1 w0 := writeBits_sameCore pre_eq _ _
  rw [post_run w1 w_pc]
  let p1 := postPrefix w1 24
  have p_pc : p1.pc=wordPC 261366 := by
    dsimp [p1];simp [postPrefix,postOps,setupOps,List.drop,List.take,List.foldl,execInstrBr,MachineState.setPC,w_pc];rfl
  have p_eq := fold_nonpc (postOps.take 24) (by decide) w1 w0 w_eq
  have b_run := Straight.run candidate p1 biasInitOps (p_pc ▸ bias_listed) (1+fuel)
  simp only [Nat.mul_zero,Nat.add_zero,pure_bind] at b_run
  change execute candidate (8+(1+fuel)) (postPrefix w1 24) true = _ at b_run
  rw [b_run]
  let b1 := seq p1 biasInitOps
  have b_pc : b1.pc=wordPC 261374 := by dsimp [b1];rw [seq_pc,p_pc];rfl
  have b_eq := seq_nonpc biasInitOps p1 (TwoPermutationPrototype.Grouped.readyState s k) p_eq
  have state_eq : b1.setPC (wordPC 38)=bootState s k := sameCore_setPC b_eq (wordPC 38)
  rw [Nat.add_comm 1 fuel,
      CommitGolfCandidate.execute_ordinary_step candidate _ b1 (b1.setPC (wordPC 38)) fuel true
        (boot_exit_fetch b1 b_pc) (boot_exit_step b1 b_pc),
      state_eq]
  simp only [bind_assoc,pure_bind,Execution.charge,instructionCycles,biasInitOps,List.length]
  apply bind_congr;intro z;cases z;simp <;> omega

end CommitGolfCandidate.W64.Setup
