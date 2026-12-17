import CommitGolfCandidate.W64LevelSetup

namespace CommitGolfCandidate.W64.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 6000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

def edgeSteps (d left : Nat) := if 1<groups d then if left=1 then 2 else 3 else 0
def edgePC (d left : Nat) := if left=1 then exitWord d else head d

private theorem unit {im : Image} {s t : MachineState} {op : Instr} (f : fetch im s=some (.base op))
    (step : ordinaryStep s (.base op)=some t) (cost : instructionCycles (.base op)=1) :
    Runs im s (Pure.pure t) 1 0 := by
  apply deterministic;intro fuel;rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true f step,cost]

private theorem then_ {im s u t n m} (a : Runs im s (Pure.pure u) n 0) (b : Runs im u (Pure.pure t) m 0) :
    Runs im s (Pure.pure t) (n+m) 0 := by
  have all := compose (next:=fun _ => Pure.pure t) a (by intro v hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst v;exact b)
  simpa only [pure_bind,Nat.zero_add] using all

private theorem dec_counter (s : MachineState) (left : Nat) (c : s.getReg .x20=BitVec.ofNat 64 left) (pos : 0<left) :
    (edgeCmd s).getReg .x20=BitVec.ofNat 64 (left-1) := by
  change s.getReg .x20+signExtend12 4095=_
  cases left with
  | zero => omega
  | succ n =>
    rw [c,show n+1-1=n by omega,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _

private theorem end_pc : ∀ d : Fin 16, 1<groups d.val →
    (wordPC (head d.val+6*width d.val)+4)+signExtend13 8 = wordPC (exitWord d.val) ∧
    ((wordPC (head d.val+6*width d.val)+4)+4)+signExtend21 (backImm d.val)=wordPC (head d.val) := by decide +kernel

theorem edge_run (d : Fin 16) (s : MachineState) (left : Nat) (pos : 0<left) (bound : left≤groups d.val)
    (pc : s.pc=wordPC (head d.val+6*width d.val)) (count_ : flag d.val = true → s.getReg .x20=BitVec.ofNat 64 left) :
    Runs Group.img s (Pure.pure (passEndState d.val left s)) (edgeSteps d.val left) 0 := by
  by_cases big : 1<groups d.val
  · have code := edge_listed d big
    let t := edgeCmd s
    have tp : t.pc=s.pc+4 := rfl
    have c := dec_counter s left (count_ (decide_eq_true big)) pos
    have first : Runs Group.img s (Pure.pure t) 1 0 := unit (code 0 (by simp [edge]) s (by rw [pc];simp)) rfl rfl
    have br : fetch Group.img t=some (.base (.BEQ .x20 .x0 8)) :=
      code 1 (by simp [edge]) t (by rw [tp,pc];rfl)
    have e := end_pc d big
    by_cases last : left=1
    · have zero : t.getReg .x20=0#64 := by rw [c,last]
      have st : ordinaryStep t (.base (.BEQ .x20 .x0 8))=some (t.setPC (wordPC (exitWord d.val))) := by
        simp only [ordinaryStep,memoryArgumentsValid,memAccess,ite_true,execInstrBr,
          zero,show t.getReg .x0=0#64 from rfl,beq_self_eq_true,ite_true,tp,pc,e.1]
      have finished := then_ first (unit br st rfl)
      simpa only [edgeSteps,passEndState,ite_eq_left big,ite_eq_left last] using finished
    · have hi : groups d.val≤32 := (geometry d).2.2.2.2.2.1
      have nz : t.getReg .x20≠0#64 := by
        rw [c];intro h
        have n:=congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at n
        change left-1=0 at n;omega
      let u:=t.setPC (t.pc+4)
      have stepB : ordinaryStep t (.base (.BEQ .x20 .x0 8))=some u := by
        simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,show t.getReg .x0=0#64 from rfl,beq_iff_eq,nz,u]
      have back : fetch Group.img u=some (.base (.JAL .x0 (backImm d.val))) :=
        code 2 (by simp [edge]) u (by change t.pc+4=_;rw [tp,pc,BitVec.add_assoc];rfl)
      have jump : ordinaryStep u (.base (.JAL .x0 (backImm d.val)))=some (t.setPC (wordPC (head d.val))) := by
        have z : u.pc+signExtend21 (backImm d.val)=wordPC (head d.val) := by
          change ((t.pc+4)+_)=_;rw [tp,pc];exact e.2
        change some ((u.setReg .x0 _).setPC _) = _
        rw [show u.setReg .x0 (u.pc+4)=u from rfl,z];rfl
      have finish := then_ (then_ first (unit br stepB rfl)) (unit back jump rfl)
      simpa only [edgeSteps,passEndState,ite_eq_left big,ite_eq_right last] using finish
  · simp only [Runs,edgeSteps,passEndState,ite_eq_right big,Nat.zero_add,Nat.mul_zero,pure_bind]
    intro fuel;apply Eq.symm
    have id_ (z : Execution) : z.charge 0 0=z := by cases z;simp [Execution.charge]
    simp [id_]

theorem edge_post (d : Fin 16) (n left : Nat) (s : MachineState) (pos : 0<left)
    (bound : left≤groups d.val) (r : RowRegs s (flag d.val) n left) (pc : s.pc=wordPC (head d.val+6*width d.val)) :
    let t:=passEndState d.val left s
    t.pc=wordPC (edgePC d.val left) ∧ t.mem=s.mem ∧ BaseRegs t ∧
    (1<left → RowRegs t (flag d.val) n (left-1)) := by
  by_cases big : 1<groups d.val
  · let t:=(edgeCmd s).setPC (wordPC (edgePC d.val left))
    have keep (q : Reg) (h : Reg.x20≠q) : t.getReg q=s.getReg q :=
      MachineState.getReg_setReg_ne _ _ _ _ h
    have base : BaseRegs t :=
      ⟨(keep _ (by decide)).trans r.h0,(keep _ (by decide)).trans r.width,(keep _ (by decide)).trans r.kind,
       (keep _ (by decide)).trans r.heap,(keep _ (by decide)).trans r.out,(keep _ (by decide)).trans r.mask⟩
    simp only [passEndState,ite_eq_left big]
    refine ⟨?_,rfl,base,fun _ => ?_⟩
    · rfl
    · exact { toBaseRegs := base
              source := (keep _ (by decide)).trans r.source
              target := (keep _ (by decide)).trans r.target
              selector := base.h0
              size := base.width
              primitive := base.kind
              counter := fun hf => dec_counter _ _ (r.counter hf) pos }
  · have one : left=1 := by omega
    simp only [passEndState,ite_eq_right big,edgePC,ite_eq_left one,exitWord,ite_eq_right big,Nat.add_zero]
    exact ⟨pc,True.intro,r.toBaseRegs,fun h => False.elim (by omega)⟩

end CommitGolfCandidate.W64.Upper
