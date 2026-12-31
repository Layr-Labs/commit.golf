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

def edgeSteps (d left : Nat) := if 1<groups d then if left=1 then 1 else 2 else 0
def edgePC (d left : Nat) := if left=1 then exitWord d else head d

private theorem unit {im : Image} {s t : MachineState} {op : Instr} (f : fetch im s=some (.base op))
    (step : ordinaryStep s (.base op)=some t) (cost : instructionCycles (.base op)=1) :
    Runs im s (Pure.pure t) 1 0 := by
  apply deterministic;intro fuel;rw [Nat.add_comm 1 fuel,execute_ordinary_step _ _ _ _ _ true f step,cost]

private theorem then_ {im s u t n m} (a : Runs im s (Pure.pure u) n 0) (b : Runs im u (Pure.pure t) m 0) :
    Runs im s (Pure.pure t) (n+m) 0 := by
  have all := compose (next:=fun _ => Pure.pure t) a (by intro v hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst v;exact b)
  simpa only [pure_bind,Nat.zero_add] using all

private theorem end_pc : ∀ d : Fin 16, 1<groups d.val →
    wordPC (head d.val+6*width d.val)+signExtend13 8 = wordPC (exitWord d.val) ∧
    (wordPC (head d.val+6*width d.val)+4)+signExtend21 (backImm d.val)=wordPC (head d.val) := by decide +kernel

theorem edge_run (d : Fin 16) (hu : d.val = 15 ∨ d.val ≤ 7) (s : MachineState) (m left : Nat) (pos : 0<left) (bound : left≤groups d.val)
    (inv : m+1=count d.val+(left-1)*width d.val)
    (pc : s.pc=wordPC (head d.val+6*width d.val))
    (r : RowRegs s (flag d.val) m (count d.val-1)) :
    Runs Group.img s (Pure.pure (passEndState d.val left s)) (edgeSteps d.val left) 0 := by
  by_cases big : 1<groups d.val
  · have code := edge_listed d hu big
    have br : fetch Group.img s=some (.base (.BEQ .x10 .x20 8)) :=
      code 0 (by simp [edge]) s (by rw [pc];simp)
    have e := end_pc d big
    have x10 := r.source
    have x20 := r.counter (decide_eq_true big)
    have gm := geometry d
    by_cases last : left=1
    · have hm : m=count d.val-1 := by rw [last,Nat.sub_self,Nat.zero_mul,Nat.add_zero] at inv;omega
      have eq12 : s.getReg .x10=s.getReg .x20 := by rw [x10,x20,hm]
      have st : ordinaryStep s (.base (.BEQ .x10 .x20 8))=some (s.setPC (wordPC (exitWord d.val))) := by
        simp only [ordinaryStep,memoryArgumentsValid,memAccess,ite_true,execInstrBr,
          eq12,beq_self_eq_true,ite_true,pc,e.1]
      simpa only [edgeSteps,passEndState,ite_eq_left big,ite_eq_left last] using unit br st rfl
    · have wpos : 0<width d.val := gm.2.2.1
      have cbound : 2*count d.val≤65536 := gm.2.1
      have hlt : count d.val-1<m ∧ m<2*count d.val := by
        have ge1 : 1≤left-1 := by omega
        have pos_prod : 0<(left-1)*width d.val := Nat.mul_pos (by omega) wpos
        have le : (left-1)*width d.val≤groups d.val*width d.val := Nat.mul_le_mul_right _ (by omega)
        have ec := gm.2.2.2.2.2.2.1
        omega
      have ne12 : s.getReg .x10≠s.getReg .x20 := by
        rw [x10,x20];intro h
        have v := congrArg BitVec.toNat h
        unfold wordAddress treeWord at v
        rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at v
        omega
      let u:=s.setPC (s.pc+4)
      have stepB : ordinaryStep s (.base (.BEQ .x10 .x20 8))=some u := by
        simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,beq_iff_eq,ne12,u]
      have back : fetch Group.img u=some (.base (.JAL .x0 (backImm d.val))) :=
        code 1 (by simp [edge]) u (by change s.pc+4=_;rw [pc];rfl)
      have jump : ordinaryStep u (.base (.JAL .x0 (backImm d.val)))=some (s.setPC (wordPC (head d.val))) := by
        have z : u.pc+signExtend21 (backImm d.val)=wordPC (head d.val) := by
          change (s.pc+4)+_=_;rw [pc];exact e.2
        change some ((u.setReg .x0 _).setPC _) = _
        rw [show u.setReg .x0 (u.pc+4)=u from rfl,z];rfl
      have finish := then_ (unit br stepB rfl) (unit back jump rfl)
      simpa only [edgeSteps,passEndState,ite_eq_left big,ite_eq_right last] using finish
  · simp only [Runs,edgeSteps,passEndState,ite_eq_right big,Nat.zero_add,Nat.mul_zero,pure_bind]
    intro fuel;apply Eq.symm
    have id_ (z : Execution) : z.charge 0 0=z := by cases z;simp [Execution.charge]
    simp [id_]

theorem edge_post (d : Fin 16) (m left : Nat) (s : MachineState) (pos : 0<left)
    (bound : left≤groups d.val) (r : RowRegs s (flag d.val) m (count d.val-1)) (pc : s.pc=wordPC (head d.val+6*width d.val)) :
    let t:=passEndState d.val left s
    t.pc=wordPC (edgePC d.val left) ∧ t.mem=s.mem ∧ BaseRegs t ∧ Cursor t m ∧
    (1<left → RowRegs t (flag d.val) m (count d.val-1)) := by
  by_cases big : 1<groups d.val
  · let t:=s.setPC (wordPC (edgePC d.val left))
    have keep (q : Reg) : t.getReg q=s.getReg q := MachineState.getReg_setPC
    have base : BaseRegs t :=
      ⟨(keep _).trans r.h0,(keep _).trans r.width,(keep _).trans r.kind,
       (keep _).trans r.heap,(keep _).trans r.out,(keep _).trans r.mask⟩
    simp only [passEndState,ite_eq_left big]
    refine ⟨rfl,rfl,base,⟨(keep _).trans r.source,(keep _).trans r.target⟩,fun _ => ?_⟩
    exact { toBaseRegs := base
            source := (keep _).trans r.source
            target := (keep _).trans r.target
            selector := base.h0
            size := base.width
            primitive := base.kind
            counter := fun hf => (keep _).trans (r.counter hf) }
  · have one : left=1 := by omega
    simp only [passEndState,ite_eq_right big,edgePC,ite_eq_left one,exitWord,Nat.add_zero]
    exact ⟨pc,True.intro,r.toBaseRegs,r.cursor,fun h => False.elim (by omega)⟩

end CommitGolfCandidate.W64.Upper
