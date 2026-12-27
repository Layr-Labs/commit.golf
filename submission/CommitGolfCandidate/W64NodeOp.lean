import CommitGolfCandidate.W64Segments
import CommitGolfCandidate.K3CUBands

namespace CommitGolfCandidate.W64.Node
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Slots Pointers Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
attribute [local irreducible] execute readBuffer writeBits

def addrOps (lane : Nat) (prev : Option Op) (op : Op) : List Instr :=
  [(src lane prev op).instr .x10] ++ (if setDst prev op then [(outMove lane prev op).instr .x12] else [])

def hashOps : Op → List Instr
  | .pair .. => [.ECALL]
  | .parent 1 .. => [.ECALL,.LHU .x10 .x12 28,.AND .x10 .x10 .x1,.SW .x12 .x10 28]
  | .parent .. => [.ECALL,.SH .x12 .x0 30]

theorem emitted_split (l : Nat) (prev : Option Op) (op : Op) :
    emitted l prev op = addrOps l prev op ++ hashOps op := by
  cases op with
  | pair => simp [emitted,addrOps,hashOps,List.append_assoc]
  | parent n r d => cases n with
    | zero => simp [emitted,addrOps,hashOps,List.append_assoc]
    | succ n => cases n <;> simp [emitted,addrOps,hashOps,List.append_assoc]

def assigned (s : MachineState) (l : Nat) (prev : Option Op) (op : Op) :=
  let t := execInstrBr s ((src l prev op).instr .x10)
  if setDst prev op then execInstrBr t ((outMove l prev op).instr .x12) else t

theorem assigned_pc (s : MachineState) (l : Nat) (prev : Option Op) (op : Op) :
    (assigned s l prev op).pc=s.pc+BitVec.ofNat 64 (4*(addrOps l prev op).length) := by
  unfold assigned addrOps
  split <;> simp [move_pc,BitVec.add_assoc]

theorem assigned_mem (s : MachineState) (l : Nat) (prev : Option Op) (op : Op) :
    (assigned s l prev op).mem=s.mem := by unfold assigned;split <;> simp [move_mem]

theorem assigned_keep (s : MachineState) (l : Nat) (prev : Option Op) (op : Op) (r : Reg)
    (a : Reg.x10≠r) (b : Reg.x12≠r) : (assigned s l prev op).getReg r=s.getReg r := by
  unfold assigned;split <;> simp only [move_keep _ _ _ _ a,move_keep _ _ _ _ b]

theorem assigned_addr (s : MachineState) (l : Nat) (prev : Option Op) (op : Op) (a p : Word)
    (r : Realizes s a p (table l prev)) (low : (s.getReg .x14).toNat%131072=0x108a8) (ok : valid l prev op=true) :
    (assigned s l prev op).getReg .x10=Ptr.value a p (input op) ∧
    (assigned s l prev op).getReg .x12=Ptr.value a p (output op) := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at ok
  let u := execInstrBr s ((src l prev op).instr .x10)
  have source := value_sound _ _ _ _ r low _ .x10 (by decide) _ ok.1
  unfold assigned
  by_cases d : setDst prev op=true
  · simp only [d,ite_true]
    refine ⟨(move_keep _ _ _ _ (by decide : Reg.x12≠.x10)).trans source,?_⟩
    have o := ok.2
    rw [ite_eq_left d] at o
    have post : Realizes u a p (postSrc (table l prev) op) := by
      intro q x hx;unfold postSrc at hx;split at hx
      · subst q;cases hx;exact source
      · rename_i ne;exact (move_keep s (src l prev op) .x10 q (Ne.symm ne)).trans (r q x hx)
    have low' : (u.getReg .x14).toNat%131072=0x108a8 := by
      rw [show u.getReg .x14=s.getReg .x14 from move_keep s (src l prev op) .x10 .x14 (by decide)];exact low
    exact value_sound _ _ _ _ post low' (outMove l prev op) .x12 (by decide) _ o
  · simp only [ite_eq_right d]
    have eq := ok.2
    rw [ite_eq_right d] at eq
    exact ⟨source,(move_keep _ _ _ _ (by decide : Reg.x10≠.x12)).trans (r _ _ eq)⟩

theorem assign_run (im : Image) (s : MachineState) (l : Nat) (prev : Option Op) (op : Op)
    (code : Listed im s.pc (addrOps l prev op)) :
    Runs im s (pure (assigned s l prev op)) (addrOps l prev op).length 0 := by
  let m := src l prev op
  let n := outMove l prev op
  let u := execInstrBr s (m.instr .x10)
  by_cases d : setDst prev op=true
  · have c : Listed im s.pc [m.instr .x10,n.instr .x12] := by simpa only [addrOps,d,ite_true,List.singleton_append] using code
    have a := Seg.move s rfl m .x10 (listed_cons c).1
    have b := Seg.move u (move_pc s m .x10) n .x12 (listed_cons (listed_cons c).2).1
    apply deterministic
    intro fuel
    have h := a (1+fuel)
    simp only [pure_bind] at h
    have len : (addrOps l prev op).length=2 := by simp [addrOps,d]
    rw [len]
    rw [show 2+fuel=1+(1+fuel) by omega,h]
    have h' := b fuel
    simp only [pure_bind] at h'
    change (do let e ← execute im (1+fuel) u true;return e.charge 1 0)=_
    rw [h'];simp only [bind_assoc,pure_bind,assigned,d,ite_true]
    apply bind_congr;intro z;apply congrArg pure
    cases z;simp [Execution.charge,addrOps,d,Nat.add_assoc] <;> omega
  · have c : Listed im s.pc [m.instr .x10] := by simpa only [addrOps,ite_eq_right d,List.append_nil] using code
    have eq : assigned s l prev op = u := by simp [assigned,u,m,d]
    have len : (addrOps l prev op).length=1 := by simp [addrOps,d]
    rw [eq,len];exact Seg.move s rfl m .x10 (listed_cons c).1

end CommitGolfCandidate.W64.Node
