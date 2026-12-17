import CommitGolfCandidate.W64Straight
import CommitGolfCandidate.TwoPermutationOpeningCopy

namespace CommitGolfCandidate.W64.Straight
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64 TwoPermutationPrototype
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 750000

@[ext] structure Bank where
  reg : Reg → Word
  low : Fin 32 → Word

def snap (s : MachineState) : Bank := ⟨s.getReg,fun i => s.getMem (wordAddress i.val)⟩

def Bank.set (b : Bank) (d : Reg) (v : Word) : Bank :=
  ⟨fun r => if d=r ∧ d≠.x0 then v else b.reg r,b.low⟩

def evalCmd (b : Bank) : Cmd → Bank
  | .add d a r => b.set d (b.reg a+b.reg r)
  | .sub d a r => b.set d (b.reg a-b.reg r)
  | .band d a r => b.set d (b.reg a &&& b.reg r)
  | .addi d a k => b.set d (b.reg a+signExtend12 k)
  | .lui d k => b.set d ((k.zeroExtend 32 <<< (12:Nat)).signExtend 64)
  | .slli d a k => b.set d (b.reg a <<< k.toNat)
  | .srli d a k => b.set d (b.reg a >>> k.toNat)
  | .load d j => b.set d (b.low j)
  | .save r j => ⟨b.reg,fun i => if i=j then b.reg r else b.low i⟩

private theorem snap_put (s : MachineState) (r : Reg) (v pc : Word) :
    snap ((s.setReg r v).setPC pc)=(snap s).set r v := by
  apply Bank.ext
  · funext q;simp [snap,Bank.set,MachineState.getReg_setPC,Opening.getReg_setReg]
  · funext j;simp [snap,Bank.set,MachineState.getMem_setPC,MachineState.getMem_setReg]

private theorem snap_store (s : MachineState) (r : Reg) (j : Fin 32) :
    snap (step s (.save r j))=evalCmd (snap s) (.save r j) := by
  have eq : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (8*j.val))=wordAddress j.val := by
    rw [show s.getReg .x0=0#64 from rfl,BitVec.zero_add,lowAddr]
  change snap ((s.setMem (s.getReg .x0+signExtend12 (BitVec.ofNat 12 (8*j.val))) (s.getReg r)).setPC (s.pc+4)) = _
  rw [eq]
  apply Bank.ext
  · funext q; cases q <;> rfl
  · funext i
    change (s.setMem (wordAddress j.val) (s.getReg r)).getMem (wordAddress i.val)=_
    by_cases same : i=j
    · subst i;simp [MachineState.getMem_setMem_eq,evalCmd,snap]
    · have diff : wordAddress j.val≠wordAddress i.val := by
        intro bad;apply same;apply Fin.ext
        exact (wordAddress_injective_of_bound (by have:=j.isLt;omega) (by have:=i.isLt;omega) bad).symm
      rw [MachineState.getMem_setMem_ne (Ne.symm diff)]
      simp [evalCmd,snap,same]

theorem snap_step (s : MachineState) (c : Cmd) : snap (step s c) = evalCmd (snap s) c := by
  cases c with
  | save => exact snap_store ..
  | load r j =>
    simp only [evalCmd,step,Cmd.instr,execInstrBr,show s.getReg .x0=0#64 from rfl,BitVec.zero_add,lowAddr,snap_put]
    rfl
  | _ => first | exact snap_put .. | (unfold step Cmd.instr execInstrBr;rw [snap_put];rfl)

theorem snap_seq (s : MachineState) (cs : List Cmd) : snap (seq s cs)=cs.foldl evalCmd (snap s) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => change snap (seq (step s c) cs)=_;rw [ih,snap_step];rfl

theorem outside (s : MachineState) (cs : List Cmd) (w : Nat) (lo : 32≤w) (hi : w<2^33) :
    memoryView (seq s cs) w=memoryView s w := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    change memoryView (seq (step s c) cs) w=_
    rw [ih]
    cases c with
    | add d | sub d | band d | addi d | lui d | slli d | srli d | load d => cases d <;> rfl
    | save r j =>
      have sep : wordAddress j.val ≠ wordAddress w := by
        intro eq
        have := wordAddress_injective_of_bound (a:=j.val) (b:=w) (by have:=j.isLt;omega) (by omega) eq
        have:=j.isLt;omega
      change (s.setMem (s.getReg .x0+signExtend12 (BitVec.ofNat 12 (8*j.val))) (s.getReg r)).getMem _=_
      rw [show s.getReg .x0=0#64 from rfl,BitVec.zero_add,lowAddr]
      exact MachineState.getMem_setMem_ne (Ne.symm sep)

theorem noStore (s : MachineState) (cs : List Cmd) (h : ∀ r j, Cmd.save r j ∉ cs) :
    (seq s cs).mem=s.mem := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    change (seq (step s c) cs).mem=_
    rw [ih _ (fun r j hin => h r j (by simp [hin]))]
    cases c with
    | save r j => exact False.elim (h r j (by simp))
    | add d | sub d | band d | addi d | lui d | slli d | srli d | load d => cases d <;> rfl

end CommitGolfCandidate.W64.Straight
