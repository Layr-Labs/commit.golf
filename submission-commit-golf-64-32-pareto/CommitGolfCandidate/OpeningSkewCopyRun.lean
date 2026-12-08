import CommitGolfCandidate.OpeningSkewCopyMemory
import CommitGolfCandidate.Execution

namespace CommitGolfCandidate.OpeningSkewCopy
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OpeningWordCopy OracleComp

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
attribute [local irreducible] execute

def chunkCode (offset : Nat) (last : Bool) : List Instr :=
  [.LD .x31 .x7 (BitVec.ofNat 12 offset), .SH .x21 .x31 (BitVec.ofNat 12 offset),
   .SRLI .x31 .x31 16, .SW .x21 .x31 (BitVec.ofNat 12 (offset+2))] ++
  (if last then [] else [.SRLI .x31 .x31 32, .SH .x21 .x31 (BitVec.ofNat 12 (offset+6))])

def instructions : List Instr :=
  chunkCode 0 false ++ chunkCode 8 false ++ chunkCode 16 false ++ chunkCode 24 true ++ [.JAL .x0 32]

def instr (i : Nat) : Instr := instructions[i]?.getD .EBREAK

def copyPrefix (s : MachineState) : Nat → MachineState
  | 0 => s
  | i+1 => execInstrBr (copyPrefix s i) (instr i)

private theorem next_pc (s : MachineState) (i : Fin 22) :
    (execInstrBr s (instr i)).pc=s.pc+4 := by fin_cases i <;> rfl

theorem prefix_pc (s : MachineState) (i : Nat) (bound : i≤22) :
    (copyPrefix s i).pc=s.pc+BitVec.ofNat 64 (4*i) := by
  induction i with
  | zero => simp [copyPrefix]
  | succ i ih =>
    change (execInstrBr _ (instr (⟨i,by omega⟩ : Fin 22))).pc=_
    rw [next_pc,ih (by omega),BitVec.add_assoc,show (4:Word)=BitVec.ofNat 64 4 by rfl,←BitVec.ofNat_add]
    congr 2

theorem final_pc (s : MachineState) :
    (copyPrefix s 23).pc=s.pc+120 := by
  change (copyPrefix s 22).pc+signExtend21 32=_
  rw [prefix_pc _ _ (by decide),BitVec.add_assoc]
  rfl

private theorem after_reg (s : MachineState) (i : Fin 23) (r : Reg) (keep : r≠.x31) :
    (execInstrBr s (instr i)).getReg r=s.getReg r := by
  fin_cases i <;> first
    | rfl
    | exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm keep)
    | cases r <;> first | rfl | contradiction

theorem prefix_reg (s : MachineState) (i : Nat) (bound : i≤23) (r : Reg) (keep : r≠.x31) :
    (copyPrefix s i).getReg r=s.getReg r := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (after_reg _ ⟨i,by omega⟩ r keep).trans (ih (by omega))

private theorem access (base offset size : Nat) (fit : base+offset+size≤MEMORY_BYTES)
    (aligned : (base+offset)%size=0) :
    accessValid (BitVec.ofNat 64 base+BitVec.ofNat 64 offset) size=true := by
  have limit : MEMORY_BYTES<2^64 := by decide
  simp only [←BitVec.ofNat_add,accessValid,rangeValid,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base+offset<2^64),Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fit,aligned⟩

private theorem ordinary (s : MachineState) (i : Fin 23) (source target : Nat)
    (src : s.getReg .x7=BitVec.ofNat 64 source) (dst : s.getReg .x21=BitVec.ofNat 64 target)
    (sa : source%8=0) (ta : target%4=2) (gap : source+40≤target) (fit : target+30≤MEMORY_BYTES) :
    ordinaryStep s (.base (instr i))=some (execInstrBr s (instr i)) := by
  have rd (offset : Nat) (off : offset≤24) (al : offset%8=0) :
      accessValid (s.getReg .x7+BitVec.ofNat 64 offset) 8=true := by
    rw [src]; exact access _ _ _ (by omega) (by omega)
  have sh (offset : Nat) (off : offset≤28) (al : offset%2=0) :
      accessValid (s.getReg .x21+BitVec.ofNat 64 offset) 2=true := by
    rw [dst]; exact access _ _ _ (by omega) (by omega)
  have sw (offset : Nat) (off : offset≤26) (al : offset%4=2) :
      accessValid (s.getReg .x21+BitVec.ofNat 64 offset) 4=true := by
    rw [dst]; exact access _ _ _ (by omega) (by omega)
  fin_cases i <;> first
    | rfl
    | apply ite_eq_left; change accessValid _ _ = true
      first | apply rd <;> decide | apply sh <;> decide | apply sw <;> decide

theorem run (image : Image) (start : Nat) (s : MachineState) (source target : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start))
    (src : s.getReg .x7=BitVec.ofNat 64 source) (dst : s.getReg .x21=BitVec.ofNat 64 target)
    (sa : source%8=0) (ta : target%4=2) (gap : source+40≤target) (fit : target+30≤MEMORY_BYTES)
    (fetched : ∀ i : Fin 23, ∀ t : MachineState,
      t.pc=BitVec.ofNat 64 (4096+4*(start+i.val)) → fetch image t=some (.base (instr i)))
    (fuel : Nat) (coins : Bool) :
    execute image (23+fuel) s coins = do
      let result ← execute image fuel (copyPrefix s 23) coins
      return result.charge 23 0 := by
  apply execute_unit_steps (states := copyPrefix s)
  intro i inside
  refine ⟨.base (instr i),fetched ⟨i,inside⟩ _ ?_,?_,?_⟩
  · rw [prefix_pc _ _ (by omega),pc,←BitVec.ofNat_add]
    congr 1
    change 4096+4*start+4*i=4096+4*(start+i)
    omega
  · exact ordinary _ ⟨i,inside⟩ source target
      ((prefix_reg _ _ (by omega) .x7 (by decide)).trans src)
      ((prefix_reg _ _ (by omega) .x21 (by decide)).trans dst) sa ta gap fit
  · have unit (k : Fin 23) : instructionCycles (.base (instr k))=1 := by fin_cases k <;> rfl
    exact unit ⟨i,inside⟩

end CommitGolfCandidate.OpeningSkewCopy
