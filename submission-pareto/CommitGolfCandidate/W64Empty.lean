import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.GroupOpenSetup

namespace CommitGolfCandidate.W64.Empty
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype
open TwoPermutationPrototype.Grouped (wordPC)

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] ArtifactEncoding.decode execute
attribute [local simp] Opening.getReg_setReg MachineState.getReg_setPC

private abbrev img := Artifact.submission.image .opening
private def pcs : List Nat := [0,12331,12640,12641,1,2,3,709,710,711,712]
private def ops : List Instr :=
  [.JAL .x0 49324, .BEQ .x16 .x0 1236, .ADDI .x20 .x15 0, .JAL .x0 2046592,
   .ADDI .x21 .x15 0, .BNE .x16 .x0 2844, .JAL .x0 2824, .SUB .x11 .x21 .x20,
   .ADDI .x5 .x0 1, .ADDI .x10 .x0 0, .ECALL]

private def pref (s : MachineState) (i : Nat) := ((ops.take i).foldl execInstrBr s)

private def word (j : Nat) : BitVec 32 :=
  if h : j < 12702 then Artifact.openingCode.get 32 ⟨j,h⟩ else 0

private theorem codes : ∀ i : Fin 11,
    TwoPermutationPrototype.RV64.Manifest.decodeBase (word (pcs[i.val]?.getD 0)) = some (ops[i.val]?.getD .EBREAK) := by
  decide +kernel

private theorem fetchedOp (i : Nat) (bound : i<11) (s : MachineState) (pc : s.pc=wordPC (pcs[i]?.getD 0)) :
    fetch img s=some (.base (ops[i]?.getD .EBREAK)) := by
  have h : pcs[i]?.getD 0 < 12702 := by interval_cases i <;> decide
  rw [fetched img Artifact.openingCode rfl s _ h (by omega) pc]
  have base := codes ⟨i,bound⟩
  simp only [Fin.val_mk,word,dite_eq_left h,TwoPermutationPrototype.RV64.Manifest.decodeBase] at base
  cases eq : decodeInstruction (Artifact.openingCode.get 32 ⟨pcs[i]?.getD 0,h⟩) with
  | none => simp [eq] at base
  | some op => cases op <;> simp_all

private theorem arguments (s : MachineState) (pc : s.pc=4096) (empty : s.getReg .x16=0) (i : Nat) (h : i<11) :
    (pref s i).pc=wordPC (pcs[i]?.getD 0) := by
  have zero (t : MachineState) : t.getReg .x0=0 := rfl
  interval_cases i <;>
    simp [pref,ops,pcs,execInstrBr,wordPC,signExtend12,signExtend13,signExtend21,
      GroupedOpening.setup_pc_setPC,Opening.getReg_setReg,pc,empty,zero,beq_iff_eq] <;> rfl

theorem empty_run (s : MachineState) (pc : s.pc=4096) (empty : s.getReg .x16=0) (fuel : Nat) :
    execute img (11+fuel) s true = pure ⟨.success,pref s 10,11,0⟩ := by
  have ranPrefix : execute img (10+(fuel+1)) s true =
      (do let z ← execute img (fuel+1) (pref s 10) true;return z.charge 10 0) := by
    apply execute_unit_steps (states := pref s)
    intro i hi
    refine ⟨.base (ops[i]?.getD .EBREAK), fetchedOp i (by omega) _ (arguments s pc empty i (by omega)), ?_, ?_⟩
    · interval_cases i <;> rfl
    · interval_cases i <;> rfl
  have halt := fetchedOp 10 (by decide) _ (arguments s pc empty 10 (by decide))
  change fetch img (pref s 10)=some (.base .ECALL) at halt
  have zero (t : MachineState) : t.getReg .x0 = 0 := rfl
  have t0 : (pref s 10).getReg .x5=1 := by simp [pref,ops,execInstrBr,Opening.getReg_setReg,signExtend12,beq_iff_eq,zero,empty]
  have a0 : (pref s 10).getReg .x10=0 := by simp [pref,ops,execInstrBr,Opening.getReg_setReg,signExtend12,beq_iff_eq,zero,empty]
  rw [show 11+fuel=10+(fuel+1) by omega,ranPrefix]
  simp [execute,halt,t0,a0,Execution.charge]

theorem empty_length (s : MachineState) (empty : s.getReg .x16 = 0) : (pref s 10).getReg .x11=0 := by
  have zero (t : MachineState) : t.getReg .x0 = 0 := rfl
  simp [pref,ops,execInstrBr,Opening.getReg_setReg,signExtend12,beq_iff_eq,zero,empty]

end CommitGolfCandidate.W64.Empty
