import CommitGolfCandidate.W64OpeningCode
import CommitGolfCandidate.GroupOpenSetup

namespace CommitGolfCandidate.W64.OpeningCode
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] execute ArtifactEncoding.decode
attribute [local simp] Opening.getReg_setReg Opening.getReg_setMem MachineState.getReg_setPC
attribute [local simp] GroupedOpening.setup_pc_setPC GroupedOpening.setup_zero
private abbrev im := Artifact.submission.image .opening
def entryOps := [.JAL .x0 49324] ++ prologue
def entryState (s : MachineState) (n : Nat) := (entryOps.take n).foldl execInstrBr s

private theorem entry_pc (s : MachineState) (initial : s.pc=4096) (nz : s.getReg .x16 ≠ 0#64)
    (i : Nat) (bound : i≤27) :
    (entryState s i).pc=wordPC (if i=0 then 0 else 12330+i) := by
  interval_cases i <;>
    simp [entryState,entryOps,prologue,execInstrBr,initial,nz,beq_iff_eq,wordPC,signExtend13,signExtend21] <;> rfl

private theorem decodedBase (w : BitVec 32) (op : Instr) (h : Manifest.decodeBase w=some op) :
    decodeInstruction w=some (.base op) := by
  unfold Manifest.decodeBase at h
  cases e : decodeInstruction w with
  | none => simp [e] at h
  | some v => cases v <;> simp_all

private def indexOf (i : Nat) := if i=0 then 0 else 12330+i
private theorem entryWords : ∀ i : Fin 27, Manifest.decodeBase (Artifact.openingCode.get 32
    ⟨indexOf i.val,by unfold indexOf;split <;> have := i.isLt <;> omega⟩)=some (entryOps[i.val]?.getD .EBREAK) := by
  decide +kernel

private theorem entryFetch (s : MachineState) (i : Nat) (hi : i<27) (pc : s.pc=wordPC (indexOf i)) :
    fetch im s=some (.base (entryOps[i]?.getD .EBREAK)) := by
  have bound : indexOf i<12610 := by unfold indexOf;split <;> omega
  exact (W64.fetched im Artifact.openingCode rfl s (indexOf i) bound (by omega) pc).trans
    (decodedBase _ _ (entryWords ⟨i,hi⟩))

theorem enter (s : MachineState) (initial : s.pc=4096) (nz : s.getReg .x16 ≠ 0#64) (fuel : Nat) :
    execute im (27+fuel) s true = (do let z ← execute im fuel (entryState s 27) true;return z.charge 27 0) := by
  apply execute_unit_steps (states := entryState s)
  intro i h
  refine ⟨.base (entryOps[i]?.getD .EBREAK),?_,?_,?_⟩
  · exact entryFetch _ i h (entry_pc s initial nz i (by omega))
  · have valid : memoryArgumentsValid (entryState s i) (entryOps[i]?.getD .EBREAK)=true := by
      interval_cases i <;> change memoryArgumentsValid _ _ = true <;>
        simp [entryOps,prologue,memoryArgumentsValid,memAccess] <;> decide
    interval_cases i <;> simp only [entryOps,prologue,List.cons_append,List.nil_append,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at valid ⊢ <;>
      simp only [ordinaryStep,valid,ite_true] <;> rfl
  · interval_cases i <;> rfl

theorem entry_regs (s : MachineState) (initial : s.pc=4096) (nz : s.getReg .x16 ≠ 0#64) :
    let t := entryState s 27
    t.pc=wordPC 12357 ∧ t.getReg .x9=4831842472 ∧ t.getReg .x18=4299165728 ∧
    t.getReg .x22=4362080288 ∧ t.getReg .x23=4328525856 ∧ t.getReg .x24=4311748640 ∧ t.getReg .x25=4303360032 ∧ t.getReg .x19=2048 ∧
    t.getReg .x31=(s.getReg .x16 <<< (3:Nat))+s.getReg .x13 ∧ t.getReg .x21=s.getReg .x13 ∧
    t.getReg .x11=64 ∧ t.getReg .x13=0 ∧ t.getReg .x5=s.getReg .x5 := by
  have p := entry_pc s initial nz 27 (by decide)
  refine ⟨p,?_⟩
  simp [entryState,entryOps,prologue,execInstrBr,nz,beq_iff_eq,signExtend12] <;> decide

/-- Donor row 713 (`s0 = a3`) is done in the prologue; the replay never writes `s0`. -/
theorem entry_s0 (s : MachineState) (nz : s.getReg .x16 ≠ 0#64) :
    (entryState s 27).getReg .x8=s.getReg .x13 := by
  simp [entryState,entryOps,prologue,execInstrBr,nz,beq_iff_eq,signExtend12]

theorem saved_abi (s : MachineState) (nz : s.getReg .x16 ≠ 0#64) :
    (entryState s 27).getMem 96=s.getReg .x12 := by
  simp [entryState,entryOps,prologue,execInstrBr,nz,beq_iff_eq,signExtend12] <;> rfl

end CommitGolfCandidate.W64.OpeningCode
