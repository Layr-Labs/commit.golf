import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.TwoPermutationRoot

namespace CommitGolfCandidate.W64
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
set_option Elab.async false
set_option autoImplicit false
attribute [local irreducible] ArtifactEncoding.decode execute
private abbrev commitImg := Artifact.submission.image .commit
private def finalOps := rootOps ++ [.ECALL]
private theorem code : ∀ j : Fin 11, Manifest.decodeBase
    (Artifact.commitCode.get 32 ⟨236889+j.val,by have := j.isLt;omega⟩) = some (finalOps[j.val]?.getD .EBREAK) := by
  decide +kernel

private theorem site (s : MachineState) (j : Nat) (bound : j<11) (pc : s.pc=wordPC (236889+j)) :
    fetch commitImg s=some (.base (finalOps[j]?.getD .EBREAK)) := by
  rw [fetched commitImg Artifact.commitCode rfl s _ (by omega) (by omega) pc]
  have d := code ⟨j,bound⟩
  simp only [Fin.val_mk,Manifest.decodeBase] at d
  cases eq : decodeInstruction (Artifact.commitCode.get 32 ⟨236889+j,by omega⟩) with
  | none => simp [eq] at d
  | some op => cases op <;> simp_all

private theorem root_access (s : MachineState) (heap : s.getReg .x9=4294971424)
    (out : s.getReg .x8=4294971392) (i : Nat) (hi : i<10) :
    memoryArgumentsValid (rootPrefix s i) ((rootOps[i]?).getD .EBREAK) = true := by
  interval_cases i
  · change accessValid (s.getReg .x9+32) 8=true;rw [heap];decide
  · change accessValid (s.getReg .x8+0) 8=true;rw [out];decide
  · change accessValid (s.getReg .x9+40) 8=true;rw [heap];decide
  · change accessValid (s.getReg .x8+8) 8=true;rw [out];decide
  · change accessValid (s.getReg .x9+48) 8=true;rw [heap];decide
  · change accessValid (s.getReg .x8+16) 8=true;rw [out];decide
  · change accessValid (s.getReg .x9+56) 8=true;rw [heap];decide
  · change accessValid (s.getReg .x8+24) 8=true;rw [out];decide
  · rfl
  · rfl

theorem execute_root_copy (s : MachineState) (pc : s.pc=wordPC 236889) (heap : s.getReg .x9=4294971424)
    (out : s.getReg .x8=4294971392) (fuel : Nat) :
    execute commitImg (11+fuel) s true = pure ⟨.success,rootPrefix s 10,11,0⟩ := by
  have body (left : Nat) :
      execute commitImg (10+left) s true =
        (do let result ← execute commitImg left (rootPrefix s 10) true
            return result.charge 10 0) := by
    apply execute_unit_steps (states := rootPrefix s)
    intro i inside
    refine ⟨.base ((rootOps[i]?).getD .EBREAK),?_,?_,?_⟩
    · have p : (rootPrefix s i).pc=wordPC (236889+i) := by
        interval_cases i <;> simp [rootPrefix,rootOps,execInstrBr,MachineState.setPC,pc,wordPC] <;> rfl
      have f := site _ i (by omega) p
      have hin : i < rootOps.length := inside
      simpa only [finalOps,List.getElem?_append_left hin] using f
    · have access := root_access s heap out i inside
      interval_cases i <;>
        simp only [rootOps,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at access ⊢ <;>
        simp only [ordinaryStep,access,↓reduceIte] <;> rfl
    · interval_cases i <;> rfl
  have endpc : (rootPrefix s 10).pc=wordPC (236889+10) := by
    change s.pc+4+4+4+4+4+4+4+4+4+4=_
    rw [pc];rfl
  have fetched : fetch commitImg (rootPrefix s 10)=some (.base .ECALL) := site _ 10 (by decide) endpc
  have halt : (rootPrefix s 10).getReg .x5=1 := rfl
  have success : (rootPrefix s 10).getReg .x10=0 := rfl
  rw [show 11+fuel=10+(fuel+1) by omega,body,execute,fetched]
  simp only [halt,success];rfl

end CommitGolfCandidate.W64
