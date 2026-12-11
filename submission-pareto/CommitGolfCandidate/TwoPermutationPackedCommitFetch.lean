import CommitGolfCandidate.TwoPermutationPackedParentImage

namespace TwoPermutationPrototype.RV64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
attribute [local irreducible] ArtifactEncoding.decode

/-! Generic commit-image fetch lemmas of the 238-bit packed parent phase (split out of the leaf fetch file:
the leaf phase is now the grouped counter-salt scan). -/

def packed_wideCodeWord (index : Nat) : BitVec 32 :=
  if inCode : index < 258100 then Artifact.commitCode.get 32 ⟨index,inCode⟩ else 0

theorem packed_wide_fetch_decoded (state : MachineState) (index : Nat)
    (inCode : index < 258100) (pc : state.pc=BitVec.ofNat 64 (4096+4*index))
    (instruction : Instr)
    (decoded : Manifest.decodeBase (packed_wideCodeWord index)=some instruction) :
    fetch packedWideCommitImage state=some (.base instruction) := by
  have address : state.pc.toNat=4096+4*index := by
    rw [pc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have code : packedWideCommitImage.code=ArtifactEncoding.decode 32 Artifact.commitCode := by
    simp only [packedWideCommitImage]
  have length : index<packedWideCommitImage.code.length := by
    rw [code,ArtifactEncoding.length_decode]
    exact inCode
  have atIndex : packedWideCommitImage.code[index]?=some (Artifact.commitCode.get 32 ⟨index,inCode⟩) := by
    rw [List.getElem?_eq_getElem length,←List.getD_eq_getElem _ _ length,code,
      ArtifactEncoding.getD_decode _ _ _ inCode]
  rw [fetch,address,ite_eq_left (by omega),show (4096+4*index-4096)/4=index by omega,atIndex]
  have base : Manifest.decodeBase (Artifact.commitCode.get 32 ⟨index,inCode⟩)=some instruction := by
    simpa only [packed_wideCodeWord,dite_eq_left inCode] using decoded
  unfold Manifest.decodeBase at base
  cases result : decodeInstruction (Artifact.commitCode.get 32 ⟨index,inCode⟩) with
  | none => simp [result] at base
  | some ins => cases ins <;> simp_all

private theorem packed_wide_parent_setup_decoded : ∀ i : Fin 4,
    Manifest.decodeBase (packed_wideCodeWord (45129+i.val))=
      some ((parentSetupOps[i.val+1]?).getD .EBREAK) := by decide +kernel

/-- Word 45128 jumps to the leaf truncation pass; the other four parent-setup
instructions stay at words 45129..45132. -/
theorem packed_wide_fetch_parent_setup (i : Fin 4) (state : MachineState)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(45129+i.val))) :
    fetch packedWideCommitImage state=some (.base ((parentSetupOps[i.val+1]?).getD .EBREAK)) := by
  have fits : 45129+i.val<258100 := by have := i.isLt; omega
  exact packed_wide_fetch_decoded state _ fits pc _ (packed_wide_parent_setup_decoded i)


theorem packed_wide_parent_setup_ready (state : MachineState) (atSetup : state.pc=184608)
    (selector : state.getReg .x5=0) (heap : state.getReg .x9=4294971424)
    (stride : state.getReg .x19=536870912)
    (stop : state.getReg .x21=wordAddress (leafDest (2^24))) :
    ParentRegs (parentSetup state 5) (2^24-1) ∧ (parentSetup state 5).pc=184628 ∧
      (parentSetup state 5).getReg .x8=state.getReg .x8 := by
  refine ⟨⟨?_,?_,selector,rfl,rfl,heap⟩,?_,rfl⟩
  · change state.getReg .x21+signExtend12 4032=_
    rw [stop]
    rfl
  · change state.getReg .x21-state.getReg .x19+signExtend12 4064=_
    rw [stop,stride]
    rfl
  · change state.pc+4+4+4+4+4=_
    rw [atSetup]
    rfl

end TwoPermutationPrototype.RV64
