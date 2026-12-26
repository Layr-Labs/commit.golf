import CommitGolfCandidate.ReconstructedOpeningQuery

namespace CommitGolfCandidate.Reconstruction.OpeningReply
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 LeafModel LeafSteps CommitWindows
open TwoPermutationPrototype.RV64 OpeningOps OpeningQuery
open TwoPermutationPrototype (window writeWindow writeWord)
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
attribute [local irreducible] ArtifactEncoding.decode Riscv.execute

abbrev replyBase : Nat := 8589934272

def loaded (s : MachineState) : Model := ⟨s.getReg,memoryView s⟩
theorem fits (s : MachineState) : Fits s (loaded s) := ⟨fun _ => rfl,fun _ _ => rfl⟩

def firstIndex (ps : Positions) (positive : 0<ps.card) : Index := (ps.sort (·≤·))[0]'(by simpa using positive)

private theorem index_word (s : MachineState) (v : Word)
    (h : s.getMem (BitVec.ofNat 64 (5905584160+8*0))=v) :
    (loaded s).mem (indexWord 0)=v := h

theorem first_entry (trap : CommitStorage.Trapdoor) (ps : Positions) (pos : 0<ps.card) :
    Entry (loaded (HonestInputs.first trap ps)) 0 (firstIndex ps pos) := by
  have setup := HonestOpeningStart.entry_registers (HonestInputs.body trap ps)
  have extra := HonestOpeningStart.entry_constants (HonestInputs.body trap ps)
  refine ⟨by decide,rfl,setup.2.2.1,extra.2.1,extra.1,?_,?_,?_,?_⟩
  · exact index_word _ (BitVec.ofNat 64 (firstIndex ps pos).val) (HonestInputs.first_index trap ps 0 pos)
  · rfl
  · rfl
  · rfl

end CommitGolfCandidate.Reconstruction.OpeningReply
