import CommitGolfCandidate.GradedFusion.FusionSparse
import CommitGolfCandidate.GradedFusion.FusionVirtual

namespace GradedFusion.Honest
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate CommitGolfCandidate.F64 GradedFusion.Opening
open TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

def storedTD (R : MachineState) : TD := readBuffer R tdBase tdBytes

theorem loadedSlice (R : MachineState) (P : Positions) (off bytes : Nat) (fit : off+bytes ≤ tdBytes) :
    readBuffer (savedState (init (storedTD R) P)) (tdBase+off) bytes = readBuffer R (tdBase+off) bytes := by
  have mem := (savedRegisters (init (storedTD R) P)).2.1
  have layout : TwoPermutationPrototype.Opening.OpeningLayout CommitGolf.Artifact.submission := ⟨rfl,rfl,rfl,rfl⟩
  have ins := TwoPermutationPrototype.Opening.input_trapdoor_slice _ layout (storedTD R) P off bytes fit
  exact (read_buffer_memory_congr _ _ mem _ _).trans (ins.trans (read_buffer_slice R tdBase tdBytes off bytes fit))

theorem loadedNodes (o : Oracle) (m : Message) (salts : CompleteSaltTape) (R : MachineState)
    (expected : Nat → BitVec 256)
    (high : ∀ n, 0<n → n<2^19 → readBuffer R (tdBase+32*n) 32=expected n)
    (low : ∀ n, 2^19≤n → n<LENGTH → heap referenceB o m salts n=expected n)
    (reps : ∀ i : Index, readBuffer R (tdBase+replyOffset+200*i.val) 200 = reply o m salts i)
    (P : Positions) (t : MachineState)
    (fix : Rebuilt .B (parent .B o.compression) P (savedState (init (storedTD R) P)) t) :
    (∀ n, BReader.readable P n → readBuffer t (tdBase+32*n) 32=expected n) ∧
      ∀ i : Index, readBuffer t (tdBase+replyOffset+200*i.val) 200=reply o m salts i := by
  let pre := savedState (init (storedTD R) P)
  have fit (i : Index) : replyOffset+200*i.val+200 ≤ tdBytes := by
    have bound : i.val < 16777216 := i.isLt
    unfold replyOffset tdBytes; omega
  have rp (i : Index) : readBuffer pre (tdBase+replyOffset+200*i.val) 200=reply o m salts i := by
    have h := loadedSlice R P (replyOffset+200*i.val) 200 (fit i)
    rw [← Nat.add_assoc] at h
    exact h.trans (reps i)
  constructor
  · apply readableAfter o m salts P pre t fix expected _ low
    · intro i
      change (readBuffer pre tdBase tdBytes).extractLsb' (8*(replyOffset+200*i.val)) (8*200) = _
      rw [read_buffer_slice pre tdBase tdBytes _ _ (fit i),←Nat.add_assoc]
      exact rp i
    · intro n pos hi
      exact (loadedSlice R P (32*n) 32 (by unfold tdBytes; omega)).trans (high n pos hi)
  · exact repliesAfter o m salts P pre t fix rp

end GradedFusion.Honest
