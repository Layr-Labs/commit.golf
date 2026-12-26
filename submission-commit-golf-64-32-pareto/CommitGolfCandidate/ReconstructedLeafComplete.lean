import CommitGolfCandidate.ReconstructedLeafTrace
import CommitGolfCandidate.ReconstructedYLeafTile

namespace CommitGolfCandidate.Reconstruction.LeafTrace
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64
open LeafModel LeafContent CommitBlocks CommitSetup

/-- The actual commitment executes all 16,777,216 Y leaves from the sampled table (8192 tiles of
45,096 words plus 3 loop-control words, minus the final jump: 8192*45099-1 = 369,451,007 steps)
and enters the parent loop at word 53528 with every leaf, parent work area and table word accounted for.
Model: the F1 `LeafTrace.leaves` proof (lane F worker A: `ReconstructedF1Leaf*`), with each tile split into
phase A (`LeafCode.aOps`, compressions, `x13 = 0`) and phase B (`LeafCode.bBody`, permutation). -/
theorem leaves (o : Oracle) (msg : Message) (r : BitVec (128*LENGTH)) :
    ∃ s m, CommitExact.Segment o im 369451007 (startState msg r) s ∧ Fits s m ∧
      s.pc=addr 53528 ∧ s.getReg .x5=0 ∧ s.getReg .x20=0 ∧
      Prefix o (CommitKey.key r) msg LENGTH m.mem := by
  obtain ⟨s,m,history,h⟩ := YLeafTile.reach o msg r 8191 (by decide)
  obtain ⟨t,n,tail,fits,pc,five,twenty,pre⟩ := YLeafTile.tile_finish h
  have full := CommitExact.compose history tail
  rw [YLeafTile.total_steps] at full
  rw [YLeafTile.total_leaves] at pre
  exact ⟨t,n,full,fits,pc,five,twenty,pre⟩

end CommitGolfCandidate.Reconstruction.LeafTrace
