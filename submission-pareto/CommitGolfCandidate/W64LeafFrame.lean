import CommitGolfCandidate.GroupedSeed
import CommitGolfCandidate.W64Frame

namespace CommitGolfCandidate.W64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Grouped TwoPermutationPrototype.RV64
open TwoPermutationPrototype.QuartetCommit (qSalt qLeaf qSource)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000

/-- All retained and borrowed root words are beyond the message window of the last
leaf and below even the earliest quartet write. -/
theorem packet_keeps_arena (o : Oracle) (regs : Reg → Word) (mem : Memory) (i w : Nat)
    (hi : i<N) (lo : 537133572≤w) (top : w<537395784) :
    packetMem o regs mem i w=mem w := by
  have src : 537395784≤qSource (i/4) := by unfold qSource;split <;> omega
  have frame := packet_frame o regs mem i w hi
    (by unfold qSalt;omega) (Or.inr (by unfold N at hi;unfold msgWord;omega))
    (Or.inl (by unfold qLeaf;omega))
  unfold packetMem
  split
  · rw [window_outside _ _ _ _ (Or.inl (by unfold replyWord;omega))]
    exact frame
  · exact frame

theorem fixed_leaf_keeps_arena (o : Oracle) (s : MachineState) (i w : Nat)
    (hi : i<N) (r : PacketRegs s i) (lo : 537133572≤w) (top : w<537395784) :
    memoryView (fixedLeaf o s i) w=memoryView s w := by
  let v : View := ⟨s.getReg,memoryView s⟩
  have m := matches_ops o s v _ (walk_post _ _ _ (packet_walk _ i hi r)).1 (matches_initial s)
  change memoryView ((plan i).foldl (fixedStep o) s) w=_
  rw [m.2 w (by omega),plan_meaning]
  exact packet_keeps_arena o _ _ i w hi lo top

theorem scan_keeps_arena (o : Oracle) (s : MachineState) (count i w : Nat) (b : i+count ≤ N)
    (r : Live s i) (lo : 537133572≤w) (top : w<537395784) :
    memoryView (fixedScan o count i s) w=memoryView s w := by
  induction count generalizing i s with
  | zero => rfl
  | succ count ih =>
    rw [fixedScan,ih (fixedLeaf o s i) (i+1) (by omega)
      (step_live s i (by omega) r _ (fixed_leaf_supported o s i))]
    exact fixed_leaf_keeps_arena o s i w (by omega) r.toPacketRegs lo top

end CommitGolfCandidate.W64
