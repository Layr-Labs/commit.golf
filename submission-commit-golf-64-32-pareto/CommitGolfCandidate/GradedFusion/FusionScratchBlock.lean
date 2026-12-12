import CommitGolfCandidate.F64BMemStep
import CommitGolfCandidate.F64BFirstPairs

namespace CommitGolfCandidate.F64.BBottom
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.RV64.C3Leaves (memoryView_congr)
open CommitGolfCandidate (read_buffer_memory_congr read_buffer_slice initial_input_byte inputByte aligned_byte)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

theorem macroLowFrame (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState) (inv : LoopRegsB s m)
    (ws : List PairWord) (hlen : ws.length = 4096) (i : Nat) (low : i < 8) :
    memoryView (macroStep o m s ws) i = memoryView s i := by
  let u := BFirstPairs.leafBlockDet o m s ws
  have lf := BFirstPairs.leafBlockDet_facts o m hm s ws hlen inv.x10 inv.x20
  have ps := postStep_spec o m hm (trivialLeaves u m) u lf.1 lf.2.1
    ((lf.2.2.2.2.2.1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x8)
    ((lf.2.2.2.2.2.1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x9)
    lf.2.2.2.2.1
    ((lf.2.2.2.2.2.1 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x17)
    lf.2.2.1 lf.2.2.2.1
    ((lf.2.2.2.2.2.1 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x21)
    ((lf.2.2.2.2.2.1 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x22)
    ((lf.2.2.2.2.2.1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x27)
    (trivialLeaves_ok u m)
  have leafFrame := lf.2.2.2.2.2.2.2 i (by omega) (by
    intro k hk p hp
    unfold pairR msgR E0 D0 replyW
    omega)
  have parentFrame := ps.2.2.2.2.2.1 (8*i) 8 (by omega)
    (Or.inl (by unfold BPostorder.groupArena tdBase; omega))
  exact (TwoPermutationPrototype.PackedOpening.read_one_word _ i).symm.trans
    (parentFrame.trans ((TwoPermutationPrototype.PackedOpening.read_one_word _ i).trans leafFrame))
end CommitGolfCandidate.F64.BBottom
