import CommitGolfCandidate.W64GroupValue
import CommitGolfCandidate.GroupedSeededLeaves
import CommitGolfCandidate.K3CUSerial

namespace CommitGolfCandidate.W64.Block
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Node Group Slots
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
attribute [local irreducible] readBuffer QuartetCommit.physicalHeap seededLeaves fixedScan

theorem completed_pair (o : Oracle) (msg : Message) (key : Key) (s : MachineState) (n u : Nat)
    (good : Good o key msg s.getReg (memoryView s) n) (done : 8*u+8≤n) (hu : u<2097152) :
    let heap:=QuartetCommit.physicalHeap o msg (chainSalts o key)
    readBuffer s (8*unitBase u) 64 = heap (4194304+(2*u+1)) ++ heap (4194304+2*u) := by
  intro heap
  let ref := memoryView (seededLeaves o msg key)
  have ready := seeded_tail_ready o msg key
  have pairs := unit_pairs o msg (chainSalts o key) key ref ready
  have same (g : Nat) (hg : 4*g+4≤n) (lim : g<4194304) (j : Fin 25) :
      memoryView s (groupReplyWord g+j.val)=ref (groupReplyWord g+j.val) := by
    have a := congrFun (good.cells.replies g hg) j
    have b := congrFun (ready.replies g lim) j
    change memoryView s (replyWord g+j.val)=_ at a
    change ref (groupReplyWord g+j.val)=_ at b
    rw [reply_word_eq] at b ⊢
    rw [quartet_reply_model] at a
    exact a.trans b.symm
  apply aligned_buffer_eq _ _ _ (by decide)
  intro j hj
  refine Eq.trans ?_ (pairs u hu j hj)
  by_cases low : j<4
  · have a : groupReplyWord (2*u+1)=unitBase u-21 := by
      unfold groupReplyWord;rw [ite_eq_right (by omega),show (2*u+1)/2=u by omega]
    have at_ : unitBase u+j=groupReplyWord (2*u+1)+(21+j) := by rw [a];unfold unitBase unitFirst cellFirst;omega
    rw [at_];exact same _ (by omega) (by omega) ⟨21+j,by omega⟩
  · have a : groupReplyWord (2*u)=unitBase u+4 := by
      unfold groupReplyWord;rw [ite_eq_left (by omega),show 2*u/2=u by omega]
    have at_ : unitBase u+j=groupReplyWord (2*u)+(j-4) := by rw [a];omega
    rw [at_];exact same _ (by omega) (by omega) ⟨j-4,by change j<8 at hj;omega⟩

theorem completed_inputs (o : Oracle) (msg : Message) (key : Key) (s : MachineState) (b lane n : Nat)
    (hb : b<1024) (hl : lane<64) (low : 32≤n) (high : n<64)
    (bound : Nat) (good : Good o key msg s.getReg (memoryView s) bound) (enough : 16384*(b+1)≤bound) :
    let g := 65536+64*b+lane
    readBuffer s (unitAddr g n) 64 =
      Replay.children (QuartetCommit.physicalHeap o msg (chainSalts o key)) (indexAt g n) := by
  intro g
  let u := 32*(g-65536)+(n-32)
  have h := completed_pair o msg key s _ u good (by dsimp [u,g];omega) (by dsimp [u,g];omega)
  have ptr : unitAddr g n=8*unitBase u := by
    unfold unitAddr replyStart u unitBase unitStride;omega
  have ix : indexAt g n=32*g+(n-32) := by unfold indexAt;split_ifs <;> dsimp only <;> omega
  rw [ptr,h,Replay.children,ix]
  rw [show 4194304+(2*u+1)=2*(32*g+(n-32))+1 by dsimp [u,g];omega,
      show 4194304+2*u=2*(32*g+(n-32)) by dsimp [u,g];omega]

end CommitGolfCandidate.W64.Block
