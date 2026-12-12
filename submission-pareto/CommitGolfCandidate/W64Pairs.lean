import CommitGolfCandidate.W64Reconstruction
import CommitGolfCandidate.K3CUUnits

namespace CommitGolfCandidate.W64
open CommitGolf TwoPermutationPrototype TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.Grouped
set_option autoImplicit false
set_option Elab.async false

/-- The read at word 12355, before adding the group's local pair displacement. -/
def serializedPair {w : Nat} (td : BitVec w) (u : Nat) :=
  td.extractLsb' (8*(536870912+2048*u+136)) 512

theorem evenOffset (u : Nat) : groupReplyOffset (2*u)=536870912+2048*u+168 := by
  unfold groupReplyOffset groupReplyWord unitBase unitFirst cellFirst unitStride trapdoorBase
  split <;> omega

theorem oddOffset (u : Nat) : groupReplyOffset (2*u+1)=536870912+2048*u-32 := by
  unfold groupReplyOffset groupReplyWord unitBase unitFirst cellFirst unitStride trapdoorBase
  split <;> omega

theorem pairSlices {w : Nat} (td : BitVec w) (u : Nat) :
    serializedPair td u =
      (trapdoorGroupReply td (2*u)).extractLsb' 0 256 ++
      (trapdoorGroupReply td (2*u+1)).extractLsb' 1344 256 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [serializedPair,trapdoorGroupReply,evenOffset,oddOffset,
    BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
  by_cases low : b<256
  · have within : 1344+b < 1600 := by omega
    simp only [low, within, show b<512 from hb, ite_true, decide_true, Bool.true_and]
    exact congrArg td.getLsbD (by omega)
  · have within : b-256<256 := by omega
    have reply : b-256<1600 := by omega
    simp only [low, within, reply, show b<512 from hb, Nat.zero_add, ite_false, decide_true, Bool.true_and]
    exact congrArg td.getLsbD (by omega)

theorem pairHeap {w : Nat} (td : BitVec w) (o : Oracle) (msg : Message) (salts : CompleteSaltTape)
    (rep : ∀ g, g<4194304 → trapdoorGroupReply td g = o.permutation (quartetEncode
      (Quartet.quartetPayload (pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) msg salts) g)))
    (u : Nat) (hu : u<2097152) :
    serializedPair td u = Replay.children (QuartetCommit.physicalHeap o msg salts) (2097152+u) := by
  have odd : (2*u+1) ^^^ 1 = 2*u := by rw [Quartet.xor_one_cases];split <;> omega
  have even : (2*u) ^^^ 1 = 2*u+1 := by rw [Quartet.xor_one_cases];split <;> omega
  rw [pairSlices, rep _ (by omega), rep _ (by omega),Replay.children,
    show 2*(2097152+u)+1=4194304+(2*u+1) by omega,
    show 2*(2097152+u)=4194304+2*u by omega,
    QuartetCommit.physical_heap_leaf _ _ _ _ (by omega),
    QuartetCommit.physical_heap_leaf _ _ _ _ (by omega),odd,even,
    quartet_node_even (show (2*u)%2=0 by omega), quartet_node_odd (show (2*u+1)%2=1 by omega)]
  rfl

end CommitGolfCandidate.W64
