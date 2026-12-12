import CommitGolfCandidate.W64ReplayCore
import CommitGolfCandidate.W64WriterContext
import CommitGolfCandidate.W64VirtualBase

set_option pp.maxSteps 180

-- W64WriterSnapshot
namespace CommitGolfCandidate.W64.Snapshot
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening
open ReplayStep
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] readBuffer writeBits ArtifactEncoding.decode virtualTd

private abbrev VT := BitVec (8*GroupedOpening.actual.sizes.trapdoor)

def origin (td : VT) (p : Positions) := GroupedOpening.actual.initialState .opening (td,p)

private theorem input_outside (td td' : VT) (p : Positions) (a : Nat)
    (apart : a< GroupedOpening.trapdoorBase ∨ GroupedOpening.trapdoorBase+GroupedOpening.trapdoorBytes≤ a) :
    inputByte GroupedOpening.actual .opening (td,p) a=inputByte GroupedOpening.actual .opening (td',p) a := by
  have gone : ¬(GroupedOpening.actual.layout.trapdoor≤ a ∧ a< GroupedOpening.actual.layout.trapdoor+
      (8*GroupedOpening.actual.sizes.trapdoor+7)/8) := by
    rw [actual_layout.trapdoor,actual_layout.trapdoorSize];omega
  simp only [inputByte,Submission.inputBuffers,fixedBuffer,List.find?_cons,gone,decide_false,Bool.false_eq_true,ite_false]

private theorem word_outside (td td' : VT) (p : Positions) (a : Nat) (hi : a<2^64)
    (apart : a+8≤ GroupedOpening.trapdoorBase ∨ GroupedOpening.trapdoorBase+GroupedOpening.trapdoorBytes≤ a) :
    (origin td p).getMem (BitVec.ofNat 64 a)=(origin td' p).getMem (BitVec.ofNat 64 a) := by
  unfold origin
  rw [initial_input_word GroupedOpening.actual .opening (td,p) a hi,initial_input_word GroupedOpening.actual .opening (td',p) a hi]
  apply congrArg (BitVec.ofNat 64);apply Finset.sum_congr rfl
  intro j hj;rw [input_outside td td' p _ (by have := Finset.mem_range.mp hj;omega)]

theorem memory (s : MachineState) (td : VT) (p : Positions) (frame : ∀ a : Nat, a<2^64 → a%8=0 →
    (a<80 ∨ 112≤ a) → (a+8≤ GroupedOpening.trapdoorBase ∨ GroupedOpening.trapdoorBase+GroupedOpening.trapdoorBytes≤ a) →
    s.getMem (BitVec.ofNat 64 a)=(origin td p).getMem (BitVec.ofNat 64 a)) :
    ∀ w : Word, WriterFrame.visible w → s.getMem w=(origin (virtualTd s) p).getMem w := by
  intro w visible
  let a:=w.toNat
  have rep : BitVec.ofNat 64 a=w := by simpa [a] using BitVec.ofNat_toNat 64 w
  have hi : a<2^64 := w.isLt
  have alg : a%8=0 := visible.1
  rw [←rep]
  by_cases within : GroupedOpening.trapdoorBase≤ a ∧ a< GroupedOpening.trapdoorBase+GroupedOpening.trapdoorBytes
  · let off:=a-GroupedOpening.trapdoorBase
    have eq : GroupedOpening.trapdoorBase+off=a := by dsimp [off];omega
    have fit : off+8≤ GroupedOpening.trapdoorBytes := by
      have a0 : GroupedOpening.trapdoorBase%8=0 := by decide
      have n0 : GroupedOpening.trapdoorBytes%8=0 := by decide
      dsimp [off];omega
    have src:=input_trapdoor_slice GroupedOpening.actual actual_layout (virtualTd s) p off 8 fit
    have dst:=virtual_slice s off 8 (by rwa [actual_layout.trapdoorSize])
    rw [eq] at src dst
    exact (word_at s a alg).symm.trans (dst.symm.trans (src.symm.trans (word_at _ a alg)))
  · have sep : a+8≤ GroupedOpening.trapdoorBase ∨ GroupedOpening.trapdoorBase+GroupedOpening.trapdoorBytes≤ a := by
      have a0 : GroupedOpening.trapdoorBase%8=0 := by decide
      omega
    exact (frame a hi alg visible.2 sep).trans (word_outside td (virtualTd s) p a hi sep)

theorem node (s : MachineState) (n : Nat) (hi : n<4194304) :
    (virtualTd s).extractLsb' (256*n) 256=nodeDigest s n := by
  have h:=virtual_slice s (32*n) 32 (by rw [actual_layout.trapdoorSize];change 32*n+32≤5100273664;omega)
  rw [show 8*(32*n)=256*n by omega] at h
  apply h.trans
  apply congrArg (fun a => readBuffer s a 32)
  rw [show GroupedOpening.trapdoorBase=4294971424 by decide];unfold treeWord;omega

private theorem word_slice_bit {w : Nat} (u v : BitVec w) (start len j : Nat) (small : j< len)
    (eq : u.extractLsb' start len=v.extractLsb' start len) :
    u.getLsbD (start+j)=v.getLsbD (start+j) := by
  have h:=congrArg (fun z : BitVec len => z.getLsbD j) eq
  simpa only [BitVec.getLsbD_extractLsb',small,decide_true,Bool.true_and] using h

theorem virtual_eq (o : Oracle) (td : TD) (p : Positions) (s : MachineState)
    (nodes : ∀ n, n<4194304 → nodeDigest s n=replayHeap o td (p.sort (· ≤ ·)) n)
    (high : ∀ q : Nat, 256*4194304≤64*q → 64*q+64≤40802189312 →
      (virtualTd s).extractLsb' (64*q) 64=td.extractLsb' (64*q) 64) :
    virtualTd s=virtual o td p := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  change i<40802189312 at hi
  by_cases low : i/256<4194304
  · have eq:=((node s _ low).trans (nodes _ low)).trans (virtual_node o td p _ low).symm
    simpa only [Nat.div_add_mod] using word_slice_bit _ _ _ _ (i%256) (Nat.mod_lt _ (by decide)) eq
  · have lo : 256*4194304≤64*(i/64) := by omega
    have room : 64*(i/64)+64≤40802189312 := by omega
    have eq:=(high _ lo room).trans (virtual_high_eq o td p _ _ lo room).symm
    simpa only [Nat.div_add_mod] using word_slice_bit _ _ _ _ (i%64) (Nat.mod_lt _ (by decide)) eq

end CommitGolfCandidate.W64.Snapshot
