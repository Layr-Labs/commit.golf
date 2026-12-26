import CommitGolfCandidate.ReconstructedLeafMemory
import CommitGolfCandidate.ReconstructedCommitKey
import CommitGolfCandidate.ReconstructedYLeaf

namespace CommitGolfCandidate.Reconstruction.LeafContent
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open TwoPermutationPrototype (Memory Words window writeWindow writeWord)
open Generator CommitWindows

def heapBase := 603980388
def location (j : Index) := heapBase+4*j.val

theorem limits (i : Index) : 512 ≤ entryStart i ∧ entryStart i+32 ≤ heapBase ∧
    location i+25 < SaltTable.base ∧ SaltTable.base+2^25 ≤ 2^33 := by
  have h : i.val < 2^24 := i.isLt
  unfold entryStart location heapBase SaltTable.base
  omega

/-- The Y leaf reply of leaf `j`: `P(W) ⊕ (q[0:8) ‖ 0)` (`TwoPermutationPrototype.Sampling.yReply`), with
`q = C(E[0:64))`, `r = C(E[192:256))` and the low 120 bits of table slot `j` as salt. The commitment's
permutation call writes `P(W)` (25 words) at the heap slot and then folds `q[0:8)` into word 0, so the
memory effect of leaf `j` is `putLeaf mem j (lastReply o k m j)` on the heap. -/
def lastReply (o : Oracle) (k : SaltTable.Key) (m : Message) (j : Index) : BitVec 1600 :=
  yReply o.permutation o.compression j (SaltTable.salt k j) (m j)

def markedReply (b : BitVec 1600) : Words 4 := fun j =>
  let w := replyWords b ⟨j.val,by have := j.isLt; omega⟩
  if j.val=3 then w ||| 0xffff000000000000 else w

def putLeaf (mem : Memory) (j : Index) (b : BitVec 1600) : Memory :=
  writeWord (writeWindow mem (location j) (replyWords b)) (location j+3)
    ((replyWords b 3) ||| 0xffff000000000000)

theorem inserted (mem : Memory) (j : Index) (b : BitVec 1600) :
    window (putLeaf mem j b) (location j) = markedReply b := by
  funext w
  have inside : location j ≤ location j+w.val ∧ location j+w.val < location j+25 := by have := w.isLt; omega
  unfold putLeaf window markedReply writeWord writeWindow
  by_cases tag : w.val = 3
  · simp [tag]
  · simp [tag,inside]

theorem outside (mem : Memory) (j : Index) (b : BitVec 1600) (w : Nat)
    (sep : w < location j ∨ location j+25 ≤ w) : putLeaf mem j b w = mem w := by
  have notTagged : w ≠ location j+3 := by omega
  have notWritten : ¬ (location j ≤ w ∧ w < location j+25) := by omega
  simp [putLeaf,writeWord,writeWindow,notTagged,notWritten]

/-- The inductive memory contract across the 2^24 leaves. It includes the reserved
parent area, which supplies the all-zero right half of every future continuation. -/
structure Prefix (o : Oracle) (k : SaltTable.Key) (message : Message) (count : Nat) (mem : Memory) : Prop where
  future : ∀ j : Index, count ≤ j.val → window mem (entryStart j) = messageWords message j
  past : ∀ j : Index, j.val < count → window mem (location j) = markedReply (lastReply o k message j)
  parents : ∀ w, 4294971424 ≤ 8*w → w < heapBase → mem w = 0
  header : SaltTable.Region mem k

/-- Model: 9f1819fe `initial` (this file), with `CommitKey.start_memory` and
`CommitKey.table_region` in place of the generator window. -/
theorem initial (o : Oracle) (r : BitVec (128*LENGTH)) (m : Message) :
    Prefix o (CommitKey.key r) m 0
      (memoryView (CommitKey.tileStart (Artifact.submission.initialState .commit m) r)) := by
  let s := Artifact.submission.initialState .commit m
  have state := CommitKey.start_memory s r
  have away (w : Nat) (hw : w < SaltTable.base) :
      memoryView (CommitKey.tileStart s r) w = memoryView s w := by
    rw [state w (by unfold SaltTable.base at hw; omega)]
    unfold writeWindow
    rw [dif_neg (by omega)]
  constructor
  · intro j _
    refine Eq.trans ?_ (CommitInput.message_window m j)
    funext p
    exact away _ (by have jh : j.val < 2^24 := j.isLt; have ph := p.isLt; unfold entryStart SaltTable.base; omega)
  · intro j h; omega
  · intro w lo hi
    have below : w < SaltTable.base := by unfold heapBase at hi; unfold SaltTable.base; omega
    exact (away w below).trans (CommitInput.empty_word m w (by omega) (by unfold SaltTable.base at below; omega))
  · intro i
    have hi : i.val < 2^24 := i.isLt
    have t := CommitKey.table_region s r i
    rw [state _ (by unfold SaltTable.base; omega), state _ (by unfold SaltTable.base; omega)]
    exact t

end CommitGolfCandidate.Reconstruction.LeafContent
