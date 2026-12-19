import CommitGolfCandidate.C18.Leaf
import CommitGolfCandidate.GradedReference.C8Spec

/-! Reference reconstruction under the sparse 240N-byte trapdoor contract.
The stored permutation block is Z, with a changed window, not the raw reply.
Only heights 6 through 24 are ever assumed present in the heap. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf GradedParent GradedParent.C8
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8192

def toggle (i : Index) (u : BitVec 64) (y : Block) : Block :=
  (c3pSplit i).symm (twist ((0 : BitVec 192) ++ u) (c3pSplit i y))

theorem toggle_twice (i : Index) (u : BitVec 64) (y : Block) :
    toggle i u (toggle i u y) = y := by
  unfold toggle
  rw [Equiv.apply_symm_apply]
  exact (congrArg (c3pSplit i).symm
    ((twist ((0 : BitVec 192) ++ u)).left_inv (c3pSplit i y))).trans (Equiv.symm_apply_apply _ _)

theorem window_toggle (i : Index) (u : BitVec 64) (y : Block) :
    c3pDigestWindow i (toggle i u y) = c3pDigestWindow i y ^^^ ((0 : BitVec 192) ++ u) := by
  rw [← c3p_split_digest, ← c3p_split_digest i y]
  unfold toggle
  rw [Equiv.apply_symm_apply]
  rfl

structure Sparse where
  stored : Index → Block
  lowWord : Index → BitVec 64
  high : Nat → Digest

def leaves (t : Sparse) : DigestTape := fun i => c3pDigestWindow i (t.stored i)
def nodes (t : Sparse) (c : Compression) (n : Nat) : Digest :=
  if n < 524288 then t.high n else gradedHeap c (leaves t) n

def raw (t : Sparse) (i : Index) := toggle i (t.lowWord i) (t.stored i)
def recoverSalt (t : Sparse) (p : BiPermutation Block) (i : Index) : Salt120 :=
  saltField (p.inverse (raw t i))

def tape (c : Compression) (p : BiPermutation Block) (m : Message) (s : CompleteSaltTape120) :
    DigestTape := fun i => digest c p.forward i (messageWords m i) (s i)

structure Fits (t : Sparse) (c : Compression) (p : BiPermutation Block) (m : Message)
    (s : CompleteSaltTape120) : Prop where
  u : ∀ i, t.lowWord i = feed (c3pQ c (messageWords m i))
  z : ∀ i, t.stored i = toggle i (t.lowWord i) (p.forward (input c i (messageWords m i) (s i)))
  high : ∀ n, 0 < n → n < 524288 → t.high n = gradedHeap c (tape c p m s) n

variable {t : Sparse} {c : Compression} {p : BiPermutation Block} {m : Message} {s : CompleteSaltTape120}

theorem read_salt (h : Fits t c p m s) (i : Index) : recoverSalt t p i = s i := by
  unfold recoverSalt raw
  rw [h.z i,toggle_twice,p.leftInverse]
  exact salt_input _ _ _ _

theorem read_leaves (h : Fits t c p m s) : leaves t = tape c p m s := by
  funext i
  unfold leaves
  rw [h.z i,window_toggle,h.u i]
  rfl

theorem read_node (h : Fits t c p m s) (n : Nat) (g : 0 < n) :
    nodes t c n = gradedHeap c (tape c p m s) n := by
  unfold nodes
  split
  · exact h.high n g (by assumption)
  · rw [read_leaves h]

def record (a : Sparse) (f : Compression) (π : BiPermutation Block) (i : Index) :
    List (Nat × Digest) :=
  (120, (recoverSalt a π i).setWidth 256) ::
    (List.range 15).map fun h => (levelWidth h,
      if h = 0 then leaves a (mate i)
      else nodes a f (((LENGTH+i.val) / 2^h) ^^^ 1))

theorem read_record (h : Fits t c p m s) (i : Index) :
    record t c p i = positionFields120 (gradedHeap c (tape c p m s)) i (s i) := by
  unfold record positionFields120
  rw [read_salt h]
  congr 1
  refine List.map_congr_left fun level hl => ?_
  have hl' := List.mem_range.mp hl
  by_cases z : level = 0
  · subst z
    rw [ite_eq_left rfl,read_leaves h,pow_zero,Nat.div_one,leaf_mate_node i.val i.isLt]
    exact congrArg (fun v => (levelWidth 0,v)) (gradedHeap_leaf c (tape c p m s) (mate i)).symm
  · rw [ite_eq_right z, read_node h _ (level_node_pos i.val i.isLt level (by omega) (by omega)).1]

def reconstruct (a : Sparse) (f : Compression) (π : BiPermutation Block) (pos : Positions) : Proof :=
  if pos.card = 0 then [] else
    encodeFields ((pos.attach.sort (fun i j => i.val ≤ j.val)).flatMap (fun i => record a f π i.val) ++
      (capFrontierNodes (sortedGroups pos) 1 9).map (fun n => (capWidth n,nodes a f n)))

theorem sparse_view (h : Fits t c p m s) (pos : Positions) :
    (t.high 1,reconstruct t c p pos) = honestView c4Builder120 c p m pos s := by
  rw [view_eq]
  change _ = (gradedHeap c (tape c p m s) 1, c4Proof120 (gradedHeap c (tape c p m s)) pos (fun i => s i.val))
  rw [h.high 1 (by decide) (by decide),c4Proof120_eq]
  congr 1
  unfold reconstruct
  split_ifs with hc
  · rfl
  · congr 2
    · congr 1
      funext i
      exact read_record h i.val
    · refine List.map_congr_left fun n hn => ?_
      obtain ⟨a,_⟩ := frontier_range (sortedGroups pos) 9 1 le_rfl (by norm_num) n hn
      rw [read_node h n a]

end GradedTwoPermutation.Sampling.C18
