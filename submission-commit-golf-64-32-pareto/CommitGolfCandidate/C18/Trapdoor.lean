import CommitGolfCandidate.C18.Leaf
import CommitGolfCandidate.Wave1B.BinarySpec

/-! Reference reconstruction under the sparse 240N-byte trapdoor contract for Wave 1B.
Only heights 6 through 24 are ever assumed present in the heap; heights 1 through 5
are recomputed deterministically from stored level-0 permutation replies. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf GradedParent GradedParent.C8 GradedTwoPermutation.Sampling.Wave1B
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
  if n < 524288 then t.high n else binHeap c (leaves t) n

def raw (t : Sparse) (i : Index) := toggle i (t.lowWord i) (t.stored i)
def recoverSalt (t : Sparse) (p : BiPermutation Block) (i : Index) := hi 128 1472 (p.inverse (raw t i))

def tape (c : Compression) (p : BiPermutation Block) (m : Message) (s : CompleteSaltTape) :
    DigestTape := fun i => digest c p.forward i (messageWords m i) (s i)

structure Fits (t : Sparse) (c : Compression) (p : BiPermutation Block) (m : Message)
    (s : CompleteSaltTape) : Prop where
  u : ∀ i, t.lowWord i = feed (c3pQ c (messageWords m i))
  z : ∀ i, t.stored i = toggle i (t.lowWord i) (p.forward (input c i (messageWords m i) (s i)))
  high : ∀ n, 0 < n → n < 524288 → t.high n = binHeap c (tape c p m s) n

variable {t : Sparse} {c : Compression} {p : BiPermutation Block} {m : Message} {s : CompleteSaltTape}

theorem read_salt (h : Fits t c p m s) (i : Index) : recoverSalt t p i = s i := by
  unfold recoverSalt raw
  rw [h.z i, toggle_twice, p.leftInverse]
  exact hi_app _ _

theorem read_leaves (h : Fits t c p m s) : leaves t = tape c p m s := by
  funext i
  unfold leaves
  rw [h.z i, window_toggle, h.u i]
  rfl

theorem read_node (h : Fits t c p m s) (n : Nat) (g : 0 < n) :
    nodes t c n = binHeap c (tape c p m s) n := by
  unfold nodes
  split
  · exact h.high n g (by assumption)
  · rw [read_leaves h]

def record (a : Sparse) (f : Compression) (π : BiPermutation Block) (i : Index) : Proof :=
  saltBytes (recoverSalt a π i) ++
    (List.range 17).flatMap fun h =>
      digestBytes (if h = 0 then leaves a (mate i) else nodes a f (((LENGTH + i.val) / 2 ^ h) ^^^ 1))

private theorem flatMap_congr {α β : Type} {f g : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, flatMap_congr (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem read_record (h : Fits t c p m s) (i : Index) :
    record t c p i = binRecord (binHeap c (tape c p m s)) i (s i) := by
  unfold record binRecord
  rw [read_salt h]
  congr 1
  refine flatMap_congr fun level hl => ?_
  have hl' : level < 24 := by have := List.mem_range.mp hl; omega
  by_cases z : level = 0
  · subst z
    rw [ite_eq_left rfl, read_leaves h, pow_zero, Nat.div_one, leaf_mate_node i.val i.isLt]
    exact congrArg digestBytes (binHeap_leaf c (tape c p m s) (mate i)).symm
  · rw [ite_eq_right z, read_node h _ (bin_level_node_range i.val i.isLt level (by omega) hl').1]

def reconstruct (a : Sparse) (f : Compression) (π : BiPermutation Block) (pos : Positions) : Proof :=
  (pos.attach.sort (fun i j => i.val ≤ j.val)).flatMap (fun i => record a f π i.val) ++
    layer17Bytes (nodes a f) ++ (if pos.card = 1 then layerBytes (nodes a f) else [])

theorem sparse_view (h : Fits t c p m s) (pos : Positions) :
    (t.high 1, reconstruct t c p pos) = honestView binBuilder c p m pos s := by
  rw [view_eq]
  change _ = (binHeap c (tape c p m s) 1, binProof (binHeap c (tape c p m s)) pos (fun i => s i.val))
  rw [h.high 1 (by decide) (by decide)]
  congr 1
  unfold reconstruct binProof layerBytes layer17Bytes
  congr 1
  · congr 1
    · exact flatMap_congr fun i _ => read_record h i.val
    · exact flatMap_congr fun j _ => by rw [read_node h _ (by omega)]
  · split_ifs
    · exact flatMap_congr fun j _ => by rw [read_node h _ (by omega)]
    · rfl

end GradedTwoPermutation.Sampling.C18
