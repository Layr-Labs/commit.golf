import CommitGolfCandidate.C18.Leaf
import CommitGolfCandidate.Wave1B.BinarySpec

/-! Reference reconstruction under the sparse trapdoor contract for Wave 1B (no-save fold: raw replies plus folded words).
Only heights 6 through 24 are ever assumed present in the heap; heights 1 through 5
are recomputed deterministically from stored level-0 permutation replies. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf GradedParent GradedParent.C8 GradedTwoPermutation.Sampling.Wave1B
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8192

structure Sparse where
  stored : Index → Block
  fold : Index → BitVec 64
  high : Nat → Digest

def leaves (t : Sparse) : DigestTape := fun i => place i (t.stored i) (t.fold i)
def nodes (t : Sparse) (c : Compression) (n : Nat) : Digest :=
  if n < 524288 then t.high n else binHeap c (leaves t) n

/-- The salt is read from the inverse of the stored reply by the parity of the position:
bytes `[184..200)` of an even leaf's input, bytes `[0..16)` of an odd leaf's input. -/
def recoverSalt (t : Sparse) (p : BiPermutation Block) (i : Index) : BitVec 128 :=
  if c3pEven i then (p.inverse (t.stored i)).extractLsb' 1472 128
  else (p.inverse (t.stored i)).extractLsb' 0 128

def tape (c : Compression) (p : BiPermutation Block) (m : Message) (s : CompleteSaltTape) :
    DigestTape := fun i => digest c p.forward i (messageWords m i) (s i)

structure Fits (t : Sparse) (c : Compression) (p : BiPermutation Block) (m : Message)
    (s : CompleteSaltTape) : Prop where
  z : ∀ i, t.stored i = p.forward (input c i (messageWords m i) (s i))
  u : ∀ i, t.fold i = (t.stored i).extractLsb' (8 * foldOff i) 64 ^^^
    feedB (!decide (c3pEven i)) (qDig c i (messageWords m i))
  high : ∀ n, 0 < n → n < 524288 → t.high n = binHeap c (tape c p m s) n

variable {t : Sparse} {c : Compression} {p : BiPermutation Block} {m : Message} {s : CompleteSaltTape}

theorem read_salt (h : Fits t c p m s) (i : Index) : recoverSalt t p i = s i := by
  unfold recoverSalt
  rw [h.z i, p.leftInverse]
  by_cases e : c3pEven i
  · rw [ite_eq_left e]; exact salt_input_even e _ _
  · rw [ite_eq_right e]; exact salt_input_odd e _ _

theorem read_leaves (h : Fits t c p m s) : leaves t = tape c p m s := by
  funext i
  unfold leaves tape
  rw [h.u i, digest_place, h.z i]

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
