import CommitGolfCandidate.P93.Spec
import CommitGolfCandidate.C18.Trapdoor

/-! # P93 — reference reconstruction from the trapdoor (`C18/Trapdoor.lean` for the 6/5/5 cap)

Same sparse trapdoor contract as R1 (`C18.Sparse`: raw leaf replies, folded low words, and the heap
`high n` for `n < 524288`), except that `high` now holds the P93 heap `heap93` at its slots
(`Slot93`: node 1 = root, `16 + k` = `U_k`, `32 + j` = `T_j`, every node `≥ 128`). Addresses that are
not slots (2…15, 21…31, 54…127) may hold anything (the permutation ecall spills there).

Main result `sparse_view93`: reading the root and the trapdoor encoder `reconstruct93` (records from
the stored heap / raw replies, then `capFrontier655` from the stored heap) gives exactly
`honestView93 builder93`, i.e. `heap93 … 1` and `c4Proof93`. This is the statement the opener
(`C20B/Layout` analogue) and the commit side (`C19B/Semantics` analogue) need. -/

namespace GradedParent.P93
open CommitGolf GradedParent GradedParent.C8 GradedParent.C4
open GradedTwoPermutation.Sampling
open GradedTwoPermutation.Sampling.C18 (Sparse leaves raw recoverSalt TagClass fieldView encode_congr
  fieldBits_low xor_mask xor_one_ge saltFieldB salt_inputB input qDig feedB window lo hi)

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8192

/-- Stored-heap reads of the P93 trapdoor (nodes `≥ 524288` are recomputed from the leaves). -/
def nodes93 (t : Sparse) (c : Compression) (n : Nat) : Digest :=
  if n < 524288 then t.high n else gradedHeap93 c (leaves t) n

/-- **The P93 trapdoor contract.** -/
structure Fits93 (t : Sparse) (c : Compression) (p : BiPermutation Block) (m : Message)
    (s : GradedTwoPermutation.Sampling.C18.CompleteSaltTape120) : Prop where
  z : ∀ i, t.stored i = p.forward (input c i (messageWords m i) (s i))
  u : ∀ i, t.lowWord i = lo 192 64 (window i (t.stored i)) ^^^ feedB (!decide (c3pEven i)) (qDig c i (messageWords m i))
  high : ∀ n, 0 < n → n < 524288 → Slot93 n → ¬ TagClass n →
    t.high n = heap93 c p.forward (tape93 c p m s) n
  low : ∀ n, 0 < n → n < 524288 → Slot93 n →
    GradedParent.C2.T.drop240 (t.high n) =
      GradedParent.C2.T.drop240 (heap93 c p.forward (tape93 c p m s) n)

variable {t : Sparse} {c : Compression} {p : BiPermutation Block} {m : Message}
  {s : GradedTwoPermutation.Sampling.C18.CompleteSaltTape120}

theorem read_salt93 (h : Fits93 t c p m s) (i : Index) : recoverSalt t p i = s i := by
  unfold recoverSalt raw
  rw [h.z i, p.leftInverse]
  exact salt_inputB _ _ _ _

theorem read_leaves93 (h : Fits93 t c p m s) : leaves t = tape93 c p m s := by
  funext i
  unfold leaves tape93 GradedTwoPermutation.Sampling.C18.digest GradedTwoPermutation.Sampling.C18.maskB
  rw [h.u i, ← h.z i, xor_mask]

theorem read_node93 (h : Fits93 t c p m s) (n : Nat) (g : 0 < n) (sl : Slot93 n) (nt : ¬ TagClass n) :
    nodes93 t c n = heap93 c p.forward (tape93 c p m s) n := by
  unfold nodes93
  split
  · exact h.high n g (by assumption) sl nt
  · rw [read_leaves93 h, heap93_high _ _ _ _ (by omega)]

theorem read_low93 (h : Fits93 t c p m s) (n : Nat) (g : 0 < n) (sl : Slot93 n) :
    GradedParent.C2.T.drop240 (nodes93 t c n) =
      GradedParent.C2.T.drop240 (heap93 c p.forward (tape93 c p m s) n) := by
  unfold nodes93
  split
  · exact h.low n g (by assumption) sl
  · rw [read_leaves93 h, heap93_high _ _ _ _ (by omega)]

theorem read_bits93 (h : Fits93 t c p m s) (n : Nat) (g : 0 < n) (sl : Slot93 n) (w : Nat)
    (hw : (192 ≤ w ∧ w ≤ 240) ∨ ¬ TagClass n) :
    fieldBits w (nodes93 t c n) = fieldBits w (heap93 c p.forward (tape93 c p m s) n) := by
  by_cases tc : TagClass n
  · have hpair := hw.resolve_right (not_not.mpr tc)
    exact fieldBits_low hpair.1 hpair.2 (read_low93 h n g sl)
  · rw [read_node93 h n g sl tc]

theorem level_ok93 (i : Index) (level : Nat) (h1 : 1 ≤ level) (h2 : level < 15) :
    (192 ≤ levelWidth93 level ∧ levelWidth93 level ≤ 240) ∨
      ¬ TagClass (((LENGTH + i.val) / 2 ^ level) ^^^ 1) := by
  by_cases e : level = 1
  · right
    subst e
    have size : LENGTH = 16777216 := rfl
    have hi := i.isLt
    intro tc
    have lo : 8388608 ≤ (LENGTH + i.val) / 2 ^ 1 := by
      rw [pow_one, Nat.le_div_iff_mul_le (by decide)]; omega
    have x := xor_one_ge ((LENGTH + i.val) / 2 ^ 1)
    unfold TagClass at tc
    omega
  · left; unfold levelWidth93; split_ifs <;> omega

/-- Record siblings at levels `1 … 15` are binary heap nodes (`≥ 128`). -/
theorem level_node_ge (i : Nat) (hi : i < LENGTH) (level : Nat) (h2 : level < 16) :
    128 ≤ ((LENGTH + i) / 2 ^ level) ^^^ 1 := by
  have hL : LENGTH = 16777216 := rfl
  have lo : 2 ^ (24 - level) ≤ (LENGTH + i) / 2 ^ level := by
    rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, show 24 - level + level = 24 by omega]
    omega
  have p9 : 512 ≤ 2 ^ (24 - level) :=
    calc 512 = 2 ^ 9 := by norm_num
      _ ≤ 2 ^ (24 - level) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have x := xor_one_ge ((LENGTH + i) / 2 ^ level)
  omega

/-- The trapdoor record of one position (as `C18.record`, P93 widths and stored heap). -/
def record93 (a : Sparse) (f : Compression) (π : BiPermutation Block) (i : Index) :
    List (Nat × Digest) :=
  (128, (recoverSalt a π i).setWidth 256) ::
    (List.range 15).map fun h => (levelWidth93 h,
      if h = 0 then leaves a (mate i)
      else nodes93 a f (((LENGTH + i.val) / 2 ^ h) ^^^ 1))

theorem read_record93 (h : Fits93 t c p m s) (i : Index) :
    (record93 t c p i).map fieldView =
      (positionFields93 (heap93 c p.forward (tape93 c p m s)) i (s i)).map fieldView := by
  unfold record93 positionFields93
  rw [read_salt93 h]
  simp only [List.map_cons, List.map_map]
  apply congrArg (List.cons _)
  refine List.map_congr_left fun level hl => ?_
  have hl' := List.mem_range.mp hl
  simp only [Function.comp, fieldView]
  by_cases z : level = 0
  · subst z
    rw [ite_eq_left rfl, read_leaves93 h, pow_zero, Nat.div_one, leaf_mate_node i.val i.isLt,
      show LENGTH + (i.val ^^^ 1) = LENGTH + (mate i).val from rfl, heap93_leaf]
  · rw [ite_eq_right z]
    apply congrArg (Prod.mk _)
    have ge := level_node_ge i.val i.isLt level (by omega)
    exact read_bits93 h _ (by omega) (Or.inr (Or.inr (Or.inr ge))) _
      (level_ok93 i level (by omega) hl')

/-- Frontier nodes of a binary subtree are at or below its root. -/
theorem frontier_ge (groups : List Nat) : ∀ (height node : Nat),
    ∀ n ∈ capFrontierNodes groups node height, node ≤ n
  | 0, node, n, hn => by
    simp only [capFrontierNodes] at hn
    split at hn
    · simp at hn
    · simp only [List.mem_singleton] at hn; omega
  | height + 1, node, n, hn => by
    simp only [capFrontierNodes] at hn
    split at hn
    · rcases List.mem_append.mp hn with l | r
      · have := frontier_ge groups height (2 * node) n l; omega
      · have := frontier_ge groups height (2 * node + 1) n r; omega
    · simp only [List.mem_singleton] at hn; omega

/-- Every P93 frontier node is a slot below 1024, and nodes `< 256` are cap or height-17 nodes. -/
theorem frontier655_range (groups : List Nat) (n : Nat) (hn : n ∈ capFrontier655 groups) :
    0 < n ∧ n < 1024 ∧ Slot93 n := by
  unfold capFrontier655 at hn
  obtain ⟨k, hk, hn⟩ := List.mem_flatMap.mp hn
  have hk' := List.mem_range.mp hk
  unfold uFrontier at hn
  split at hn
  · obtain ⟨j, hj, hn⟩ := List.mem_flatMap.mp hn
    have hj' : j < 22 := by have := (List.mem_filter.mp hj).2; simpa using this
    unfold tFrontier at hn
    split at hn
    · obtain ⟨cc, hc, hn⟩ := List.mem_flatMap.mp hn
      have hc' : cc < 128 := by have := (List.mem_filter.mp hc).2; simpa using this
      unfold subFrontier at hn
      have a := frontier_range groups 2 (128 + cc) (by omega) (by omega) n hn
      have b := frontier_ge groups 2 (128 + cc) n hn
      exact ⟨a.1, a.2, Or.inr (Or.inr (Or.inr (by omega)))⟩
    · simp only [List.mem_singleton] at hn
      subst hn
      exact ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
  · simp only [List.mem_singleton] at hn
    subst hn
    exact ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩

/-- **The P93 trapdoor encoder** (opener reference): records, then the 6/5/5 cap frontier, read
from the stored heap. -/
def reconstruct93 (a : Sparse) (f : Compression) (π : BiPermutation Block) (pos : Positions) : Proof :=
  if pos.card = 0 then [] else
    encodeFields ((pos.attach.sort (fun i j => i.val ≤ j.val)).flatMap (fun i => record93 a f π i.val) ++
      (capFrontier655 (sortedGroups pos)).map (fun n => (capW93 n, nodes93 a f n)))

/-- **The trapdoor read gives the honest P93 view**: `t.high 1` is the commitment and
`reconstruct93` is `c4Proof93` of the honest `heap93`. -/
theorem sparse_view93 (h : Fits93 t c p m s) (pos : Positions) :
    (t.high 1, reconstruct93 t c p pos) = honestView93 builder93 c p m pos s := by
  rw [view93_builder]
  rw [h.high 1 (by decide) (by decide) (Or.inl rfl) (by unfold TagClass; omega)]
  congr 1
  unfold reconstruct93 c4Proof93 frontierFields93
  split_ifs with hc
  · rfl
  · apply encode_congr
    rw [List.map_append, List.map_append, List.map_flatMap, List.map_flatMap, List.map_map, List.map_map]
    apply congrArg₂ List.append
    · refine congrArg (fun f => List.flatMap f _) ?_
      funext i
      exact read_record93 h i.val
    · refine List.map_congr_left fun n hn => ?_
      obtain ⟨a, b, sl⟩ := frontier655_range (sortedGroups pos) n hn
      simp only [Function.comp, fieldView]
      apply congrArg (Prod.mk _)
      refine read_bits93 h n a sl _ ?_
      by_cases h256 : 256 ≤ n
      · left; unfold capW93 cw; rw [if_pos h256]; omega
      · right; unfold TagClass; omega

/-- **Trapdoor-read proof = specification proof** (the C8 `tdProof_honest` / `honest_view_proof`
statement for P93): under `Fits93`, the encoder reading the trapdoor produces `c4Proof93` of the
honest `heap93` with the opened salts. -/
theorem reconstruct93_eq (h : Fits93 t c p m s) (pos : Positions) :
    reconstruct93 t c p pos =
      c4Proof93 (heap93 c p.forward (tape93 c p m s)) pos (fun i => s i.val) :=
  congrArg Prod.snd (sparse_view93 h pos)

/-- The stored root is the honest P93 commitment. -/
theorem root93_eq (h : Fits93 t c p m s) : t.high 1 = heap93 c p.forward (tape93 c p m s) 1 :=
  congrArg Prod.fst (sparse_view93 h ∅)

#print axioms sparse_view93

end GradedParent.P93
