import CommitGolfCandidate.GradedReference.C8Spec

/-! # Wave 1B uniform 256-bit binary Merkle tree specification

Replaces the graded/packed C4/C8 tree with a uniform full 256-bit binary compression tree
over the unchanged C18 2c1p paired leaf. The opening proof is one flat 592-byte record per
opened position (16-byte recovered salt and 18 full 32-byte sibling digests from level 0 to
level 17) followed by the 64-node height-18 layer. -/

namespace GradedTwoPermutation.Sampling.Wave1B
open CommitGolf GradedParent GradedParent.C2.T GradedParent.C2.T.Rows
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64

set_option autoImplicit false

/-- Uniform ungraded 256-bit binary compression heap over `leaves`. -/
def binHeap (compress : Compression) (leaves : DigestTape) (node : Nat) : Digest :=
  if branch : 0 < node ∧ node < LENGTH then
    combine compress (binHeap compress leaves (2 * node)) (binHeap compress leaves (2 * node + 1))
  else if leaf : LENGTH ≤ node ∧ node < 2 * LENGTH then
    leaves ⟨node - LENGTH, by omega⟩
  else 0
termination_by 2 * LENGTH - node
decreasing_by all_goals omega

theorem binHeap_branch (compress : Compression) (leaves : DigestTape) {node : Nat}
    (lo : 0 < node) (hi : node < LENGTH) :
    binHeap compress leaves node =
      combine compress (binHeap compress leaves (2 * node)) (binHeap compress leaves (2 * node + 1)) := by
  rw [binHeap, dite_eq_left ⟨lo, hi⟩]

theorem binHeap_leaf (compress : Compression) (leaves : DigestTape) (i : Index) :
    binHeap compress leaves (LENGTH + i.val) = leaves i := by
  have hi := i.isLt
  rw [binHeap, dite_eq_right (show ¬(0 < LENGTH + i.val ∧ LENGTH + i.val < LENGTH) by omega),
    dite_eq_left (show LENGTH ≤ LENGTH + i.val ∧ LENGTH + i.val < 2 * LENGTH by omega)]
  exact congrArg leaves (Fin.ext (Nat.add_sub_cancel_left (n := LENGTH) (m := i.val)))

/-- Little-endian 16-byte salt encoding. -/
def saltBytes (s : BitVec 128) : Proof :=
  List.ofFn fun i : Fin 16 => s.extractLsb' (8 * i.val) 8

theorem saltBytes_length (s : BitVec 128) : (saltBytes s).length = 16 := by
  simp [saltBytes]

/-- Exact sibling address bounds across all 24 levels `0 ≤ level < 24`. -/
theorem bin_level_node_range (i : Nat) (hi : i < LENGTH) (level : Nat) (pos : 1 ≤ level)
    (hl : level < LOG_LENGTH) :
    let sib := ((LENGTH + i) / 2 ^ level) ^^^ 1
    0 < sib ∧ sib < LENGTH ∧ (6 ≤ level → sib < 524288) ∧ (level ≤ 5 → 524288 ≤ sib) := by
  have q24 : LENGTH = 2 ^ 24 := rfl
  have qL : LOG_LENGTH = 24 := rfl
  have qlen : LENGTH = 16777216 := rfl
  have lo : 2 ^ (24 - level) ≤ (LENGTH + i) / 2 ^ level := by
    rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, show 24 - level + level = 24 by omega]
    omega
  have up : (LENGTH + i) / 2 ^ level < 2 ^ (25 - level) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 25 - level + level = 25 by omega]
    omega
  have p1 : 2 ≤ 2 ^ (24 - level) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (24 - level) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p24 : 2 ^ (25 - level) ≤ LENGTH := by
    rw [q24]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have p6 : 6 ≤ level → 2 ^ (25 - level) ≤ 524288 := fun h6 => by
    calc 2 ^ (25 - level) ≤ 2 ^ 19 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 524288 := by norm_num
  have p5 : level ≤ 5 → 524288 ≤ 2 ^ (24 - level) := fun h5 => by
    calc 524288 = 2 ^ 19 := by norm_num
      _ ≤ 2 ^ (24 - level) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have twoPowEven : ∀ n, 1 ≤ n → 2 ^ n % 2 = 0 := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ]; omega
  have ev24 : 2 ^ (24 - level) % 2 = 0 := twoPowEven _ (by omega)
  have ev25 : 2 ^ (25 - level) % 2 = 0 := twoPowEven _ (by omega)
  dsimp only
  generalize (LENGTH + i) / 2 ^ level = x at lo up
  rcases Nat.even_or_odd x with e | o
  · have e' : x % 2 = 0 := Nat.even_iff.mp e
    rw [Nat.xor_one_of_even e]
    refine ⟨by omega, by omega, fun h6 => by have := p6 h6; omega, fun h5 => by have := p5 h5; omega⟩
  · have o' : x % 2 = 1 := Nat.odd_iff.mp o
    rw [Nat.xor_one_of_odd o]
    refine ⟨by omega, by omega, fun h6 => by have := p6 h6; omega, fun h5 => by have := p5 h5; omega⟩

/-- One fixed-width 560-byte opening record: 16B salt + 17 × 32B sibling digests (levels 0..16).
Siblings at levels 17..23 are covered by the shared height-17 layer. -/
def binRecord (heap : Nat → Digest) (i : Index) (s : BitVec 128) : Proof :=
  saltBytes s ++ (List.range 17).flatMap fun h =>
    digestBytes (heap (((LENGTH + i.val) / 2 ^ h) ^^^ 1))

theorem binRecord_length (heap : Nat → Digest) (i : Index) (s : BitVec 128) :
    (binRecord heap i s).length = 560 := by
  simp only [binRecord, List.length_append, saltBytes_length, List.length_flatMap,
    digestBytes_length, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]

/-- The 128 heap nodes at height 17 (`128 ≤ n < 256`), 4096 bytes. -/
def layer17Bytes (heap : Nat → Digest) : Proof :=
  (List.range 128).flatMap fun j => digestBytes (heap (128 + j))

theorem layer17Bytes_length (heap : Nat → Digest) : (layer17Bytes heap).length = 4096 := by
  simp only [layer17Bytes, List.length_flatMap, digestBytes_length, List.map_const',
    List.length_range, List.sum_replicate, smul_eq_mul]

/-- The 64 heap nodes at height 18 (`64 ≤ n < 128`), 2048 bytes (sent only for a single position). -/
def layerBytes (heap : Nat → Digest) : Proof :=
  (List.range 64).flatMap fun j => digestBytes (heap (64 + j))

theorem layerBytes_length (heap : Nat → Digest) : (layerBytes heap).length = 2048 := by
  simp only [layerBytes, List.length_flatMap, digestBytes_length, List.map_const',
    List.length_range, List.sum_replicate, smul_eq_mul]

/-- Opening proof: the sorted 560-byte records, the shared height-17 layer, and (only when exactly
one position is opened) the height-18 layer: `560 * k + 4096` bytes for `k ≠ 1`. -/
def binProof (heap : Nat → Digest) (p : Positions) (s : OpenedSalts p) : Proof :=
  (p.attach.sort (fun i j => i.val ≤ j.val)).flatMap (fun i => binRecord heap i.val (s i)) ++
    layer17Bytes heap ++ (if p.card = 1 then layerBytes heap else [])

theorem binProof_length (heap : Nat → Digest) (p : Positions) (s : OpenedSalts p) :
    (binProof heap p s).length = 4096 + 560 * p.card + (if p.card = 1 then 2048 else 0) := by
  unfold binProof
  rw [List.length_append, List.length_append, layer17Bytes_length, List.length_flatMap,
    List.map_congr_left (fun x _ => binRecord_length heap x.val (s x))]
  split_ifs with h1
  · rw [layerBytes_length]; simp [List.sum_replicate, Finset.length_sort, Nat.mul_comm, Nat.add_comm]
  · simp [List.sum_replicate, Finset.length_sort, Nat.mul_comm, Nat.add_comm]

/-- Uniform binary transcript builder over C18 paired leaves. -/
def binBuilder : TranscriptBuilder := fun compress positions salts leaves =>
  (binHeap compress leaves 1, binProof (binHeap compress leaves) positions salts)

/-- Single ungraded Merkle compression step recorded in `rows`. -/
def BinStep (rows : List PublicRow) (node _height : Nat) (child parent : Digest) : Prop :=
  ∃ sibling : Digest, PublicRow.compression (pathPair node child sibling) parent ∈ rows

theorem binStep_mono {a c : List PublicRow} (inc : ∀ v ∈ a, v ∈ c) {node height : Nat}
    {child parent : Digest} (step : BinStep a node height child parent) :
    BinStep c node height child parent := by
  obtain ⟨s, hit⟩ := step
  exact ⟨s, inc _ hit⟩

/-- Local comparison for ungraded binary Merkle steps yields a direct compression collision. -/
theorem bin_local_compare (rows : List PublicRow) :
    ∀ node height a b parent, BinStep rows node height a parent → BinStep rows node height b parent →
      GradedTreeWitness rows ∨ a = b := by
  intro node _ a b parent ⟨s₀, h₀⟩ ⟨s₁, h₁⟩
  by_cases same : pathPair node a s₀ = pathPair node b s₁
  · exact Or.inr (pathPair_child same)
  · exact Or.inl (Or.inr (Or.inl ⟨_, _, _, _, h₀, h₁, same, rfl⟩))

end GradedTwoPermutation.Sampling.Wave1B
