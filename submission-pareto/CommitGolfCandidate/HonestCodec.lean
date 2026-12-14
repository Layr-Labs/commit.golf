import CommitGolfCandidate.TwoPermutationTranscript
import CommitGolfCandidate.ProofCodec

/-! The honest packed-mode transcript has the unpacked codec layout, and every stored
internal digest has byte 29 below 64, so the codec round-trips it. -/
namespace TwoPermutationPrototype.Sampling.HonestCodec
open CommitGolf CommitGolfCandidate TwoPermutationPrototype.Sampling

theorem getElem?_flatMap_uniform {α : Type} (L : List α) (f : α → List Byte) (n : Nat)
    (uniform : ∀ a ∈ L, (f a).length = n) (r : Nat) (hr : r < L.length) (o : Nat) (ho : o < n) :
    (L.flatMap f)[n*r + o]? = (f L[r])[o]? := by
  induction L generalizing r with
  | nil => simp at hr
  | cons a rest ih =>
    have ha : (f a).length = n := uniform a (by simp)
    rw [List.flatMap_cons]
    cases r with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ r =>
      rw [List.getElem?_append_right (by rw [ha]; nlinarith), ha,
        show n*(r+1) + o - n = n*r + o by rw [Nat.mul_succ]; omega]
      simp only [List.getElem_cons_succ]
      exact ih (fun b hb => uniform b (by simp [hb])) r (by simp at hr; omega)

theorem internal_byte29 (x : BitVec 256) :
    ((digestBytes ((0#16) ++ CommitGolfCandidate.low240 x))[29]?.getD 0).toNat < 64 := by
  have key : ((((0#16) ++ CommitGolfCandidate.low240 x).extractLsb' (8*29) 8)).toNat < 64 := by
    have hy : (CommitGolfCandidate.lowBits 238 x : BitVec 238).toNat < 2^238 := BitVec.isLt _
    simp only [BitVec.extractLsb'_toNat, CommitGolfCandidate.low240, BitVec.toNat_append,
      BitVec.toNat_ofNat]
    simp
    omega
  simpa [digestBytes] using key

theorem heap_byte29 (compress : Compression) (leaves : DigestTape) (node : Nat)
    (lo : 0 < node) (hi : node < levelLow) :
    ((digestBytes (transcriptHeap true compress leaves node))[29]?.getD 0).toNat < 64 := by
  rw [transcript_heap_parent true compress leaves node lo (by unfold levelLow at hi; change _ < 16777216; omega)]
  have hf : ¬ levelFull ≤ node := by unfold levelFull levelLow at *; omega
  simp only [projectInternal, projectNode, ite_true, hf, Nat.not_le.mpr hi, ite_false]
  exact internal_byte29 _

theorem lower_sibling_low (index : Index) (level : Nat) (later : 9 ≤ level) :
    ((LENGTH + index.val) / 2^level) ^^^ 1 < levelLow := by
  have bounded := index.isLt
  change index.val < 16777216 at bounded
  have scale : 512 ≤ (2:Nat)^level := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) later
  generalize hnode : (LENGTH + index.val) / 2^level = node
  have hi : node < 65536 := by
    rw [← hnode]
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:Nat)^level)).mpr
    have fit : (65536:Nat)*512 ≤ 65536*2^level := Nat.mul_le_mul_left _ scale
    change 16777216+index.val < 65536*2^level
    omega
  change node ^^^ 1 < 65536
  by_cases parity : node % 2 = 0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr parity)]
    omega
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))]
    omega

theorem lower_sibling_internal (index : Index) (level : Nat) (later : 0 < level) (within : level < 16) :
    0 < ((LENGTH + index.val) / 2^level) ^^^ 1 ∧ ((LENGTH + index.val) / 2^level) ^^^ 1 < LENGTH := by
  have bounded := index.isLt
  have scale : 2 ≤ (2:Nat)^level := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show 1 ≤ level by omega)
  have scaleBound : (2:Nat)^level ≤ 32768 :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show level ≤ 15 by omega)).trans (by decide)
  generalize hnode : (LENGTH + index.val) / 2^level = node
  have lo : 2 ≤ node := by
    rw [← hnode]
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2:Nat)^level)).mpr
    change 2*2^level ≤ 16777216+index.val
    omega
  have hi : node < LENGTH := by
    rw [← hnode]
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:Nat)^level)).mpr
    have fit : (16777216:Nat)*2 ≤ 16777216*2^level := Nat.mul_le_mul_left _ scale
    change 16777216+index.val < 16777216*2^level
    change index.val < 16777216 at bounded
    omega
  change 0 < node ^^^ 1 ∧ node ^^^ 1 < 16777216
  change node < 16777216 at hi
  by_cases parity : node % 2 = 0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr parity)]
    omega
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))]
    omega

theorem frontier_nodes_range (groups : List Nat) (node height entry : Nat) (positive : 1 ≤ node)
    (member : entry ∈ capFrontierNodes groups node height) :
    node ≤ entry ∧ entry < (node+1) * 2^height := by
  induction height generalizing node with
  | zero =>
    unfold capFrontierNodes at member
    split at member
    · simp at member
    · rw [List.mem_singleton] at member
      subst member
      simp
  | succ height ih =>
    unfold capFrontierNodes at member
    split at member
    · rcases List.mem_append.mp member with child | child
      · have := ih _ (by omega) child
        rw [Nat.pow_succ]
        constructor
        · omega
        · nlinarith [this.2]
      · have := ih _ (by omega) child
        rw [Nat.pow_succ]
        constructor
        · omega
        · nlinarith [this.2]
    · rw [List.mem_singleton] at member
      subst member
      have : 1 ≤ 2^(height+1) := Nat.one_le_two_pow
      constructor <;> nlinarith

set_option maxRecDepth 20000 in
theorem lower_record_later (heap : Nat → BitVec 256) (index : Index) (salt : BitVec 128)
    (m o : Nat) (hm : m < 13) (ho : o < 30) :
    (lowerRecord true heap index salt)[112 + 30*m + o]? =
      (proofDigestBytes true (heap (((LENGTH + index.val) / 2^(3+m)) ^^^ 1)))[o]? := by
  unfold lowerRecord
  rw [show List.range 16 = List.range (3+13) from rfl, List.range_add, List.flatMap_append,
    ← List.append_assoc]
  have hpre : (saltBytes salt ++ (List.range 3).flatMap (fun level =>
      proofDigestBytes (true && decide (2 < level)) (heap (((LENGTH + index.val) / 2 ^ level) ^^^ 1)))).length = 112 := by
    simp [saltBytes, proofDigestBytes, digestBytes, List.range_succ]
  rw [List.getElem?_append_right (by rw [hpre]; omega), hpre, show 112 + 30*m + o - 112 = 30*m+o by omega,
    List.flatMap_map]
  rw [getElem?_flatMap_uniform (List.range 13) _ 30 (by
      intro a _
      simp [proofDigestBytes, digestBytes, show 2 < 3+a by omega]) m (by simp; omega) o ho]
  have hc : (true && decide (2 < 3+m)) = true := by simp; omega
  simp only [List.getElem_range, Function.comp, hc]

theorem lower_record_byte29 (compress : Compression) (leaves : DigestTape) (index : Index)
    (salt : BitVec 128) (d : Nat) (hd : d < 7) :
    ((lowerRecord true (transcriptHeap true compress leaves) index salt)[292 + 30*d + 29]?.getD 0).toNat < 64 := by
  rw [show 292 + 30*d + 29 = 112 + 30*(d+6) + 29 by omega,
    lower_record_later _ _ _ (d+6) 29 (by omega) (by decide)]
  simp only [proofDigestBytes, ite_true]
  rw [List.getElem?_take_of_lt (by decide)]
  obtain ⟨lo, _⟩ := lower_sibling_internal index (3+(d+6)) (by omega) (by omega)
  exact heap_byte29 compress leaves _ lo (lower_sibling_low index (3+(d+6)) (by omega))

theorem honest_codec_shape (compress : Compression) (positions : Positions)
    (salts : OpenedSalts positions) (leaves : DigestTape) :
    let proof := (transcriptBuilder true compress positions salts leaves).2
    ∃ b, proof.length = 502*positions.card + 30*b ∧ b ≤ 128 ∧
      ∀ j < 7*positions.card + b,
        (proof.getD (ProofCodec.unpackedDigest positions.card j + 29) 0).toNat < 64 := by
  intro proof
  let heap := transcriptHeap true compress leaves
  let ordered := positions.attach.sort (fun i j => i.val ≤ j.val)
  let groups := ordered.map (capGroup ∘ Subtype.val)
  let path := ordered.flatMap (fun index => lowerRecord true heap index.val (salts index))
  let nodes := capFrontierNodes groups 1 8
  have hproof : proof = path ++ frontierProof true heap groups := rfl
  have hord : ordered.length = positions.card := by simp [ordered]
  have hrec : ∀ index ∈ ordered, (lowerRecord true heap index.val (salts index)).length = 502 := by
    intro index _
    simp [lower_record_length]
  have hpath : path.length = 502*positions.card := by
    simp only [path, List.length_flatMap]
    rw [List.map_congr_left (fun index h => hrec index h)]
    simp [hord, Nat.mul_comm]
  have hnodes : nodes.length ≤ 128 :=
    (cap_frontier_length groups 1 8).trans_le (production_boundary_bound (capMarkTree groups 1 8))
  have hfoot : ∀ node ∈ nodes, (proofDigestBytes true (heap node)).length = 30 := by
    intro node _
    simp [proof_digest_length]
  let b := if groups.isEmpty then 0 else nodes.length
  have hflen : (frontierProof true heap groups).length = 30*b := by
    unfold frontierProof
    simp only [b]
    split
    · simp
    · simp only [List.length_flatMap]
      rw [List.map_congr_left (fun node h => hfoot node h)]
      simp [nodes, Nat.mul_comm]
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [hproof, List.length_append, hpath, hflen]
  · simp only [b]; split <;> omega
  intro j hj
  rw [hproof, List.getD_eq_getElem?_getD]
  unfold ProofCodec.unpackedDigest
  split
  · rename_i hjk
    rw [List.getElem?_append_left (by rw [hpath]; omega)]
    have e : 502*(j/7) + 292 + 30*(j%7) + 29 = 502*(j/7) + (292 + 30*(j%7) + 29) := by omega
    rw [e, getElem?_flatMap_uniform ordered _ 502 hrec (j/7) (by rw [hord]; omega) _ (by omega)]
    exact lower_record_byte29 compress leaves _ _ (j%7) (Nat.mod_lt _ (by decide))
  · rename_i hjk
    rw [List.getElem?_append_right (by rw [hpath]; omega), hpath]
    have e : 502*positions.card + 30*(j - 7*positions.card) + 29 - 502*positions.card =
        30*(j - 7*positions.card) + 29 := by omega
    rw [e]
    unfold frontierProof
    split
    · rename_i hempty
      simp only [b, hempty, ite_true] at hj
      omega
    · rename_i hne
      simp only [b, hne, Bool.false_eq_true, ite_false] at hj
      have hidx : j - 7*positions.card < nodes.length := by omega
      rw [getElem?_flatMap_uniform nodes _ 30 hfoot (j - 7*positions.card) hidx 29 (by decide)]
      simp only [proofDigestBytes, ite_true]
      rw [List.getElem?_take_of_lt (by decide)]
      have range := frontier_nodes_range groups 1 8 _ (le_refl 1) (List.getElem_mem hidx)
      exact heap_byte29 compress leaves _ (by omega) (by unfold levelLow; omega)

theorem honest_unpack_pack (compress : Compression) (positions : Positions)
    (salts : OpenedSalts positions) (leaves : DigestTape) :
    let proof := (transcriptBuilder true compress positions salts leaves).2
    ProofCodec.unpack positions.card (ProofCodec.pack positions.card proof) = some proof := by
  intro proof
  obtain ⟨b, len, hb, top⟩ := honest_codec_shape compress positions salts leaves
  have card : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  change positions.card ≤ 16777216 at card
  exact ProofCodec.unpack_pack positions.card b proof len
    (by unfold ProofCodec.packedLength ProofCodec.bodyLength; omega) top

end TwoPermutationPrototype.Sampling.HonestCodec

namespace TwoPermutationPrototype.Sampling
open CommitGolf CommitGolfCandidate

/-- The delivered transcript: the packed-mode commitment with the codec-packed proof. -/
def packedBuilder : TranscriptBuilder := fun compress positions salts leaves =>
  ((transcriptBuilder true compress positions salts leaves).1,
    ProofCodec.pack positions.card (transcriptBuilder true compress positions salts leaves).2)

end TwoPermutationPrototype.Sampling
