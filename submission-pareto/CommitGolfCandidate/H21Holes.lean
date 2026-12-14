import CommitGolfCandidate.H21Squeeze
import CommitGolfCandidate.Layout2OneByteDecode

/-! # H21: the honest wire proof is zero at the holes

Record `j`'s depth-21 sibling (V1 record bytes `144..175`) is a level-21 heap node, whose top 16 bits are zero
(`nodeKeep` keeps 240 bits on `[2^17, 2^22)`). The quartet encoder (`gather encTables` on 2136-byte blocks, then the
184-byte word rearrangement) puts its bytes 30 and 31 at wire bytes `holeBase j` and `holeBase j + 1`. -/
namespace CommitGolfCandidate.H21
open CommitGolf TwoPermutationPrototype
open TwoPermutationPrototype.Sampling (saltBytes proofDigestBytes)
open TwoPermutationPrototype.QuartetCertificate (honestCheckInput)

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Every bit of the two hole bytes of block record `q` comes from V1 bytes `534 q + 174` or `534 q + 175`. -/
theorem table_holes : ∀ r : Fin 5, ∀ q : Fin 4, ∀ b : Fin 2, ∀ i : Fin 8, 1 ≤ r.val → q.val < r.val →
    Layout2.encTables r.val (8*(534*q.val+(16-(534*q.val)%8)+158+b.val)+i.val)/8-(534*q.val+174) < 2 ∧
      534*q.val+174 ≤ Layout2.encTables r.val (8*(534*q.val+(16-(534*q.val)%8)+158+b.val)+i.val)/8 := by
  decide +kernel

theorem gather_zero (τ : Layout2.Tables) (r : Nat) (src : Nat → Byte) (j : Nat)
    (zero : ∀ i, i < 8 → src (τ r (8*j+i)/8) = 0) : Layout2.gather τ r src j = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Layout2.gather_bit _ _ _ _ _ hi, zero i hi]
  simp

/-- The V1 bytes 30 and 31 of record `j`'s depth-21 sibling are zero. -/
theorem honest_v1_hole (o : Oracle) (m : Message) (p : Positions) (s : Sampling.CompleteSaltTape) (j b : Nat)
    (hj : j < p.card) (hb : b < 2) :
    (honestCheckInput o m p s).proof[534*j+174+b]?.getD 0 = 0 := by
  rw [PackedHonest.honest_proof_parts]
  have recs := PackedHonest.fixed_flatmap_length
    (fun i : {i // i ∈ p} => Sampling.Quartet.openingRecord (PackedHonest.honestLeaves o m s)
      (PackedHonest.honestHeap o m s) i.val (s i.val)) 534
    (fun _ => Sampling.Quartet.opening_record_length _ _ _ _) (PackedHonest.honestOrder p)
  rw [PackedHonest.honest_order_length] at recs
  rw [List.getElem?_append_left (by rw [recs]; nlinarith), show 534*j+174+b = 534*j+(174+b) by omega]
  rw [PackedHonest.fixed_flatmap_byte _ 534 (fun _ => Sampling.Quartet.opening_record_length _ _ _ _) _ j (174+b)
    (by rw [PackedHonest.honest_order_length]; exact hj) (by omega)]
  generalize ((PackedHonest.honestOrder p)[j]'(by rw [PackedHonest.honest_order_length]; exact hj)) = idx
  unfold Sampling.Quartet.openingRecord
  let heap := PackedHonest.honestHeap o m s
  let node := (4194304 + (idx.val.val/4 ^^^ 1))/2 ^^^ 1
  have six : ∀ f : Nat → List Byte, (List.range 6).flatMap f = f 0 ++ (f 1 ++ (f 2 ++ (f 3 ++ (f 4 ++ f 5)))) := by
    intro f; simp [List.range_succ, List.flatMap_append]
  rw [six]
  have sl : (saltBytes (s idx.val)).length = 16 := by simp [saltBytes]
  have ml : (([1, 2, 3] : List Nat).flatMap (fun j => digestBytes (Sampling.Quartet.leafAt
      (PackedHonest.honestLeaves o m s) (idx.val.val ^^^ j)))).length = 96 := by simp [digestBytes]
  have l0 : (proofDigestBytes (2 ≤ 0) (heap ((4194304 + (idx.val.val/4 ^^^ 1))/2^0 ^^^ 1))).length = 32 := by
    simp [proofDigestBytes, digestBytes]
  rw [List.getElem?_append_left (by simp only [List.length_append, sl, ml, l0]; simp [proofDigestBytes, digestBytes]; omega),
    List.getElem?_append_right (by rw [List.length_append, sl, ml]; omega), List.length_append, sl, ml,
    show 174+b-(16+96) = 32+(30+b) by omega, List.getElem?_append_right (by rw [l0]; omega), l0,
    show 32+(30+b)-32 = 30+b by omega, List.getElem?_append_left (by simp [proofDigestBytes, digestBytes]; omega)]
  have nb : 2^21 ≤ node ∧ node < 2^22 := by
    have := idx.val.isLt
    change idx.val.val < 16777216 at this
    have x : idx.val.val/4 ^^^ 1 < 4194304 := by
      rw [Sampling.Quartet.xor_one_cases]; split <;> omega
    have y : (4194304 + (idx.val.val/4 ^^^ 1))/2 < 2^22 := by omega
    have z : 2^21 ≤ (4194304 + (idx.val.val/4 ^^^ 1))/2 := by omega
    show 2^21 ≤ (4194304 + (idx.val.val/4 ^^^ 1))/2 ^^^ 1 ∧ (4194304 + (idx.val.val/4 ^^^ 1))/2 ^^^ 1 < 2^22
    rw [Sampling.Quartet.xor_one_cases]
    split <;> omega
  obtain ⟨v, kept⟩ : ∃ v, heap node = ShortTree.padLow v := by
    have h := Sampling.Quartet.upper_heap_parent (Sampling.Quartet.quartetLookup (Sampling.BiPermutation.equiv (BitVec PERMUTATION_WIDTH) o.permutation))
      o.compression (PackedHonest.honestLeaves o m s) node (by omega) (by omega)
    exact ⟨_, h.trans (Sampling.node_keep_240 (node := node) (by omega) nb.2 _)⟩
  change (proofDigestBytes (2 ≤ 1) (heap ((4194304 + (idx.val.val/4 ^^^ 1))/2^1 ^^^ 1)))[30+b]?.getD 0 = 0
  rw [show (4194304 + (idx.val.val/4 ^^^ 1))/2^1 ^^^ 1 = node by rfl, kept]
  unfold proofDigestBytes digestBytes ShortTree.padLow
  simp only [show ¬ (2 ≤ 1) from by decide, decide_false, Bool.false_eq_true, ite_false]
  rw [List.getElem?_ofFn]
  simp only [show 30+b < 32 by omega, dite_true, Option.getD_some]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp only [show i < 8 from hi, decide_true, Bool.true_and, show ¬ (8*(30+b)+i < 240) by omega, ite_false]
  simp

/-- The wire bytes of the quartet encoder at the holes of record `j < k` read V1 hole bytes. -/
theorem quartet_wire_hole (p : Positions) (H : Proof) (j b : Nat) (hj : j < p.card) (hb : b < 2)
    (long : 534*p.card ≤ H.length)
    (zero : ∀ b', b' < 2 → H[534*j+174+b']?.getD 0 = 0) :
    (Layout2.Quartet.encoder p H)[holeBase j + b]?.getD 0 = 0 := by
  let k := p.card
  let w := 16-(534*j)%8
  let c := 534*j+w+158+b
  have inside : holeBase j + b < 534*k := by unfold holeBase; omega
  unfold Layout2.Quartet.encoder
  rw [Layout2.Quartet.read_transform _ _ _ _ _ (by simpa using long) (by simp; unfold holeBase at inside ⊢; omega)]
  have idx : Layout2.Quartet.index true k (Layout2.Quartet.selectors p) (holeBase j + b) = c := by
    unfold Layout2.Quartet.index
    rw [if_pos inside]
    have q : (holeBase j + b)/534 = j := by unfold holeBase; omega
    have r : (holeBase j + b)%534 = 40+2*((j+3)%4)+b := by unfold holeBase; omega
    simp only [q, r]
    have win : Layout2.Quartet.window j = w := rfl
    rw [win]
    have lo : w ≤ 40+2*((j+3)%4)+b := by dsimp [w]; omega
    have hi : 40+2*((j+3)%4)+b < w+184 := by dsimp [w]; omega
    have d : (40+2*((j+3)%4)+b-w)/8 = 3 := by dsimp [w]; omega
    have e : (40+2*((j+3)%4)+b-w)%8 = 6+b := by dsimp [w]; omega
    unfold Layout2.Quartet.within
    rw [if_pos ⟨lo, hi⟩, d, e]
    simp only [Layout2.Quartet.wordAt]
    dsimp [c]
    omega
  rw [idx]
  have cl : c < (Layout2.convert Layout2.encTables k H).length := by
    rw [Layout2.convert_length]; dsimp [c, w]; omega
  rw [List.getElem?_eq_getElem cl]
  simp only [Option.getD_some, Layout2.convert, List.getElem_ofFn, Layout2.convertAt]
  rw [if_pos (by dsimp [c, w]; omega)]
  have cg : c/2136 = j/4 := by dsimp [c, w]; omega
  have cr : c%2136 = 534*(j%4)+(16-(534*(j%4))%8)+158+b := by dsimp [c, w]; omega
  rw [cg, cr]
  apply gather_zero
  intro i hi
  have rpos : 1 ≤ Layout2.blockSize k (j/4) ∧ Layout2.blockSize k (j/4) ≤ 4 ∧ j%4 < Layout2.blockSize k (j/4) := by
    unfold Layout2.blockSize; split <;> omega
  have t := table_holes ⟨Layout2.blockSize k (j/4), by omega⟩ ⟨j%4, by omega⟩ ⟨b, hb⟩ ⟨i, hi⟩ rpos.1 rpos.2.2
  simp only at t
  generalize Layout2.encTables (Layout2.blockSize k (j/4)) (8*(534*(j%4)+(16-(534*(j%4))%8)+158+b)+i)/8 = u at t ⊢
  have e : 2136*(j/4)+u = 534*j+174+(u-(534*(j%4)+174)) := by omega
  rw [e]
  exact zero _ (by omega)

/-- The honest wire proof (`obEnc` of the honest proof) is zero at the holes of every record. -/
theorem honest_wire_hole (o : Oracle) (m : Message) (p : Positions) (s : Sampling.CompleteSaltTape) (j b : Nat)
    (hj : j < p.card) (hb : b < 2) :
    at' (Layout2.Cap.obEnc p (honestCheckInput o m p s).proof) (holeBase j + b) = 0 := by
  let H := (honestCheckInput o m p s).proof
  have long : 534*p.card ≤ H.length := by
    rw [PackedHonest.honest_proof_length]; omega
  have inside : holeBase j + b < 534*p.card := by unfold holeBase; omega
  have qw : (Layout2.Quartet.encoder p H)[holeBase j + b]?.getD 0 = 0 :=
    quartet_wire_hole p H j b hj hb long (fun b' hb' => honest_v1_hole o m p s j b' hj hb')
  have cw : (Layout2.Cap.encoder p H)[holeBase j + b]?.getD 0 = 0 := by
    unfold Layout2.Cap.encoder
    rw [Layout2.Cap.read_transform _ _ _ _ (by simp; omega), if_neg (by omega)]
    exact qw
  unfold at' Layout2.Cap.obEnc
  split
  · rename_i h
    rw [List.getElem?_take]
    have : holeBase j + b < 72159 := by rw [h.1] at inside; omega
    simp only [this, ite_true]
    exact cw
  · exact cw

end CommitGolfCandidate.H21
