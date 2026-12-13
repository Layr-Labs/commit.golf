import CommitGolfCandidate.Layout2CapOpenerSpec
import CommitGolfCandidate.Layout2Closing
import CommitGolfCandidate.W64Opened

namespace CommitGolfCandidate.W64.Writer
open TwoPermutationPrototype
open TwoPermutationPrototype.GroupedOpening.Layout2V2
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening TwoPermutationPrototype.GroupedOpening.Layout2
open Sampling
open CommitGolfCandidate.Layout2 (convert encTables decTables)
open CommitGolfCandidate.Layout2CapStage (CapStage frontierDigests)
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2048
set_option Elab.async false

structure Virtual (o : Oracle) (m : Message) (k : BitVec 192) (p : Positions)
    (td : BitVec (8*actual.sizes.trapdoor)) : Prop where
  heap : ∀ n, 0<n → n<4194304 → Visible p n → Opening.trapdoorHeap (s:=actual) td n =
    QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n
  replies : ∀ g<4194304, groupReply td g = o.permutation (quartetEncode (Quartet.quartetPayload
    (pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (Grouped.chainSalts o k)) g))
  key : keyOf td = k

theorem selected_proof (o : Oracle) (m : Message) (k : BitVec 192) (p : Positions)
    (vtd : BitVec (8*actual.sizes.trapdoor)) (v : Virtual o m k p vtd) :
    proofFromTrapdoor (s:=actual) (refTd o vtd p) p =
      (Quartet.honestView Quartet.builder o.compression (BiPermutation.equiv Block o.permutation) m p
        (Permutation.LinkedSalt.salts QuartetCounterCertificate.linkedSchedule o.permutation k)).2 := by
  let d := pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (Grouped.chainSalts o k)
  rw [opened_selected o vtd p d v.heap v.replies, v.key]
  rfl

theorem selected_clean (o : Oracle) (m : Message) (k : BitVec 192) (p : Positions)
    (vtd : BitVec (8*actual.sizes.trapdoor)) (v : Virtual o m k p vtd) :
    CleanRecords actual (refTd o vtd p) p := by
  let d := pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (Grouped.chainSalts o k)
  have heap (n : Nat) (pos : 0<n) (hn : n<4194304) (vis : Visible p n) :
      Opening.trapdoorHeap (s:=actual) (refTd o vtd p) n=
        Quartet.upperHeap (Quartet.quartetLookup (BiPermutation.equiv Block o.permutation)) o.compression d n := by
    rw [ref_heap o _ p n hn]
    exact v.heap n pos hn vis
  constructor
  · intro j hj a
    rw [record_fields actual _ p j hj]
    show (Opening.trapdoorHeap (s:=actual) _ (upperNode (posAt p j) (2+a.val) ^^^ 1)).extractLsb' 240 16=0
    have r := CommitGolfCandidate.Layout2.bandA_sibling_range (posAt p j) a
    have hv : Visible p (upperNode (posAt p j) (2+a.val) ^^^ 1) :=
      Or.inr ⟨_,pos_at_mem p j hj,Replay.lower_sibling _ _ (by omega) (by have := a.isLt;omega)⟩
    rw [heap _ (by omega) (by omega) hv]
    exact CommitGolfCandidate.Layout2.upper_heap_high_240 _ _ _ _ r.1 r.2
  · intro j hj b
    rw [record_fields actual _ p j hj]
    show (Opening.trapdoorHeap (s:=actual) _ (upperNode (posAt p j) (6+b.val) ^^^ 1)).extractLsb' 238 18=0
    have r := CommitGolfCandidate.Layout2.bandB_sibling_range (posAt p j) b
    have hv := Replay.upper_sibling (posAt p j) (6+b.val) (by omega) (by have := b.isLt;omega)
    rw [heap _ r.1 (by omega) (Or.inl hv.2)]
    exact upper_heap_high _ _ _ _ r.1 r.2

theorem lower_eq (o : Oracle) (m : Message) (k : BitVec 192) (p : Positions)
    (vtd : BitVec (8*actual.sizes.trapdoor)) (v : Virtual o m k p vtd) :
    l2ProofFromPass (s:=actual) vtd (passEnd o vtd p) p =
      l2Enc p (Quartet.honestView Quartet.builder o.compression (BiPermutation.equiv Block o.permutation) m p
        (Permutation.LinkedSalt.salts QuartetCounterCertificate.linkedSchedule o.permutation k)).2 := by
  rw [pass_proof_eq o _ p _ (end_seen o _ p), ← selected_proof o m k p vtd v,
    l2_proof_convert actual actual_layout _ p (selected_clean o m k p vtd v)]
  rfl

private theorem frontier_node_bounds (groups : List Nat) (node height : Nat)
    (span : Opening.CapSpan node height) (entry : Nat)
    (member : entry ∈ capFrontierNodes groups node height) : 0 < entry ∧ entry < 512 := by
  induction height generalizing node with
  | zero =>
    unfold capFrontierNodes at member
    split at member
    · simp at member
    · rw [List.mem_singleton] at member
      subst entry
      exact Opening.cap_span_node _ _ span
  | succ height ih =>
    unfold capFrontierNodes at member
    split at member
    · obtain ⟨left,right⟩ := Opening.cap_span_children node height span
      rcases List.mem_append.mp member with child | child
      · exact ih _ left child
      · exact ih _ right child
    · rw [List.mem_singleton] at member
      subst entry
      exact Opening.cap_span_node _ _ span

theorem selected_digests (o : Oracle) (m : Message) (k : BitVec 192) (p : Positions)
    (vtd : BitVec (8*actual.sizes.trapdoor)) (v : Virtual o m k p vtd) :
    ∀ d ∈ frontierDigests (s:=actual) vtd p, d.extractLsb' 238 18=0 := by
  intro d hd
  unfold frontierDigests at hd
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hd
  have r : 0<n ∧ n<512 := by
    unfold Opening.openingNodes at hn
    split at hn
    · simp at hn
    · exact frontier_node_bounds _ 1 8 Opening.cap_span_root n hn
  change (Opening.trapdoorHeap (s:=actual) vtd n).extractLsb' 238 18=0
  have h : Opening.trapdoorHeap (s:=actual) vtd n=_ := v.heap n r.1 (by omega) (Or.inl (by omega))
  rw [h]
  exact upper_heap_high _ _ _ _ r.1 (by omega)

theorem cap_eq (capRaw : List (BitVec 256) → List Byte) (cap : CapStage capRaw)
    (o : Oracle) (m : Message) (k : BitVec 192) (p : Positions)
    (vtd : BitVec (8*actual.sizes.trapdoor)) (v : Virtual o m k p vtd) :
    l2bProofFromPass (s:=actual) capRaw vtd (passEnd o vtd p) p =
      l2bEnc p (Quartet.honestView Quartet.builder o.compression (BiPermutation.equiv Block o.permutation) m p
        (Permutation.LinkedSalt.salts QuartetCounterCertificate.linkedSchedule o.permutation k)).2 := by
  let H := (Quartet.honestView Quartet.builder o.compression (BiPermutation.equiv Block o.permutation) m p
        (Permutation.LinkedSalt.salts QuartetCounterCertificate.linkedSchedule o.permutation k)).2
  let td := vtd
  let ld := actual.initialState .opening (td,p)
  let pass := passEnd o td p
  let R := (List.range p.card).flatMap (physRecord2 ld pass p) ++ physFlush ld p
  let ds := frontierDigests (s:=actual) td p
  have rl : R.length=534*p.card := prefix_length ld pass p
  have v2b : l2bProofFromPass (s:=actual) capRaw td pass p=R ++ capRaw ds := rfl
  have v2a : l2ProofFromPass (s:=actual) td pass p=R ++ foldNodes ds := rfl
  have old : CommitGolfCandidate.Layout2.Quartet.encoder p H=R ++ foldNodes ds := by
    rw [← v2a]; exact (lower_eq o m k p vtd v).symm
  have fl := fold_nodes_length ds
  have cl := cap.length ds
  have hlen : H.length=534*p.card+capOffset ds.length := by
    have := congrArg List.length old
    rw [CommitGolfCandidate.Layout2.Quartet.encoder_length, List.length_append, rl, fl] at this
    exact this
  have dsl : ds.length ≤ 128 := by
    show ((Opening.openingNodes p).map (fun n => td.extractLsb' (256*n) 256)).length ≤ 128
    rw [List.length_map]; exact Opening.opening_nodes_bound p
  show l2bProofFromPass (s:=actual) capRaw td pass p=_
  rw [v2b]
  apply CommitGolfCandidate.Layout2.Cap.encoder_of_blocks p H
  · rw [List.length_append, rl, cl, hlen]
  · intro j _ hj
    have hR : j<R.length := by omega
    rw [old, List.getElem?_append_left hR, List.getElem?_append_left hR]
  · intro g j hj hlt
    have hc : 952*g+j<capOffset ds.length := by omega
    have cap_at := cap.honest ds dsl (selected_digests o m k p vtd v) g j hj hc
    have lhs : (R ++ capRaw ds)[534*p.card+(952*g+j)]?.getD 0=(capRaw ds)[952*g+j]?.getD 0 := by
      rw [show 534*p.card+(952*g+j)=R.length+(952*g+j) by omega,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have src : ∀ z, (CommitGolfCandidate.Layout2.Quartet.encoder p H)[534*p.card+(952*g+z)]?.getD 0=
        (foldNodes ds)[952*g+z]?.getD 0 := by
      intro z
      rw [old, show 534*p.card+(952*g+z)=R.length+(952*g+z) by omega,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have nlen : H.length-534*p.card=capOffset ds.length := by omega
    rw [lhs, cap_at, nlen]
    simp only [src]

theorem honest_length (o : Oracle) (m : Message) (k : BitVec 192) (p : Positions)
    (td : BitVec (8*actual.sizes.trapdoor)) (v : Virtual o m k p td) :
    (Quartet.honestView Quartet.builder o.compression (BiPermutation.equiv Block o.permutation) m p
        (Permutation.LinkedSalt.salts QuartetCounterCertificate.linkedSchedule o.permutation k)).2.length=
      QuartetOpening.proofLength p := by
  let ld := actual.initialState .opening (td,p)
  let pass := passEnd o td p
  let ds := frontierDigests (s:=actual) td p
  have rl : ((List.range p.card).flatMap (physRecord2 ld pass p) ++ physFlush ld p).length=534*p.card :=
    prefix_length ld pass p
  have v2a : l2ProofFromPass (s:=actual) td pass p=
      ((List.range p.card).flatMap (physRecord2 ld pass p) ++ physFlush ld p) ++ foldNodes ds := rfl
  have e := congrArg List.length (lower_eq o m k p td v)
  rw [v2a, CommitGolfCandidate.Layout2.Quartet.encoder_length, List.length_append, rl, fold_nodes_length] at e
  have dl : ds.length=(Opening.openingNodes p).length := by
    show ((Opening.openingNodes p).map (fun n => td.extractLsb' (256*n) 256)).length=_
    rw [List.length_map]
  rw [← e, dl, proof_length_split]

theorem proof_eq (capRaw : List (BitVec 256) → List Byte) (cap : CapStage capRaw)
    (o : Oracle) (m : Message) (k : BitVec 192) (p : Positions)
    (vtd : BitVec (8*actual.sizes.trapdoor)) (v : Virtual o m k p vtd) :
    obProofFromPass capRaw vtd (passEnd o vtd p) p =
      obEnc p (Quartet.honestView Quartet.builder o.compression (BiPermutation.equiv Block o.permutation) m p
        (Permutation.LinkedSalt.salts QuartetCounterCertificate.linkedSchedule o.permutation k)).2 := by
  have len := (cap_encoder_length p _).trans (honest_length o m k p vtd v)
  have split := proof_length_split p
  have nb := Opening.opening_nodes_bound p
  unfold obProofFromPass obEnc
  rw [cap_eq capRaw cap o m k p vtd v, len]
  unfold CommitGolfCandidate.Layout2CapStage.dropped
  by_cases hd : p.card=128 ∧ (Opening.openingNodes p).length=128
  · have L : QuartetOpening.proofLength p=72160 := by rw [split, hd.1, hd.2]; rfl
    rw [if_pos hd, if_pos ⟨hd.1, L⟩, L]
  · have nd : ¬(p.card=128 ∧ QuartetOpening.proofLength p=72160) := by
      rintro ⟨c, h⟩
      apply hd
      refine ⟨c, ?_⟩
      rw [split, c] at h
      unfold capOffset at h
      omega
    rw [if_neg hd, if_neg nd, Nat.sub_zero, List.take_of_length_le (by rw [len])]

end CommitGolfCandidate.W64.Writer
