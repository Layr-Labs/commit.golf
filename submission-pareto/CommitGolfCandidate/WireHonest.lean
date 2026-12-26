import CommitGolfCandidate.WireRead
import CommitGolfCandidate.Layout2OneByteDecode
import CommitGolfCandidate.Layout2Abstract

namespace CommitGolfCandidate.Wire
open CommitGolf TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.PackedHonest TwoPermutationPrototype.QuartetCertificate
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

private theorem high (o : Oracle) (m : Message) (s : CompleteSaltTape) (idx : Index) :
    (honestHeap o m s (Opening.lowerNode idx 3 ^^^ 1)).extractLsb' 240 16=0 := by
  let n := Opening.lowerNode idx 3 ^^^ 1
  have r : 2^17≤n ∧ n<2^22 := by
    have hi : idx.val<16777216 := idx.isLt
    unfold n Opening.lowerNode LENGTH LOG_LENGTH
    rw [Quartet.xor_one_cases];split <;> omega
  have stored := (Quartet.upper_heap_parent (Quartet.quartetLookup (BiPermutation.equiv Block o.permutation))
    o.compression (honestLeaves o m s) n (by omega) (by omega)).trans (node_keep_band r.1 r.2 _)
  change (honestHeap o m s n).extractLsb' 240 16=0
  unfold honestHeap;rw [stored];unfold ShortTree.padLow;exact BitVec.extractLsb'_append_eq_left

private theorem old (o : Oracle) (m : Message) (p : Positions) (s : CompleteSaltTape) (k : p.card=128)
    (j : Nat) (hj : j<128) (a : Nat) (ha : a<2) :
    view (honestCheckInput o m p s).proof (534*j+174+a)=0 := by
  have present : j<p.card:=by omega
  unfold view
  rw [show 534*j+174+a=534*j+(144+(30+a)) by omega,honest_record_byte _ _ _ _ _ _ present (by omega),
    second_sibling_byte _ _ _ _ _ (by omega),Option.getD_some]
  apply BitVec.eq_of_getLsbD_eq;intro b hb
  have z:=congrArg (fun v : BitVec 16=>v.getLsbD (8*a+b)) (high o m s (QuartetCheck.flipIndex (honestIndex p j present)))
  simpa [BitVec.getLsbD_extractLsb',show 8*a+b<16 by omega,hb,show 8*(30+a)+b=240+(8*a+b) by omega] using z

def encode (p : Positions) (P : Proof) := pack p.card (Layout2.Cap.obEnc p P)

theorem honest (o : Oracle) (m : Message) (p : Positions) (s : CompleteSaltTape) :
    expand (honestCheckInputEnc encode o m p s)=honestCheckInputEnc Layout2.Cap.obEnc o m p s := by
  let i:=honestCheckInputEnc Layout2.Cap.obEnc o m p s
  let H:=(honestCheckInput o m p s).proof
  let f:=(Opening.openingNodes p).length
  have cap : f≤128:=Opening.opening_nodes_bound p
  have len : H.length=534*p.card+(30*f-2*(f/8)):=honest_proof_length o m p s
  have enc : (Layout2.Cap.encoder p H).length=H.length := Layout2.Cap.encoder_len p H
  have shape : i.proof.length=size i.positions.card f := by
    change (Layout2.Cap.obEnc p H).length=size p.card f
    unfold Layout2.Cap.obEnc size
    split_ifs <;> (try rw [List.length_take]) <;> omega
  refine recover i f cap shape ?_
  intro h j hj
  have k : p.card=128:=h.1
  have z:=clean_encoded p H k (by omega) (old o m p s k) j hj
  change view (Layout2.Cap.obEnc p H) (hole j)=0
  unfold Layout2.Cap.obEnc
  split
  · unfold view at z ⊢
    rw [List.getElem?_take,ite_eq_left (by have:=hole_bound hj;omega)]
    exact z
  · exact z
end CommitGolfCandidate.Wire
