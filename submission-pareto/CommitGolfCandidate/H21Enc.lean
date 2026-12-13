import CommitGolfCandidate.H21Holes
import CommitGolfCandidate.Layout2Abstract

/-! # H21: the opener's encoding `sqEnc` and the checker's view of honest proofs

`sqEnc p H` is the one-byte encoding `obEnc p H`, squeezed when `k ≠ 0`. On honest proofs the checker's prepass
undoes the squeeze: `unsq (honest sqEnc input) = honest obEnc input`. -/
namespace CommitGolfCandidate.H21
open CommitGolf TwoPermutationPrototype
open TwoPermutationPrototype.QuartetCertificate (honestCheckInput honestCheckInputEnc)

set_option maxHeartbeats 4000000

def sqEnc (p : Positions) (H : Proof) : Proof :=
  if p.card = 0 then Layout2.Cap.obEnc p H else squeeze (Layout2.Cap.obEnc p H)

theorem ob_len_le (p : Positions) (H : Proof) : (Layout2.Cap.obEnc p H).length ≤ H.length := by
  have e : (Layout2.Cap.encoder p H).length = H.length := by simp [Layout2.Cap.encoder]
  unfold Layout2.Cap.obEnc
  split
  · rw [List.length_take]; omega
  · omega

theorem honest_ob_fit (o : Oracle) (m : Message) (p : Positions) (s : Sampling.CompleteSaltTape) :
    (Layout2.Cap.obEnc p (honestCheckInput o m p s).proof).length ≤ 534*p.card+3808 := by
  have hl := PackedHonest.honest_proof_length o m p s
  have nb := Opening.opening_nodes_bound p
  have le := ob_len_le p (honestCheckInput o m p s).proof
  omega

theorem unsq_honest (o : Oracle) (m : Message) (p : Positions) (s : Sampling.CompleteSaltTape) :
    unsq (honestCheckInputEnc sqEnc o m p s) = honestCheckInputEnc Layout2.Cap.obEnc o m p s := by
  by_cases k0 : p.card = 0
  · have same : honestCheckInputEnc sqEnc o m p s = honestCheckInputEnc Layout2.Cap.obEnc o m p s := by
      unfold honestCheckInputEnc sqEnc; simp only [k0, if_true]
    rw [same]
    unfold unsq
    have k0' : (honestCheckInputEnc Layout2.Cap.obEnc o m p s).positions.card = 0 := k0
    rw [if_pos (Or.inl k0')]
  · let H := (honestCheckInput o m p s).proof
    let P := Layout2.Cap.obEnc p H
    have fit : P.length ≤ 534*p.card+3808 := honest_ob_fit o m p s
    have hc : holeCount P.length ≤ p.card := by unfold holeCount; split <;> omega
    have u := unsq_squeeze (honestCheckInputEnc sqEnc o m p s) P
      (by show sqEnc p H = _; unfold sqEnc; rw [if_neg k0])
      k0 (by
        have := Checker.checker_positions_bound (honestCheckInput o m p s)
        have pp : (honestCheckInput o m p s).positions = p := rfl
        rw [pp] at this; unfold CAP; omega) fit
      (fun j hj b hb => honest_wire_hole o m p s j b (by omega) hb)
    rw [u]
    rfl

end CommitGolfCandidate.H21
