import CommitGolfCandidate.W64VirtualBase

namespace CommitGolfCandidate.W64
open CommitGolf CommitGolfCandidate TwoPermutationPrototype
open TwoPermutationPrototype.GroupedOpening TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 80000
set_option maxRecDepth 1800

attribute [local irreducible] virtual replayHeap QuartetCommit.physicalHeap Grouped.packedOutput Grouped.seededLeaves Layout2V2.passEnd Layout2V2.obProofFromPass

private theorem keyFromWords {w : Nat} (td : BitVec w) (k : BitVec 192)
    (words : ∀ j : Fin 3, Grouped.savedKey td j=k.extractLsb' (64*j.val) 64) :
    td.extractLsb' (8*4831838216) 192=k := by
  apply BitVec.eq_of_getLsbD_eq;intro bit hb
  let j : Fin 3 := ⟨bit/64,by omega⟩
  have eq := words j
  change td.extractLsb' (8*(4831838216+8*j.val)) 64=_ at eq
  rw [show 8*(4831838216+8*j.val)=8*4831838216+64*j.val by omega] at eq
  have kslice : (td.extractLsb' (8*4831838216) 192).extractLsb' (64*j.val) 64=k.extractLsb' (64*j.val) 64 :=
    (nested_slice _ (show 64*j.val+64≤192 by have:=j.isLt;omega)).trans eq
  have e := congrArg (fun z : BitVec 64 => z.getLsbD (bit%64)) kslice
  simpa only [BitVec.getLsbD_extractLsb',Nat.mod_lt bit (by decide : 0<64),decide_true,Bool.true_and,
    j,Fin.val_mk,Nat.div_add_mod] using e

theorem virtualHonest (o : Oracle) (m : Message) (k : Grouped.Key) (td : TD) (p : Positions)
    (v : Retained o m k td) : Writer.Virtual o m k p (virtual o td p) := by
  constructor
  · intro n pos small vis
    let xs := p.sort (· ≤ ·)
    let current := QuartetCommit.physicalHeap o m (Grouped.chainSalts o k) n
    let stored := td.extractLsb' (256*n) 256
    have h : (if xs.any (fun i => decide (Replay.Covered (Replay.groupOf i) n)) then current else stored)=current := by
      split
      · rfl
      · next outside =>
        rcases vis with retained | ⟨i,mem,cov⟩
        · exact v.nodes n pos retained
        · exact False.elim (outside (List.any_eq_true.mpr ⟨i,by simpa [xs] using mem, by simpa using cov⟩))
    exact (virtual_node o td p n small).trans ((tagRows o m k td v xs n).trans h)
  · intro g hg
    exact (group_reply_eq (virtual o td p) g).symm.trans ((virtual_reply o td p g hg).trans
      ((v.replies g hg).trans ((Grouped.physical_results o m k).2.2.1 g hg)))
  · exact (virtual_key o td p).trans (keyFromWords td k v.key)

noncomputable def proofOf (o : Oracle) (td : TD) (p : Positions) : Proof :=
  let vtd := virtual o td p
  Layout2V2.sqProofFromPass CapB.capRaw vtd (Layout2V2.passEnd o vtd p) p

theorem donor_open (o : Oracle) (td : TD) (p : Positions) :
    fixedOracleRun o (K1Artifact.submission.scheme.opening (virtual o td p) p) = pure (proofOf o td p) := by
  unfold proofOf
  exact Layout2V2.fixed_open CapB.capRaw
    (Layout2CapStage.cap_stage_of (fun ds _ clean => CapB.cap_raw_honest ds clean)) o _ p

theorem proofOf_honest (o : Oracle) (m : Message) (k : Grouped.Key) (td : TD) (p : Positions)
    (v : Retained o m k td) :
    proofOf o td p = CommitGolfCandidate.H21.sqEnc p (Quartet.honestView Quartet.builder
      o.compression (BiPermutation.equiv Block o.permutation) m p
      (Permutation.LinkedSalt.salts QuartetCounterCertificate.linkedSchedule o.permutation k)).2 := by
  unfold proofOf Layout2V2.sqProofFromPass CommitGolfCandidate.H21.sqEnc
  dsimp only
  rw [Writer.proof_eq CapB.capRaw
    (Layout2CapStage.cap_stage_of (fun ds _ clean => CapB.cap_raw_honest ds clean))
    o m k p _ (virtualHonest o m k td p v)]

end CommitGolfCandidate.W64
