import CommitGolfCandidate.W64C7CheckHonest
import CommitGolfCandidate.W64C7Laws

namespace CommitGolfCandidate.W64C7.Honest
open CommitGolfCandidate.W64C7.OpenLaw
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.Sampling TwoPermutationPrototype.Sampling.Quartet
open TwoPermutationPrototype.GroupedOpening (virtualTd keyOf)
open TwoPermutationPrototype.Grouped (trapdoorGroupReply)
open TwoPermutationPrototype.Grouped (wordPC)
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.OpenFixed CommitGolfCandidate.W64C7.Commit

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute TwoPermutationPrototype.GroupedOpening.virtualTd
  QuartetCommit.physicalHeap W64.virtual W64.replayHeap

noncomputable abbrev tree (o : Oracle) (m : Message) (salts : CompleteSaltTape) :=
  c7HeapFrom o.compression (QuartetCommit.physicalHeap o m salts)

noncomputable abbrev leaves (o : Oracle) (m : Message) (salts : CompleteSaltTape) :=
  pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m salts

noncomputable def recBytes (o : Oracle) (m : Message) (salts : CompleteSaltTape) (i : Index) :=
  c7RecPrefixPhys (leaves o m salts) (tree o m salts) i (salts i)

noncomputable def stream (o : Oracle) (m : Message) (salts : CompleteSaltTape) (l : List Index) :=
  packBitsLE (c7StreamBits (tree o m salts) l)

noncomputable def proof (o : Oracle) (m : Message) (salts : CompleteSaltTape) (l : List Index) :=
  l.flatMap (recBytes o m salts) ++ stream o m salts l

theorem order_eq (p : Positions) :
    (p.attach.sort (fun i j => i.val ≤ j.val)).map Subtype.val = p.sort (· ≤ ·) := by
    have hperm : ((p.attach.sort (fun i j => i.val ≤ j.val)).map Subtype.val).Perm (p.sort (· ≤ ·)) := by
      refine List.Perm.trans ?_ (Finset.sort_perm_toList p (· ≤ ·)).symm
      have hp' := (Finset.sort_perm_toList p.attach (fun i j => i.val ≤ j.val)).map Subtype.val
      refine hp'.trans ?_
      rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.coe_toList]
      have h := congrArg Finset.val (Finset.attach_map_val (s := p)); simpa [Finset.map_val] using h
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (List.Pairwise.map _ (fun _ _ h => h) (Finset.pairwise_sort p.attach (fun i j => i.val ≤ j.val)))
      (Finset.pairwise_sort p (· ≤ ·)) hperm

theorem honest_data (o : Oracle) (m : Message) (p : Positions) (c : Commitment × Commit.TD)
    (pf : Proof) (hpos : 1 ≤ p.card)
    (hc : c ∈ support (fixedOracleRun o (Artifact.submission.scheme.commit m)))
    (hpf : pf ∈ support (fixedOracleRun o (Artifact.submission.scheme.opening c.2 p))) :
    ∃ salts : CompleteSaltTape, c.1 = tree o m salts 1 ∧
      pf = proof o m salts (p.sort (· ≤ ·)) ∧ pf.length ≤ CheckTop.PROOF_CAP := by
  rw [c7_opening_fixed o c.2 p, support_pure, Set.mem_singleton_iff] at hpf
  subst pf
  have hcap := (CheckHonest.c7ProofOf_eq_decomp o c.2 p hpos).2.2.2
  have hcommit : fixedOracleRun o (Artifact.submission.scheme.commit m) =
      (do let k ← $ᵗ CommitGolfCandidate.Permutation.NonceChain.Key
          pure (Artifact.submission.readCommit (c7Output (c7Terminal o m k)))) := by
    change fixedOracleRun o (Artifact.submission.readCommit <$> Artifact.submission.run .commit m) = _
    rw [fixed_oracle_run_map]
    unfold fixedOracleRun
    rw [Commit.counted o m]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    rfl
  rw [hcommit] at hc
  erw [mem_support_bind_iff] at hc
  obtain ⟨k, _, hc⟩ := hc
  erw [support_pure, Set.mem_singleton_iff] at hc
  subst c
  have hphys := Commit.physical o m k
  refine ⟨Grouped.chainSalts o k, hphys.1.trans (c7Heap_eq_c7HeapFrom _ _ _ _), ?_, hcap⟩
  rw [c7_proofOf_honest o m k _ p hphys.2]
  have hne : (p.attach.sort (fun i j => i.val ≤ j.val)).isEmpty = false := by
    have : 0 < (p.attach.sort (fun i j => i.val ≤ j.val)).length := by
      rw [Finset.length_sort, Finset.card_attach]; omega
    generalize p.attach.sort (fun i j => i.val ≤ j.val) = ls at this ⊢
    cases ls with
    | nil => simp at this
    | cons _ _ => rfl
  unfold Quartet.honestView c7BuilderPhys c7BuilderPhysFrom proof
  dsimp only
  rw [hne, ite_eq_right (by decide), ← order_eq p, List.flatMap_map]
  unfold recBytes stream tree leaves QuartetCommit.physicalHeap upperHeap
  rfl

theorem c7RecPrefixPhys_length (leaves : DigestTape) (heap : Nat → BitVec 256)
    (index : Index) (salt : BitVec 128) :
    (c7RecPrefixPhys leaves heap index salt).length = 488 := by
  have hsalt : (saltBytes salt).length = 16 := by simp [saltBytes]
  have hd : ∀ x : BitVec 256, (digestBytes x).length = 32 := fun x => by simp [digestBytes]
  have hb : ∀ x : BitVec 192, (bytesOf192 x).length = 24 := fun x => by simp [bytesOf192]
  have hp : ∀ xs : List (BitVec 48), xs.length = 4 → (pack48s xs).length = 24 := by
    intro xs hxs
    match xs with
    | [a, b, c, d] => simp [pack48s, bytesOf192]
    | [] | [_] | [_, _] | [_, _, _] | _::_::_::_::_::_ => simp at hxs
  have hq : ((List.range 4).flatMap fun s =>
      if s == index.val % 4 then digestBytes (heap (4194304 + index.val / 4))
      else digestBytes (leafAt leaves (4 * (index.val / 4) + s))).length = 128 := by
    have : ∀ s, (if s = index.val % 4 then digestBytes (heap (4194304 + index.val / 4))
        else digestBytes (leafAt leaves (4 * (index.val / 4) + s))).length = 32 := by
      intro s; split <;> exact hd _
    simp [List.length_flatMap, this]
  simp only [c7RecPrefixPhys, List.length_append, hsalt, hd, hb, hq]
  have h3 : ((List.range 3).flatMap fun i =>
      bytesOf192 ((heap (((4194304 + index.val / 4) / 2 ^ (3 + i)) ^^^ 1)).extractLsb' 0 192)).length = 72 := by
    simp [List.length_flatMap, hb]
  have h8 : ((List.range 8).flatMap fun j =>
      bytesOf192 ((heap (((4194304 + index.val / 4) / 2 ^ (6 + j)) ^^^ 1)).extractLsb' 0 192)).length = 192 := by
    simp [List.length_flatMap, hb]
  rw [h3, h8, hp _ (by simp)]

theorem rec_len (o : Oracle) (m : Message) (salts : CompleteSaltTape) (i : Index) :
    (recBytes o m salts i).length = 488 := c7RecPrefixPhys_length _ _ _ _

theorem records_len (o : Oracle) (m : Message) (salts : CompleteSaltTape) (l : List Index) :
    (l.flatMap (recBytes o m salts)).length = 488 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.length_append, rec_len, ih, List.length_cons]; omega

end CommitGolfCandidate.W64C7.Honest
