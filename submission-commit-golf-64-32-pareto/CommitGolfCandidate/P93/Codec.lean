import CommitGolfCandidate.P93.Spec
import CommitGolfCandidate.C18.Codec

/-! # P93 — exact proof length of `c4Proof93` and `ProofSize 66688` from the view refinement

R1's `C18/Codec.lean` (`exact_bytes`, `builder_size`, `proof_size_from_view`) for `builder93`,
with CapSpec's `splitLength93` / `splitLength93_le`. -/

namespace GradedParent.P93
open CommitGolf OracleComp GradedParent GradedParent.C8 GradedParent.C4
open GradedTwoPermutation.Sampling
open GradedTwoPermutation.Sampling.C18 (widths widths_append encode_len)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem pos_width93 (g : Nat → Nat) (heap : Nat → Digest) (i : Index) (s : BitVec 128) :
    widths g (positionFields93 heap i s) =
      ((128 :: (List.range 15).map levelWidth93).map g).sum := by
  simp [widths, positionFields93, List.map_map, Function.comp_def]

theorem widths_positions93 (p : Positions) (heap : Nat → Digest)
    (s : {i : Index // i ∈ p} → BitVec 128) (xs : List {i // i ∈ p}) :
    let fs := xs.flatMap (fun i => positionFields93 heap i.val (s i))
    widths (· / 64) fs = 49 * xs.length ∧ widths (· % 64) fs = 572 * xs.length := by
  induction xs with
  | nil => simp [widths]
  | cons i xs ih =>
    dsimp only at ih ⊢
    simp only [List.flatMap_cons, List.length_cons, widths_append, pos_width93,
      position_field_split93.1, position_field_split93.2, ih.1, ih.2]
    omega

theorem widths_frontier93 (heap : Nat → Digest) (xs : List Nat) :
    let fs := xs.map (fun n => (capW93 n, heap n))
    widths (· / 64) fs = (xs.map (cw 3 3 4)).sum ∧
      widths (· % 64) fs = (xs.map (cw 38 46 0)).sum := by
  induction xs with
  | nil => simp [widths]
  | cons i xs ih =>
    dsimp only [widths] at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih.1, ih.2]
    unfold capW93 cw
    split_ifs <;> omega

/-- **Exact length** of the P93 proof for any non-empty opening. -/
theorem exact_bytes93 (heap : Nat → Digest) (p : Positions) (s : {i : Index // i ∈ p} → BitVec 128)
    (ne : p.card ≠ 0) :
    (c4Proof93 heap p s).length = splitLength93 p.card (sortedGroups p) := by
  unfold c4Proof93
  rw [ite_eq_right ne, encode_len]
  let xs := p.attach.sort (fun i j => i.val ≤ j.val)
  have hx : xs.length = p.card := by simp [xs]
  have a := widths_positions93 p heap s xs
  have b := widths_frontier93 heap (capFrontier655 (sortedGroups p))
  dsimp only at a b
  unfold splitLength93 frontierFields93
  rw [widths_append, widths_append, a.1, a.2, b.1, b.2, hx]

theorem c4Proof93_size (heap : Nat → Digest) (p : Positions) (s : {i : Index // i ∈ p} → BitVec 128)
    (h : p.card = BATCH) : (c4Proof93 heap p s).length ≤ 66688 := by
  rw [exact_bytes93 _ _ _ (by rw [h]; decide), h]
  exact splitLength93_le _

theorem builder93_size (c : Compression) (perm : Block → Block) (p : Positions)
    (s : GradedTwoPermutation.Sampling.C18.OpenedSalts120 p)
    (v : DigestTape) (h : p.card = BATCH) : (builder93 c perm p s v).2.length ≤ 66688 :=
  c4Proof93_size _ _ _ h

section
local instance {α : Type} : MeasurableSpace α := ⊤
theorem length_event93 (s : Scheme) (o : Oracle) (m : Message) (p : Positions) :
    (fun r : Scheme.HonestResult => r.proofBytes ≤ 66688) <$> s.honest o m p =
      (fun v : Commitment × Proof => v.2.length ≤ 66688) <$>
        fixedOracleRun o (executableTranscript s m p) := by
  simp only [Scheme.honest, executableTranscript, fixed_oracle_run_bind,
    fixed_oracle_run_pure, map_bind, map_pure]
  simp only [fixedOracleRun, bind_map_left]

set_option linter.constructorNameAsVariable false in
/-- **`ProofSize 66688` from the P93 view refinement.** -/
theorem proof_size_from_view93 (s : Scheme) (h : Refinement93 s) : s.ProofSize 66688 := by
  intro o m p k
  rw [length_event93, (h o m p).prEvent_eq]
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro v hv
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
  obtain ⟨salts, _, rfl⟩ := hv
  rw [view93_eq]
  exact builder93_size _ _ _ _ _ k
end

#print axioms proof_size_from_view93

end GradedParent.P93
