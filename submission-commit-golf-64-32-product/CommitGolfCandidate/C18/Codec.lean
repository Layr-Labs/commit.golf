import CommitGolfCandidate.C18.Machines
import CommitGolfCandidate.C18.Resources
import CommitGolfCandidate.GradedReference.C4ProofSize

/-! Exact length and maximum of the actual split encoder on arbitrary positions.
Transfers the length bound to Scheme.ProofSize via transcript refinement alone. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent GradedParent.C8 GradedParent.C4
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option autoImplicit false

abbrev Fields := List (Nat × Digest)
def widths (g : Nat → Nat) (fs : Fields) := (fs.map (fun f => g f.1)).sum

theorem widths_append (g : Nat → Nat) (l r : Fields) :
    widths g (l ++ r) = widths g l + widths g r := by simp [widths]

theorem sections (fs : Fields) :
    (fs.flatMap (fun f => wordPart f.1 f.2)).length = 64 * widths (· / 64) fs ∧
    (fs.flatMap (fun f => restPart f.1 f.2)).length = widths (· % 64) fs := by
  induction fs with
  | nil => simp [widths]
  | cons f fs ih =>
    have w : (wordPart f.1 f.2).length = 64 * (f.1 / 64) := by
      simp only [wordPart,fieldBits,List.length_take,List.length_map,List.length_range]
      omega
    have r : (restPart f.1 f.2).length = f.1 % 64 := by
      simp only [restPart,fieldBits,List.length_drop,List.length_map,List.length_range]
      omega
    simp only [List.flatMap_cons,List.length_append,w,r,ih.1,ih.2]
    simp [widths,Nat.mul_add]

theorem encode_len (fs : Fields) : (encodeFields fs).length =
    8 * widths (· / 64) fs + (widths (· % 64) fs + 7) / 8 := by
  simp only [encodeFields, List.length_append, bitsToBytes,List.length_map,List.length_range,
    (sections fs).1,(sections fs).2]
  omega

theorem pos_width (g : Nat → Nat) (heap : Nat → Digest) (i : Index) (s : Salt120) :
    widths g (positionFields120 heap i s) =
      ((120 :: (List.range 15).map levelWidth).map g).sum := by
  simp [widths,positionFields120,List.map_map,Function.comp_def]

theorem widths_positions (p : Positions) (heap : Nat → Digest) (s : OpenedSalts120 p)
    (xs : List {i // i ∈ p}) :
    let fs := xs.flatMap (fun i => positionFields120 heap i.val (s i))
    widths (· / 64) fs = 48 * xs.length ∧ widths (· % 64) fs = 626 * xs.length := by
  induction xs with
  | nil => simp [widths]
  | cons i xs ih =>
    dsimp only at ih ⊢
    simp only [List.flatMap_cons,List.length_cons,widths_append,pos_width,
      position_field_split120.1,position_field_split120.2,ih.1,ih.2]
    omega

theorem widths_frontier (heap : Nat → Digest) (xs : List Nat) :
    let fs := xs.map (fun n => (capWidth n,heap n))
    widths (· / 64) fs = 3 * xs.length ∧
      widths (· % 64) fs = (xs.map (nodeWidth 39 46)).sum := by
  induction xs with
  | nil => simp [widths]
  | cons i xs ih =>
    dsimp only [widths] at ih ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih.1,ih.2]
    unfold capWidth nodeWidth
    split <;> omega

theorem exact_bytes (heap : Nat → Digest) (p : Positions) (s : OpenedSalts120 p)
    (ne : p.card ≠ 0) :
    (c4Proof120 heap p s).length = splitLength p.card (sortedGroups p) := by
  rw [c4Proof120_eq, ite_eq_right ne, encode_len]
  let xs := p.attach.sort (fun i j => i.val ≤ j.val)
  have hx : xs.length = p.card := by simp [xs]
  have a := widths_positions p heap s xs
  have b := widths_frontier heap (capFrontierNodes (sortedGroups p) 1 9)
  dsimp only at a b
  unfold splitLength
  rw [widths_append,widths_append,a.1,a.2,b.1,b.2,hx]

theorem builder_size (c : Compression) (p : Positions) (s : OpenedSalts120 p)
    (v : DigestTape) (h : p.card = BATCH) : (c4Builder120 c p s v).2.length ≤ 66560 := by
  change (c4Proof120 (gradedHeap c v) p s).length ≤ _
  rw [exact_bytes _ _ _ (by rw [h]; decide), h]
  exact splitLength_le _

section
local instance {α : Type} : MeasurableSpace α := ⊤
theorem length_event (s : Scheme) (o : Oracle) (m : Message) (p : Positions) :
    (fun r : Scheme.HonestResult => r.proofBytes ≤ 66560) <$> s.honest o m p =
      (fun v : Commitment × Proof => v.2.length ≤ 66560) <$>
        fixedOracleRun o (executableTranscript s m p) := by
  simp only [Scheme.honest, executableTranscript, fixed_oracle_run_bind,
    fixed_oracle_run_pure, map_bind, map_pure]
  simp only [fixedOracleRun, bind_map_left]

set_option linter.constructorNameAsVariable false in
theorem proof_size_from_view (s : Scheme) (h : TranscriptRefinesView120 s (honestView c4Builder120)) :
    s.ProofSize 66560 := by
  intro o m p k
  rw [length_event, (h o m p).prEvent_eq]
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro v hv
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hv
  obtain ⟨salts,_,rfl⟩ := hv
  rw [view_eq]
  exact builder_size _ _ _ _ k
end

def leaves16 (xs : List Nat) := (xs.filter (fun n => decide (256 ≤ n))).length

theorem node_sums (xs : List Nat) :
    (xs.map (nodeWidth 231 238)).sum + 7 * leaves16 xs = 238 * xs.length ∧
    (xs.map (nodeWidth 39 46)).sum + 7 * leaves16 xs = 46 * xs.length ∧
    leaves16 xs ≤ xs.length := by
  induction xs with
  | nil => simp [leaves16]
  | cons i xs ih =>
    unfold leaves16 at *
    by_cases hi : 256 ≤ i <;> simp [nodeWidth,hi] <;> omega

theorem open_cycle_envelope (groups : List Nat) :
    let fs := capFrontierNodes groups 1 9
    CommitGolf.C18.openCycles 128 fs.length (leaves16 fs) ≤ 124067 := by
  have hf := frontier_count_le groups
  have a := node_sums (capFrontierNodes groups 1 9)
  have w := frontier_bits_le groups
  dsimp only
  unfold CommitGolf.C18.openCycles CommitGolf.C18.openSteps CommitGolf.C18.tailBits
  omega

end GradedTwoPermutation.Sampling.C18
