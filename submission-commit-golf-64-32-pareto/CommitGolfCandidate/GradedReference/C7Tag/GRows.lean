import CommitGolfCandidate.GradedReference.C7Tag.GErasure
import CommitGolfCandidate.GradedReference.C3PBindingWitness
/-! C7 retagged copy of `GradedParent.C3GRows` (C3, verbatim except: module and namespace
renamed under `C2.T.T`/`C3G.T.T`, and in `Formats` the tag constants set to the ones the frozen C4
images write: first tag `h.val + 10`, continuation tag `h.val + 266` for parent height `h.val + 9`). -/

/-! # C3 (O2, O3, O5): official row-level evidence and the official graded tree bound

`GradedParent.C2.Rows` restates the C2 draft `C2Static` definitions over the official
`PublicRow` traces, verbatim except that `low`, `keyAt`, and the format layer are the checked
`C2LCore` ones (the draft's own `low` and `keyAt` are textually identical). The global
disjunct is the official `CompressionWitness` (low-240 via `extractLsb'`), as in the draft.

The bridge to the checked standalone core is exact: `GradedTreeWitness rows` holds iff the
standalone `C2.T.GradedTreeWitness` holds on the compression rows of the trace.

`graded_tree_bound_official` then proves the C2 draft target type `GradedTreeBound` (the
official fixed-permutation, uniformly sampled compression, recorded-trace experiment) from:
`compression_sampling_empty` (official lazy/eager equivalence), `compression_replay_stored`
(O2: every recorded compression row lies in the terminal official cache), the O1 erasure, and
the checked standalone `C2.T.graded_tree_bound`. -/
namespace GradedParent.C2.T.Rows
open CommitGolf OracleComp OracleSpec GradedParent GradedParent.C3G.T
open GradedTwoPermutation.Sampling

set_option autoImplicit false

/-! ### Draft `C2Static` over official rows -/

def row (rows : List PublicRow) (x : Key) (y : State) : Prop :=
  PublicRow.compression x y ∈ rows

def consistent (rows : List PublicRow) : Prop :=
  ∀ x a c, row rows x a → row rows x c → a = c

def noFullCollision (rows : List PublicRow) : Prop :=
  ∀ x z a, row rows x a → row rows z a → x = z

def covers (rows : List PublicRow) (f : Key → State) (h : H) (r : Key) (n : Nat) : Prop :=
  ∀ i < n, row rows (keyAt f h r i) (f (keyAt f h r i))

def CompleteChain (rows : List PublicRow) (h : H) (r : Key) (final : State) : Prop :=
  First h r ∧ ∃ f : Key → State, covers rows f h r (k h) ∧
    final = f (keyAt f h r (k h - 1))

theorem complete_mono {a c : List PublicRow} (inc : ∀ v ∈ a, v ∈ c)
    {h : H} {r : Key} {y : State} (w : CompleteChain a h r y) : CompleteChain c h r y := by
  obtain ⟨hf, f, cv, fin⟩ := w
  exact ⟨hf, f, fun i hi => inc _ (cv i hi), fin⟩

def midCollision (rows : List PublicRow) : Prop :=
  ∃ x z a c, row rows x a ∧ row rows z c ∧ x ≠ z ∧ mid240 a = mid240 c

def ordinaryCollision (rows : List PublicRow) : Prop :=
  ∃ x z a c, row rows x a ∧ row rows z c ∧ x ≠ z ∧ U x ∧ U z ∧ low 239 a = low 239 c

def gradedCollision (rows : List PublicRow) : Prop :=
  -- C2-L repair (R3) carried over: the draft's mixed binder list does not parse.
  ∃ (h : H) (r s : Key) (a c : State), CompleteChain rows h r a ∧ CompleteChain rows h s c ∧ r ≠ s ∧
    low (b h) a = low (b h) c

def GradedTreeWitness (rows : List PublicRow) : Prop :=
  ordinaryCollision rows ∨ CompressionWitness rows ∨ midCollision rows ∨ gradedCollision rows

def GradedReplayEvidence (rows : List PublicRow) : Prop :=
  GradedTreeWitness rows ∨ C3PPermWitness rows

theorem tree_mono {a c : List PublicRow} (inc : ∀ v ∈ a, v ∈ c) (w : GradedTreeWitness a) :
    GradedTreeWitness c := by
  rcases w with ⟨x,z,y,w,hx,hz,ne,ux,uz,eq⟩ | ⟨x,z,y,w,hx,hz,ne,eq⟩ |
      ⟨x,z,y,w,hx,hz,ne,eq⟩ | ⟨h,r,s,y,w,hr,hs,ne,eq⟩
  · exact Or.inl ⟨x,z,y,w,inc _ hx,inc _ hz,ne,ux,uz,eq⟩
  · exact Or.inr (Or.inl ⟨x,z,y,w,inc _ hx,inc _ hz,ne,eq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x,z,y,w,inc _ hx,inc _ hz,ne,eq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h,r,s,y,w,complete_mono inc hr,complete_mono inc hs,ne,eq⟩))

theorem replay_mono {a c : List PublicRow} (inc : ∀ v ∈ a, v ∈ c) (w : GradedReplayEvidence a) :
    GradedReplayEvidence c := by
  rcases w with h | h
  · exact Or.inl (tree_mono inc h)
  · exact Or.inr (h.mono inc)

/-- The previously accepted 64→32 product event (low-240 compression collision or paired leaf)
embeds into the graded replay evidence. -/
theorem old_leaf_event_embeds {rows : List PublicRow} (w : C3PReplayEvidence rows) :
    GradedReplayEvidence rows := by
  rcases w with h | h
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr h

/-! ### Exact correspondence with the standalone rows -/

/-- The compression rows of an official trace, in order. -/
def compressionPairs : List PublicRow → List (Key × State)
  | [] => []
  | .compression x y :: rest => (x, y) :: compressionPairs rest
  | .permutation _ _ :: rest => compressionPairs rest

theorem mem_compressionPairs {rows : List PublicRow} {x : Key} {y : State} :
    (x, y) ∈ compressionPairs rows ↔ PublicRow.compression x y ∈ rows := by
  induction rows with
  | nil => simp [compressionPairs]
  | cons r rows ih =>
    cases r with
    | compression a c => simp [compressionPairs, ih, and_comm, eq_comm]
    | permutation a c => simp [compressionPairs, ih]

theorem row_iff (rows : List PublicRow) (x : Key) (y : State) :
    row rows x y ↔ C2.T.row (compressionPairs rows) x y := by
  simp only [row, C2.T.row, mem_compressionPairs]

theorem completeChain_iff (rows : List PublicRow) (h : H) (r : Key) (y : State) :
    CompleteChain rows h r y ↔ C2.T.CompleteChain (compressionPairs rows) h r y := by
  simp only [CompleteChain, C2.T.CompleteChain, covers, C2.T.covers, row_iff]

theorem compressionWitness_iff (rows : List PublicRow) :
    CompressionWitness rows ↔ C2.T.globalCollision (compressionPairs rows) := by
  rw [C2.T.globalCollision_iff_extract]
  simp only [CompressionWitness, C2.T.row, mem_compressionPairs, low240]

theorem gradedTreeWitness_iff (rows : List PublicRow) :
    GradedTreeWitness rows ↔ C2.T.GradedTreeWitness (compressionPairs rows) := by
  simp only [GradedTreeWitness, C2.T.GradedTreeWitness, ordinaryCollision, C2.T.ordinaryCollision,
    midCollision, C2.T.midCollision, gradedCollision, C2.T.gradedCollision,
    row_iff, completeChain_iff, compressionWitness_iff]

/-! ### Terminal-cache event -/

/-- Some finite set of rows stored in the official cache exhibits the standalone witness. -/
def CacheWitness (cache : CompressionCache) : Prop :=
  ∃ R : List (Key × State), (∀ v ∈ R, cache v.1 = some v.2) ∧ C2.T.GradedTreeWitness R

/-- O2: every recorded compression row is stored in the terminal official cache, so a
row-level witness is a cache-level witness. -/
theorem cacheWitness_of_rows {rows : List PublicRow} {cache : CompressionCache}
    (stores : ∀ row ∈ rows, compressionStored cache row) (w : GradedTreeWitness rows) :
    CacheWitness cache := by
  refine ⟨compressionPairs rows, fun v hv => ?_, (gradedTreeWitness_iff rows).mp w⟩
  obtain ⟨x, y⟩ := v
  exact stores _ (mem_compressionPairs.mp hv)

/-- Through the exact cache correspondence, a cache-level witness is the standalone witness
of the standalone list (by `lookup_mem` and the checked `C2.T.tree_mono`). -/
theorem cacheWitness_toCache {L : List (Key × State)} (w : CacheWitness (toCache L)) :
    C2.T.GradedTreeWitness L := by
  obtain ⟨R, stored, hit⟩ := w
  refine C2.T.tree_mono (fun v hv => ?_) hit
  obtain ⟨x, y⟩ := v
  exact lookup_mem (stored _ hv)

/-! ### O3: ENNReal transfer and the official graded tree bound -/

theorem ofReal_share (c d q : ℕ) (hd : 0 < d) :
    ENNReal.ofReal ((c : ℝ) / d * ((q : ℝ) / 2 ^ 120)) = (c : ENNReal) / d * ((q : ENNReal) / 2 ^ 120) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by exact_mod_cast hd),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- The C2 draft target type (`C2Interface.GradedTreeBound`), verbatim. -/
abbrev GradedTreeBound :=
  ∀ {α : Type} (p : Perm) (program : OracleComp World α) (q calls : Nat),
    1 ≤ q → q ≤ 2^120 → calls ≤ q+2^32 → PublicQueryBound (recordRows program) calls →
    Pr{let result ← (do let compress ← $ᵗ Compression
                        fixedOracleRun ⟨compress, p⟩ (recordRows program))}[
      GradedTreeWitness result.2] ≤ (811033 : ENNReal)/819200 * ((q : ENNReal)/2^120)

/-- **Official graded tree bound** (C2 obligations O1–O3 discharged): for every fixed
permutation and every adaptive official computation with at most `q + 2^32` recorded public
calls, the recorded trace contains the graded tree witness with probability at most
`811033/819200 · q/2^120` over the uniformly sampled compression function. -/
theorem graded_tree_bound_official : GradedTreeBound := by
  intro α p program q calls hq1 hq2 hc bounded
  classical
  letI : MeasurableSpace (α × List PublicRow) := ⊤
  have equivalent := (EvalDistEq.of_evalDist_eq (compression_sampling_empty p (recordRows program))).prEvent_eq
    (fun result => GradedTreeWitness result.2)
  rw [← equivalent, prEvent_map]
  -- O2: rows → terminal cache
  have toCacheEvent :
      Pr{let result ← compressionRun p (recordRows program) ∅}[GradedTreeWitness result.1.2] ≤
        Pr{let result ← compressionRun p (recordRows program) ∅}[CacheWitness result.2] :=
    prEvent_mono_of_support _ _ _ fun result reached hit =>
      cacheWitness_of_rows (compression_replay_stored p program ∅ result reached) hit
  refine toCacheEvent.trans ?_
  -- O1: exact erasure
  rw [← toCache_nil, erasure p (recordRows program) CacheWitness []]
  -- standalone event inclusion and the checked standalone theorem
  have mono := C2L.prob_mono (permAns p) (E := fun M => CacheWitness (toCache M))
    (E' := C2.T.GradedTreeWitness) (fun M w => cacheWitness_toCache w) (toProg (recordRows program)) []
  have core := C2.T.graded_tree_bound (permAns p) (toProg (recordRows program)) q calls hq1 hq2 hc
    (toProg_bounded _ _ bounded)
  have real : C2L.prob (permAns p) (fun M => CacheWitness (toCache M)) (toProg (recordRows program)) [] ≤
      ((811033 : ℕ) : ℝ) / ((819200 : ℕ) : ℝ) * ((q : ℝ) / 2 ^ 120) := by
    refine mono.trans (core.trans (le_of_eq ?_))
    norm_num
  refine (ENNReal.ofReal_le_ofReal real).trans_eq ?_
  rw [ofReal_share 811033 819200 q (by norm_num)]
  norm_num

#print axioms gradedTreeWitness_iff
#print axioms graded_tree_bound_official

end GradedParent.C2.T.Rows
