import CommitGolfCandidate.GradedReference.C7Tag.GInterface
import CommitGolfCandidate.GradedReference.ProjectedCompression
import CommitGolfCandidate.GradedReference.K3T238Witness
/-! C7 retagged copy of `GradedParent.C3GPaths` (C3, verbatim except: module and namespace
renamed under `C2.T.T`/`C3G.T.T`, and in `Formats` the tag constants set to the ones the frozen C4
images write: first tag `h.val + 10`, continuation tag `h.val + 266` for parent height `h.val + 9`). -/

/-! # C3 (O4 orientation, O10, O11): graded reference paths and the graded opening conflict

This module is a *reference specification* of what an accepted graded opening records. It mirrors
the pinned leader's own intermediate specification (`TwoPermutationHybridPaths`:
`normalize`, `ProjectedPath`, `ProjectedOpening`, `HybridAcceptedTrace`, `binding_of_packed_trace`)
and changes only the hardened heights.

* Parent heights are counted from the leaves (the lowest parent has height 1). The grade of a parent
  height follows the leader's unchanged normalization (`full` at height 1, low 240 at heights 2–5,
  low 238 above) except at the frozen hardened heights 9–16, where the parent is the final state of
  the `k_h`-step tagged chain and only its low `b_h` bits are stored.
* `GradedStep` is one authenticated step. Ordinary steps cite one recorded compression row
  `pathPair node child sibling ↦ reply`; low-238 steps additionally require the key to be in the
  ordinary class `U` (the checker zero-extends revealed siblings). Hardened steps require a
  canonical 238-bit child and a recorded complete chain from `first h l r` (left child in the low
  half, the same orientation as `pathPair`; see `hardKey_left`).
* `graded_local_compare` discharges the `localCompare` premise of `path_compare` for every grade:
  global low-240 collisions (`CompressionWitness`) at heights 1–5, ordinary `U`/low-238 collisions
  at the low-238 heights, and `hardened_conflict` (graded collision) at heights 9–16.
* `graded_openings_conflict` (O11): two recorded graded openings of different entries at one
  position expose `GradedReplayEvidence`, via `path_compare` and the pinned paired-leaf lemma
  `c3p_leaf_rows_conflict`.
* `binding_of_graded_trace`: the official `Scheme.Binding` for any submission whose accepted checks
  satisfy `GradedAcceptedTrace` (at most `2^31` public calls per accepted check and a recorded
  graded opening of every opened position). This premise is the exact remaining executable
  obligation; it is the graded analogue of the leader's `HybridAcceptedTrace`, which the leader
  discharges for its own RISC-V checker. -/
namespace GradedParent.C2.T.Rows
open CommitGolf CommitGolf.Riscv OracleComp GradedParent GradedParent.ShortTree
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker GradedTwoPermutation.RV64

set_option autoImplicit false

/-! ### Grades and normalization -/

/-- How a parent reply is stored, by parent height. -/
inductive Grade where
  /-- parent height 1: the full reply (leader, unchanged) -/
  | full
  /-- parent heights 2–5: low 240 bits (leader `padLow`, unchanged) -/
  | wide
  /-- parent heights 6–8 and 17–24: low 238 bits (leader `pad238`), ordinary keys -/
  | narrow
  /-- parent heights 9–16: `k_h`-step tagged chain, low `b_h` bits -/
  | hard (h : H)
  deriving DecidableEq

def grade (parentHeight : Nat) : Grade :=
  if parentHeight ≤ 1 then .full
  else if parentHeight ≤ 5 then .wide
  else if hh : 9 ≤ parentHeight ∧ parentHeight ≤ 16 then .hard ⟨parentHeight - 9, by omega⟩
  else .narrow

/-- The frozen schedule: parent height `9 + i` is hardened with index `i`, i.e. with
`(k, b) = (3,235), (6,233), (9,232), (12,231) × 5`. -/
theorem grade_hard (h : H) : grade (9 + h.val) = .hard h := by
  fin_cases h <;> rfl

theorem grade_frozen :
    (List.range 25).map (fun t => match grade t with | .hard h => (k h, b h) | _ => (0, 0)) =
      [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
       (3,236), (5,234), (7,233), (10,232), (14,231), (14,231), (14,231), (14,231),
       (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)] := by
  decide

/-- The 239-bit field of a stored child. -/
def c238 (v : State) : BitVec 239 := v.extractLsb' 0 239

/-- A stored child is canonical when its high 17 bits are zero. -/
def Canonical (v : State) : Prop := ((0 : BitVec 17) ++ c238 v : BitVec 256) = v

theorem canonical_of_lt {v : State} (small : v.toNat < 2 ^ 239) : Canonical v := by
  unfold Canonical c238
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.extractLsb'_toNat]
  have zero : (0 : BitVec 17).toNat = 0 := rfl
  rw [zero, Nat.zero_shiftLeft, Nat.zero_or, Nat.shiftRight_zero]
  exact Nat.mod_eq_of_lt small

/-- The stored value at a hardened height. -/
def hardStore (h : H) (final : State) : State := BitVec.ofNat 256 (low (b h) final)

theorem hardStore_toNat (h : H) (final : State) : (hardStore h final).toNat = low (b h) final := by
  unfold hardStore low
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by norm_num) ((b_le h).trans (by norm_num)))

/-- Hardened stored values are canonical children for the next height. -/
theorem hardStore_canonical (h : H) (final : State) : Canonical (hardStore h final) := by
  apply canonical_of_lt
  rw [hardStore_toNat]
  unfold low
  exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by norm_num) ((b_le h).trans (by norm_num)))

theorem hardStore_low {h : H} {y z : State} (same : hardStore h y = hardStore h z) :
    low (b h) y = low (b h) z := by
  rw [← hardStore_toNat, ← hardStore_toNat, same]

/-- The low-239 storage. -/
def narrowStore (reply : State) : State := ((0 : BitVec 17) ++ reply.extractLsb' 0 239 : BitVec 256)

theorem narrowStore_canonical (reply : State) : Canonical (narrowStore reply) := by
  unfold Canonical c238 narrowStore
  rw [BitVec.extractLsb'_append_eq_right]

theorem narrowStore_low {y z : State} (same : narrowStore y = narrowStore z) : low 239 y = low 239 z := by
  have hit := congrArg c238 same
  unfold c238 narrowStore at hit
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_right] at hit
  rw [low_eq_extract, low_eq_extract]
  exact congrArg BitVec.toNat hit

/-! ### O4 (orientation): hardened keys use the `pathPair` orientation -/

/-- The first key of a hardened chain at heap address `node`, from the canonical child field and
the revealed sibling field. Even addresses are left children (low half), as in `pathPair`. -/
def hardKey (h : H) (node : Nat) (child sibling : BitVec 239) : Key :=
  if node % 2 = 0 then first h child sibling else first h sibling child

theorem pathPair_left (node : Nat) (child sibling : State) :
    leftHalf (pathPair node child sibling) = if node % 2 = 0 then child else sibling := by
  unfold pathPair leftHalf
  split <;> exact BitVec.extractLsb'_append_eq_right

theorem hardKey_left (h : H) (node : Nat) (child sibling : BitVec 239) :
    leftHalf (hardKey h node child sibling) =
      (0 : BitVec 17) ++ (if node % 2 = 0 then child else sibling) := by
  unfold hardKey
  split <;> exact first_left _ _ _

theorem hardKey_first (h : H) (node : Nat) (child sibling : BitVec 239) :
    First h (hardKey h node child sibling) := by
  unfold hardKey
  split <;> exact first_class _ _ _

theorem hardKey_child {h : H} {node : Nat} {c₀ s₀ c₁ s₁ : BitVec 239}
    (same : hardKey h node c₀ s₀ = hardKey h node c₁ s₁) : c₀ = c₁ := by
  unfold hardKey at same
  split at same
  · exact (first_pair_inj same).1
  · exact (first_pair_inj same).2

/-- Same `pathPair` input, same child (the pinned lemma is private). -/
theorem pathPair_child {node : Nat} {child₀ sibling₀ child₁ sibling₁ : BitVec 256}
    (same : pathPair node child₀ sibling₀ = pathPair node child₁ sibling₁) : child₀ = child₁ := by
  by_cases parity : node % 2 = 0
  · simp only [pathPair, ite_eq_left parity] at same
    have hit := congrArg (fun packed : BitVec 512 => packed.extractLsb' 0 256) same
    exact BitVec.extractLsb'_append_eq_right.symm.trans (hit.trans BitVec.extractLsb'_append_eq_right)
  · simp only [pathPair, ite_eq_right parity] at same
    have hit := congrArg (fun packed : BitVec 512 => packed.extractLsb' 256 256) same
    exact BitVec.extractLsb'_append_eq_left.symm.trans (hit.trans BitVec.extractLsb'_append_eq_left)

/-! ### O10: graded steps and the local comparison -/

/-- One authenticated step at a given grade. -/
def StepAt (rows : List PublicRow) : Grade → Nat → State → State → Prop
  | .full, node, child, parent =>
      ∃ sibling reply, row rows (pathPair node child sibling) reply ∧ parent = reply
  | .wide, node, child, parent =>
      ∃ sibling reply, row rows (pathPair node child sibling) reply ∧ parent = padLow reply
  | .narrow, node, child, parent =>
      ∃ sibling reply, row rows (pathPair node child sibling) reply ∧
        U (pathPair node child sibling) ∧ parent = narrowStore reply
  | .hard h, node, child, parent =>
      Canonical child ∧ ∃ (sibling : BitVec 239) (final : State),
        CompleteChain rows h (hardKey h node (c238 child) sibling) final ∧ parent = hardStore h final

/-- One authenticated step from a stored child at `node`/`height` to its stored parent. -/
def GradedStep (rows : List PublicRow) (node height : Nat) (child parent : State) : Prop :=
  StepAt rows (grade (height + 1)) node child parent

theorem stepAt_mono {a c : List PublicRow} (inc : ∀ v ∈ a, v ∈ c) {g : Grade} {node : Nat}
    {child parent : State} (step : StepAt a g node child parent) : StepAt c g node child parent := by
  cases g with
  | full =>
    obtain ⟨s, y, hit, e⟩ := step
    exact ⟨s, y, inc _ hit, e⟩
  | wide =>
    obtain ⟨s, y, hit, e⟩ := step
    exact ⟨s, y, inc _ hit, e⟩
  | narrow =>
    obtain ⟨s, y, hit, u, e⟩ := step
    exact ⟨s, y, inc _ hit, u, e⟩
  | hard h =>
    obtain ⟨canon, s, y, chain, e⟩ := step
    exact ⟨canon, s, y, complete_mono inc chain, e⟩

theorem gradedStep_mono {a c : List PublicRow} (inc : ∀ v ∈ a, v ∈ c) {node height : Nat}
    {child parent : State} (step : GradedStep a node height child parent) :
    GradedStep c node height child parent :=
  stepAt_mono inc step

theorem stepAt_compare (rows : List PublicRow) (g : Grade) {node : Nat} {a c parent : State}
    (left : StepAt rows g node a parent) (right : StepAt rows g node c parent) :
    GradedTreeWitness rows ∨ a = c := by
  cases g with
  | full =>
    obtain ⟨s₀, y₀, hit₀, e₀⟩ := left
    obtain ⟨s₁, y₁, hit₁, e₁⟩ := right
    by_cases same : pathPair node a s₀ = pathPair node c s₁
    · exact Or.inr (pathPair_child same)
    · exact Or.inl (Or.inr (Or.inl ⟨_, _, _, _, hit₀, hit₁, same, by rw [← e₀, ← e₁]⟩))
  | wide =>
    obtain ⟨s₀, y₀, hit₀, e₀⟩ := left
    obtain ⟨s₁, y₁, hit₁, e₁⟩ := right
    by_cases same : pathPair node a s₀ = pathPair node c s₁
    · exact Or.inr (pathPair_child same)
    · refine Or.inl (Or.inr (Or.inl ⟨_, _, _, _, hit₀, hit₁, same, ?_⟩))
      exact (low240_padLow y₀).symm.trans ((congrArg low240 (e₀.symm.trans e₁)).trans (low240_padLow y₁))
  | narrow =>
    obtain ⟨s₀, y₀, hit₀, u₀, e₀⟩ := left
    obtain ⟨s₁, y₁, hit₁, u₁, e₁⟩ := right
    by_cases same : pathPair node a s₀ = pathPair node c s₁
    · exact Or.inr (pathPair_child same)
    · exact Or.inl (Or.inl ⟨_, _, _, _, hit₀, hit₁, same, u₀, u₁, narrowStore_low (e₀.symm.trans e₁)⟩)
  | hard h =>
    obtain ⟨canon₀, s₀, y₀, chain₀, e₀⟩ := left
    obtain ⟨canon₁, s₁, y₁, chain₁, e₁⟩ := right
    rcases hardened_conflict chain₀ chain₁ (hardStore_low (e₀.symm.trans e₁)) with hit | same
    · exact Or.inl hit
    · have field := hardKey_child same
      exact Or.inr (canon₀.symm.trans ((congrArg (fun w : BitVec 239 =>
        ((0 : BitVec 17) ++ w : BitVec 256)) field).trans canon₁))

/-- The `localCompare` premise of `path_compare`, for every grade. -/
theorem graded_local_compare (rows : List PublicRow) :
    ∀ node height a c parent, GradedStep rows node height a parent → GradedStep rows node height c parent →
      GradedTreeWitness rows ∨ a = c :=
  fun _ height _ _ _ left right => stepAt_compare rows (grade (height + 1)) left right

theorem Path.mono_step {step step' : Nat → Nat → State → State → Prop}
    (sub : ∀ node height a p, step node height a p → step' node height a p)
    {node height length : Nat} {a root : State} (path : Path step node height length a root) :
    Path step' node height length a root := by
  induction path with
  | done node height v => exact .done node height v
  | next first _ ih => exact .next (sub _ _ _ _ first) ih

/-! ### Non-vacuity of the hardened step

The honest hardened computation satisfies `StepAt … (.hard h)` on exactly its own `k_h` chain rows,
and its stored output is again a canonical child, so consecutive hardened heights compose. This
checks that the reference step is not vacuous; it says nothing about adversarial openings. -/

/-- The `k_h` compression rows of the honest chain from the first key `r` under `f`. -/
def chainRows (f : Key → State) (h : H) (r : Key) : List PublicRow :=
  (List.range (k h)).map fun i => PublicRow.compression (keyAt f h r i) (f (keyAt f h r i))

theorem honest_chain (f : Key → State) (h : H) (r : Key) (isFirst : First h r) :
    CompleteChain (chainRows f h r) h r (f (keyAt f h r (k h - 1))) :=
  ⟨isFirst, f, fun i hi => List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, rfl⟩

theorem honest_hard_step (f : Key → State) (h : H) (node : Nat) (child : State)
    (sibling : BitVec 239) (canon : Canonical child) :
    StepAt (chainRows f h (hardKey h node (c238 child) sibling)) (.hard h) node child
      (hardStore h (f (keyAt f h (hardKey h node (c238 child) sibling) (k h - 1)))) :=
  ⟨canon, sibling, _, honest_chain f h _ (hardKey_first h node _ sibling), rfl⟩

theorem honest_hard_output_canonical (f : Key → State) (h : H) (node : Nat) (child : State)
    (sibling : BitVec 239) :
    Canonical (hardStore h (f (keyAt f h (hardKey h node (c238 child) sibling) (k h - 1)))) :=
  hardStore_canonical h _

/-! ### O11: the graded opening conflict -/

/-- The four paired-leaf rows and the graded authenticated path of an opened position, all in a
single genuine checker replay (graded analogue of the leader's `ProjectedOpening`). -/
structure GradedOpening (oracle : Oracle) (index : Index) (entry : Entry) (root : Commitment)
    (rows : List PublicRow) where
  nonce : GradedTwoPermutation.Words 2
  leaf : C3PLeafRows rows oracle.compression oracle.permutation index nonce (entryWords entry)
  path : Path (GradedStep rows) (LENGTH + index.val) 0 LOG_LENGTH
    (c3pLeafDigest oracle.compression oracle.permutation index nonce (entryWords entry)) root

theorem graded_openings_conflict (oracle : Oracle) (index : Index) (root : Commitment)
    (value₀ value₁ : Entry) (conflict : value₀ ≠ value₁)
    (rows₀ rows₁ : List PublicRow) (left : GradedOpening oracle index value₀ root rows₀)
    (right : GradedOpening oracle index value₁ root rows₁) :
    GradedReplayEvidence (rows₀ ++ rows₁) := by
  have inc₀ : ∀ v ∈ rows₀, v ∈ rows₀ ++ rows₁ := fun _ h => List.mem_append_left _ h
  have inc₁ : ∀ v ∈ rows₁, v ∈ rows₀ ++ rows₁ := fun _ h => List.mem_append_right _ h
  rcases path_compare (rows₀ ++ rows₁) (GradedStep (rows₀ ++ rows₁)) (graded_local_compare _)
      (left.path.mono_step (fun _ _ _ _ s => gradedStep_mono inc₀ s))
      (right.path.mono_step (fun _ _ _ _ s => gradedStep_mono inc₁ s)) with hit | sameLeaf
  · exact Or.inl hit
  · exact old_leaf_event_embeds (c3p_leaf_rows_conflict (rows₀ ++ rows₁) oracle.compression
      oracle.permutation index left.nonce right.nonce (entryWords value₀) (entryWords value₁)
      (left.leaf.mono inc₀) (right.leaf.mono inc₁) sameLeaf
      (fun same => conflict (entry_words_injective same)))

/-! ### Binding from the graded accepted-trace specification -/

/-- Graded analogue of the leader's `HybridAcceptedTrace`, with the `2^31` per-check limiter of the
frozen `R = 2^32` replay allowance. A statement about every accepted check input. -/
def GradedAcceptedTrace (s : Submission) : Prop :=
  ∀ (oracle : Oracle) (input : CheckInput),
    let observed := checkObservation s oracle input
    observed.1.1.exit = .success →
      observed.2 ≤ 2^31 ∧
      ∀ index : {i // i ∈ input.positions},
        Nonempty (GradedOpening oracle index.val (input.values index) input.commitment observed.1.2)

def gradedCheckerSpec (s : Submission) (trace : GradedAcceptedTrace s) : GradedCheckerSpec s where
  Opening oracle index entry root rows := Nonempty (GradedOpening oracle index entry root rows)
  accepted oracle input good := trace oracle input good
  conflict oracle index root value₀ value₁ rows₀ rows₁ different left right :=
    left.elim fun l => right.elim fun r =>
      graded_openings_conflict oracle index root value₀ value₁ different rows₀ rows₁ l r

/-- **Official binding for a graded submission**, from the graded accepted-trace specification.
No probability premise remains. -/
theorem binding_of_graded_trace (s : Submission) (trace : GradedAcceptedTrace s) : s.scheme.Binding :=
  graded_binding_of_checker s (gradedCheckerSpec s trace)

#print axioms grade_frozen
#print axioms honest_hard_step
#print axioms graded_local_compare
#print axioms graded_openings_conflict
#print axioms binding_of_graded_trace

end GradedParent.C2.T.Rows
