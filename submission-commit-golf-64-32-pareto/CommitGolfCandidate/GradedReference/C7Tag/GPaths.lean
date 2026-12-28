import CommitGolfCandidate.GradedReference.C7Tag.GInterface
import CommitGolfCandidate.GradedReference.ProjectedCompression
import CommitGolfCandidate.GradedReference.K3T238Witness
/-! C7 `GPaths` for the unified `drop22_23` (`swapW23`) projection and `(k, b) = (6,233), (6,233), (9,232), (12,231), (12,231), (12,231) × 3` schedule. -/
namespace GradedParent.C2.T.Rows
open CommitGolf CommitGolf.Riscv OracleComp GradedParent GradedParent.ShortTree
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker GradedTwoPermutation.RV64

set_option autoImplicit false

/-! ### Grades and normalization -/

inductive Grade where
  | full
  | wide
  | narrow
  | hard (h : H)
  deriving DecidableEq

def grade (parentHeight : Nat) : Grade :=
  if parentHeight = 0 then .full
  else if parentHeight ≤ 1 then .wide
  else if hh : 9 ≤ parentHeight ∧ parentHeight ≤ 16 then .hard ⟨parentHeight - 9, by omega⟩
  else .narrow

theorem grade_hard (h : H) : grade (9 + h.val) = .hard h := by
  fin_cases h <;> rfl

theorem grade_frozen :
    (List.range 25).map (fun t => match grade t with | .hard h => (k h, b h) | _ => (0, 0)) =
      [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
       (6,233), (6,233), (9,232), (12,231), (12,231), (12,231), (12,231), (12,231),
       (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)] := by
  decide

/-- The 238-bit `drop22_23` field of a stored child. -/
def c238 (v : State) : BitVec 238 := (swapW23 v).extractLsb' 0 238

/-- A stored child is canonical when its top 18 bits of `swapW23 v` (i.e. `W2[46..64)`) are zero. -/
def Canonical (v : State) : Prop := swapW23 ((0 : BitVec 18) ++ c238 v : BitVec 256) = v

theorem canonical_of_lt {v : State} (small : (swapW23 v).toNat < 2 ^ 238) : Canonical v := by
  unfold Canonical c238
  have h : ((0 : BitVec 18) ++ (swapW23 v).extractLsb' 0 238 : BitVec 256) = swapW23 v := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append, BitVec.extractLsb'_toNat]
    have zero : (0 : BitVec 18).toNat = 0 := rfl
    rw [zero, Nat.zero_shiftLeft, Nat.zero_or, Nat.shiftRight_zero]
    exact Nat.mod_eq_of_lt small
  rw [h, swapW23_involutive]

/-- The stored value at a hardened height under `drop22_23`. -/
def hardStore (h : H) (final : State) : State := swapW23 (BitVec.ofNat 256 (low (b h) final))

theorem hardStore_swap_toNat (h : H) (final : State) :
    (swapW23 (hardStore h final)).toNat = low (b h) final := by
  unfold hardStore low
  rw [swapW23_involutive, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by norm_num) ((b_le h).trans (by norm_num)))

theorem hardStore_canonical (h : H) (final : State) : Canonical (hardStore h final) := by
  apply canonical_of_lt
  rw [hardStore_swap_toNat]
  unfold low
  exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by norm_num) ((b_le h).trans (by norm_num)))

theorem hardStore_low {h : H} {y z : State} (same : hardStore h y = hardStore h z) :
    low (b h) y = low (b h) z := by
  rw [← hardStore_swap_toNat, ← hardStore_swap_toNat, same]

/-- The 238-bit storage under `drop22_23` (zeroes `W2[46..64)`). -/
def narrowStore (reply : State) : State :=
  swapW23 ((0 : BitVec 18) ++ (swapW23 reply).extractLsb' 0 238 : BitVec 256)

theorem narrowStore_canonical (reply : State) : Canonical (narrowStore reply) := by
  unfold Canonical c238 narrowStore
  rw [swapW23_involutive, BitVec.extractLsb'_append_eq_right]

theorem narrowStore_low {y z : State} (same : narrowStore y = narrowStore z) : low 238 y = low 238 z := by
  have hit := congrArg c238 same
  unfold c238 narrowStore at hit
  rw [swapW23_involutive, swapW23_involutive,
    BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_right] at hit
  rw [low_eq_extract, low_eq_extract]
  exact congrArg BitVec.toNat hit

/-! ### Orientation: hardened keys use the `pathPair` orientation -/

def hardKey (h : H) (node : Nat) (child sibling : BitVec 238) : Key :=
  if node % 2 = 0 then first h child sibling else first h sibling child

theorem pathPair_left (node : Nat) (child sibling : State) :
    leftHalf (pathPair node child sibling) = if node % 2 = 0 then child else sibling := by
  unfold pathPair leftHalf
  split <;> exact BitVec.extractLsb'_append_eq_right

theorem hardKey_left (h : H) (node : Nat) (child sibling : BitVec 238) :
    leftHalf (hardKey h node child sibling) =
      swapW23 ((0 : BitVec 18) ++ (if node % 2 = 0 then child else sibling)) := by
  unfold hardKey
  split <;> exact first_left _ _ _

theorem hardKey_first (h : H) (node : Nat) (child sibling : BitVec 238) :
    First h (hardKey h node child sibling) := by
  unfold hardKey
  split <;> exact first_class _ _ _

theorem hardKey_child {h : H} {node : Nat} {c₀ s₀ c₁ s₁ : BitVec 238}
    (same : hardKey h node c₀ s₀ = hardKey h node c₁ s₁) : c₀ = c₁ := by
  unfold hardKey at same
  split at same
  · exact (first_pair_inj same).1
  · exact (first_pair_inj same).2

theorem pathPair_child {node : Nat} {child₀ sibling₀ child₁ sibling₁ : BitVec 256}
    (same : pathPair node child₀ sibling₀ = pathPair node child₁ sibling₁) : child₀ = child₁ := by
  by_cases parity : node % 2 = 0
  · simp only [pathPair, ite_eq_left parity] at same
    have hit := congrArg (fun packed : BitVec 512 => packed.extractLsb' 0 256) same
    exact BitVec.extractLsb'_append_eq_right.symm.trans (hit.trans BitVec.extractLsb'_append_eq_right)
  · simp only [pathPair, ite_eq_right parity] at same
    have hit := congrArg (fun packed : BitVec 512 => packed.extractLsb' 256 256) same
    exact BitVec.extractLsb'_append_eq_left.symm.trans (hit.trans BitVec.extractLsb'_append_eq_left)

/-! ### Graded steps and the local comparison -/

def StepAt (rows : List PublicRow) : Grade → Nat → State → State → Prop
  | .full, node, child, parent =>
      ∃ sibling reply, row rows (pathPair node child sibling) reply ∧ parent = reply
  | .wide, node, child, parent =>
      ∃ sibling reply, row rows (pathPair node child sibling) reply ∧ parent = wideStore reply
  | .narrow, node, child, parent =>
      ∃ sibling reply, row rows (pathPair node child sibling) reply ∧
        U (pathPair node child sibling) ∧ parent = narrowStore reply
  | .hard h, node, child, parent =>
      Canonical child ∧ ∃ (sibling : BitVec 238) (final : State),
        CompleteChain rows h (hardKey h node (c238 child) sibling) final ∧ parent = hardStore h final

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
      exact (drop240_wideStore y₀).symm.trans ((congrArg drop240 (e₀.symm.trans e₁)).trans (drop240_wideStore y₁))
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
      exact Or.inr (canon₀.symm.trans ((congrArg (fun w : BitVec 238 =>
        swapW23 ((0 : BitVec 18) ++ w : BitVec 256)) field).trans canon₁))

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

def chainRows (f : Key → State) (h : H) (r : Key) : List PublicRow :=
  (List.range (k h)).map fun i => PublicRow.compression (keyAt f h r i) (f (keyAt f h r i))

theorem honest_chain (f : Key → State) (h : H) (r : Key) (isFirst : First h r) :
    CompleteChain (chainRows f h r) h r (f (keyAt f h r (k h - 1))) :=
  ⟨isFirst, f, fun i hi => List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, rfl⟩

theorem honest_hard_step (f : Key → State) (h : H) (node : Nat) (child : State)
    (sibling : BitVec 238) (canon : Canonical child) :
    StepAt (chainRows f h (hardKey h node (c238 child) sibling)) (.hard h) node child
      (hardStore h (f (keyAt f h (hardKey h node (c238 child) sibling) (k h - 1)))) :=
  ⟨canon, sibling, _, honest_chain f h _ (hardKey_first h node _ sibling), rfl⟩

theorem honest_hard_output_canonical (f : Key → State) (h : H) (node : Nat) (child : State)
    (sibling : BitVec 238) :
    Canonical (hardStore h (f (keyAt f h (hardKey h node (c238 child) sibling) (k h - 1)))) :=
  hardStore_canonical h _

#print axioms grade_frozen
#print axioms honest_hard_step
#print axioms graded_local_compare

end GradedParent.C2.T.Rows
