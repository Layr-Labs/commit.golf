import CommitGolfCandidate.MixedRadixSpec

/-! Pure Octopus topology, mixed-radix proof codec, worst-case `proofBytes ≤ 65,321`
bound at `BATCH = 128`, and reference `specCommit` / `specOpen` / `specCheck`. -/

namespace CommitGolfCandidate
open CommitGolf

/-! ### Octopus Topology & Exact Worst-Case Proof Size (`65,321 B`) -/

/-- One bottom-up Octopus level step over strictly increasing active indices.
Returns `(nextActive, siblingIndices)` where `siblingIndices` are the unpaired siblings `u ^^^ 1`. -/
def octopusStep : List Nat → List Nat × List Nat
  | [] => ([], [])
  | [u] => ([u / 2], [u ^^^ 1])
  | u :: v :: rest =>
      if u % 2 = 0 ∧ v = u + 1 then
        (u / 2 :: (octopusStep rest).1, (octopusStep rest).2)
      else
        (u / 2 :: (octopusStep (v :: rest)).1, (u ^^^ 1) :: (octopusStep (v :: rest)).2)

/-- Exact Euler identity at a single level: `sibs.length + active.length = 2 * next.length`. -/
theorem octopusStep_euler (active : List Nat) :
    (octopusStep active).2.length + active.length = 2 * (octopusStep active).1.length := by
  induction active using octopusStep.induct with
  | case1 => simp [octopusStep]
  | case2 u => simp [octopusStep]
  | case3 u v rest h ih =>
    simp [octopusStep, h] at ih ⊢
    omega
  | case4 u v rest h ih =>
    simp [octopusStep, h] at ih ⊢
    omega

/-- Active list never grows: `(octopusStep active).1.length ≤ active.length`. -/
theorem octopusStep_length_le (active : List Nat) :
    (octopusStep active).1.length ≤ active.length := by
  induction active using octopusStep.induct with
  | case1 => simp [octopusStep]
  | case2 u => simp [octopusStep]
  | case3 u v rest h ih =>
    simp [octopusStep, h] at ih ⊢
    omega
  | case4 u v rest h ih =>
    simp [octopusStep, h] at ih ⊢
    omega

/-- Non-emptiness is preserved by `octopusStep`. -/
theorem octopusStep_nonempty {active : List Nat} (hne : active ≠ []) :
    (octopusStep active).1 ≠ [] := by
  cases active with
  | nil => exact (hne rfl).elim
  | cons u rest =>
    cases rest with
    | nil => simp [octopusStep]
    | cons v tl =>
      unfold octopusStep
      split_ifs <;> simp

/-- Every element of `(octopusStep l).1` is `w / 2` for some `w ∈ l`. -/
theorem octopusStep_fst_mem (l : List Nat) :
    ∀ z ∈ (octopusStep l).1, ∃ w ∈ l, z = w / 2 := by
  induction l using octopusStep.induct with
  | case1 => intro z hz; simp [octopusStep] at hz
  | case2 a => intro z hz; simp [octopusStep] at hz; exact ⟨a, by simp, hz⟩
  | case3 a b t hab ih =>
    intro z hz
    simp only [octopusStep, hab, and_self, ↓reduceIte, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨a, by simp, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := ih z hz
      exact ⟨w, by simp [hw], rfl⟩
  | case4 a b t hab ih =>
    intro z hz
    simp only [octopusStep, hab, ↓reduceIte, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨a, by simp, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := ih z hz
      exact ⟨w, by simp [hw], rfl⟩

/-- Every element in `(octopusStep active).1` is strictly bounded by `B` when elements of `active` are `< 2 * B`. -/
theorem octopusStep_lt {active : List Nat} {B : Nat}
    (hlt : ∀ u ∈ active, u < 2 * B) :
    ∀ u ∈ (octopusStep active).1, u < B := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := octopusStep_fst_mem active x hx
  have := hlt w hw
  omega

/-- `octopusStep` preserves strict monotonicity (`List.Pairwise (· < ·)`). -/
theorem octopusStep_sorted {active : List Nat} (hsort : active.Pairwise (· < ·)) :
    (octopusStep active).1.Pairwise (· < ·) := by
  revert hsort
  induction active using octopusStep.induct with
  | case1 => intro _; simp [octopusStep]
  | case2 u => intro _; simp [octopusStep]
  | case3 u v rest h ih =>
    intro hsort
    simp only [octopusStep, h, and_self, ↓reduceIte]
    have hrest_sort : rest.Pairwise (· < ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).2
    have h_v_lt : ∀ w ∈ rest, v < w := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1
    refine List.pairwise_cons.mpr ⟨?_, ih hrest_sort⟩
    intro x hx
    obtain ⟨w, hw, rfl⟩ := octopusStep_fst_mem rest x hx
    have hv := h_v_lt w hw
    omega
  | case4 u v rest h ih =>
    intro hsort
    simp only [octopusStep, h, ↓reduceIte]
    have hcons := List.pairwise_cons.mp hsort
    have huv : u < v := hcons.1 v (by simp)
    refine List.pairwise_cons.mpr ⟨?_, ih hcons.2⟩
    intro x hx
    obtain ⟨w, hw, rfl⟩ := octopusStep_fst_mem (v :: rest) x hx
    rcases List.mem_cons.mp hw with rfl | hwr
    · omega
    · have hv_lt : v < w := (List.pairwise_cons.mp hcons.2).1 w hwr
      omega

/-- A strictly increasing list of naturals all `< B` has length `≤ B`. -/
theorem pairwise_lt_length_le {l : List Nat} {B : Nat}
    (hsort : l.Pairwise (· < ·)) (hlt : ∀ u ∈ l, u < B) : l.length ≤ B := by
  have hnodup : l.Nodup := hsort.imp (fun {a b} h => Nat.ne_of_lt h)
  have hsub : l.toFinset ⊆ Finset.range B := by
    intro x hx
    exact Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup, Finset.card_range] at hcard
  exact hcard

/-- Active list at height `h` starting from sorted leaf list `active0`. -/
def activeAt (active0 : List Nat) : Nat → List Nat
  | 0 => active0
  | h + 1 => (octopusStep (activeAt active0 h)).1

/-- Sibling list emitted at height `h`. -/
def sibsAt (active0 : List Nat) (h : Nat) : List Nat :=
  (octopusStep (activeAt active0 h)).2

theorem activeAt_length_le (active0 : List Nat) (h : Nat) :
    (activeAt active0 h).length ≤ active0.length := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact (octopusStep_length_le _).trans ih

theorem activeAt_sorted {active0 : List Nat} (hsort : active0.Pairwise (· < ·)) (h : Nat) :
    (activeAt active0 h).Pairwise (· < ·) := by
  induction h with
  | zero => exact hsort
  | succ h ih => exact octopusStep_sorted ih

theorem activeAt_lt {active0 : List Nat} (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH) (h : Nat)
    (hle : h ≤ DEPTH) :
    ∀ u ∈ activeAt active0 h, u < 2 ^ (DEPTH - h) := by
  induction h with
  | zero => simpa [activeAt] using hlt
  | succ h ih =>
    have hprev := ih (by omega)
    have hpow : 2 ^ (DEPTH - h) = 2 * 2 ^ (DEPTH - (h + 1)) := by
      have : DEPTH - h = (DEPTH - (h + 1)) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow] at hprev
    exact octopusStep_lt hprev

theorem activeAt_length_le_pow {active0 : List Nat}
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (h : Nat) (hle : h ≤ DEPTH) :
    (activeAt active0 h).length ≤ 2 ^ (DEPTH - h) :=
  pairwise_lt_length_le (activeAt_sorted hsort h) (activeAt_lt hlt h hle)

theorem activeAt_nonempty {active0 : List Nat} (hne : active0 ≠ []) (h : Nat) :
    activeAt active0 h ≠ [] := by
  induction h with
  | zero => exact hne
  | succ h ih => exact octopusStep_nonempty ih

theorem activeAt_depth_eq_singleton {active0 : List Nat}
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (hne : active0 ≠ []) :
    activeAt active0 DEPTH = [0] := by
  have hlen : (activeAt active0 DEPTH).length ≤ 1 := by
    simpa [DEPTH] using activeAt_length_le_pow hsort hlt DEPTH le_rfl
  have hne' := activeAt_nonempty hne DEPTH
  cases hact : activeAt active0 DEPTH with
  | nil => exact (hne' hact).elim
  | cons u rest =>
    cases rest with
    | cons _ _ => simp [hact] at hlen
    | nil =>
      have hu : u < 1 := by
        have := activeAt_lt hlt DEPTH le_rfl u (by simp [hact])
        simpa using this
      have : u = 0 := by omega
      subst this
      rfl

/-! ### 4-Ary Cap Octopus Topology (`h = 16 -> 18 -> 20 -> 22 -> 24`) -/

/-- Consume one slot `c` from sorted active list `cur`: if head equals `c`, pop it (no sibling);
otherwise emit `c` as a missing sibling and leave `cur` unchanged. -/
def slot4Consume (c : Nat) : List Nat → List Nat × List Nat
  | a :: t => if a = c then ([], t) else ([c], a :: t)
  | [] => ([c], [])

private theorem slot4Consume_euler (c : Nat) (l : List Nat) :
    (slot4Consume c l).1.length + l.length = (slot4Consume c l).2.length + 1 := by
  cases l with
  | nil => simp [slot4Consume]
  | cons a t => dsimp only [slot4Consume]; split_ifs <;> (simp; try omega)

private theorem slot4Consume_len_le (c : Nat) (l : List Nat) :
    (slot4Consume c l).2.length ≤ l.length := by
  cases l with
  | nil => simp [slot4Consume]
  | cons a t => dsimp only [slot4Consume]; split_ifs <;> simp

private theorem slot4Consume_head_eq (c : Nat) (t : List Nat) :
    (slot4Consume c (c :: t)).2 = t := by
  simp [slot4Consume]

private theorem slot4Consume_head_lt (c a : Nat) (t : List Nat) (h : c < a) :
    (slot4Consume c (a :: t)).2 = a :: t := by
  have hne : a ≠ c := by omega
  simp [slot4Consume, hne]

private theorem slot4Consume_sublist (c : Nat) (l : List Nat) :
    (slot4Consume c l).2.Sublist l := by
  cases l with
  | nil => simp [slot4Consume]
  | cons a t =>
    dsimp only [slot4Consume]
    split_ifs
    · exact List.sublist_cons_self a t
    · exact List.Sublist.refl _

private theorem slot4Consume_sorted (c : Nat) {l : List Nat} (hs : l.Pairwise (· < ·)) :
    (slot4Consume c l).2.Pairwise (· < ·) :=
  hs.sublist (slot4Consume_sublist c l)

private theorem slot4Consume_mem_ge {c : Nat} {l : List Nat} (hs : l.Pairwise (· < ·))
    (hge : ∀ x ∈ l, c ≤ x) :
    ∀ x ∈ (slot4Consume c l).2, c + 1 ≤ x := by
  cases l with
  | nil => simp [slot4Consume]
  | cons a t =>
    dsimp only [slot4Consume]
    have ha : c ≤ a := hge a (by simp)
    split_ifs with heq
    · subst heq
      intro x hx
      have hlt := (List.pairwise_cons.mp hs).1 x hx
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · omega
      · have hlt := (List.pairwise_cons.mp hs).1 x hxt
        omega

/-- Split one 4-ary group `{4*g, 4*g+1, 4*g+2, 4*g+3}` out of `cur`, returning
`(missingSibsInGroup, remainingActive)`. -/
def group4Split (g : Nat) (cur : List Nat) : List Nat × List Nat :=
  let b := 4 * g
  let (s0, r0) := slot4Consume b cur
  let (s1, r1) := slot4Consume (b + 1) r0
  let (s2, r2) := slot4Consume (b + 2) r1
  let (s3, r3) := slot4Consume (b + 3) r2
  (s0 ++ s1 ++ s2 ++ s3, r3)

theorem group4Split_euler (g : Nat) (cur : List Nat) :
    (group4Split g cur).1.length + cur.length = (group4Split g cur).2.length + 4 := by
  unfold group4Split
  dsimp only
  have e0 := slot4Consume_euler (4 * g) cur
  have e1 := slot4Consume_euler (4 * g + 1) (slot4Consume (4 * g) cur).2
  have e2 := slot4Consume_euler (4 * g + 2) (slot4Consume (4 * g + 1) (slot4Consume (4 * g) cur).2).2
  have e3 := slot4Consume_euler (4 * g + 3)
    (slot4Consume (4 * g + 2) (slot4Consume (4 * g + 1) (slot4Consume (4 * g) cur).2).2).2
  simp only [List.length_append]
  omega

theorem group4Split_sublist (g : Nat) (cur : List Nat) :
    (group4Split g cur).2.Sublist cur := by
  unfold group4Split
  dsimp only
  exact ((slot4Consume_sublist _ _).trans (slot4Consume_sublist _ _)).trans
    ((slot4Consume_sublist _ _).trans (slot4Consume_sublist _ _))

theorem group4Split_lt (u : Nat) (rest : List Nat) :
    (group4Split (u / 4) (u :: rest)).2.length < (u :: rest).length := by
  unfold group4Split
  dsimp only
  set g := u / 4
  have hr : u = 4 * g ∨ u = 4 * g + 1 ∨ u = 4 * g + 2 ∨ u = 4 * g + 3 := by omega
  rcases hr with h | h | h | h
  · have h0 : (slot4Consume (4 * g) (u :: rest)).2 = rest := by rw [h]; exact slot4Consume_head_eq _ _
    have h1 := slot4Consume_len_le (4 * g + 1) rest
    have h2 := slot4Consume_len_le (4 * g + 2) (slot4Consume (4 * g + 1) rest).2
    have h3 := slot4Consume_len_le (4 * g + 3) (slot4Consume (4 * g + 2) (slot4Consume (4 * g + 1) rest).2).2
    rw [h0]; simp; omega
  · have h0 : (slot4Consume (4 * g) (u :: rest)).2 = u :: rest := slot4Consume_head_lt _ _ _ (by omega)
    have h1 : (slot4Consume (4 * g + 1) (u :: rest)).2 = rest := by rw [h]; exact slot4Consume_head_eq _ _
    have h2 := slot4Consume_len_le (4 * g + 2) rest
    have h3 := slot4Consume_len_le (4 * g + 3) (slot4Consume (4 * g + 2) rest).2
    rw [h0, h1]; simp; omega
  · have h0 : (slot4Consume (4 * g) (u :: rest)).2 = u :: rest := slot4Consume_head_lt _ _ _ (by omega)
    have h1 : (slot4Consume (4 * g + 1) (u :: rest)).2 = u :: rest := slot4Consume_head_lt _ _ _ (by omega)
    have h2 : (slot4Consume (4 * g + 2) (u :: rest)).2 = rest := by rw [h]; exact slot4Consume_head_eq _ _
    have h3 := slot4Consume_len_le (4 * g + 3) rest
    rw [h0, h1, h2]; simp; omega
  · have h0 : (slot4Consume (4 * g) (u :: rest)).2 = u :: rest := slot4Consume_head_lt _ _ _ (by omega)
    have h1 : (slot4Consume (4 * g + 1) (u :: rest)).2 = u :: rest := slot4Consume_head_lt _ _ _ (by omega)
    have h2 : (slot4Consume (4 * g + 2) (u :: rest)).2 = u :: rest := slot4Consume_head_lt _ _ _ (by omega)
    have h3 : (slot4Consume (4 * g + 3) (u :: rest)).2 = rest := by rw [h]; exact slot4Consume_head_eq _ _
    rw [h0, h1, h2, h3]; simp

theorem group4Split_rem_ge {u : Nat} {rest : List Nat} (hs : (u :: rest).Pairwise (· < ·)) :
    ∀ x ∈ (group4Split (u / 4) (u :: rest)).2, 4 * (u / 4) + 4 ≤ x := by
  unfold group4Split
  dsimp only
  have hge0 : ∀ x ∈ u :: rest, 4 * (u / 4) ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · omega
    · have := (List.pairwise_cons.mp hs).1 x hxt; omega
  have hs1 := slot4Consume_sorted (4 * (u / 4)) hs
  have hge1 := slot4Consume_mem_ge hs hge0
  have hs2 := slot4Consume_sorted (4 * (u / 4) + 1) hs1
  have hge2 := slot4Consume_mem_ge hs1 hge1
  have hs3 := slot4Consume_sorted (4 * (u / 4) + 2) hs2
  have hge3 := slot4Consume_mem_ge hs2 hge2
  exact slot4Consume_mem_ge hs3 hge3

/-- One bottom-up 4-ary Octopus level step over strictly increasing active indices. -/
def octopus4Step : List Nat → List Nat × List Nat
  | [] => ([], [])
  | u :: rest =>
      let g := u / 4
      let sp := group4Split g (u :: rest)
      let nxt := octopus4Step sp.2
      (g :: nxt.1, sp.1 ++ nxt.2)
termination_by l => l.length
decreasing_by
  simpa using group4Split_lt u rest

theorem octopus4Step_euler (active : List Nat) :
    (octopus4Step active).2.length + active.length = 4 * (octopus4Step active).1.length := by
  induction active using octopus4Step.induct with
  | case1 => simp [octopus4Step]
  | case2 u rest g sp ih =>
    rw [octopus4Step]
    dsimp only
    dsimp only [g, sp] at ih
    have hsp := group4Split_euler (u / 4) (u :: rest)
    simp only [List.length_cons, List.length_append] at hsp ih ⊢
    omega

theorem octopus4Step_length_le (active : List Nat) :
    (octopus4Step active).1.length ≤ active.length := by
  induction active using octopus4Step.induct with
  | case1 => simp [octopus4Step]
  | case2 u rest g sp ih =>
    rw [octopus4Step]
    dsimp only
    dsimp only [g, sp] at ih
    have hlt := group4Split_lt u rest
    simp only [List.length_cons] at hlt ⊢
    omega

theorem octopus4Step_nonempty {active : List Nat} (hne : active ≠ []) :
    (octopus4Step active).1 ≠ [] := by
  cases active with
  | nil => exact (hne rfl).elim
  | cons u rest => rw [octopus4Step]; simp

theorem octopus4Step_fst_mem (l : List Nat) :
    ∀ z ∈ (octopus4Step l).1, ∃ w ∈ l, z = w / 4 := by
  induction l using octopus4Step.induct with
  | case1 => intro z hz; simp [octopus4Step] at hz
  | case2 u rest _ _ ih =>
    intro z hz
    rw [octopus4Step] at hz
    dsimp only at hz
    rcases List.mem_cons.mp hz with rfl | hzt
    · exact ⟨u, by simp, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := ih z hzt
      exact ⟨w, (group4Split_sublist _ _).subset hw, rfl⟩

theorem octopus4Step_lt {active : List Nat} {B : Nat}
    (hlt : ∀ u ∈ active, u < 4 * B) :
    ∀ u ∈ (octopus4Step active).1, u < B := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := octopus4Step_fst_mem active x hx
  have := hlt w hw; omega

theorem octopus4Step_sorted {active : List Nat} (hsort : active.Pairwise (· < ·)) :
    (octopus4Step active).1.Pairwise (· < ·) := by
  revert hsort
  induction active using octopus4Step.induct with
  | case1 => intro _; simp [octopus4Step]
  | case2 u rest _ _ ih =>
    intro hsort
    rw [octopus4Step]; dsimp only
    have hrem_sort : (group4Split (u / 4) (u :: rest)).2.Pairwise (· < ·) :=
      hsort.sublist (group4Split_sublist _ _)
    refine List.pairwise_cons.mpr ⟨?_, ih hrem_sort⟩
    intro x hx
    obtain ⟨w, hw, rfl⟩ := octopus4Step_fst_mem _ x hx
    have hge := group4Split_rem_ge hsort w hw
    omega

/-- Active list at 4-ary cap level `l ∈ 0..4` (height `16 + 2 * l`, starting from `activeAt active0 16`). -/
def active4At (active0 : List Nat) : Nat → List Nat
  | 0 => activeAt active0 CAP_START
  | l + 1 => (octopus4Step (active4At active0 l)).1

/-- Missing sibling list emitted at 4-ary cap level `l ∈ 0..3` (height `16 + 2 * l`). -/
def sibs4At (active0 : List Nat) (l : Nat) : List Nat :=
  (octopus4Step (active4At active0 l)).2

theorem active4At_length_le (active0 : List Nat) (l : Nat) :
    (active4At active0 l).length ≤ (activeAt active0 CAP_START).length := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact (octopus4Step_length_le _).trans ih

theorem active4At_sorted {active0 : List Nat} (hsort : active0.Pairwise (· < ·)) (l : Nat) :
    (active4At active0 l).Pairwise (· < ·) := by
  induction l with
  | zero => exact activeAt_sorted hsort CAP_START
  | succ l ih => exact octopus4Step_sorted ih

theorem active4At_lt {active0 : List Nat} (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH) (l : Nat) (hle : l ≤ 4) :
    ∀ u ∈ active4At active0 l, u < 2 ^ (8 - 2 * l) := by
  induction l with
  | zero =>
    simpa [active4At, CAP_START, DEPTH, LOG_LENGTH] using activeAt_lt hlt CAP_START (by decide)
  | succ l ih =>
    have hprev := ih (by omega)
    have hpow : 2 ^ (8 - 2 * l) = 4 * 2 ^ (8 - 2 * (l + 1)) := by
      have : 8 - 2 * l = (8 - 2 * (l + 1)) + 2 := by omega
      rw [this, pow_add]; ring
    rw [hpow] at hprev
    exact octopus4Step_lt hprev

theorem active4At_length_le_pow {active0 : List Nat}
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (l : Nat) (hle : l ≤ 4) :
    (active4At active0 l).length ≤ 2 ^ (8 - 2 * l) :=
  pairwise_lt_length_le (active4At_sorted hsort l) (active4At_lt hlt l hle)

theorem active4At_nonempty {active0 : List Nat} (hne : active0 ≠ []) (l : Nat) :
    active4At active0 l ≠ [] := by
  induction l with
  | zero => exact activeAt_nonempty hne CAP_START
  | succ l ih => exact octopus4Step_nonempty ih

/-- Lower sibling counts partitioned by modulus class:
- `mLow0`: height 0 (`M = 21`, `21^9 -> 5B`)
- `mLow5`: heights `1..11` (`M = 67`, `67^15 -> 11B + 3s3b`)
- `mLow6`: heights `12..15` (binary) + height `16` (4-ary `l = 0`) (`M = 47`, `47^10 -> 7B`)
- `mLow`: total lower siblings `mLow0 + mLow5 + mLow6`
- `mHigh`: 4-ary cap siblings at `l = 1, 2, 3` (heights `18, 20, 22`, full 32B digests). -/
def mLow0 (active0 : List Nat) : Nat := (sibsAt active0 0).length

def mLow5 (active0 : List Nat) : Nat :=
  ∑ h ∈ Finset.Ico 1 12, (sibsAt active0 h).length

def mLow6 (active0 : List Nat) : Nat :=
  (∑ h ∈ Finset.Ico 12 CAP_START, (sibsAt active0 h).length) + (sibs4At active0 0).length

def mLow (active0 : List Nat) : Nat :=
  mLow0 active0 + mLow5 active0 + mLow6 active0

def mHigh (active0 : List Nat) : Nat :=
  ∑ l ∈ Finset.Ico 1 4, (sibs4At active0 l).length

/-- Exact serialized proof byte length for `k` positions and sibling counts `(ml0, ml5, ml6, mh)`:
- `14 * k` low salt bytes
- `28 * ml` low sibling bytes (`ml = ml0 + ml5 + ml6`)
- `5 * (ml0 / 9) + ml0 % 9` base-21 top bytes (`h = 0`)
- `11 * (ml5 / 15) + ml5 % 15` base-67 top bytes (`h = 1..11`)
- `7 * (ml6 / 10) + ml6 % 10` base-47 top bytes (`h = 12..16`)
- `ceil(5 * k / 8)` 5-bit salt top stream
- `ceil(3 * (ml + ml5 / 15) / 8)` 3-bit stream (sibling bits 224..226 + base-67 chunk bits 88..90)
- `32 * mh` full-digest 4-ary cap siblings (`h = 18, 20, 22`). -/
def expectedProofLen (k ml0 ml5 ml6 mh : Nat) : Nat :=
  if k = 0 then 0
  else
    let ml := ml0 + ml5 + ml6
    14 * k + 28 * ml +
      (5 * (ml0 / 9) + ml0 % 9) +
      (11 * (ml5 / 15) + ml5 % 15) +
      (7 * (ml6 / 10) + ml6 % 10) +
      (5 * k + 7) / 8 +
      (3 * (ml + ml5 / 15) + 7) / 8 +
      32 * mh

/-- Telescoping Euler sum over `[a, b)`:
`∑_{h=a}^{b-1} sibs(h) + n(a) = n(b) + ∑_{h=a}^{b-1} n(h+1)`. -/
private theorem sum_sibs_euler (active0 : List Nat) (a b : Nat) (hab : a ≤ b) :
    (∑ h ∈ Finset.Ico a b, (sibsAt active0 h).length) + (activeAt active0 a).length =
      (activeAt active0 b).length + ∑ h ∈ Finset.Ico a b, (activeAt active0 (h + 1)).length := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    simp
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq
      simp
    · have hle : a ≤ b := by omega
      rw [Finset.sum_Ico_succ_top hle, Finset.sum_Ico_succ_top hle]
      have hstep := octopusStep_euler (activeAt active0 b)
      change (sibsAt active0 b).length + (activeAt active0 b).length =
        2 * (activeAt active0 (b + 1)).length at hstep
      have hih := ih hle
      omega

private theorem activeAt_mono_len (active0 : List Nat) {a b : Nat} (hab : a ≤ b) :
    (activeAt active0 b).length ≤ (activeAt active0 a).length := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact le_rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact le_rfl
    · exact (octopusStep_length_le _).trans (ih (by omega))

/-- Tight coupled Euler bounds linking `(mLow0, mLow5, mLow6, mHigh)` via the frontiers
`a1 = n(1)` and `a12 = n(12)` at `BATCH = 128`. -/
theorem batch_sibling_bounds {active0 : List Nat}
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (hcard : active0.length = BATCH) :
    let a1 := (activeAt active0 1).length
    let a12 := (activeAt active0 12).length
    a1 ≤ 128 ∧ a12 ≤ a1 ∧
    mLow0 active0 + 128 = 2 * a1 ∧
    mLow5 active0 ≤ 9 * a1 + 2 * a12 ∧
    12 * a12 ≤ mLow5 active0 + a1 ∧
    mLow6 active0 + 4 * mHigh active0 ≤ 3 * a12 + 256 := by
  dsimp only
  set a1 := (activeAt active0 1).length
  set a12 := (activeAt active0 12).length
  set a16 := (activeAt active0 16).length
  set a18 := (active4At active0 1).length
  set a20 := (active4At active0 2).length
  set a22 := (active4At active0 3).length
  set a24 := (active4At active0 4).length
  have ha1_le : a1 ≤ 128 := (activeAt_length_le active0 1).trans (by simp [hcard, BATCH])
  have ha12_le : a12 ≤ a1 := activeAt_mono_len active0 (by decide)
  have h0_euler : mLow0 active0 + 128 = 2 * a1 := by
    have h := octopusStep_euler active0
    simpa [mLow0, sibsAt, activeAt, a1, hcard, BATCH] using h
  -- h = 1..11 Euler
  have h5_euler := sum_sibs_euler active0 1 12 (by decide)
  have h5_upper : ∑ h ∈ Finset.Ico 1 12, (activeAt active0 (h + 1)).length ≤ 10 * a1 + a12 := by
    rw [show (12 : Nat) = 11 + 1 by rfl, Finset.sum_Ico_succ_top (by decide : 1 ≤ 11)]
    have h10 : ∑ h ∈ Finset.Ico 1 11, (activeAt active0 (h + 1)).length ≤ ∑ _h ∈ Finset.Ico 1 11, a1 :=
      Finset.sum_le_sum fun h hh => activeAt_mono_len active0 (by have := (Finset.mem_Ico.mp hh).1; omega)
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at h10
    change _ + a12 ≤ _
    omega
  have h5_lower : 11 * a12 ≤ ∑ h ∈ Finset.Ico 1 12, (activeAt active0 (h + 1)).length := by
    have h11 : ∑ _h ∈ Finset.Ico 1 12, a12 ≤ ∑ h ∈ Finset.Ico 1 12, (activeAt active0 (h + 1)).length :=
      Finset.sum_le_sum fun h hh => activeAt_mono_len active0 (by have := (Finset.mem_Ico.mp hh).2; omega)
    simpa only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] using h11
  change mLow5 active0 + a1 = a12 + ∑ h ∈ Finset.Ico 1 12, (activeAt active0 (h + 1)).length at h5_euler
  -- h = 12..15 + l = 0 Euler
  have h6_bin := sum_sibs_euler active0 12 CAP_START (by decide)
  have h6_bin_sum : ∑ h ∈ Finset.Ico 12 CAP_START, (activeAt active0 (h + 1)).length ≤ 4 * a12 := by
    have h4 : ∑ h ∈ Finset.Ico 12 CAP_START, (activeAt active0 (h + 1)).length ≤ ∑ _h ∈ Finset.Ico 12 CAP_START, a12 :=
      Finset.sum_le_sum fun h hh => activeAt_mono_len active0 (by have := (Finset.mem_Ico.mp hh).1; omega)
    simpa only [Finset.sum_const, Nat.card_Ico, CAP_START, smul_eq_mul] using h4
  have hl0_euler : (sibs4At active0 0).length + a16 = 4 * a18 :=
    octopus4Step_euler (active4At active0 0)
  have hl1_euler : (sibs4At active0 1).length + a18 = 4 * a20 :=
    octopus4Step_euler (active4At active0 1)
  have hl2_euler : (sibs4At active0 2).length + a20 = 4 * a22 :=
    octopus4Step_euler (active4At active0 2)
  have hl3_euler : (sibs4At active0 3).length + a22 = 4 * a24 :=
    octopus4Step_euler (active4At active0 3)
  have hmhigh_eq : mHigh active0 = (sibs4At active0 1).length + (sibs4At active0 2).length + (sibs4At active0 3).length := by
    unfold mHigh
    rw [show Finset.Ico 1 4 = {1, 2, 3} by decide]
    simp [Finset.sum_insert, add_assoc]
  have ha20_le : a20 ≤ 16 := by simpa using active4At_length_le_pow hsort hlt 2 (by decide)
  have ha22_le : a22 ≤ 4 := by simpa using active4At_length_le_pow hsort hlt 3 (by decide)
  have ha24_le : a24 ≤ 1 := by simpa using active4At_length_le_pow hsort hlt 4 (by decide)
  have hmh_bound : mHigh active0 + a18 ≤ 64 := by omega
  have ha16_eq : (activeAt active0 CAP_START).length = a16 := rfl
  have hml6_eq : mLow6 active0 = (∑ h ∈ Finset.Ico 12 CAP_START, (sibsAt active0 h).length) + (sibs4At active0 0).length := rfl
  refine ⟨ha1_le, ha12_le, h0_euler, by omega, by omega, by omega⟩

/-- Exact worst-case proof size bound at `BATCH = 128`: `proofBytes ≤ 65,207`! -/
theorem expectedProofLen_le_65207 {active0 : List Nat}
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (hcard : active0.length = BATCH) :
    expectedProofLen BATCH (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) ≤ 65207 := by
  obtain ⟨ha1, ha12, h0, h5u, h5l, h6h⟩ := batch_sibling_bounds hsort hlt hcard
  simp only [expectedProofLen, BATCH, OfNat.ofNat_ne_zero, ↓reduceIte]
  by_cases h128 : (activeAt active0 12).length = 128
  · have hm0 : mLow0 active0 = 128 := by omega
    have hm5 : mLow5 active0 = 1408 := by omega
    rw [hm0, hm5]
    omega
  · omega

/-- Universal bounds on `mLow0`, `mLow5`, `mLow6`, `mLow`, `mHigh`, and `expectedProofLen`
for ANY sorted subset of `Fin (2^24)`. -/
theorem octopus_universal_bounds {active0 : List Nat}
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH) :
    mLow active0 < LENGTH ∧
    mHigh active0 < 64 ∧
    expectedProofLen active0.length (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) ≤ 48 * LENGTH := by
  have hk : active0.length ≤ LENGTH := by
    simpa [LENGTH, DEPTH] using pairwise_lt_length_le hsort hlt
  have hsib_le : ∀ h < DEPTH, (sibsAt active0 h).length ≤ 2 ^ (DEPTH - h - 1) := by
    intro h hh
    have heu := octopusStep_euler (activeAt active0 h)
    have hn1 : (activeAt active0 (h + 1)).length ≤ 2 ^ (DEPTH - (h + 1)) :=
      activeAt_length_le_pow hsort hlt (h + 1) (by omega)
    have hmono := octopusStep_length_le (activeAt active0 h)
    change (activeAt active0 (h + 1)).length ≤ (activeAt active0 h).length at hmono
    change (sibsAt active0 h).length + (activeAt active0 h).length =
      2 * (activeAt active0 (h + 1)).length at heu
    have : DEPTH - (h + 1) = DEPTH - h - 1 := by omega
    rw [← this]; omega
  have hsib4_le : ∀ l < 4, (sibs4At active0 l).length ≤ 3 * 2 ^ (8 - 2 * (l + 1)) := by
    intro l hl
    have heu := octopus4Step_euler (active4At active0 l)
    have hn1 := active4At_length_le_pow hsort hlt (l + 1) (by omega)
    have hmono := octopus4Step_length_le (active4At active0 l)
    change (active4At active0 (l + 1)).length ≤ (active4At active0 l).length at hmono
    change (sibs4At active0 l).length + (active4At active0 l).length =
      4 * (active4At active0 (l + 1)).length at heu
    omega
  have hml0 : mLow0 active0 ≤ 2 ^ 23 := by
    simpa [mLow0, DEPTH, LOG_LENGTH] using hsib_le 0 (by decide)
  have hml5 : mLow5 active0 ≤ ∑ h ∈ Finset.Ico 1 12, 2 ^ (DEPTH - h - 1) :=
    Finset.sum_le_sum fun h hh => hsib_le h (by have := (Finset.mem_Ico.mp hh).2; unfold DEPTH LOG_LENGTH; omega)
  have hml5_val : ∑ h ∈ Finset.Ico 1 12, 2 ^ (DEPTH - h - 1) = 2 ^ 23 - 2 ^ 12 := by decide
  have hml6_bin : ∑ h ∈ Finset.Ico 12 CAP_START, (sibsAt active0 h).length ≤
      ∑ h ∈ Finset.Ico 12 CAP_START, 2 ^ (DEPTH - h - 1) :=
    Finset.sum_le_sum fun h hh => hsib_le h (by have := (Finset.mem_Ico.mp hh).2; unfold CAP_START DEPTH LOG_LENGTH at *; omega)
  have hml6_bin_val : ∑ h ∈ Finset.Ico 12 CAP_START, 2 ^ (DEPTH - h - 1) = 2 ^ 12 - 2 ^ 8 := by decide
  have hml6_cap : (sibs4At active0 0).length ≤ 192 := by
    simpa using hsib4_le 0 (by decide)
  have hml : mLow active0 < LENGTH := by
    unfold mLow mLow6 LENGTH LOG_LENGTH at *; omega
  have hmh : mHigh active0 < 64 := by
    unfold mHigh
    rw [show Finset.Ico 1 4 = {1, 2, 3} by decide]
    simp [Finset.sum_insert, add_assoc]
    have h1 : (sibs4At active0 1).length ≤ 48 := by simpa using hsib4_le 1 (by decide)
    have h2 : (sibs4At active0 2).length ≤ 12 := by simpa using hsib4_le 2 (by decide)
    have h3 : (sibs4At active0 3).length ≤ 3 := by simpa using hsib4_le 3 (by decide)
    omega
  refine ⟨hml, hmh, ?_⟩
  unfold expectedProofLen
  split_ifs
  · exact Nat.zero_le _
  · dsimp only
    unfold mLow LENGTH LOG_LENGTH at *
    omega

/-! ### Bit-Exact 5-Bit & Base-17 Proof Codec -/

/-- Pack a list of 5-bit values (`< 32`) into little-endian bytes (`ceil(5*n/8)` bytes). -/
def pack5Loop : List Nat → Nat → Nat → List Byte
  | [], buf, bits => if bits = 0 then [] else [BitVec.ofNat 8 buf]
  | v :: rest, buf, bits =>
      let buf' := buf ||| (v <<< bits)
      let bits' := bits + 5
      if bits' ≥ 8 then
        BitVec.ofNat 8 buf' :: pack5Loop rest (buf' >>> 8) (bits' - 8)
      else
        pack5Loop rest buf' bits'

def pack5 (vals : List Nat) : List Byte := pack5Loop vals 0 0

/-- Unpack `n` 5-bit values from a byte stream, requiring exact byte consumption and zero trailing padding bits. -/
def unpack5Loop : Nat → List Byte → Nat → Nat → Option (List Nat)
  | 0, rest, buf, _ => if rest.isEmpty ∧ buf = 0 then some [] else none
  | n + 1, bytes, buf, bits =>
      if bits < 5 then
        match bytes with
        | [] => none
        | b :: rest =>
            let buf' := buf ||| (b.toNat <<< bits)
            let bits' := bits + 8
            let v := buf' % 32
            (unpack5Loop n rest (buf' >>> 5) (bits' - 5)).map (v :: ·)
      else
        let v := buf % 32
        (unpack5Loop n bytes (buf >>> 5) (bits - 5)).map (v :: ·)

def unpack5 (bytes : List Byte) (n : Nat) : Option (List Nat) :=
  unpack5Loop n bytes 0 0

private theorem pack5Loop_length (vals : List Nat) (buf bits : Nat) (hbits : bits < 8) :
    (pack5Loop vals buf bits).length = (bits + 5 * vals.length + 7) / 8 := by
  induction vals generalizing buf bits with
  | nil =>
    simp only [pack5Loop, List.length_nil, Nat.mul_zero, Nat.add_zero]
    split_ifs <;> simp <;> omega
  | cons v rest ih =>
    simp only [pack5Loop, List.length_cons]
    split_ifs with hge
    · rw [List.length_cons, ih _ _ (by omega)]
      omega
    · rw [ih _ _ (by omega)]
      congr 1
      omega

theorem pack5_length (vals : List Nat) :
    (pack5 vals).length = (5 * vals.length + 7) / 8 := by
  simpa [pack5] using pack5Loop_length vals 0 0 (by decide)

/-! ### Clean Bit-Stream Exact Invariant for `pack5` / `unpack5` -/

/-- Value of a little-endian bit stream of `vals` (5 bits each) prepended with `buf` (`bits` low bits). -/
def bitStreamVal (buf bits : Nat) : List Nat → Nat
  | [] => buf
  | v :: rest => buf + 2 ^ bits * (v + 32 * bitStreamVal 0 0 rest)

private theorem bitStreamVal_cons (buf bits v : Nat) (rest : List Nat) :
    bitStreamVal buf bits (v :: rest) =
      bitStreamVal (buf + v * 2 ^ bits) (bits + 5) rest := by
  cases rest with
  | nil => simp [bitStreamVal]; ring
  | cons w tl =>
    simp only [bitStreamVal, Nat.pow_add, Nat.zero_add, pow_zero, Nat.one_mul]
    ring

/-- Value of a little-endian byte list `bytes` prepended with `buf` (`bits` low bits). -/
def byteStreamVal (buf bits : Nat) : List Byte → Nat
  | [] => buf
  | b :: rest => buf + 2 ^ bits * (b.toNat + 256 * byteStreamVal 0 0 rest)

private theorem pack5Loop_stream_eq (vals : List Nat) (hvals : ∀ v ∈ vals, v < 32)
    (buf bits : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ bits) :
    byteStreamVal 0 0 (pack5Loop vals buf bits) = bitStreamVal buf bits vals := by
  induction vals generalizing buf bits with
  | nil =>
    simp only [pack5Loop, bitStreamVal]
    split_ifs with hz
    · simp [byteStreamVal]
      subst hz; simp at hbuf; omega
    · simp only [byteStreamVal, pow_zero, Nat.zero_add, Nat.one_mul, Nat.mul_zero, Nat.add_zero,
        BitVec.toNat_ofNat]
      have : buf < 256 := lt_of_lt_of_le hbuf (Nat.pow_le_pow_right (by decide : 0 < 2) (show bits ≤ 8 by omega))
      exact Nat.mod_eq_of_lt this
  | cons v rest ih =>
    have hv : v < 32 := hvals v (by simp)
    have hrest : ∀ w ∈ rest, w < 32 := fun w hw => hvals w (by simp [hw])
    have hor : (buf ||| (v <<< bits)) = buf + v * 2 ^ bits := by
      rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hbuf, Nat.shiftLeft_eq, Nat.add_comm]
    have hbound : buf + v * 2 ^ bits < 2 ^ (bits + 5) := by
      rw [pow_add]
      have : v ≤ 31 := by omega
      nlinarith
    simp only [pack5Loop, hor]
    split_ifs with hge
    · simp only [byteStreamVal, pow_zero, Nat.zero_add, Nat.one_mul]
      have hdiv_lt : (buf + v * 2 ^ bits) >>> 8 < 2 ^ (bits + 5 - 8) := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        have : 2 ^ 8 * 2 ^ (bits + 5 - 8) = 2 ^ (bits + 5) := by rw [← pow_add]; congr 1; omega
        omega
      rw [ih hrest _ _ (by omega) hdiv_lt, bitStreamVal_cons]
      have hdiv_add : ((buf + v * 2 ^ bits) % 256) + 256 * ((buf + v * 2 ^ bits) / 256) =
          buf + v * 2 ^ bits := by omega
      have hshift : (buf + v * 2 ^ bits) >>> 8 = (buf + v * 2 ^ bits) / 256 :=
        Nat.shiftRight_eq_div_pow _ 8
      -- Relate bitStreamVal of (q, bits+5-8) scaled by 256 + rem to bitStreamVal of (buf+v*2^bits, bits+5)
      cases rest with
      | nil =>
        simp only [bitStreamVal, BitVec.toNat_ofNat, hshift]
        omega
      | cons w tl =>
        simp only [bitStreamVal, BitVec.toNat_ofNat, hshift]
        have hpow : 256 * 2 ^ (bits + 5 - 8) = 2 ^ (bits + 5) := by
          have : 256 = 2 ^ 8 := by decide
          rw [this, ← pow_add]; congr 1; omega
        calc (buf + v * 2 ^ bits) % 256 +
              256 * ((buf + v * 2 ^ bits) / 256 + 2 ^ (bits + 5 - 8) * (w + 32 * bitStreamVal 0 0 tl))
            = ((buf + v * 2 ^ bits) % 256 + 256 * ((buf + v * 2 ^ bits) / 256)) +
              (256 * 2 ^ (bits + 5 - 8)) * (w + 32 * bitStreamVal 0 0 tl) := by ring
          _ = buf + v * 2 ^ bits + 2 ^ (bits + 5) * (w + 32 * bitStreamVal 0 0 tl) := by
              rw [hdiv_add, hpow]
    · rw [ih hrest _ _ (by omega) hbound, bitStreamVal_cons]

/-! ### Exact Self-Contained `unpack5_pack5` Proof (Stream Equation with RHS `bitStreamVal 0 0 vals`) -/

private theorem unpack5Loop_exact (vals : List Nat) (hvals : ∀ v ∈ vals, v < 32)
    (bytes : List Byte) (buf bits : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ bits)
    (hlen : bytes.length = (5 * vals.length + 7 - bits) / 8)
    (hval : byteStreamVal buf bits bytes = bitStreamVal 0 0 vals) :
    unpack5Loop vals.length bytes buf bits = some vals := by
  induction vals generalizing bytes buf bits with
  | nil =>
    simp only [List.length_nil] at hlen
    have hb0 : bytes.length = 0 := by omega
    cases bytes with
    | cons _ _ => simp at hb0
    | nil =>
      simp only [byteStreamVal, bitStreamVal] at hval
      simp [unpack5Loop, hval]
  | cons v rest ih =>
    have hv : v < 32 := hvals v (by simp)
    have hrest : ∀ w ∈ rest, w < 32 := fun w hw => hvals w (by simp [hw])
    have hrhs : bitStreamVal 0 0 (v :: rest) = v + 32 * bitStreamVal 0 0 rest := by
      simp [bitStreamVal]
    rw [hrhs] at hval
    simp only [List.length_cons, unpack5Loop]
    split_ifs with hlt5
    · -- bits < 5: must pull 1 byte from bytes
      simp only [List.length_cons] at hlen
      have hpos : 0 < bytes.length := by omega
      cases bytes with
      | nil => simp at hpos
      | cons b tl =>
        simp only [List.length_cons] at hlen
        have hor : (buf ||| (b.toNat <<< bits)) = buf + b.toNat * 2 ^ bits := by
          rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hbuf, Nat.shiftLeft_eq, Nat.add_comm]
        have hbuf'_lt : buf + b.toNat * 2 ^ bits < 2 ^ (bits + 8) := by
          rw [pow_add]
          have : b.toNat ≤ 255 := by have := b.isLt; omega
          nlinarith
        have hstream' : byteStreamVal (buf + b.toNat * 2 ^ bits) (bits + 8) tl =
            v + 32 * bitStreamVal 0 0 rest := by
          cases tl with
          | nil =>
            simp only [byteStreamVal] at hval ⊢
            linarith
          | cons b2 tl2 =>
            simp only [byteStreamVal] at hval ⊢
            have hpow : 2 ^ (bits + 8) = 2 ^ bits * 256 := by rw [pow_add]; rfl
            rw [hpow]
            linarith
        -- Now divide stream by 32: low 5 bits = v, quotient = byteStreamVal (buf' / 32) (bits + 3) tl
        have hmod32 : (buf + b.toNat * 2 ^ bits) % 32 = v := by
          have h32 : 32 ∣ 2 ^ (bits + 8) := by
            have : bits + 8 = 5 + (bits + 3) := by omega
            rw [this, pow_add]; exact Nat.dvd_mul_right 32 _
          have hm := congrArg (· % 32) hstream'
          cases tl with
          | nil =>
            simp only [byteStreamVal] at hm
            simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv] using hm
          | cons b2 tl2 =>
            simp only [byteStreamVal] at hm
            obtain ⟨k, hk⟩ := h32
            rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hv] at hm
            exact hm
        have hdiv32 : byteStreamVal ((buf + b.toNat * 2 ^ bits) / 32) (bits + 3) tl =
            bitStreamVal 0 0 rest := by
          have hpow : 2 ^ (bits + 8) = 32 * 2 ^ (bits + 3) := by
            have : bits + 8 = 5 + (bits + 3) := by omega
            rw [this, pow_add]; rfl
          have hd := congrArg (· / 32) hstream'
          cases tl with
          | nil =>
            simp only [byteStreamVal] at hd ⊢
            rw [Nat.add_mul_div_left _ _ (by decide : 0 < 32), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
            exact hd
          | cons b2 tl2 =>
            simp only [byteStreamVal] at hd ⊢
            rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 32),
              Nat.add_mul_div_left _ _ (by decide : 0 < 32), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
            exact hd
        have hq_lt : (buf + b.toNat * 2 ^ bits) / 32 < 2 ^ (bits + 3) := by
          apply Nat.div_lt_of_lt_mul
          have : 32 * 2 ^ (bits + 3) = 2 ^ (bits + 8) := by
            have h1 : bits + 8 = 5 + (bits + 3) := by omega
            conv_rhs => rw [h1, pow_add]
            rfl
          omega
        have hsh5 : (buf + b.toNat * 2 ^ bits) >>> 5 = (buf + b.toNat * 2 ^ bits) / 32 :=
          Nat.shiftRight_eq_div_pow _ 5
        simp only [hor, hmod32, hsh5, show bits + 8 - 5 = bits + 3 by omega]
        rw [ih hrest tl _ (bits + 3) (by omega) hq_lt (by omega) hdiv32]
        rfl
    · -- bits ≥ 5: no new byte needed
      simp only [List.length_cons] at hlen
      have h32 : 32 ∣ 2 ^ bits := by
        have h1 : bits = 5 + (bits - 5) := by omega
        conv_rhs => rw [h1, pow_add]
        exact Nat.dvd_mul_right 32 _
      have hpow : 2 ^ bits = 32 * 2 ^ (bits - 5) := by
        have h1 : bits = 5 + (bits - 5) := by omega
        conv_lhs => rw [h1, pow_add]
        rfl
      have hmod32 : buf % 32 = v := by
        have hm := congrArg (· % 32) hval
        cases bytes with
        | nil =>
          simp only [byteStreamVal] at hm
          simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv] using hm
        | cons b tl =>
          simp only [byteStreamVal] at hm
          obtain ⟨k, hk⟩ := h32
          rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hv] at hm
          exact hm
      have hdiv32 : byteStreamVal (buf / 32) (bits - 5) bytes = bitStreamVal 0 0 rest := by
        have hd := congrArg (· / 32) hval
        cases bytes with
        | nil =>
          simp only [byteStreamVal] at hd ⊢
          rw [Nat.add_mul_div_left _ _ (by decide : 0 < 32), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
          exact hd
        | cons b tl =>
          simp only [byteStreamVal] at hd ⊢
          rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 32),
            Nat.add_mul_div_left _ _ (by decide : 0 < 32), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
          exact hd
      have hq_lt : buf / 32 < 2 ^ (bits - 5) := by
        apply Nat.div_lt_of_lt_mul
        omega
      have hsh5 : buf >>> 5 = buf / 32 := Nat.shiftRight_eq_div_pow _ 5
      simp only [hmod32, hsh5]
      rw [ih hrest bytes _ (bits - 5) (by omega) hq_lt (by omega) hdiv32]
      rfl

theorem unpack5_pack5 (vals : List Nat) (hvals : ∀ v ∈ vals, v < 32) :
    unpack5 (pack5 vals) vals.length = some vals := by
  unfold unpack5 pack5
  exact unpack5Loop_exact vals hvals (pack5Loop vals 0 0) 0 0 (by decide) (by decide)
    (by simpa [pack5] using pack5_length vals)
    (pack5Loop_stream_eq vals hvals 0 0 (by decide) (by decide))

/-! ### 3-Bit Stream Codec (`pack3` / `unpack3`, mechanical copy of the 5-bit codec) -/

/-- Pack a list of 3-bit values (`< 8`) into little-endian bytes (`ceil(3*n/8)` bytes). -/
def pack3Loop : List Nat → Nat → Nat → List Byte
  | [], buf, bits => if bits = 0 then [] else [BitVec.ofNat 8 buf]
  | v :: rest, buf, bits =>
      let buf' := buf ||| (v <<< bits)
      let bits' := bits + 3
      if bits' ≥ 8 then
        BitVec.ofNat 8 buf' :: pack3Loop rest (buf' >>> 8) (bits' - 8)
      else
        pack3Loop rest buf' bits'

def pack3 (vals : List Nat) : List Byte := pack3Loop vals 0 0

/-- Unpack `n` 3-bit values from a byte stream, requiring exact byte consumption and zero trailing padding bits. -/
def unpack3Loop : Nat → List Byte → Nat → Nat → Option (List Nat)
  | 0, rest, buf, _ => if rest.isEmpty ∧ buf = 0 then some [] else none
  | n + 1, bytes, buf, bits =>
      if bits < 3 then
        match bytes with
        | [] => none
        | b :: rest =>
            let buf' := buf ||| (b.toNat <<< bits)
            let bits' := bits + 8
            let v := buf' % 8
            (unpack3Loop n rest (buf' >>> 3) (bits' - 3)).map (v :: ·)
      else
        let v := buf % 8
        (unpack3Loop n bytes (buf >>> 3) (bits - 3)).map (v :: ·)

def unpack3 (bytes : List Byte) (n : Nat) : Option (List Nat) :=
  unpack3Loop n bytes 0 0

theorem pack3Loop_length (vals : List Nat) (buf bits : Nat) (hbits : bits < 8) :
    (pack3Loop vals buf bits).length = (bits + 3 * vals.length + 7) / 8 := by
  induction vals generalizing buf bits with
  | nil =>
    simp only [pack3Loop, List.length_nil, Nat.mul_zero, Nat.add_zero]
    split_ifs <;> simp <;> omega
  | cons v rest ih =>
    simp only [pack3Loop, List.length_cons]
    split_ifs with hge
    · rw [List.length_cons, ih _ _ (by omega)]
      omega
    · rw [ih _ _ (by omega)]
      congr 1
      omega

theorem pack3_length (vals : List Nat) :
    (pack3 vals).length = (3 * vals.length + 7) / 8 := by
  simpa [pack3] using pack3Loop_length vals 0 0 (by decide)

/-! ### Clean Bit-Stream Exact Invariant for `pack3` / `unpack3` -/

/-- Value of a little-endian bit stream of `vals` (3 bits each) prepended with `buf` (`bits` low bits). -/
def bitStreamVal3 (buf bits : Nat) : List Nat → Nat
  | [] => buf
  | v :: rest => buf + 2 ^ bits * (v + 8 * bitStreamVal3 0 0 rest)

theorem bitStreamVal3_cons (buf bits v : Nat) (rest : List Nat) :
    bitStreamVal3 buf bits (v :: rest) =
      bitStreamVal3 (buf + v * 2 ^ bits) (bits + 3) rest := by
  cases rest with
  | nil => simp [bitStreamVal3]; ring
  | cons w tl =>
    simp only [bitStreamVal3, Nat.pow_add, Nat.zero_add, pow_zero, Nat.one_mul]
    ring

theorem pack3Loop_stream_eq (vals : List Nat) (hvals : ∀ v ∈ vals, v < 8)
    (buf bits : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ bits) :
    byteStreamVal 0 0 (pack3Loop vals buf bits) = bitStreamVal3 buf bits vals := by
  induction vals generalizing buf bits with
  | nil =>
    simp only [pack3Loop, bitStreamVal3]
    split_ifs with hz
    · simp [byteStreamVal]
      subst hz; simp at hbuf; omega
    · simp only [byteStreamVal, pow_zero, Nat.zero_add, Nat.one_mul, Nat.mul_zero, Nat.add_zero,
        BitVec.toNat_ofNat]
      have : buf < 256 := lt_of_lt_of_le hbuf (Nat.pow_le_pow_right (by decide : 0 < 2) (show bits ≤ 8 by omega))
      exact Nat.mod_eq_of_lt this
  | cons v rest ih =>
    have hv : v < 8 := hvals v (by simp)
    have hrest : ∀ w ∈ rest, w < 8 := fun w hw => hvals w (by simp [hw])
    have hor : (buf ||| (v <<< bits)) = buf + v * 2 ^ bits := by
      rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hbuf, Nat.shiftLeft_eq, Nat.add_comm]
    have hbound : buf + v * 2 ^ bits < 2 ^ (bits + 3) := by
      rw [pow_add]
      have : v ≤ 7 := by omega
      nlinarith
    simp only [pack3Loop, hor]
    split_ifs with hge
    · simp only [byteStreamVal, pow_zero, Nat.zero_add, Nat.one_mul]
      have hdiv_lt : (buf + v * 2 ^ bits) >>> 8 < 2 ^ (bits + 3 - 8) := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        have : 2 ^ 8 * 2 ^ (bits + 3 - 8) = 2 ^ (bits + 3) := by rw [← pow_add]; congr 1; omega
        omega
      rw [ih hrest _ _ (by omega) hdiv_lt, bitStreamVal3_cons]
      have hdiv_add : ((buf + v * 2 ^ bits) % 256) + 256 * ((buf + v * 2 ^ bits) / 256) =
          buf + v * 2 ^ bits := by omega
      have hshift : (buf + v * 2 ^ bits) >>> 8 = (buf + v * 2 ^ bits) / 256 :=
        Nat.shiftRight_eq_div_pow _ 8
      -- Relate bitStreamVal3 of (q, bits+3-8) scaled by 256 + rem to bitStreamVal3 of (buf+v*2^bits, bits+3)
      cases rest with
      | nil =>
        simp only [bitStreamVal3, BitVec.toNat_ofNat, hshift]
        omega
      | cons w tl =>
        simp only [bitStreamVal3, BitVec.toNat_ofNat, hshift]
        have hpow : 256 * 2 ^ (bits + 3 - 8) = 2 ^ (bits + 3) := by
          have : 256 = 2 ^ 8 := by decide
          rw [this, ← pow_add]; congr 1; omega
        calc (buf + v * 2 ^ bits) % 256 +
              256 * ((buf + v * 2 ^ bits) / 256 + 2 ^ (bits + 3 - 8) * (w + 8 * bitStreamVal3 0 0 tl))
            = ((buf + v * 2 ^ bits) % 256 + 256 * ((buf + v * 2 ^ bits) / 256)) +
              (256 * 2 ^ (bits + 3 - 8)) * (w + 8 * bitStreamVal3 0 0 tl) := by ring
          _ = buf + v * 2 ^ bits + 2 ^ (bits + 3) * (w + 8 * bitStreamVal3 0 0 tl) := by
              rw [hdiv_add, hpow]
    · rw [ih hrest _ _ (by omega) hbound, bitStreamVal3_cons]

/-! ### Exact Self-Contained `unpack3_pack3` Proof (Stream Equation with RHS `bitStreamVal3 0 0 vals`) -/

theorem unpack3Loop_exact (vals : List Nat) (hvals : ∀ v ∈ vals, v < 8)
    (bytes : List Byte) (buf bits : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ bits)
    (hlen : bytes.length = (3 * vals.length + 7 - bits) / 8)
    (hval : byteStreamVal buf bits bytes = bitStreamVal3 0 0 vals) :
    unpack3Loop vals.length bytes buf bits = some vals := by
  induction vals generalizing bytes buf bits with
  | nil =>
    simp only [List.length_nil] at hlen
    have hb0 : bytes.length = 0 := by omega
    cases bytes with
    | cons _ _ => simp at hb0
    | nil =>
      simp only [byteStreamVal, bitStreamVal3] at hval
      simp [unpack3Loop, hval]
  | cons v rest ih =>
    have hv : v < 8 := hvals v (by simp)
    have hrest : ∀ w ∈ rest, w < 8 := fun w hw => hvals w (by simp [hw])
    have hrhs : bitStreamVal3 0 0 (v :: rest) = v + 8 * bitStreamVal3 0 0 rest := by
      simp [bitStreamVal3]
    rw [hrhs] at hval
    simp only [List.length_cons, unpack3Loop]
    split_ifs with hlt5
    · -- bits < 3: must pull 1 byte from bytes
      simp only [List.length_cons] at hlen
      have hpos : 0 < bytes.length := by omega
      cases bytes with
      | nil => simp at hpos
      | cons b tl =>
        simp only [List.length_cons] at hlen
        have hor : (buf ||| (b.toNat <<< bits)) = buf + b.toNat * 2 ^ bits := by
          rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hbuf, Nat.shiftLeft_eq, Nat.add_comm]
        have hbuf'_lt : buf + b.toNat * 2 ^ bits < 2 ^ (bits + 8) := by
          rw [pow_add]
          have : b.toNat ≤ 255 := by have := b.isLt; omega
          nlinarith
        have hstream' : byteStreamVal (buf + b.toNat * 2 ^ bits) (bits + 8) tl =
            v + 8 * bitStreamVal3 0 0 rest := by
          cases tl with
          | nil =>
            simp only [byteStreamVal] at hval ⊢
            linarith
          | cons b2 tl2 =>
            simp only [byteStreamVal] at hval ⊢
            have hpow : 2 ^ (bits + 8) = 2 ^ bits * 256 := by rw [pow_add]; rfl
            rw [hpow]
            linarith
        -- Now divide stream by 8: low 3 bits = v, quotient = byteStreamVal (buf' / 8) (bits + 5) tl
        have hmod32 : (buf + b.toNat * 2 ^ bits) % 8 = v := by
          have h32 : 8 ∣ 2 ^ (bits + 8) := by
            have : bits + 8 = 3 + (bits + 5) := by omega
            rw [this, pow_add]; exact Nat.dvd_mul_right 8 _
          have hm := congrArg (· % 8) hstream'
          cases tl with
          | nil =>
            simp only [byteStreamVal] at hm
            simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv] using hm
          | cons b2 tl2 =>
            simp only [byteStreamVal] at hm
            obtain ⟨k, hk⟩ := h32
            rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hv] at hm
            exact hm
        have hdiv32 : byteStreamVal ((buf + b.toNat * 2 ^ bits) / 8) (bits + 5) tl =
            bitStreamVal3 0 0 rest := by
          have hpow : 2 ^ (bits + 8) = 8 * 2 ^ (bits + 5) := by
            have : bits + 8 = 3 + (bits + 5) := by omega
            rw [this, pow_add]; rfl
          have hd := congrArg (· / 8) hstream'
          cases tl with
          | nil =>
            simp only [byteStreamVal] at hd ⊢
            rw [Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
            exact hd
          | cons b2 tl2 =>
            simp only [byteStreamVal] at hd ⊢
            rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 8),
              Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
            exact hd
        have hq_lt : (buf + b.toNat * 2 ^ bits) / 8 < 2 ^ (bits + 5) := by
          apply Nat.div_lt_of_lt_mul
          have : 8 * 2 ^ (bits + 5) = 2 ^ (bits + 8) := by
            have h1 : bits + 8 = 3 + (bits + 5) := by omega
            conv_rhs => rw [h1, pow_add]
            rfl
          omega
        have hsh5 : (buf + b.toNat * 2 ^ bits) >>> 3 = (buf + b.toNat * 2 ^ bits) / 8 :=
          Nat.shiftRight_eq_div_pow _ 3
        simp only [hor, hmod32, hsh5, show bits + 8 - 3 = bits + 5 by omega]
        rw [ih hrest tl _ (bits + 5) (by omega) hq_lt (by omega) hdiv32]
        rfl
    · -- bits ≥ 3: no new byte needed
      simp only [List.length_cons] at hlen
      have h32 : 8 ∣ 2 ^ bits := by
        have h1 : bits = 3 + (bits - 3) := by omega
        conv_rhs => rw [h1, pow_add]
        exact Nat.dvd_mul_right 8 _
      have hpow : 2 ^ bits = 8 * 2 ^ (bits - 3) := by
        have h1 : bits = 3 + (bits - 3) := by omega
        conv_lhs => rw [h1, pow_add]
        rfl
      have hmod32 : buf % 8 = v := by
        have hm := congrArg (· % 8) hval
        cases bytes with
        | nil =>
          simp only [byteStreamVal] at hm
          simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv] using hm
        | cons b tl =>
          simp only [byteStreamVal] at hm
          obtain ⟨k, hk⟩ := h32
          rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hv] at hm
          exact hm
      have hdiv32 : byteStreamVal (buf / 8) (bits - 3) bytes = bitStreamVal3 0 0 rest := by
        have hd := congrArg (· / 8) hval
        cases bytes with
        | nil =>
          simp only [byteStreamVal] at hd ⊢
          rw [Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
          exact hd
        | cons b tl =>
          simp only [byteStreamVal] at hd ⊢
          rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 8),
            Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hv, Nat.zero_add] at hd
          exact hd
      have hq_lt : buf / 8 < 2 ^ (bits - 3) := by
        apply Nat.div_lt_of_lt_mul
        omega
      have hsh5 : buf >>> 3 = buf / 8 := Nat.shiftRight_eq_div_pow _ 3
      simp only [hmod32, hsh5]
      rw [ih hrest bytes _ (bits - 3) (by omega) hq_lt (by omega) hdiv32]
      rfl

theorem unpack3_pack3 (vals : List Nat) (hvals : ∀ v ∈ vals, v < 8) :
    unpack3 (pack3 vals) vals.length = some vals := by
  unfold unpack3 pack3
  exact unpack3Loop_exact vals hvals (pack3Loop vals 0 0) 0 0 (by decide) (by decide)
    (by simpa [pack3] using pack3_length vals)
    (pack3Loop_stream_eq vals hvals 0 0 (by decide) (by decide))


/-! ### Base-17 Chunk Codec (`11` digits per `45`-bit chunk) -/

/-- Encode a list of digits (`< 17`, length `≤ 11`) into a little-endian base-17 integer `< 2^45`. -/
def encodeBase17 : List Nat → Nat
  | [] => 0
  | d :: rest => d + 17 * encodeBase17 rest

/-- Decode `len` digits in base 17, rejecting non-zero remainder (`acc ≥ 17^len`). -/
def decodeBase17 : Nat → Nat → Option (List Nat)
  | 0, acc => if acc = 0 then some [] else none
  | len + 1, acc => (decodeBase17 len (acc / 17)).map ((acc % 17) :: ·)

theorem encodeBase17_lt (ds : List Nat) (hds : ∀ d ∈ ds, d < 17) :
    encodeBase17 ds < 17 ^ ds.length := by
  induction ds with
  | nil => simp [encodeBase17]
  | cons d rest ih =>
    have hd : d < 17 := hds d (by simp)
    have hih := ih (fun x hx => hds x (by simp [hx]))
    simp only [encodeBase17, List.length_cons, pow_succ']
    omega

theorem encodeBase17_lt_pow45 (ds : List Nat) (hds : ∀ d ∈ ds, d < 17) (hlen : ds.length ≤ 11) :
    encodeBase17 ds < 2 ^ 45 := by
  have h1 := encodeBase17_lt ds hds
  have h2 : 17 ^ ds.length ≤ 17 ^ 11 := Nat.pow_le_pow_right (by decide) hlen
  have h3 : 17 ^ 11 < 2 ^ 45 := by decide
  omega

theorem decodeBase17_encodeBase17 (ds : List Nat) (hds : ∀ d ∈ ds, d < 17) :
    decodeBase17 ds.length (encodeBase17 ds) = some ds := by
  induction ds with
  | nil => simp [encodeBase17, decodeBase17]
  | cons d rest ih =>
    have hd : d < 17 := hds d (by simp)
    have hih := ih (fun x hx => hds x (by simp [hx]))
    simp only [List.length_cons, encodeBase17, decodeBase17]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
      Nat.add_mul_div_left _ _ (by decide : 0 < 17), Nat.div_eq_of_lt hd, Nat.zero_add, hih]
    rfl

theorem decodeBase17_digits_lt {len acc : Nat} {ds : List Nat}
    (h : decodeBase17 len acc = some ds) :
    ds.length = len ∧ ∀ d ∈ ds, d < 17 := by
  induction len generalizing acc ds with
  | zero =>
    simp only [decodeBase17] at h
    split_ifs at h
    cases h; simp
  | succ len ih =>
    simp only [decodeBase17, Option.map_eq_some_iff] at h
    obtain ⟨rest, hrest, rfl⟩ := h
    obtain ⟨hlen, hall⟩ := ih hrest
    refine ⟨by simp [hlen], ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact Nat.mod_lt _ (by decide)
    · exact hall d hmem

/-! ### Base-67 Chunk Codec (`15` digits per `91`-bit chunk, D1) -/

/-- Encode a list of digits (`< 67`, length `≤ 15`) into a little-endian base-67 integer `< 2^91`. -/
def encodeBase67 : List Nat → Nat
  | [] => 0
  | d :: rest => d + 67 * encodeBase67 rest

/-- Decode `len` digits in base 67, rejecting non-zero remainder (`acc ≥ 67^len`). -/
def decodeBase67 : Nat → Nat → Option (List Nat)
  | 0, acc => if acc = 0 then some [] else none
  | len + 1, acc => (decodeBase67 len (acc / 67)).map ((acc % 67) :: ·)

theorem encodeBase67_lt (ds : List Nat) (hds : ∀ d ∈ ds, d < 67) :
    encodeBase67 ds < 67 ^ ds.length := by
  induction ds with
  | nil => simp [encodeBase67]
  | cons d rest ih =>
    have hd : d < 67 := hds d (by simp)
    have hih := ih (fun x hx => hds x (by simp [hx]))
    simp only [encodeBase67, List.length_cons, pow_succ']
    omega

theorem encodeBase67_lt_pow91 (ds : List Nat) (hds : ∀ d ∈ ds, d < 67) (hlen : ds.length ≤ 15) :
    encodeBase67 ds < 2 ^ 91 := by
  have h1 := encodeBase67_lt ds hds
  have h2 : 67 ^ ds.length ≤ 67 ^ 15 := Nat.pow_le_pow_right (by decide) hlen
  have h3 : 67 ^ 15 < 2 ^ 91 := by decide
  omega

theorem decodeBase67_encodeBase67 (ds : List Nat) (hds : ∀ d ∈ ds, d < 67) :
    decodeBase67 ds.length (encodeBase67 ds) = some ds := by
  induction ds with
  | nil => simp [encodeBase67, decodeBase67]
  | cons d rest ih =>
    have hd : d < 67 := hds d (by simp)
    have hih := ih (fun x hx => hds x (by simp [hx]))
    simp only [List.length_cons, encodeBase67, decodeBase67]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
      Nat.add_mul_div_left _ _ (by decide : 0 < 67), Nat.div_eq_of_lt hd, Nat.zero_add, hih]
    rfl

theorem decodeBase67_digits_lt {len acc : Nat} {ds : List Nat}
    (h : decodeBase67 len acc = some ds) :
    ds.length = len ∧ ∀ d ∈ ds, d < 67 := by
  induction len generalizing acc ds with
  | zero =>
    simp only [decodeBase67] at h
    split_ifs at h
    cases h; simp
  | succ len ih =>
    simp only [decodeBase67, Option.map_eq_some_iff] at h
    obtain ⟨rest, hrest, rfl⟩ := h
    obtain ⟨hlen, hall⟩ := ih hrest
    refine ⟨by simp [hlen], ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact Nat.mod_lt _ (by decide)
    · exact hall d hmem

/-! ### Two-limb chunk arithmetic (X = hi * 2^64 + lo < 2^91, d = 67^5) -/

/-- Schoolbook division of a 91-bit value by `d = 67^5` in 32-bit steps, exactly as the D1 `check` image
computes it (`t1 = hi<<32 | lo>>32`, `q1 = t1 / d`, `r1 = t1 % d`, `t0 = r1<<32 | lo & (2^32-1)`). -/
theorem schoolbook_div_67pow5 (hi lo : Nat) (hhi : hi < 2 ^ 27) (hlo : lo < 2 ^ 64) :
    let t1 := hi * 2 ^ 32 + lo / 2 ^ 32
    let t0 := (t1 % 1350125107) * 2 ^ 32 + lo % 2 ^ 32
    (t1 / 1350125107) * 2 ^ 32 + t0 / 1350125107 = (hi * 2 ^ 64 + lo) / 1350125107 ∧
    t0 % 1350125107 = (hi * 2 ^ 64 + lo) % 1350125107 ∧
    t1 < 2 ^ 59 ∧ t0 < 2 ^ 63 ∧ t0 / 1350125107 < 2 ^ 32 ∧
    (t1 / 1350125107) * 2 ^ 32 + t0 / 1350125107 < 2 ^ 61 := by
  intro t1 t0
  have ht1 : t1 = hi * 2 ^ 32 + lo / 2 ^ 32 := rfl
  have ht0 : t0 = (t1 % 1350125107) * 2 ^ 32 + lo % 2 ^ 32 := rfl
  norm_num at ht1 ht0 hhi hlo ⊢
  omega

/-- Two-limb combine used by the D1 `opening` image: `X = g0 + d * Y` with `g0 < 67^5`, `d = 67^5`, `Y < 67^10`
never overflows 91 bits; `mul`/`mulhu`/`sltu` give its low and high limbs. -/
theorem combine_67pow5 (g0 y : Nat) (hg : g0 < 1350125107) (hy : y < 1350125107 * 1350125107) :
    g0 + 1350125107 * y < 2 ^ 91 ∧
    (1350125107 * y) / 2 ^ 64 + (if (1350125107 * y % 2 ^ 64 + g0) % 2 ^ 64 < 1350125107 * y % 2 ^ 64 then 1 else 0) =
      (g0 + 1350125107 * y) / 2 ^ 64 ∧
    (1350125107 * y % 2 ^ 64 + g0) % 2 ^ 64 = (g0 + 1350125107 * y) % 2 ^ 64 := by
  norm_num at hy ⊢
  split_ifs <;> omega

/-! ### Base-21 (`21^9 < 2^40`) & Base-47 (`47^10 < 2^56`) Single-Register Chunk Codecs -/

def encodeBase21 : List Nat → Nat
  | [] => 0
  | d :: rest => d + 21 * encodeBase21 rest

def decodeBase21 : Nat → Nat → Option (List Nat)
  | 0, acc => if acc = 0 then some [] else none
  | len + 1, acc => (decodeBase21 len (acc / 21)).map ((acc % 21) :: ·)

theorem encodeBase21_lt (ds : List Nat) (hds : ∀ d ∈ ds, d < 21) :
    encodeBase21 ds < 21 ^ ds.length := by
  induction ds with
  | nil => simp [encodeBase21]
  | cons d rest ih =>
    have hd : d < 21 := hds d (by simp)
    have hih := ih (fun x hx => hds x (by simp [hx]))
    simp only [encodeBase21, List.length_cons, pow_succ']
    omega

theorem encodeBase21_lt_pow40 (ds : List Nat) (hds : ∀ d ∈ ds, d < 21) (hlen : ds.length ≤ 9) :
    encodeBase21 ds < 2 ^ 40 := by
  have h1 := encodeBase21_lt ds hds
  have h2 : 21 ^ ds.length ≤ 21 ^ 9 := Nat.pow_le_pow_right (by decide) hlen
  have h3 : 21 ^ 9 < 2 ^ 40 := by decide
  omega

theorem decodeBase21_encodeBase21 (ds : List Nat) (hds : ∀ d ∈ ds, d < 21) :
    decodeBase21 ds.length (encodeBase21 ds) = some ds := by
  induction ds with
  | nil => simp [encodeBase21, decodeBase21]
  | cons d rest ih =>
    have hd : d < 21 := hds d (by simp)
    have hih := ih (fun x hx => hds x (by simp [hx]))
    simp only [List.length_cons, encodeBase21, decodeBase21]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
      Nat.add_mul_div_left _ _ (by decide : 0 < 21), Nat.div_eq_of_lt hd, Nat.zero_add, hih]
    rfl

theorem decodeBase21_digits_lt {len acc : Nat} {ds : List Nat}
    (h : decodeBase21 len acc = some ds) :
    ds.length = len ∧ ∀ d ∈ ds, d < 21 := by
  induction len generalizing acc ds with
  | zero =>
    simp only [decodeBase21] at h
    split_ifs at h; cases h; simp
  | succ len ih =>
    simp only [decodeBase21, Option.map_eq_some_iff] at h
    obtain ⟨rest, hrest, rfl⟩ := h
    obtain ⟨hlen, hall⟩ := ih hrest
    refine ⟨by simp [hlen], ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact Nat.mod_lt _ (by decide)
    · exact hall d hmem

def encodeBase47 : List Nat → Nat
  | [] => 0
  | d :: rest => d + 47 * encodeBase47 rest

def decodeBase47 : Nat → Nat → Option (List Nat)
  | 0, acc => if acc = 0 then some [] else none
  | len + 1, acc => (decodeBase47 len (acc / 47)).map ((acc % 47) :: ·)

theorem encodeBase47_lt (ds : List Nat) (hds : ∀ d ∈ ds, d < 47) :
    encodeBase47 ds < 47 ^ ds.length := by
  induction ds with
  | nil => simp [encodeBase47]
  | cons d rest ih =>
    have hd : d < 47 := hds d (by simp)
    have hih := ih (fun x hx => hds x (by simp [hx]))
    simp only [encodeBase47, List.length_cons, pow_succ']
    omega

theorem encodeBase47_lt_pow56 (ds : List Nat) (hds : ∀ d ∈ ds, d < 47) (hlen : ds.length ≤ 10) :
    encodeBase47 ds < 2 ^ 56 := by
  have h1 := encodeBase47_lt ds hds
  have h2 : 47 ^ ds.length ≤ 47 ^ 10 := Nat.pow_le_pow_right (by decide) hlen
  have h3 : 47 ^ 10 < 2 ^ 56 := by decide
  omega

theorem decodeBase47_encodeBase47 (ds : List Nat) (hds : ∀ d ∈ ds, d < 47) :
    decodeBase47 ds.length (encodeBase47 ds) = some ds := by
  induction ds with
  | nil => simp [encodeBase47, decodeBase47]
  | cons d rest ih =>
    have hd : d < 47 := hds d (by simp)
    have hih := ih (fun x hx => hds x (by simp [hx]))
    simp only [List.length_cons, encodeBase47, decodeBase47]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
      Nat.add_mul_div_left _ _ (by decide : 0 < 47), Nat.div_eq_of_lt hd, Nat.zero_add, hih]
    rfl

theorem decodeBase47_digits_lt {len acc : Nat} {ds : List Nat}
    (h : decodeBase47 len acc = some ds) :
    ds.length = len ∧ ∀ d ∈ ds, d < 47 := by
  induction len generalizing acc ds with
  | zero =>
    simp only [decodeBase47] at h
    split_ifs at h; cases h; simp
  | succ len ih =>
    simp only [decodeBase47, Option.map_eq_some_iff] at h
    obtain ⟨rest, hrest, rfl⟩ := h
    obtain ⟨hlen, hall⟩ := ih hrest
    refine ⟨by simp [hlen], ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact Nat.mod_lt _ (by decide)
    · exact hall d hmem

end CommitGolfCandidate
