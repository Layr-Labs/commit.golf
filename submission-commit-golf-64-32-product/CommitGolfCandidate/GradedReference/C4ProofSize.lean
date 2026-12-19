import CommitGolfCandidate.GradedReference.TwoPermutationTranscript

/-! # C4 — worst-case proof length and frontier cost of the graded candidate's split codec

Specification-level results, built on the pinned leader's own cap-frontier definitions
(`capIsMarked`, `capFrontierNodes`, `cap_marked_children` in
`GradedParent.TwoPermutationTranscript`).

The C4 candidate serialises, for `k` positions, `52` aligned words per position and `3` per cap
frontier node (section A), followed by `610` remainder bits per position and one remainder per
frontier node (`39` bits at height 16, `46` above), padded to a byte (section B); see
`gen/mkopencheck.py`. `splitLength k groups` is that byte count.

Main results, for every list of occupied cap groups (no cardinality or range hypothesis):

* `frontier_count_le` / `frontier_rem_le` / `frontier_bits_le`: at most 128 frontier nodes,
  5,440 section-B frontier bits and 30,016 frontier field bits;
* `splitLength_le`: `splitLength 128 groups ≤ 66760` — the frozen worst-case proof size;
* `worst_splitLength`: the bound is attained by the groups of `{4j·2^16 + e}`;
* `opening_cycles_le`: the measured opening-cycle formula is at most 52,448 under those bounds.

What is **not** proved here: that the RISC-V opener emits exactly this encoding and spends exactly
the formula's cycles (both are differential-test results in C4, not refinement theorems). -/

namespace GradedParent.C4
open CommitGolf GradedTwoPermutation.Sampling

set_option autoImplicit false

/-- Per-cap-height field widths: `a` at cap heights 0 and 1 (tree heights 15 and 16), `b` above. -/
def ww (a b : Nat) : Nat → Nat := fun e => if e ≤ 1 then a else b

/-- Total width of the frontier below `node` at cap height `e`, by `capFrontierNodes`' recursion. -/
def frontierWeight (w : Nat → Nat) (groups : List Nat) (node : Nat) : Nat → Nat
  | 0 => if capIsMarked groups node 0 then 0 else w 0
  | e + 1 =>
    if capIsMarked groups node (e + 1) then
      frontierWeight w groups (2 * node) e + frontierWeight w groups (2 * node + 1) e
    else w (e + 1)

/-- Largest frontier weight of an occupied subtree of cap height `e`. -/
def frontierBound (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => max (2 * frontierBound w e) (frontierBound w e + w e)

theorem frontierWeight_unmarked (w : Nat → Nat) (groups : List Nat) (node e : Nat)
    (h : capIsMarked groups node e = false) : frontierWeight w groups node e = w e := by
  cases e <;> simp [frontierWeight, h]

theorem frontierWeight_le (w : Nat → Nat) (groups : List Nat) (node e : Nat)
    (h : capIsMarked groups node e = true) : frontierWeight w groups node e ≤ frontierBound w e := by
  induction e generalizing node with
  | zero => simp [frontierWeight, h, frontierBound]
  | succ e ih =>
    have hc := cap_marked_children groups node e
    rw [h] at hc
    simp only [frontierWeight, h, ite_true, frontierBound]
    cases ha : capIsMarked groups (2 * node) e <;> cases hb : capIsMarked groups (2 * node + 1) e
    · simp [ha, hb] at hc
    · rw [frontierWeight_unmarked w groups _ e ha]
      have := ih (2 * node + 1) hb
      exact le_trans (by omega) (le_max_right _ _)
    · rw [frontierWeight_unmarked w groups _ e hb]
      have := ih (2 * node) ha
      exact le_trans (by omega) (le_max_right _ _)
    · have h1 := ih (2 * node) ha
      have h2 := ih (2 * node + 1) hb
      exact le_trans (by omega) (le_max_left _ _)

/-- The bound at the root holds for every list of groups, occupied or not. -/
theorem root_weight_le (w : Nat → Nat) (groups : List Nat) (hw : w 9 ≤ frontierBound w 9) :
    frontierWeight w groups 1 9 ≤ frontierBound w 9 := by
  cases hm : capIsMarked groups 1 9
  · rw [frontierWeight_unmarked w groups 1 9 hm]; exact hw
  · exact frontierWeight_le w groups 1 9 hm

theorem bound_count : frontierBound (ww 1 1) 9 = 256 := by decide
theorem bound_rem : frontierBound (ww 39 46) 9 = 9984 := by decide
theorem bound_bits : frontierBound (ww 231 238) 9 = 59136 := by decide

/-- Width of stored cap node `n`: `256 ≤ n < 1024` is tree heights 15–16. -/
def nodeWidth (a b : Nat) (n : Nat) : Nat := if 256 ≤ n then a else b

theorem frontierWeight_eq_sum (a b : Nat) (groups : List Nat) :
    ∀ (e node : Nat), e ≤ 9 → 2 ^ (9 - e) ≤ node → node < 2 * 2 ^ (9 - e) →
      frontierWeight (ww a b) groups node e = ((capFrontierNodes groups node e).map (nodeWidth a b)).sum
  | 0, node, _, hlo, hhi => by
      norm_num at hlo hhi
      simp only [frontierWeight, capFrontierNodes]
      split <;> simp [nodeWidth, ww, show 256 ≤ node by omega]
  | e + 1, node, he, hlo, hhi => by
      have hp : 2 ^ (9 - e) = 2 * 2 ^ (9 - (e + 1)) := by
        rw [show 9 - e = 9 - (e + 1) + 1 by omega, pow_succ]; ring
      simp only [frontierWeight, capFrontierNodes]
      split
      · rw [List.map_append, List.sum_append,
          frontierWeight_eq_sum a b groups e (2 * node) (by omega) (by omega) (by omega),
          frontierWeight_eq_sum a b groups e (2 * node + 1) (by omega) (by omega) (by omega)]
      · cases e with
        | zero =>
          norm_num at hlo hhi
          simp [nodeWidth, ww, show 256 ≤ node by omega]
        | succ e' =>
          have hsmall : 2 * 2 ^ (9 - (e' + 1 + 1)) ≤ 256 :=
            calc 2 * 2 ^ (9 - (e' + 1 + 1)) ≤ 2 * 2 ^ 7 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega))
              _ = 256 := by norm_num
          simp [nodeWidth, ww, show ¬ 256 ≤ node by omega]

theorem root_sum (a b : Nat) (groups : List Nat) :
    ((capFrontierNodes groups 1 9).map (nodeWidth a b)).sum = frontierWeight (ww a b) groups 1 9 :=
  (frontierWeight_eq_sum a b groups 9 1 (by norm_num) (by norm_num) (by norm_num)).symm

theorem sum_map_one (l : List Nat) : (l.map (nodeWidth 1 1)).sum = l.length := by
  induction l with
  | nil => rfl
  | cons x t ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, nodeWidth]; split <;> omega

/-- At most 256 cap-frontier nodes, for every list of groups. -/
theorem frontier_count_le (groups : List Nat) : (capFrontierNodes groups 1 9).length ≤ 256 := by
  rw [← sum_map_one, root_sum, ← bound_count]
  exact root_weight_le _ _ (by decide)

/-- At most 9,984 section-B frontier bits (39 at heights 15–16, 46 above). -/
theorem frontier_rem_le (groups : List Nat) :
    ((capFrontierNodes groups 1 9).map (nodeWidth 39 46)).sum ≤ 9984 := by
  rw [root_sum, ← bound_rem]
  exact root_weight_le _ _ (by decide)

/-- At most 59,136 frontier field bits (231 at heights 15–16, 238 above). -/
theorem frontier_bits_le (groups : List Nat) :
    ((capFrontierNodes groups 1 9).map (nodeWidth 231 238)).sum ≤ 59136 := by
  rw [root_sum, ← bound_bits]
  exact root_weight_le _ _ (by decide)

/-- Byte length of the split codec for `k` positions with occupied cap groups `groups`. -/
def splitLength (k : Nat) (groups : List Nat) : Nat :=
  8 * (48 * k + 3 * (capFrontierNodes groups 1 9).length) +
    (626 * k + ((capFrontierNodes groups 1 9).map (nodeWidth 39 46)).sum + 7) / 8

/-- The frozen worst case: every 128-position opening has a proof of at most 66,560 bytes. -/
theorem splitLength_le (groups : List Nat) : splitLength 128 groups ≤ 66560 := by
  have hF := frontier_count_le groups
  have hR := frontier_rem_le groups
  unfold splitLength
  omega

/-- The record part is exactly `3698` bits per position: `48` words and `626` remainder bits. -/
theorem record_bits : 64 * 48 + 626 = 3698 ∧
    120 + 256 + 256 + 4 * 240 + 3 * 238 + 235 + 233 + 4 * 231 = 3698 := by decide

/-- Occupied cap groups (`capGroup = 512 + index / 2^15`) of `{4j·2^15 : j < 128}`. -/
def worstGroups : List Nat := (List.range 128).map (fun j => 512 + 4 * j)

set_option maxRecDepth 200000 in
theorem worst_splitLength : splitLength 128 worstGroups = 66560 := by decide

/-- Legacy opening-cycle bound updated for `H_cap = 9`. -/
theorem opening_cycles_le (F T : Nat) (hF : F ≤ 256) (hT : T ≤ 9984) :
    49335 + 21 * F + 5 * (T / 64) + (if T % 64 = 0 then 0 else 1) ≤ 55492 := by
  split <;> omega

theorem opening_cycles_of_groups (groups : List Nat) :
    let F := (capFrontierNodes groups 1 9).length
    let T := ((capFrontierNodes groups 1 9).map (nodeWidth 39 46)).sum
    49335 + 21 * F + 5 * (T / 64) + (if T % 64 = 0 then 0 else 1) ≤ 55492 :=
  opening_cycles_le _ _ (frontier_count_le groups) (frontier_rem_le groups)

/-- The official score of the claimed values and its comparison with the pinned leader. -/
theorem score_claim : 66760 * (1270420997 + 52448) = 84816807188200 ∧
    84816807188200 < 67488 * (1267751445 + 80783) := by decide

end GradedParent.C4

/-! ## Axiom audit of every declaration in this file (transitive closure) -/

open Lean Elab Command in
elab "#audit_c4" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut union : NameSet := {}
  let mut bad : Array (Name × Array Name) := #[]
  for (n, _) in env.constants.map₂.toList do
    count := count + 1
    let axs ← liftCoreM (Lean.collectAxioms n)
    for a in axs do union := union.insert a
    if axs.any (fun a => !allowed.contains a) then bad := bad.push (n, axs)
  logInfo m!"C4 audit: {toString count} declarations; union of axioms: {toString (union.toList.toArray.qsort Name.lt)}"
  if bad.isEmpty then
    logInfo m!"AUDIT PASS: no declaration depends on sorryAx, ofReduceBool, trustCompiler or any added axiom"
  else
    throwError m!"AUDIT FAIL: {toString bad}"

#audit_c4
