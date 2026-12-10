import CommitGolfCandidate.F64Boundary
import CommitGolfCandidate.C3PProofMatch
/-! # The leader's proof from a trapdoor that is right only where the records read it

The paired opener's trapdoor′ holds the honest internal nodes, and for each opened leaf its salt and its
mate's digest; the other leaf slots hold reply bytes. The proof reads nothing else. -/
namespace CommitGolfCandidate.F64.BReader
open TwoPermutationPrototype TwoPermutationPrototype.PackedOpening
open CommitGolf CommitGolfCandidate TwoPermutationPrototype.Sampling OracleComp
open Opening (groupsBefore lower_swap_bound lowerNode trapdoorHeap trapdoorSalt openingNodes
  cap_frontier_nodes_small cap_span_root cap_span_node cap_span_children)
set_option autoImplicit false

private theorem sorted_value_indices' (positions : Positions) :
    (positions.attach.sort (fun i j => i.val ≤ j.val)).map Subtype.val =
      positions.sort (· ≤ ·) := by
  have mapped := Finset.map_sort (r := fun i j : {i // i ∈ positions} => i.val ≤ j.val)
    (r' := fun i j : Index => i ≤ j) (f := Function.Embedding.subtype (· ∈ positions))
    (s := positions.attach) (by intro a _ b _; rfl)
  simpa only [Finset.attach_map_val, Function.Embedding.coe_subtype] using mapped

private theorem grouping_sorted' (positions : Positions) :
    groupsBefore positions positions.card =
      (positions.attach.sort (fun i j => i.val ≤ j.val)).map (capGroup ∘ Subtype.val) := by
  unfold groupsBefore
  have size : (positions.sort (· ≤ ·)).length = positions.card := by simp
  rw [← size, List.take_length, ← sorted_value_indices' positions, List.map_map]

private theorem grouping_empty' (positions : Positions) :
    (groupsBefore positions positions.card).isEmpty = true ↔ positions.card = 0 := by
  have size : (groupsBefore positions positions.card).length = positions.card := by
    simp [groupsBefore]
  rw [List.isEmpty_iff]
  simpa only [size] using (List.length_eq_zero_iff (l := groupsBefore positions positions.card)).symm

private theorem cap_frontier_positive' (groups : List Nat) (node height : Nat)
    (span : Opening.CapSpan node height) :
    ∀ n ∈ capFrontierNodes groups node height, 0 < n := by
  induction height generalizing node with
  | zero =>
    have positive := (cap_span_node node 0 span).1
    cases mark : capIsMarked groups node 0 <;> simp [capFrontierNodes, mark, positive]
  | succ height ih =>
    have positive := (cap_span_node node (height+1) span).1
    have ⟨left, right⟩ := cap_span_children node height span
    cases mark : capIsMarked groups node (height+1)
    · simp [capFrontierNodes, mark, positive]
    · intro n member
      simp only [capFrontierNodes, mark, ite_true, List.mem_append] at member
      exact member.elim (ih _ left n) (ih _ right n)

/-- Exactly the retained nodes and the canonical cells rebuilt for this query. -/
def readable (ps : Positions) (n : Nat) : Prop :=
  (0 < n ∧ n < 2^19) ∨ ∃ h j, selected ps h j ∧ n=LENGTH/2^h+j

theorem sibling_readable (ps : Positions) (index : Index) (member : index ∈ ps)
    (level : Nat) (lo : 1 ≤ level) (hi : level < 16) :
    readable ps (lowerNode index level ^^^ 1) := by
  have ix : index.val < 16777216 := index.isLt
  by_cases small : level ≤ 5
  · right
    refine ⟨level,(index.val/2^level) ^^^ 1,⟨lo,small,index,member,?_⟩,?_⟩
    · by_cases ev : index.val / 2^level % 2 = 0
      · rw [xor_one_even ev]
        interval_cases level <;> norm_num at * <;> omega
      · rw [xor_one_odd (by omega : index.val / 2^level % 2 = 1)]
        interval_cases level <;> norm_num at * <;> omega
    · unfold lowerNode
      change (16777216+index.val)/2^level ^^^ 1 = 16777216/2^level+((index.val/2^level) ^^^ 1)
      by_cases ev : index.val / 2^level % 2 = 0
      · have ev' : (16777216+index.val)/2^level % 2 = 0 := by interval_cases level <;> norm_num at * <;> omega
        rw [xor_one_even ev,xor_one_even ev']
        interval_cases level <;> norm_num at * <;> omega
      · have od' : (16777216+index.val)/2^level % 2 = 1 := by interval_cases level <;> norm_num at * <;> omega
        rw [xor_one_odd (by omega : index.val / 2^level % 2 = 1),xor_one_odd od']
        interval_cases level <;> norm_num at * <;> omega
  · left
    refine ⟨(sibling_internal index level lo hi).1,?_⟩
    unfold lowerNode
    change (16777216+index.val)/2^level ^^^ 1 < 524288
    have low : 6 ≤ level := by omega
    by_cases ev : (16777216+index.val)/2^level % 2 = 0
    · rw [xor_one_even ev]
      interval_cases level <;> norm_num at * <;> omega
    · rw [xor_one_odd (by omega : (16777216+index.val)/2^level % 2 = 1)]
      interval_cases level <;> norm_num at * <;> omega

theorem record_matches_on (s : Submission) (trapdoor : BitVec (8 * s.sizes.trapdoor))
    (heap : Nat → BitVec 256) (salts : CompleteSaltTape) (index : Index) (positions : Positions) (member : index ∈ positions)
    (internal : ∀ node, readable positions node → trapdoorHeap (s := s) trapdoor node = heap node)
    (mate : trapdoorHeap (s := s) trapdoor (LENGTH + (index.val ^^^ 1)) = heap (LENGTH + (index.val ^^^ 1)))
    (salt : trapdoorSalt (s := s) trapdoor index = salts index) :
    Hybrid.record (trapdoorHeap (s := s) trapdoor) index (trapdoorSalt (s := s) trapdoor index) =
      Hybrid.record heap index (salts index) := by
  unfold Hybrid.record
  rw [salt]
  congr 1
  apply List.flatMap_congr
  intro level live
  have inside := List.mem_range.mp live
  by_cases zero : level = 0
  · subst zero
    simp only [Nat.pow_zero, Nat.div_one]
    rw [leaf_mate_node index.val index.isLt, mate]
  · have both := sibling_internal index level (by omega) inside
    have same := internal _ (sibling_readable positions index member level (by omega) inside)
    simp only [lowerNode] at same
    rw [same]

/-- **The proof read from trapdoor′** equals the honest proof when trapdoor′ is right at every internal
node and, for each opened leaf, at its salt and its mate's leaf slot. -/
theorem proof_from_trapdoor_on (s : Submission) (trapdoor : BitVec (8 * s.sizes.trapdoor))
    (positions : Positions) (compress : Compression) (leaves : DigestTape) (salts : CompleteSaltTape)
    (internal : ∀ node, readable positions node →
      trapdoorHeap (s := s) trapdoor node = Hybrid.heap compress leaves node)
    (mates : ∀ i ∈ positions, trapdoorHeap (s := s) trapdoor (LENGTH + (i.val ^^^ 1)) =
      Hybrid.heap compress leaves (LENGTH + (i.val ^^^ 1)))
    (salt : ∀ i ∈ positions, trapdoorSalt (s := s) trapdoor i = salts i) :
    proofFromTrapdoor (s := s) trapdoor positions =
      (Hybrid.builder compress positions (fun i => salts i.val) leaves).2 := by
  let heap := Hybrid.heap compress leaves
  unfold proofFromTrapdoor Hybrid.builder
  dsimp only
  congr 1
  · rw [← sorted_value_indices' positions, List.flatMap_map]
    apply List.flatMap_congr
    intro index _
    exact record_matches_on s trapdoor heap salts index.val positions index.property internal (mates index.val index.property)
      (salt index.val index.property)
  · unfold frontierProof
    rw [← grouping_sorted' positions]
    by_cases empty : positions.card = 0
    · simp [openingNodes, empty, groupsBefore]
    · have someGroups : (groupsBefore positions positions.card).isEmpty = false := by
        cases h : (groupsBefore positions positions.card).isEmpty
        · rfl
        · exact False.elim (empty ((grouping_empty' positions).mp h))
      simp only [openingNodes, empty, someGroups, Bool.false_eq_true, ite_false]
      apply List.flatMap_congr
      intro node member
      have small := cap_frontier_nodes_small _ 1 8 cap_span_root node member
      have capacity : 512 < 2^19 := by decide
      rw [internal _ (Or.inl ⟨cap_frontier_positive' _ 1 8 cap_span_root node member,by omega⟩)]

end CommitGolfCandidate.F64.BReader
