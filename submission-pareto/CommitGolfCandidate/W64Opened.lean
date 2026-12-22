import CommitGolfCandidate.W64Replay
import CommitGolfCandidate.Layout2V2Facts

namespace CommitGolfCandidate.W64
open CommitGolf CommitGolfCandidate TwoPermutationPrototype TwoPermutationPrototype.GroupedOpening
open TwoPermutationPrototype.Sampling OracleComp
open Opening (openingNodes trapdoorHeap groupsBefore cap_span_root cap_span_node cap_span_children cap_frontier_nodes_small)
open Sampling.Quartet (upperHeap leafAt builder)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def Visible (p : Positions) (n : Nat) := n<131072 ∨ ∃ i∈p, Replay.Kept (Replay.groupOf i) (Replay.pathOf i) n

private theorem frontier_positive (groups : List Nat) (node height : Nat)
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

/-- `n ^^^ j` for `j < 2^k` only changes the low `k` bits. -/
private theorem xor_split (n j k : Nat) (small : j < 2^k) :
    n ^^^ j = 2^k*(n/2^k) + (n % 2^k ^^^ j) := by
  have g : (n ^^^ j)/2^k = n/2^k := by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
    have zero : j >>> k = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt small
    simp [zero]
  have p : (n ^^^ j)%2^k = n%2^k ^^^ j := by
    rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt small]
  have split := Nat.div_add_mod (n ^^^ j) (2^k)
  rw [g, p] at split
  omega

private theorem sibling_range (u : Nat) (pos : 2 ≤ u) : 0 < u ^^^ 1 ∧ u ^^^ 1 ≤ u+1 := by
  have split := xor_split u 1 1 (by decide)
  have low : u % 2^1 ^^^ 1 < 2^1 := Nat.xor_lt_two_pow (by rw [Nat.pow_one]; omega) (by decide)
  simp only [Nat.pow_one] at split low
  rw [split]
  omega

theorem proof_from_selected (s : Submission) (t : BitVec (8*s.sizes.trapdoor)) (positions : Positions)
    (lookup : Nat → BitVec 1024 → BitVec 256) (compress : Compression) (leaves : DigestTape) (salts : CompleteSaltTape)
    (heap : ∀ n, 0 < n → n < 4194304 → Visible positions n → trapdoorHeap (s:=s) t n = upperHeap lookup compress leaves n)
    (sibling : ∀ i ∈ positions, trapdoorQuad (s:=s) t i = upperHeap lookup compress leaves (4194304 + i.val/4))
    (leaf : ∀ i ∈ positions, ∀ j < 4, trapdoorLeaf (s:=s) t (4*(i.val/4)+j) = leafAt leaves (4*(i.val/4)+j))
    (salt : ∀ i ∈ positions, trapdoorSalt (s:=s) t i = salts i) :
    proofFromTrapdoor (s:=s) t positions = (builder lookup compress positions (fun i => salts i.val) leaves).2 := by
  have flip : ∀ g : Nat, (4194304 + g) ^^^ 1 = 4194304 + (g ^^^ 1) := by
    intro g
    have outer := xor_split (4194304+g) 1 1 (by decide)
    have inner := xor_split g 1 1 (by decide)
    have parity : (4194304+g) % 2^1 = g % 2^1 := by omega
    rw [parity] at outer
    rw [outer, inner]
    omega
  apply proof_from_trapdoor_matches s t positions lookup compress leaves salts _ _ _ _ salt
  · intro i member l level nonzero
    have hi : i.val < 16777216 := i.isLt
    have zero : l ≠ 0 := by omega
    · rw [Sampling.Quartet.flip_start_shift _ _ (by omega), upper_node_heap_index]
      have p1 : 2^l ≤ 8192 := (Nat.pow_le_pow_right (by decide) (show l ≤ 13 by omega)).trans (by decide)
      have p0 : 2 ≤ 2^l := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have range : 2 ≤ (4194304+i.val/4)/2^l ∧ (4194304+i.val/4)/2^l < 4194304 := by
        constructor
        · rw [Nat.le_div_iff_mul_le (by positivity)]; omega
        · rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
      have side := sibling_range _ range.1
      exact heap _ side.1 (Nat.xor_lt_two_pow (n := 22) (by simpa using range.2) (by decide)) (by
        rw [←upper_node_heap_index i l]
        by_cases low : l ≤ 5
        · exact Or.inr ⟨i,member,Replay.lower_sibling i l (by omega) low⟩
        · exact Or.inl (Replay.upper_sibling i l (by omega) (by omega)).2)
  · intro i member
    rw [Nat.pow_zero, Nat.div_one, flip, Sampling.Quartet.xor_one_xor_one]
    exact sibling i member
  · intro n member
    have nonempty : positions.card ≠ 0 := by
      intro empty
      simp [openingNodes, empty] at member
    have inside : n ∈ capFrontierNodes (groupsBefore positions positions.card) 1 8 := by
      simpa only [openingNodes, nonempty, ite_false] using member
    have bound := cap_frontier_nodes_small _ 1 8 cap_span_root n inside
    exact heap n (frontier_positive _ 1 8 cap_span_root n inside) (by omega) (Or.inl (by omega))
  · intro i member j pos small
    have slot := xor_split i.val j 2 (by simpa using small)
    have low : i.val % 2^2 ^^^ j < 4 := Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by simpa using small)
    have four : (2:Nat)^2 = 4 := by decide
    rw [four] at slot low
    rw [slot]
    exact leaf i member _ low


open GroupedOpening.Layout2V2
open TwoPermutationPrototype.RV64
theorem opened_selected (o : Oracle) (td : BitVec (8*actual.sizes.trapdoor)) (p : Positions)
    (leaves : DigestTape)
    (heap : ∀ n, 0<n → n<4194304 → Visible p n → Opening.trapdoorHeap (s:=actual) td n =
      Quartet.upperHeap (Quartet.quartetLookup (BiPermutation.equiv Block o.permutation)) o.compression leaves n)
    (replies : ∀ g<4194304, groupReply td g=o.permutation (quartetEncode (Quartet.quartetPayload leaves g))) :
    proofFromTrapdoor (s:=actual) (refTd o td p) p =
      (Quartet.builder (Quartet.quartetLookup (BiPermutation.equiv Block o.permutation)) o.compression p
        (fun i => Permutation.LinkedSalt.salts (Permutation.LinkedSalt.schedule Permutation.LinkedSalt.period)
          o.permutation (keyOf td) i.val) leaves).2 := by
  apply proof_from_selected actual (refTd o td p) p _ o.compression leaves
    (fun i => linkedSalts o (keyOf td) i)
  · intro n pos hn vis
    rw [ref_heap o td p n hn]; exact heap n pos hn vis
  · intro i member
    have ix := i.isLt; change _<16777216 at ix
    have hx := xor_one_lt (i.val/4) 22 (by omega) (by decide)
    rw [ref_quad o td p i]
    unfold trapdoorQuad
    rw [quad_address_node,node_slice td _ hx,
      Quartet.upper_heap_leaf _ _ _ _ (by omega : i.val/4<4194304),replies _ hx]
    rfl
  · intro i member j hj
    have ix := i.isLt; change _<16777216 at ix
    have block := ref_rebuilt o td p i member
    unfold trapdoorLeaf
    rw [show 8*(32*LENGTH+512+1024*((4*(i.val/4)+j)/4)+72+32*((4*(i.val/4)+j)%4))=
        8*(32*LENGTH+512+1024*(i.val/4))+(576+256*j) by unfold LENGTH LOG_LENGTH; omega,
      ← nested_slice (width := 1600) _ (show 576+256*j+256≤1600 by omega), block, replies _ (by omega)]
    simp only [Equiv.symm_apply_apply]
    exact payload_leaf leaves (i.val/4) j hj
  · intro i member
    exact ref_salt_slice o td p i member


end CommitGolfCandidate.W64
