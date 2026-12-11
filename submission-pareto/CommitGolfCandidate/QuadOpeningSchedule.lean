import CommitGolfCandidate.QOpeningResources
import CommitGolfCandidate.QOpeningGeometry
import CommitGolfCandidate.TwoPermutationQuad3Spec

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf TwoPermutationPrototype.Sampling

/-- Quad3 lower path: level 0 is the level-3 node `(LENGTH + index) / 64`, level `l` is
`(LENGTH + index) / 2^(l+6)`. -/
def lowerNode (index : Index) (level : Nat) : Nat := QOpening.lowerNode index (level+6)

theorem lower_node_next (index : Index) (level : Nat) :
    lowerNode index (level+1) = lowerNode index level / 2 := QOpening.lower_node_next index (level+6)

theorem lower_node_bound (index : Index) (level : Nat) : lowerNode index level < 2 * LENGTH :=
  QOpening.lower_node_bound index (level+6)

theorem lower_swap_bound (index : Index) (level : Nat) : lowerNode index level ^^^ 1 < 2 * LENGTH :=
  QOpening.lower_swap_bound index (level+6)

theorem lower_cap_range (index : Index) : 256 ≤ lowerNode index 10 ∧ lowerNode index 10 < 512 :=
  QOpening.lower_cap_range index

def recordBytes : Nat := 606
def capacity : Nat := recordBytes * LENGTH + 30*256

theorem capacity_value : capacity = QUAD3_PROOF_CAPACITY := rfl

def proofLength (positions : Positions) : Nat :=
  recordBytes*positions.card + 30*(QOpening.openingNodes positions).length

def siblingWidth (level : Nat) : Nat := if level = 0 then 32 else 30

def siblingOffset (level : Nat) : Nat :=
  if level = 0 then 304 else 336+30*(level-1)

def recordBase (ordinal : Nat) : Nat := QOpening.proofBase+recordBytes*ordinal

def siblingDestination (ordinal level : Nat) : Nat := recordBase ordinal+siblingOffset level

/-- Record offset of the `j`-th neighbour leaf digest (rotation order, `j < 3`). -/
def leafOffset (j : Nat) : Nat := 16+32*j

def leafDestination (ordinal j : Nat) : Nat := recordBase ordinal+leafOffset j

theorem even_leaf_destination (ordinal j : Nat) : leafDestination ordinal j % 2 = 0 := by
  have base : QOpening.proofBase % 2 = 0 := by decide
  unfold leafDestination recordBase recordBytes leafOffset
  omega

/-- Record offset of the `j`-th neighbour quad node (rotation order, `j < 3`). -/
def quadOffset (j : Nat) : Nat := 112+32*j

def quadDestination (ordinal j : Nat) : Nat := recordBase ordinal+quadOffset j

theorem even_quad_destination (ordinal j : Nat) : quadDestination ordinal j % 2 = 0 := by
  have base : QOpening.proofBase % 2 = 0 := by decide
  unfold quadDestination recordBase recordBytes quadOffset
  omega

/-- Record offset of the `j`-th neighbour level-2 node (rotation order, `j < 3`). -/
def quad2Offset (j : Nat) : Nat := 208+32*j

def quad2Destination (ordinal j : Nat) : Nat := recordBase ordinal+quad2Offset j

theorem even_quad2_destination (ordinal j : Nat) : quad2Destination ordinal j % 2 = 0 := by
  have base : QOpening.proofBase % 2 = 0 := by decide
  unfold quad2Destination recordBase recordBytes quad2Offset
  omega

theorem sibling_offset_next (level : Nat) :
    siblingOffset (level+1) = siblingOffset level+siblingWidth level := by
  cases level <;> simp [siblingOffset, siblingWidth, Nat.mul_succ] <;> omega

theorem record_end (ordinal : Nat) :
    siblingDestination ordinal 10 = recordBase (ordinal+1) := by
  simp [siblingDestination, recordBase, recordBytes, siblingOffset]
  omega

theorem even_sibling_destination (ordinal level : Nat) :
    siblingDestination ordinal level % 2 = 0 := by
  have base : QOpening.proofBase % 2 = 0 := by decide
  unfold siblingDestination recordBase recordBytes siblingOffset
  split <;> omega

/-! ### Record cycles

A record's copy sites cost `cost32` (32-byte fields) or `cost30` (30-byte siblings) cycles, by the
alignment of their destination; everything else in a record is 153 cycles (743 with halfword copies). -/

def cost32 (target : Nat) : Nat :=
  if target % 8 = 0 then 10 else if target % 8 = 4 then 18 else if target % 8 = 2 then 23 else 20
def cost30 (target : Nat) : Nat := if target % 8 = 0 then 14 else if target % 8 = 4 then 22 else 28
def cost16 (target : Nat) : Nat :=
  if target % 8 = 0 then 6 else if target % 8 = 4 then 10 else if target % 8 = 2 then 13 else 12
def cost30d (target : Nat) : Nat :=
  if target % 8 = 0 then 12 else if target % 8 = 4 then 18 else if target % 8 = 2 then 21 else 18

theorem cost32_le (target : Nat) : cost32 target ≤ 32 := by unfold cost32; split_ifs <;> omega
theorem cost30_le (target : Nat) : cost30 target ≤ 30 := by unfold cost30; split_ifs <;> omega
theorem cost16_le (target : Nat) : cost16 target ≤ 16 := by unfold cost16; split_ifs <;> omega
theorem cost30d_le (target : Nat) : cost30d target ≤ 30 := by unfold cost30d; split_ifs <;> omega

/-- Cap cursor cost from the lookup copy entered at `node` (height `≥ 1`) until the node is
finished (cursor on the node, at the climb loop if it is odd and at the right step if it is even):
- an unmarked node is the 2-cycle lookup, the 3-cycle source and table jump and its 30-byte
  emission block (`cost30d dest`, which includes the 3-cycle block tail and the return less one);
- a marked node of height one costs its lookup (4 cycles) and the leaf-pair test: 5 cycles if
  both leaves are marked, otherwise 9 more and the emission of the one unmarked leaf;
- a marked higher node is the 4-cycle lookup, its left subtree, the 1-cycle right step, its right
  subtree and the climb from the right child (3 cycles to an odd parent, 4 to an even one). -/
def capSubtreeCycles (groups : List Nat) (node : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | 1, dest =>
    if capIsMarked groups node 1 then
      (if capIsMarked groups (2*node) 0 && capIsMarked groups (2*node+1) 0 then 9 else 13 + cost30d dest)
    else 6 + cost30d dest
  | height+2, dest =>
    if capIsMarked groups node (height+2) then
      5 + (if node % 2 = 1 then 3 else 4) + capSubtreeCycles groups (2*node) (height+1) dest +
        capSubtreeCycles groups (2*node+1) (height+1)
          (dest + 30*(capFrontierNodes groups (2*node) (height+1)).length)
    else 6 + cost30d dest

/-- The same walk with flat costs: `io`/`ie` per marked odd/even node above height one, `p2` per
marked height-one node with both leaves marked, `p1` with one leaf emitted, `e` per emitted node. -/
def capFlat (io ie p2 p1 e : Nat) (groups : List Nat) (node : Nat) : Nat → Nat
  | 0 => 0
  | 1 =>
    if capIsMarked groups node 1 then
      (if capIsMarked groups (2*node) 0 && capIsMarked groups (2*node+1) 0 then p2 else p1)
    else e
  | height+2 =>
    if capIsMarked groups node (height+2) then
      (if node % 2 = 1 then io else ie) + capFlat io ie p2 p1 e groups (2*node) (height+1) +
        capFlat io ie p2 p1 e groups (2*node+1) (height+1)
    else e

/-- Path cycles of `count` consecutive 30-byte emissions starting at `dest`. -/
def capEmitCycles (dest : Nat) : Nat → Nat
  | 0 => 0
  | count+1 => cost30d dest + capEmitCycles (dest+30) count

theorem cap_emit_append (dest a b : Nat) :
    capEmitCycles dest (a+b) = capEmitCycles dest a + capEmitCycles (dest+30*a) b := by
  induction a generalizing dest with
  | zero => simp [capEmitCycles]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega, capEmitCycles, capEmitCycles, ih (dest+30)]
    rw [show dest+30+30*a = dest+30*(a+1) by omega]
    omega

/-- A marked height-one node's frontier: the unmarked one of its two leaves, if any. -/
theorem frontier_succ (groups : List Nat) (node height : Nat) :
    capFrontierNodes groups node (height+1) =
      if capIsMarked groups node (height+1) then
        capFrontierNodes groups (2*node) height ++ capFrontierNodes groups (2*node+1) height
      else [node] := rfl

theorem pair_frontier (groups : List Nat) (node : Nat) (marked : capIsMarked groups node 1 = true) :
    (capFrontierNodes groups node 1).length =
      if capIsMarked groups (2*node) 0 && capIsMarked groups (2*node+1) 0 then 0 else 1 := by
  have m := marked
  rw [cap_marked_children] at m
  rw [frontier_succ, if_pos marked, List.length_append]
  cases l : capIsMarked groups (2*node) 0 <;> cases r : capIsMarked groups (2*node+1) 0 <;>
    simp [capFrontierNodes, l, r] at m ⊢

theorem cap_flat_shift (io ie p2 p1 e k : Nat) (groups : List Nat) (node height : Nat) :
    capFlat io ie p2 (p1+k) (e+k) groups node (height+1) = capFlat io ie p2 p1 e groups node (height+1) +
      k*(capFrontierNodes groups node (height+1)).length := by
  induction height generalizing node with
  | zero =>
    cases m : capIsMarked groups node 1
    · simp [capFlat, capFrontierNodes, m]
    · have p := pair_frontier groups node m
      simp only [capFlat, m, ite_true] at p ⊢
      rw [p]
      split <;> simp
  | succ height ih =>
    cases m : capIsMarked groups node (height+2)
    · simp [capFlat, capFrontierNodes, m]
    · rw [frontier_succ, if_pos m, List.length_append]
      simp only [capFlat, m, ite_true, ih]
      rw [Nat.mul_add]
      omega

theorem cap_flat_scale (c io ie p2 p1 e : Nat) (groups : List Nat) (node height : Nat) :
    c * capFlat io ie p2 p1 e groups node height =
      capFlat (c*io) (c*ie) (c*p2) (c*p1) (c*e) groups node height := by
  induction height using Nat.strong_induction_on generalizing node with
  | _ height ih =>
    match height with
    | 0 => simp [capFlat]
    | 1 =>
      cases m : capIsMarked groups node 1 <;> simp only [capFlat, m] <;> split <;> simp
    | height+2 =>
      cases m : capIsMarked groups node (height+2)
      · simp [capFlat, m]
      · simp only [capFlat, m, ite_true, Nat.mul_add, ih (height+1) (by omega)]
        split <;> rfl

theorem cap_split (groups : List Nat) (node height dest : Nat) :
    capSubtreeCycles groups node (height+1) dest = capFlat 8 9 9 13 6 groups node (height+1) +
      capEmitCycles dest (capFrontierNodes groups node (height+1)).length := by
  induction height generalizing node dest with
  | zero =>
    cases m : capIsMarked groups node 1
    · simp [capSubtreeCycles, capFlat, capFrontierNodes, capEmitCycles, m]
    · have p := pair_frontier groups node m
      simp only [capSubtreeCycles, capFlat, m, ite_true]
      rw [p]
      split <;> simp [capEmitCycles] <;> omega
  | succ height ih =>
    cases m : capIsMarked groups node (height+2)
    · simp [capSubtreeCycles, capFlat, capFrontierNodes, capEmitCycles, m]
    · rw [frontier_succ, if_pos m, List.length_append, cap_emit_append]
      simp only [capSubtreeCycles, capFlat, m, ite_true, ih]
      split <;> omega

theorem cost30d_le21 (target : Nat) : cost30d target ≤ 21 := by unfold cost30d; split_ifs <;> omega

theorem cap_emit_le (dest count : Nat) : capEmitCycles dest count ≤ 21*count := by
  induction count generalizing dest with
  | zero => simp [capEmitCycles]
  | succ count ih =>
    have := cost30d_le21 dest
    have := ih (dest+30)
    simp only [capEmitCycles]
    omega

theorem cap_emit_four (dest count : Nat) (even : dest % 2 = 0) :
    capEmitCycles dest (count+4) = 69 + capEmitCycles (dest+120) count := by
  simp only [capEmitCycles]
  rw [show dest+30+30+30+30 = dest+120 by omega]
  suffices four : cost30d dest + cost30d (dest+30) + cost30d (dest+30+30) + cost30d (dest+30+30+30) = 69 by omega
  have cls : dest % 8 = 0 ∨ dest % 8 = 2 ∨ dest % 8 = 4 ∨ dest % 8 = 6 := by omega
  rcases cls with h | h | h | h
  · simp only [cost30d, show (dest) % 8 = 0 by omega, show (dest+30) % 8 = 6 by omega, show (dest+30+30) % 8 = 4 by omega, show (dest+30+30+30) % 8 = 2 by omega]
    decide
  · simp only [cost30d, show (dest) % 8 = 2 by omega, show (dest+30) % 8 = 0 by omega, show (dest+30+30) % 8 = 6 by omega, show (dest+30+30+30) % 8 = 4 by omega]
    decide
  · simp only [cost30d, show (dest) % 8 = 4 by omega, show (dest+30) % 8 = 2 by omega, show (dest+30+30) % 8 = 0 by omega, show (dest+30+30+30) % 8 = 6 by omega]
    decide
  · simp only [cost30d, show (dest) % 8 = 6 by omega, show (dest+30) % 8 = 4 by omega, show (dest+30+30) % 8 = 2 by omega, show (dest+30+30+30) % 8 = 0 by omega]
    decide

theorem cap_emit_aligned (dest count : Nat) (aligned : dest % 8 = 0) :
    4*capEmitCycles dest count ≤ 69*count := by
  induction count using Nat.strong_induction_on generalizing dest with
  | _ count ih =>
    by_cases small : count < 4
    · have cases : count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;>
        simp only [capEmitCycles, cost30d] <;> (try split_ifs) <;> omega
    · obtain ⟨rest, rfl⟩ : ∃ rest, count = rest+4 := ⟨count-4, by omega⟩
      rw [cap_emit_four dest rest (by omega)]
      have := ih rest (by omega) (dest+120) (by omega)
      omega

/-- Worst case of `capFlat` for a node of height `height+1`, by the node's parity. -/
def capWorst (io ie l : Nat) : Nat → Bool → Nat
  | 0, _ => l
  | height+1, odd => (if odd then io else ie) + capWorst io ie l height false + capWorst io ie l height true

theorem cap_worst_floor (io ie l height : Nat) (odd : Bool) : l ≤ capWorst io ie l height odd := by
  induction height generalizing odd with
  | zero => simp only [capWorst]; omega
  | succ height ih => have := ih false; simp only [capWorst]; omega

theorem cap_flat_sharp_bound (io ie p2 p1 e l : Nat) (a : p2 ≤ l) (b : p1 ≤ l) (c : e ≤ l)
    (groups : List Nat) (node height : Nat) :
    capFlat io ie p2 p1 e groups node (height+1) ≤ capWorst io ie l height (node % 2 = 1) := by
  induction height generalizing node with
  | zero =>
    simp only [capFlat, capWorst]
    split
    · split <;> omega
    · omega
  | succ height ih =>
    have left := ih (2*node)
    have right := ih (2*node+1)
    have e1 : decide ((2*node) % 2 = 1) = false := by simp
    have e2 : decide ((2*node+1) % 2 = 1) = true := by simp
    rw [e1] at left
    rw [e2] at right
    have floor := cap_worst_floor io ie l (height+1) (decide (node % 2 = 1))
    simp only [capFlat]
    split
    · simp only [capWorst]
      by_cases odd : node % 2 = 1 <;> simp [odd] <;> omega
    · omega

/-- Any start: every emission costs at most 21 path cycles. -/
theorem cap_cycles_bound (groups : List Nat) (dest : Nat) : capSubtreeCycles groups 1 8 dest ≤ 5431 := by
  change capSubtreeCycles groups 1 (7+1) dest ≤ _
  rw [cap_split]
  have emit := cap_emit_le dest (capFrontierNodes groups 1 (7+1)).length
  have flat := cap_flat_sharp_bound 8 9 9 34 27 34 (by decide) (by decide) (by decide) groups 1 7
  have worst : capWorst 8 9 34 7 (1 % 2 = 1) = 5431 := by decide
  rw [worst, show (34 : Nat) = 13+21 from rfl, show (27 : Nat) = 6+21 from rfl, cap_flat_shift] at flat
  omega

/-- An 8-aligned start: four consecutive emissions cost 12+18+18+21 = 69 path cycles. -/
theorem cap_cycles_aligned (groups : List Nat) (dest : Nat) (aligned : dest % 8 = 0) :
    capSubtreeCycles groups 1 8 dest ≤ 4951 := by
  change capSubtreeCycles groups 1 (7+1) dest ≤ _
  rw [cap_split]
  have emit := cap_emit_aligned dest (capFrontierNodes groups 1 (7+1)).length aligned
  have flat := cap_flat_sharp_bound 32 36 36 121 93 121 (by decide) (by decide) (by decide) groups 1 7
  have worst : capWorst 32 36 121 7 (1 % 2 = 1) = 19804 := by decide
  have scaled := cap_flat_scale 4 8 9 9 13 6 groups 1 (7+1)
  rw [worst, show (121 : Nat) = 52+69 from rfl, show (93 : Nat) = 24+69 from rfl, cap_flat_shift] at flat
  simp only [show 4*8 = 32 from rfl, show 4*9 = 36 from rfl, show 4*13 = 52 from rfl,
    show 4*6 = 24 from rfl] at scaled
  omega

/-- The last chain in the layout (records `≡ 3 (mod 4)`) jumps back to the first. -/
def wrapCycles (ordinal : Nat) : Nat := if ordinal % 4 = 3 then 1 else 0

/-- The batch's last record pays one stub jump to the cap preparation instead of its wrap jump. -/
def finalCycles (size : Nat) : Nat := if size % 4 = 0 then 0 else 1

def recordCycles (ordinal : Nat) : Nat :=
  59+wrapCycles ordinal+cost16 (recordBase ordinal)+cost32 (leafDestination ordinal 0)+cost32 (leafDestination ordinal 1)+cost32 (leafDestination ordinal 2)+
    cost32 (quadDestination ordinal 0)+cost32 (quadDestination ordinal 1)+cost32 (quadDestination ordinal 2)+
    cost32 (quad2Destination ordinal 0)+cost32 (quad2Destination ordinal 1)+
    cost32 (quad2Destination ordinal 2)+
    cost32 (siblingDestination ordinal 0)+cost30d (siblingDestination ordinal 1)+cost30d (siblingDestination ordinal 2)+
    cost30d (siblingDestination ordinal 3)+cost30d (siblingDestination ordinal 4)+cost30d (siblingDestination ordinal 5)+
    cost30d (siblingDestination ordinal 6)+cost30d (siblingDestination ordinal 7)+cost30d (siblingDestination ordinal 8)+
    cost30d (siblingDestination ordinal 9)

def recordsCycles : Nat → Nat
  | 0 => 0
  | n+1 => recordsCycles n+recordCycles n

theorem record_cycles_le (ordinal : Nat) : recordCycles ordinal ≤ 668 := by
  unfold recordCycles
  have : wrapCycles ordinal ≤ 1 := by unfold wrapCycles; split <;> omega
  have := cost16_le (recordBase ordinal)
  have := cost32_le (leafDestination ordinal 0); have := cost32_le (leafDestination ordinal 1)
  have := cost32_le (leafDestination ordinal 2); have := cost32_le (quadDestination ordinal 0)
  have := cost32_le (quadDestination ordinal 1); have := cost32_le (quadDestination ordinal 2)
  have := cost32_le (quad2Destination ordinal 0); have := cost32_le (quad2Destination ordinal 1)
  have := cost32_le (quad2Destination ordinal 2)
  have := cost32_le (siblingDestination ordinal 0); have := cost30d_le (siblingDestination ordinal 1)
  have := cost30d_le (siblingDestination ordinal 2); have := cost30d_le (siblingDestination ordinal 3)
  have := cost30d_le (siblingDestination ordinal 4); have := cost30d_le (siblingDestination ordinal 5)
  have := cost30d_le (siblingDestination ordinal 6); have := cost30d_le (siblingDestination ordinal 7)
  have := cost30d_le (siblingDestination ordinal 8); have := cost30d_le (siblingDestination ordinal 9)
  omega

theorem record_cycles_pos (ordinal : Nat) : 59 ≤ recordCycles ordinal := by
  unfold recordCycles; omega

theorem records_cycles_le (n : Nat) : recordsCycles n ≤ 668*n := by
  induction n with
  | zero => rfl
  | succ n ih => have := record_cycles_le n; simp only [recordsCycles]; omega

theorem records_cycles_pos (n : Nat) (positive : 0 < n) : 1 ≤ recordsCycles n := by
  cases n with
  | zero => omega
  | succ n => have := record_cycles_pos n; simp only [recordsCycles]; omega

set_option maxRecDepth 100000 in
theorem records_cycles_batch : recordsCycles 128 = 51488 := by decide

def scheduledCycles (positions : Positions) : Nat :=
  if positions.card = 0 then 7 else
    25 + (recordsCycles positions.card+finalCycles positions.card) + 647 +
      capSubtreeCycles (QOpening.groupsBefore positions positions.card) 1 8 (recordBase positions.card) + 9

theorem proof_fits_every_cardinality (positions : Positions) :
    proofLength positions ≤ capacity := by
  have cardinal : positions.card ≤ LENGTH := by
    simpa [Index] using Finset.card_le_univ positions
  have nodes := QOpening.opening_nodes_bound positions
  unfold proofLength capacity recordBytes
  omega

theorem scheduled_fuel_fits (positions : Positions) : scheduledCycles positions ≤ 17179934720 := by
  have cardinal : positions.card ≤ 16777216 := by
    have bound : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
    exact bound
  unfold scheduledCycles
  split
  · decide
  · have rc := records_cycles_le positions.card
    have fc : finalCycles positions.card ≤ 1 := by unfold finalCycles; split <;> omega
    have counts := cap_cycles_bound (QOpening.groupsBefore positions positions.card) (recordBase positions.card)
    omega

theorem scheduled_scored_limits (positions : Positions) (count : positions.card = BATCH) :
    scheduledCycles positions ≤ 57120 ∧ proofLength positions ≤ 81408 := by
  have size : positions.card = 128 := count
  have rc : recordsCycles positions.card = 51488 := by rw [size]; exact records_cycles_batch
  have fc : finalCycles positions.card = 0 := by rw [size]; rfl
  have cap := cap_cycles_aligned (QOpening.groupsBefore positions positions.card) (recordBase positions.card)
    (by rw [size]; decide)
  have bytes := QOpening.opening_nodes_bound positions
  have positive : positions.card ≠ 0 := by omega
  rw [scheduledCycles, ite_eq_right positive]
  unfold proofLength recordBytes
  simp only [QOpening.openingNodes, ite_eq_right positive] at bytes ⊢
  omega

private def scatteredIndex : Fin 128 ↪ Index where
  toFun i := ⟨131072*i.val, by
    have bounded := i.isLt
    norm_num [LENGTH, LOG_LENGTH]
    omega⟩
  inj' := by
    intro a b same
    have values := congrArg Fin.val same
    apply Fin.ext
    change 131072*a.val = 131072*b.val at values
    omega

private def scattered128 : Positions := (Finset.univ : Finset (Fin 128)).map scatteredIndex

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- One request per even cap group attains both scored bounds. -/
theorem scheduled_scored_attainment :
    ∃ positions : Positions, positions.card = BATCH ∧ scheduledCycles positions = 57120 ∧
      proofLength positions = 81408 := by
  have count : scattered128.card = 128 := by decide
  let groups := ((List.finRange 128).map scatteredIndex).map capGroup
  have order : scattered128.sort (· ≤ ·) = (List.finRange 128).map scatteredIndex := by
    have transport := Finset.map_sort (r := fun a b : Fin 128 => a ≤ b)
      (r' := fun a b : Index => a ≤ b) (f := scatteredIndex) (s := Finset.univ)
      (by
        intro a _ b _
        change a.val ≤ b.val ↔ 131072*a.val ≤ 131072*b.val
        omega)
    simpa only [scattered128, Fin.sort_univ] using transport.symm
  have exactGroups : QOpening.groupsBefore scattered128 128 = groups := by
    unfold QOpening.groupsBefore groups
    rw [order, List.take_of_length_le (by simp)]
  have cap : capSubtreeCycles groups 1 8 (recordBase 128) = 4951 := by decide
  have frontier : (capFrontierNodes groups 1 8).length = 128 := by decide
  have rc : recordsCycles 128 = 51488 := records_cycles_batch
  have fc : finalCycles 128 = 0 := rfl
  refine ⟨scattered128, count, ?_, ?_⟩
  · simp [scheduledCycles, count, exactGroups, cap, rc, fc]
  · simp [proofLength, recordBytes, QOpening.openingNodes, count, exactGroups, frontier]

end TwoPermutationPrototype.QuadOpening
