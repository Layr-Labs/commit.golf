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

/-- Cap cursor cost: an emitted frontier node is the 4-cycle lookup plus the 33-cycle halfword
emission; a marked leaf is the lookup plus one branch; a marked internal node is the lookup, the
3-cycle descent and two 5-cycle advances (root test against `x23`, parity test, step). -/
def capSubtreeCycles (groups : List Nat) (node : Nat) : Nat → Nat
  | 0 => if capIsMarked groups node 0 then 5 else 37
  | height+1 =>
    if capIsMarked groups node (height+1) then
      17 + capSubtreeCycles groups (2*node) height + capSubtreeCycles groups (2*node+1) height
    else 37

def capWorst : Nat → Nat
  | 0 => 59
  | remaining + 1 => 17 + 2 * capWorst remaining

theorem cap_worst_floor (height : Nat) : 59 ≤ capWorst height := by
  induction height with
  | zero => decide
  | succ height ih => simp only [capWorst]; omega

theorem cap_subtree_sharp_bound (groups : List Nat) (node height : Nat) :
    capSubtreeCycles groups node (height+1) ≤ capWorst height := by
  induction height generalizing node with
  | zero =>
    rw [capSubtreeCycles, cap_marked_children]
    cases left : capIsMarked groups (2*node) 0 <;>
      cases right : capIsMarked groups (2*node+1) 0 <;>
      simp [capSubtreeCycles, capWorst, left, right]
  | succ height ih =>
    have left := ih (2*node)
    have right := ih (2*node+1)
    have floor := cap_worst_floor height
    rw [capSubtreeCycles, capWorst]
    split <;> omega

/-- A marked height-one subtree contains an occupied leaf, so its worst case is 59 cycles. -/
theorem cap_cycles_bound (groups : List Nat) : capSubtreeCycles groups 1 8 ≤ 9711 :=
  cap_subtree_sharp_bound groups 1 7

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

def cost32 (target : Nat) : Nat := if target % 8 = 0 then 12 else if target % 8 = 4 then 22 else 30
def cost30 (target : Nat) : Nat := if target % 8 = 0 then 14 else if target % 8 = 4 then 22 else 28

theorem cost32_le (target : Nat) : cost32 target ≤ 32 := by unfold cost32; split_ifs <;> omega
theorem cost30_le (target : Nat) : cost30 target ≤ 30 := by unfold cost30; split_ifs <;> omega

def recordCycles (ordinal : Nat) : Nat :=
  153+cost32 (leafDestination ordinal 0)+cost32 (leafDestination ordinal 1)+cost32 (leafDestination ordinal 2)+
    cost32 (quadDestination ordinal 0)+cost32 (quadDestination ordinal 1)+cost32 (quadDestination ordinal 2)+
    cost32 (quad2Destination ordinal 0)+cost32 (quad2Destination ordinal 1)+
    cost32 (quad2Destination ordinal 2)+
    cost32 (siblingDestination ordinal 0)+cost30 (siblingDestination ordinal 1)+cost30 (siblingDestination ordinal 2)+
    cost30 (siblingDestination ordinal 3)+cost30 (siblingDestination ordinal 4)+cost30 (siblingDestination ordinal 5)+
    cost30 (siblingDestination ordinal 6)+cost30 (siblingDestination ordinal 7)+cost30 (siblingDestination ordinal 8)+
    cost30 (siblingDestination ordinal 9)

def recordsCycles : Nat → Nat
  | 0 => 0
  | n+1 => recordsCycles n+recordCycles n

theorem record_cycles_le (ordinal : Nat) : recordCycles ordinal ≤ 743 := by
  unfold recordCycles
  have := cost32_le (leafDestination ordinal 0); have := cost32_le (leafDestination ordinal 1)
  have := cost32_le (leafDestination ordinal 2); have := cost32_le (quadDestination ordinal 0)
  have := cost32_le (quadDestination ordinal 1); have := cost32_le (quadDestination ordinal 2)
  have := cost32_le (quad2Destination ordinal 0); have := cost32_le (quad2Destination ordinal 1)
  have := cost32_le (quad2Destination ordinal 2)
  have := cost32_le (siblingDestination ordinal 0); have := cost30_le (siblingDestination ordinal 1)
  have := cost30_le (siblingDestination ordinal 2); have := cost30_le (siblingDestination ordinal 3)
  have := cost30_le (siblingDestination ordinal 4); have := cost30_le (siblingDestination ordinal 5)
  have := cost30_le (siblingDestination ordinal 6); have := cost30_le (siblingDestination ordinal 7)
  have := cost30_le (siblingDestination ordinal 8); have := cost30_le (siblingDestination ordinal 9)
  omega

theorem record_cycles_pos (ordinal : Nat) : 153 ≤ recordCycles ordinal := by
  unfold recordCycles; omega

theorem records_cycles_le (n : Nat) : recordsCycles n ≤ 743*n := by
  induction n with
  | zero => rfl
  | succ n ih => have := record_cycles_le n; simp only [recordsCycles]; omega

theorem records_cycles_pos (n : Nat) (positive : 0 < n) : 1 ≤ recordsCycles n := by
  cases n with
  | zero => omega
  | succ n => have := record_cycles_pos n; simp only [recordsCycles]; omega

set_option maxRecDepth 100000 in
theorem records_cycles_batch : recordsCycles 128 = 76160 := by decide

def scheduledCycles (positions : Positions) : Nat :=
  if positions.card = 0 then 7 else
    19 + (recordsCycles positions.card-1) + 1788 +
      (capSubtreeCycles (QOpening.groupsBefore positions positions.card) 1 8 + 2) + 4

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
    have counts := cap_cycles_bound (QOpening.groupsBefore positions positions.card)
    omega

theorem scheduled_scored_limits (positions : Positions) (count : positions.card = BATCH) :
    scheduledCycles positions ≤ 87683 ∧ proofLength positions ≤ 81408 := by
  have size : positions.card = 128 := count
  have rc : recordsCycles positions.card = 76160 := by rw [size]; exact records_cycles_batch
  have cap := cap_cycles_bound (QOpening.groupsBefore positions positions.card)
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
    ∃ positions : Positions, positions.card = BATCH ∧ scheduledCycles positions = 87683 ∧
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
  have cap : capSubtreeCycles groups 1 8 = 9711 := by decide
  have frontier : (capFrontierNodes groups 1 8).length = 128 := by decide
  have rc : recordsCycles 128 = 76160 := records_cycles_batch
  refine ⟨scattered128, count, ?_, ?_⟩
  · simp [scheduledCycles, count, exactGroups, cap, rc]
  · simp [proofLength, recordBytes, QOpening.openingNodes, count, exactGroups, frontier]

end TwoPermutationPrototype.QuadOpening
