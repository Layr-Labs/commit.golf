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

/-- Cap cursor cost: an emitted frontier node is the 4-cycle lookup, the 5-cycle source and path
setup, the direct 30-byte table path into `dest` (`cost30d dest`, alignment dependent) and the 1-cycle
advance; a marked leaf is the lookup plus one branch; a marked internal node is the lookup, the
3-cycle descent and two 4-cycle advances (parity test, step). Frontier nodes are emitted left to
right, so the right subtree starts after the left subtree's frontier. -/
def capSubtreeCycles (groups : List Nat) (node : Nat) : Nat → Nat → Nat
  | 0, dest => if capIsMarked groups node 0 then 5 else 10 + cost30d dest
  | height+1, dest =>
    if capIsMarked groups node (height+1) then
      13 + capSubtreeCycles groups (2*node) height dest +
        capSubtreeCycles groups (2*node+1) height
          (dest + 30*(capFrontierNodes groups (2*node) height).length)
    else 10 + cost30d dest

/-- The same walk with flat costs: `i` per marked internal node, `l` per marked leaf, `e` per
emitted node. -/
def capFlat (i l e : Nat) (groups : List Nat) (node : Nat) : Nat → Nat
  | 0 => if capIsMarked groups node 0 then l else e
  | height+1 =>
    if capIsMarked groups node (height+1) then
      i + capFlat i l e groups (2*node) height + capFlat i l e groups (2*node+1) height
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

theorem cap_flat_shift (i l e k : Nat) (groups : List Nat) (node height : Nat) :
    capFlat i l (e+k) groups node height = capFlat i l e groups node height +
      k*(capFrontierNodes groups node height).length := by
  induction height generalizing node with
  | zero =>
    cases m : capIsMarked groups node 0 <;> simp [capFlat, capFrontierNodes, m]
  | succ height ih =>
    cases m : capIsMarked groups node (height+1)
    · simp [capFlat, capFrontierNodes, m]
    · simp only [capFlat, capFrontierNodes, m, ite_true, List.length_append, ih]
      rw [Nat.mul_add]
      omega

theorem cap_flat_scale (c i l e : Nat) (groups : List Nat) (node height : Nat) :
    c * capFlat i l e groups node height = capFlat (c*i) (c*l) (c*e) groups node height := by
  induction height generalizing node with
  | zero =>
    cases m : capIsMarked groups node 0 <;> simp [capFlat, m]
  | succ height ih =>
    cases m : capIsMarked groups node (height+1)
    · simp [capFlat, m]
    · simp only [capFlat, m, ite_true, Nat.mul_add, ih]

theorem cap_split (groups : List Nat) (node height dest : Nat) :
    capSubtreeCycles groups node height dest = capFlat 13 5 10 groups node height +
      capEmitCycles dest (capFrontierNodes groups node height).length := by
  induction height generalizing node dest with
  | zero =>
    cases m : capIsMarked groups node 0 <;> simp [capSubtreeCycles, capFlat, capFrontierNodes, capEmitCycles, m]
  | succ height ih =>
    cases m : capIsMarked groups node (height+1)
    · simp [capSubtreeCycles, capFlat, capFrontierNodes, capEmitCycles, m]
    · simp only [capSubtreeCycles, capFlat, capFrontierNodes, m, ite_true, List.length_append,
        cap_emit_append, ih]
      omega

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

def capWorst (i l e : Nat) : Nat → Nat
  | 0 => i + l + e
  | remaining + 1 => i + 2 * capWorst i l e remaining

theorem cap_worst_floor (i l e height : Nat) : e ≤ capWorst i l e height := by
  induction height with
  | zero => simp only [capWorst]; omega
  | succ height ih => simp only [capWorst]; omega

theorem cap_flat_sharp_bound (i l e : Nat) (large : l ≤ e) (groups : List Nat) (node height : Nat) :
    capFlat i l e groups node (height+1) ≤ capWorst i l e height := by
  induction height generalizing node with
  | zero =>
    rw [capFlat, cap_marked_children]
    cases left : capIsMarked groups (2*node) 0 <;>
      cases right : capIsMarked groups (2*node+1) 0 <;>
      simp [capFlat, capWorst, left, right] <;> omega
  | succ height ih =>
    have left := ih (2*node)
    have right := ih (2*node+1)
    have floor := cap_worst_floor i l e height
    rw [capFlat, capWorst]
    split <;> omega

/-- Any start: every emission costs at most 21 path cycles. -/
theorem cap_cycles_bound (groups : List Nat) (dest : Nat) : capSubtreeCycles groups 1 8 dest ≤ 7923 := by
  rw [cap_split]
  have emit := cap_emit_le dest (capFrontierNodes groups 1 8).length
  have flat : capFlat 13 5 31 groups 1 8 ≤ capWorst 13 5 31 7 := cap_flat_sharp_bound 13 5 31 (by decide) groups 1 7
  have worst : capWorst 13 5 31 7 = 7923 := by decide
  rw [worst, show (31 : Nat) = 10+21 from rfl, cap_flat_shift] at flat
  omega

/-- An 8-aligned start: four consecutive emissions cost 12+18+18+21 = 69 path cycles. -/
theorem cap_cycles_aligned (groups : List Nat) (dest : Nat) (aligned : dest % 8 = 0) :
    capSubtreeCycles groups 1 8 dest ≤ 7443 := by
  rw [cap_split]
  have emit := cap_emit_aligned dest (capFrontierNodes groups 1 8).length aligned
  have flat : capFlat 52 20 109 groups 1 8 ≤ capWorst 52 20 109 7 :=
    cap_flat_sharp_bound 52 20 109 (by decide) groups 1 7
  have worst : capWorst 52 20 109 7 = 29772 := by decide
  have scaled := cap_flat_scale 4 13 5 10 groups 1 8
  rw [worst, show (109 : Nat) = 40+69 from rfl, cap_flat_shift] at flat
  simp only [show 4*13 = 52 from rfl, show 4*5 = 20 from rfl, show 4*10 = 40 from rfl] at scaled
  omega

/-- The last chain in the layout (records `≡ 3 (mod 4)`) jumps back to the first. -/
def wrapCycles (ordinal : Nat) : Nat := if ordinal % 4 = 3 then 1 else 0

/-- The batch's last record pays one stub jump to the cap preparation instead of its wrap jump. -/
def finalCycles (size : Nat) : Nat := if size % 4 = 0 then 0 else 1

def recordCycles (ordinal : Nat) : Nat :=
  61+wrapCycles ordinal+cost16 (recordBase ordinal)+cost32 (leafDestination ordinal 0)+cost32 (leafDestination ordinal 1)+cost32 (leafDestination ordinal 2)+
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

theorem record_cycles_le (ordinal : Nat) : recordCycles ordinal ≤ 670 := by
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

theorem record_cycles_pos (ordinal : Nat) : 61 ≤ recordCycles ordinal := by
  unfold recordCycles; omega

theorem records_cycles_le (n : Nat) : recordsCycles n ≤ 670*n := by
  induction n with
  | zero => rfl
  | succ n ih => have := record_cycles_le n; simp only [recordsCycles]; omega

theorem records_cycles_pos (n : Nat) (positive : 0 < n) : 1 ≤ recordsCycles n := by
  cases n with
  | zero => omega
  | succ n => have := record_cycles_pos n; simp only [recordsCycles]; omega

set_option maxRecDepth 100000 in
theorem records_cycles_batch : recordsCycles 128 = 51744 := by decide

def scheduledCycles (positions : Positions) : Nat :=
  if positions.card = 0 then 7 else
    25 + (recordsCycles positions.card+finalCycles positions.card) + 1180 +
      (capSubtreeCycles (QOpening.groupsBefore positions positions.card) 1 8 (recordBase positions.card) + 2) + 8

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
    scheduledCycles positions ≤ 60402 ∧ proofLength positions ≤ 81408 := by
  have size : positions.card = 128 := count
  have rc : recordsCycles positions.card = 51744 := by rw [size]; exact records_cycles_batch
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
    ∃ positions : Positions, positions.card = BATCH ∧ scheduledCycles positions = 60402 ∧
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
  have cap : capSubtreeCycles groups 1 8 (recordBase 128) = 7443 := by decide
  have frontier : (capFrontierNodes groups 1 8).length = 128 := by decide
  have rc : recordsCycles 128 = 51744 := records_cycles_batch
  have fc : finalCycles 128 = 0 := rfl
  refine ⟨scattered128, count, ?_, ?_⟩
  · simp [scheduledCycles, count, exactGroups, cap, rc, fc]
  · simp [proofLength, recordBytes, QOpening.openingNodes, count, exactGroups, frontier]

end TwoPermutationPrototype.QuadOpening
