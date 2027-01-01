import CommitGolfCandidate.GradedReference.C4ProofSize

/-! # P93 — the 6/5/5 permutation cap: frontier specification and worst-case proof length

Tree above height 17 (heap addresses as stored in the trapdoor):

* root (node 1) has the five children `U_k` = node `16 + k`;
* `U_k` has the children `T_j` = node `32 + j`, `5k ≤ j < 5k + 5`, `j < 22`;
* `T_j` has the height-17 children `128 + c`, `6j ≤ c < 6j + 6`, `c < 128`;
* below a height-17 node the tree is the binary tree of the parent (`capFrontierNodes … 2`).

`capFrontier655` lists, in depth-first pre-order, every node that is off the opened paths while its
parent is on them; this is the order in which the P93 opener writes and the P93 checker reads the
frontier fields. Field widths: 230 bits for nodes `≥ 256` (heights 15–16), 238 bits for the
height-17 nodes, 256 bits for `T_j` and `U_k` (four aligned words, no remainder bits).

Main results, for every list of occupied groups (no cardinality or range hypothesis):

* `frontier655_bits_le`: at most 58,880 frontier field bits;
* `frontier655_words_le` / `frontier655_rem_le`: at most 768 aligned frontier words and 9,728
  remainder bits;
* `splitLength93_le`: `splitLength93 128 groups ≤ 66688`;
* `worst_splitLength93`: the bound is attained by one position in every height-17 subtree.

Not proved here: that the images emit this encoding (machine refinement). -/

namespace GradedParent.P93
open CommitGolf GradedTwoPermutation.Sampling GradedParent.C4

set_option autoImplicit false

/-- Height-17 children (as offsets `c`, node `128 + c`) of `T_j`. -/
def tChildren (j : Nat) : List Nat := (List.range' (6 * j) 6).filter (fun c => c < 128)

/-- `T` children (as offsets `j`, node `32 + j`) of `U_k`. -/
def uChildren (k : Nat) : List Nat := (List.range' (5 * k) 5).filter (fun j => j < 22)

/-- The frontier below the height-17 node `128 + c` (the parent's binary frontier, two levels). -/
def subFrontier (groups : List Nat) (c : Nat) : List Nat := capFrontierNodes groups (128 + c) 2

def tMarked (groups : List Nat) (j : Nat) : Bool :=
  (tChildren j).any (fun c => capIsMarked groups (128 + c) 2)

def tFrontier (groups : List Nat) (j : Nat) : List Nat :=
  if tMarked groups j then (tChildren j).flatMap (subFrontier groups) else [32 + j]

def uMarked (groups : List Nat) (k : Nat) : Bool := (uChildren k).any (tMarked groups)

def uFrontier (groups : List Nat) (k : Nat) : List Nat :=
  if uMarked groups k then (uChildren k).flatMap (tFrontier groups) else [16 + k]

/-- **The P93 cap frontier**, depth-first pre-order. -/
def capFrontier655 (groups : List Nat) : List Nat := (List.range 5).flatMap (uFrontier groups)

/-- Weight of a stored node: `a` for heights 15–16, `b` for height 17, `c` for `T_j` and `U_k`. -/
def cw (a b c : Nat) (n : Nat) : Nat := if 256 ≤ n then a else if 128 ≤ n then b else c

theorem flatMap_sum_le (g : Nat → Nat) (f : Nat → List Nat) (B : Nat → Nat) :
    ∀ (l : List Nat), (∀ x ∈ l, ((f x).map g).sum ≤ B x) → ((l.flatMap f).map g).sum ≤ (l.map B).sum
  | [], _ => by simp
  | x :: t, h => by
    have h1 := h x (List.mem_cons_self ..)
    have h2 := flatMap_sum_le g f B t (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega

/-- A height-17 subtree contributes at most two height-15/16 fields, or its own field. -/
theorem sub_sum_le (a b c : Nat) (groups : List Nat) (n : Nat) (hlo : 128 ≤ n) :
    ((capFrontierNodes groups n 2).map (cw a b c)).sum ≤ max (2 * a) b := by
  have c2 := cap_marked_children groups n 1
  have cl := cap_marked_children groups (2 * n) 0
  have cr := cap_marked_children groups (2 * n + 1) 0
  have w1 : ∀ m, 256 ≤ m → cw a b c m = a := fun m hm => by simp [cw, hm]
  have wn : cw a b c n ≤ max (2 * a) b := by
    unfold cw; split_ifs
    · exact le_max_of_le_left (by omega)
    · exact le_max_right _ _
  have e1 := w1 (2 * n) (by omega)
  have e2 := w1 (2 * n + 1) (by omega)
  have e3 := w1 (2 * (2 * n)) (by omega)
  have e4 := w1 (2 * (2 * n) + 1) (by omega)
  have e5 := w1 (2 * (2 * n + 1)) (by omega)
  have e6 := w1 (2 * (2 * n + 1) + 1) (by omega)
  have hmax : 2 * a ≤ max (2 * a) b := le_max_left _ _
  simp only [capFrontierNodes]
  cases h2 : capIsMarked groups n 2
  · simpa using wn
  · rw [h2] at c2
    cases hl : capIsMarked groups (2 * n) 1 <;> cases hr : capIsMarked groups (2 * n + 1) 1 <;>
      rw [hl, hr] at c2 <;> simp only [Bool.or_false, Bool.or_true, Bool.false_eq_true, Bool.true_eq_false] at c2
    · rw [hr] at cr
      cases h3 : capIsMarked groups (2 * (2 * n + 1)) 0 <;> cases h4 : capIsMarked groups (2 * (2 * n + 1) + 1) 0 <;>
        rw [h3, h4] at cr <;> simp at cr <;> simp [e1, e2, e3, e4, e5, e6] <;> omega
    · rw [hl] at cl
      cases h3 : capIsMarked groups (2 * (2 * n)) 0 <;> cases h4 : capIsMarked groups (2 * (2 * n) + 1) 0 <;>
        rw [h3, h4] at cl <;> simp at cl <;> simp [e1, e2, e3, e4, e5, e6] <;> omega
    · rw [hl] at cl; rw [hr] at cr
      cases h3 : capIsMarked groups (2 * (2 * n)) 0 <;> cases h4 : capIsMarked groups (2 * (2 * n) + 1) 0 <;>
        rw [h3, h4] at cl <;> simp at cl <;>
      cases h5 : capIsMarked groups (2 * (2 * n + 1)) 0 <;> cases h6 : capIsMarked groups (2 * (2 * n + 1) + 1) 0 <;>
        rw [h5, h6] at cr <;> simp at cr <;> simp [e1, e2, e3, e4, e5, e6] <;> omega

/-- Bound of the frontier below `T_j`. -/
def tBound (a b c : Nat) (j : Nat) : Nat := max c (((tChildren j).map (fun _ => max (2 * a) b)).sum)

/-- Bound of the frontier below `U_k`. -/
def uBound (a b c : Nat) (k : Nat) : Nat := max c (((uChildren k).map (tBound a b c)).sum)

/-- Bound of the whole cap frontier. -/
def capBound (a b c : Nat) : Nat := ((List.range 5).map (uBound a b c)).sum

theorem t_sum_le (a b c : Nat) (groups : List Nat) (j : Nat) (hj : j < 22) :
    ((tFrontier groups j).map (cw a b c)).sum ≤ tBound a b c j := by
  unfold tFrontier tBound
  split
  · exact le_trans (flatMap_sum_le _ _ _ _ (fun x _ => sub_sum_le a b c groups (128 + x) (by omega)))
      (le_max_right _ _)
  · have : cw a b c (32 + j) = c := by
      unfold cw; rw [if_neg (by omega), if_neg (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, this, Nat.add_zero]
    exact le_max_left _ _

theorem u_sum_le (a b c : Nat) (groups : List Nat) (k : Nat) (hk : k < 5) :
    ((uFrontier groups k).map (cw a b c)).sum ≤ uBound a b c k := by
  unfold uFrontier uBound
  split
  · refine le_trans (flatMap_sum_le _ _ _ _ (fun j hj => t_sum_le a b c groups j ?_)) (le_max_right _ _)
    have := (List.mem_filter.mp hj).2
    simpa using this
  · have : cw a b c (16 + k) = c := by
      unfold cw; rw [if_neg (by omega), if_neg (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, this, Nat.add_zero]
    exact le_max_left _ _

/-- **The cap frontier weighs at most `capBound`, for every list of groups.** -/
theorem frontier655_sum_le (a b c : Nat) (groups : List Nat) :
    ((capFrontier655 groups).map (cw a b c)).sum ≤ capBound a b c :=
  flatMap_sum_le _ _ _ _ (fun k hk => u_sum_le a b c groups k (List.mem_range.mp hk))

theorem bound655_bits : capBound 230 238 256 = 58880 := by decide
theorem bound655_count : capBound 1 1 1 = 256 := by decide
theorem bound655_words : capBound 3 3 4 = 768 := by decide
theorem bound655_rem : capBound 38 46 0 = 9728 := by decide

/-- At most 58,880 frontier field bits. -/
theorem frontier655_bits_le (groups : List Nat) :
    ((capFrontier655 groups).map (cw 230 238 256)).sum ≤ 58880 :=
  bound655_bits ▸ frontier655_sum_le 230 238 256 groups

/-- At most 768 aligned frontier words (three per 230/238-bit field, four per 256-bit field). -/
theorem frontier655_words_le (groups : List Nat) :
    ((capFrontier655 groups).map (cw 3 3 4)).sum ≤ 768 :=
  bound655_words ▸ frontier655_sum_le 3 3 4 groups

/-- At most 9,728 section-B frontier bits. -/
theorem frontier655_rem_le (groups : List Nat) :
    ((capFrontier655 groups).map (cw 38 46 0)).sum ≤ 9728 :=
  bound655_rem ▸ frontier655_sum_le 38 46 0 groups

/-- Byte length of the P93 split codec for `k` positions: 49 words and 572 remainder bits per record. -/
def splitLength93 (k : Nat) (groups : List Nat) : Nat :=
  8 * (49 * k + ((capFrontier655 groups).map (cw 3 3 4)).sum) +
    (572 * k + ((capFrontier655 groups).map (cw 38 46 0)).sum + 7) / 8

/-- **Every 128-position opening has a proof of at most 66,688 bytes.** -/
theorem splitLength93_le (groups : List Nat) : splitLength93 128 groups ≤ 66688 := by
  have hW := frontier655_words_le groups
  have hR := frontier655_rem_le groups
  unfold splitLength93
  omega

/-- The P93 record: salt 128, levels 0–14 = 256,256,240×4,238×3,235,233,233,231,231,231. -/
theorem record_bits93 : 64 * 49 + 572 = 3708 ∧
    128 + 256 + 256 + 4 * 240 + 3 * 238 + 235 + 233 + 233 + 231 + 231 + 231 = 3708 := by decide

set_option maxRecDepth 200000 in
/-- The bound is attained: one position in every height-17 subtree. -/
theorem worst_splitLength93 : splitLength93 128 worstGroups = 66688 := by decide

/-- The check-call count of one path: three leaf-stage calls, eight plain parents, the hardened
chains `3,6,6,12,12,12,17,17` at heights 9–16, the height-17 compression and three permutations. -/
theorem check_calls93 : 3 + 8 + (3 + 6 + 6 + 12 + 12 + 12 + 17 + 17) + 1 + 3 = 100 := by decide

#print axioms splitLength93_le
#print axioms worst_splitLength93

end GradedParent.P93
