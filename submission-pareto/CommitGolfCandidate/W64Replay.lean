import CommitGolfCandidate.GroupOpenStep
import CommitGolfCandidate.GroupOpenModel

namespace CommitGolfCandidate.W64.Replay
open CommitGolf TwoPermutationPrototype.GroupedOpening

set_option Elab.async false
set_option autoImplicit false

/-- g is the absolute depth-16 group root. Width counts descendants at a level. -/
def InRow (g width n : Nat) : Prop := width*g ≤ n ∧ n < width*(g+1)
instance (g w n : Nat) : Decidable (InRow g w n) := by unfold InRow; infer_instance

def Covered (g n : Nat) := InRow g 32 n ∨ InRow g 16 n ∨ InRow g 8 n ∨ InRow g 4 n ∨ InRow g 2 n
instance (g n : Nat) : Decidable (Covered g n) := by unfold Covered; infer_instance

def row {α : Type} (g width : Nat) (value mem : Nat → α) (n : Nat) :=
  if InRow g width n then value n else mem n

def level {α : Type} (join : Nat → α → α → α) (g w : Nat) (mem : Nat → α) :=
  row g w (fun n => join n (mem (2*n)) (mem (2*n+1))) mem

def group {α : Type} (first : Nat → α) (join : Nat → α → α → α) (g : Nat) (mem : Nat → α) :=
  level join g 2 (level join g 4 (level join g 8 (level join g 16 (row g 32 first mem))))

private theorem next {α : Type} (g w : Nat) (mem heap : Nat → α) (join : Nat → α → α → α)
    (ready : ∀ n, InRow g (2*w) n → mem n = heap n)
    (eqn : ∀ n, InRow g w n → join n (heap (2*n)) (heap (2*n+1)) = heap n) :
    level join g w mem = row g w heap mem := by
  funext n
  by_cases h : InRow g w n
  · have a : InRow g (2*w) (2*n) := by
      unfold InRow at *; rw [Nat.mul_assoc,Nat.mul_assoc];omega
    have b : InRow g (2*w) (2*n+1) := by
      unfold InRow at *; rw [Nat.mul_assoc,Nat.mul_assoc];omega
    simp [level,row,h, ready _ a, ready _ b, eqn _ h]
  · simp [level,row,h]

theorem group_eq {α : Type} (first heap mem : Nat → α) (join : Nat → α → α → α)
    (g : Nat) (pairs : ∀ n, InRow g 32 n → first n=heap n)
    (parents : ∀ n, Covered g n → join n (heap (2*n)) (heap (2*n+1))=heap n) :
    group first join g mem = fun n => if Covered g n then heap n else mem n := by
  let bottom := row g 32 first mem
  have b : ∀ n, InRow g 32 n → bottom n=heap n := by intro n h; simp [bottom,row,h,pairs _ h]
  have s16 := next g 16 bottom heap join b (fun n h => parents n (Or.inr (Or.inl h)))
  have s8 := next g 8 (row g 16 heap bottom) heap join
    (by intro n h; simp [row,show InRow g 16 n from h])
    (fun n h => parents n (Or.inr (Or.inr (Or.inl h))))
  have s4 := next g 4 (row g 8 heap (row g 16 heap bottom)) heap join
    (by intro n h; simp [row,show InRow g 8 n from h])
    (fun n h => parents n (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have s2 := next g 2 (row g 4 heap (row g 8 heap (row g 16 heap bottom))) heap join
    (by intro n h; simp [row,show InRow g 4 n from h])
    (fun n h => parents n (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  unfold group
  change level join g 2 (level join g 4 (level join g 8 (level join g 16 bottom))) = _
  rw [s16,s8,s4,s2]
  funext n
  dsimp only [row,bottom,Covered]
  split_ifs <;> first | rfl | exact pairs _ (by assumption) | tauto

/-- Row `width` of group `g` except its cell `hole`. -/
def holedRow {α : Type} (g width hole : Nat) (value mem : Nat → α) (n : Nat) :=
  if InRow g width n ∧ n≠width*g+hole then value n else mem n

def holedLevel {α : Type} (join : Nat → α → α → α) (g w hole : Nat) (mem : Nat → α) :=
  holedRow g w hole (fun n => join n (mem (2*n)) (mem (2*n+1))) mem

/-- A group rebuild that skips the cells on the path to bottom cell `v`. -/
def holedGroup {α : Type} (first : Nat → α) (join : Nat → α → α → α) (g v : Nat) (mem : Nat → α) :=
  holedLevel join g 2 (v/16) (holedLevel join g 4 (v/8) (holedLevel join g 8 (v/4)
    (holedLevel join g 16 (v/2) (holedRow g 32 v first mem))))

/-- The cells of group `g` that a rebuild for bottom cell `v` writes: all but its path. -/
def Kept (g v n : Nat) := (InRow g 32 n ∧ n≠32*g+v) ∨ (InRow g 16 n ∧ n≠16*g+v/2) ∨
  (InRow g 8 n ∧ n≠8*g+v/4) ∨ (InRow g 4 n ∧ n≠4*g+v/8) ∨ (InRow g 2 n ∧ n≠2*g+v/16)
instance (g v n : Nat) : Decidable (Kept g v n) := by unfold Kept; infer_instance

private theorem holed_next {α : Type} (g w h : Nat) (mem heap : Nat → α) (join : Nat → α → α → α)
    (ready : ∀ n, InRow g (2*w) n → n≠2*w*g+(2*h+n%2) → mem n = heap n)
    (eqn : ∀ n, InRow g w n → n≠w*g+h → join n (heap (2*n)) (heap (2*n+1)) = heap n) :
    holedLevel join g w h mem = holedRow g w h heap mem := by
  funext n
  by_cases c : InRow g w n ∧ n≠w*g+h
  · have a : InRow g (2*w) (2*n) := by
      unfold InRow at *; rw [Nat.mul_assoc,Nat.mul_assoc];omega
    have b : InRow g (2*w) (2*n+1) := by
      unfold InRow at *; rw [Nat.mul_assoc,Nat.mul_assoc];omega
    have a' : 2*n≠2*w*g+(2*h+(2*n)%2) := by
      unfold InRow at c; rw [Nat.mul_assoc];omega
    have b' : 2*n+1≠2*w*g+(2*h+(2*n+1)%2) := by
      unfold InRow at c; rw [Nat.mul_assoc];omega
    simp only [holedLevel,holedRow,c,and_self,ite_true,ready _ a a',ready _ b b',eqn _ c.1 c.2]
  · simp only [holedLevel,holedRow,c,ite_false]

theorem holed_group_eq {α : Type} (first heap mem : Nat → α) (join : Nat → α → α → α)
    (g v : Nat) (hv : v<32) (pairs : ∀ n, InRow g 32 n → n≠32*g+v → first n=heap n)
    (parents : ∀ n, Kept g v n → join n (heap (2*n)) (heap (2*n+1))=heap n) :
    holedGroup first join g v mem = fun n => if Kept g v n then heap n else mem n := by
  let bottom := holedRow g 32 v first mem
  have b : ∀ n, InRow g (2*16) n → n≠2*16*g+(2*(v/2)+n%2) → bottom n=heap n := by
    intro n h ne
    have ne' : n≠32*g+v := by unfold InRow at h;omega
    simp [bottom,holedRow,h,ne',pairs _ h ne']
  have s16 := holed_next g 16 (v/2) bottom heap join b (fun n h ne => parents n (Or.inr (Or.inl ⟨h,ne⟩)))
  have s8 := holed_next g 8 (v/4) (holedRow g 16 (v/2) heap bottom) heap join
    (by intro n h ne
        have ne' : n≠16*g+v/2 := by unfold InRow at h;omega
        simp [holedRow,show InRow g 16 n from h,ne'])
    (fun n h ne => parents n (Or.inr (Or.inr (Or.inl ⟨h,ne⟩))))
  have s4 := holed_next g 4 (v/8) (holedRow g 8 (v/4) heap (holedRow g 16 (v/2) heap bottom)) heap join
    (by intro n h ne
        have ne' : n≠8*g+v/4 := by unfold InRow at h;omega
        simp [holedRow,show InRow g 8 n from h,ne'])
    (fun n h ne => parents n (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,ne⟩)))))
  have s2 := holed_next g 2 (v/16) (holedRow g 4 (v/8) heap (holedRow g 8 (v/4) heap (holedRow g 16 (v/2) heap bottom))) heap join
    (by intro n h ne
        have ne' : n≠4*g+v/8 := by unfold InRow at h;omega
        simp [holedRow,show InRow g 4 n from h,ne'])
    (fun n h ne => parents n (Or.inr (Or.inr (Or.inr (Or.inr ⟨h,ne⟩)))))
  unfold holedGroup
  change holedLevel join g 2 (v/16) (holedLevel join g 4 (v/8) (holedLevel join g 8 (v/4) (holedLevel join g 16 (v/2) bottom))) = _
  rw [s16,s8,s4,s2]
  funext n
  dsimp only [holedRow,bottom,Kept]
  split_ifs <;> first | rfl | exact pairs _ (by assumption) (by assumption) | (exfalso;tauto) | tauto

def groupOf (i : Index) := 65536+i.val/256
/-- The bottom cell of position `i` within its group: the depth-21 pair holding its quartet. -/
def pathOf (i : Index) := i.val/8%32

theorem lower_sibling (i : Index) (l : Nat) (lo : 1 ≤ l) (hi : l≤5) :
    Kept (groupOf i) (pathOf i) (upperNode i l ^^^ 1) := by
  rw [upper_node_heap_index, TwoPermutationPrototype.Sampling.Quartet.xor_one_cases]
  unfold Kept groupOf pathOf InRow
  interval_cases l <;> norm_num <;> split <;> omega

theorem upper_sibling (i : Index) (l : Nat) (lo : 6 ≤ l) (hi : l≤13) :
    0 < (upperNode i l ^^^ 1) ∧ (upperNode i l ^^^ 1) < 131072 := by
  have bound : i.val<16777216 := i.isLt
  rw [upper_node_heap_index, TwoPermutationPrototype.Sampling.Quartet.xor_one_cases]
  interval_cases l <;> norm_num <;> split <;> omega

theorem retained_disjoint (i : Index) (n : Nat) (small : n<131072) : ¬ Kept (groupOf i) (pathOf i) n := by
  unfold Kept InRow groupOf;omega

theorem replay_calls (k : Nat) : (32+16+8+4+2-5)*k + 35*k ≤ 97*k := by omega
theorem batch_cycles : 68316 + (610*128+16) = 146412 := by decide

end CommitGolfCandidate.W64.Replay
