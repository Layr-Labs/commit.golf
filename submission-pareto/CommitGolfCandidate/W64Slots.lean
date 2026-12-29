import Mathlib.Tactic

namespace CommitGolfCandidate.W64.Slots

set_option Elab.async false
set_option autoImplicit false

/-- Node numbers are local heap indices, with 1 at the root and 32–63 at depth 21. -/
inductive Op
  | pair (node dst : Nat)
  | parent (node src dst : Nat)
  deriving DecidableEq

def dst : Op → Nat | .pair _ d | .parent _ _ d => d
def node : Op → Nat | .pair n _ | .parent n _ _ => n

def update {α : Type} (s : Nat → α) (i : Nat) (x : α) (j : Nat) : α :=
  if j = i then x else s j

def tags (s : Nat → Nat) (op : Op) := update s (dst op) (node op)

def Safe (s : Nat → Nat) : Op → Prop
  | .pair n d => 32 ≤ n ∧ n < 64 ∧ d < 5000000
  | .parent n r d => 0 < n ∧ n < 32 ∧ s r = 2*n ∧ s (r+1) = 2*n+1 ∧ d < 5000000

def Valid (s : Nat → Nat) : List Op → Prop
  | [] => True
  | op :: rest => Safe s op ∧ Valid (tags s op) rest

instance (s : Nat → Nat) (op : Op) : Decidable (Safe s op) := by
  cases op <;> unfold Safe <;> infer_instance

instance validDec (s : Nat → Nat) (ops : List Op) : Decidable (Valid s ops) :=
  match ops with
  | [] => isTrue True.intro
  | op :: rest =>
    let _ := validDec (tags s op) rest
    inferInstanceAs (Decidable (Safe s op ∧ Valid (tags s op) rest))

def step {α : Type} (pair : Nat → α) (parent : Nat → α → α → α)
    (s : Nat → α) (op : Op) : Nat → α := update s (dst op) (match op with
  | .pair n _ => pair n
  | .parent n r _ => parent n (s r) (s (r+1)))

/-- A zero tag permits arbitrary initial contents in a borrowed slot. -/
private theorem simulation {α : Type} (heap pair : Nat → α) (parent : Nat → α → α → α)
    (pairs : ∀ n, 32 ≤ n → n < 64 → pair n = heap n)
    (parents : ∀ n, 0 < n → n < 32 → parent n (heap (2*n)) (heap (2*n+1)) = heap n)
    (ops : List Op) (s : Nat → Nat) (mem : Nat → α) (safe : Valid s ops)
    (agree : ∀ i, s i ≠ 0 → mem i = heap (s i)) :
    ∀ i, ops.foldl tags s i ≠ 0 →
      ops.foldl (step pair parent) mem i = heap (ops.foldl tags s i) := by
  induction ops generalizing s mem with
  | nil => exact agree
  | cons op rest ih =>
    obtain ⟨live,tail⟩ := safe
    apply ih (tags s op) (step pair parent mem op) tail
    intro i known
    by_cases same : i = dst op
    · subst i
      cases op with
      | pair n d => exact (by simpa [step, tags, update, dst, node] using pairs n live.1 live.2.1)
      | parent n r d =>
        obtain ⟨pos,lt,left,right,_⟩ := live
        have l := agree r (by omega)
        have h := agree (r+1) (by omega)
        simpa [step, tags, update, dst, node, l, h, left, right] using parents n pos lt
    · simp only [tags,update,if_neg same] at known ⊢
      simpa only [step,update,if_neg same] using agree i known

/-- Each group keeps four pairs of 240-bit children in eight parity-specific stripes.
The two stripes used by the left half are translated by 327680 cells. -/
def stripe (l b : Nat) := 4194304 + 81920 * (2*(3-b) + l%2)
def indexSlot (l i : Nat) := if i=0 then 0 else stripe l ((i-1)/2)+(i-1)%2
def localNode (i : Nat) := if i=0 then 1 else 16+4*((i-1)/2)+(i-1)%2

def Space (l d : Nat) : Prop := d<4 ∨ (327680≤d ∧ d≤327683) ∨
  (stripe l 0≤d ∧ d≤stripe l 0+2) ∨ (stripe l 1≤d ∧ d≤stripe l 1+2) ∨
  (stripe l 2≤d ∧ d≤stripe l 2+2) ∨ (stripe l 3≤d ∧ d≤stripe l 3+2)
instance (l d : Nat) : Decidable (Space l d) := by unfold Space;infer_instance

/-- Slots 0..3 and 327680..327683 form matching work areas. Each retained
pair uses its next free cell to reduce the two depth-21 siblings in place.
The last root is written to slot 0 in both lane parities. -/
def schedule (l : Nat) : List Op :=
  let a:=stripe l 0
  let c:=stripe l 1
  let b:=stripe l 2
  let d:=stripe l 3
  [
  .pair 53 1, .pair 52 0, .parent 26 0 0, .pair 55 2,
  .pair 54 1, .parent 27 1 1, .parent 13 0 1, .pair 49 (b+1),
  .pair 48 b, .parent 24 b b, .pair 51 (b+2), .pair 50 (b+1),
  .parent 25 (b+1) (b+1), .parent 12 b 0, .parent 6 0 0, .pair 61 2,
  .pair 60 1, .parent 30 1 1, .pair 63 3, .pair 62 2,
  .parent 31 2 2, .parent 15 1 2, .pair 57 (d+1), .pair 56 d,
  .parent 28 d d, .pair 59 (d+2), .pair 58 (d+1), .parent 29 (d+1) (d+1),
  .parent 14 d 1, .parent 7 1 1, .parent 3 0 1, .pair 37 327681,
  .pair 36 327680, .parent 18 327680 327680, .pair 39 327682, .pair 38 327681,
  .parent 19 327681 327681, .parent 9 327680 327681, .pair 33 (a+1), .pair 32 a,
  .parent 16 a a, .pair 35 (a+2), .pair 34 (a+1), .parent 17 (a+1) (a+1),
  .parent 8 a 327680, .parent 4 327680 327680, .pair 45 327682, .pair 44 327681,
  .parent 22 327681 327681, .pair 47 327683, .pair 46 327682, .parent 23 327682 327682,
  .parent 11 327681 327682, .pair 41 (c+1), .pair 40 c, .parent 20 c c,
  .pair 43 (c+2), .pair 42 (c+1), .parent 21 (c+1) (c+1), .parent 10 c 327681,
  .parent 5 327681 327681, .parent 2 327680 0, .parent 1 0 0]

theorem schedule_valid (l : Nat) : Valid (fun _ => 0) (schedule l) := by
  unfold schedule stripe;rcases (show l%2=0 ∨ l%2=1 by omega) with h|h <;> rw [h] <;> decide +kernel

set_option maxHeartbeats 1600000 in
theorem root_tag (l i : Nat) (hi : i<9) : (schedule l).foldl tags (fun _ => 0) (indexSlot l i) = localNode i := by
  unfold schedule indexSlot stripe;rcases (show l%2=0 ∨ l%2=1 by omega) with h|h <;>
    rw [h] <;> interval_cases i <;> decide +kernel

theorem call_count (l : Nat) : (schedule l).length = 63 := rfl

theorem root_correct (l i : Nat) (hi : i<9) {α : Type} (heap pair : Nat → α) (parent : Nat → α → α → α)
    (pairs : ∀ n, 32 ≤ n → n < 64 → pair n = heap n)
    (parents : ∀ n, 0 < n → n < 32 → parent n (heap (2*n)) (heap (2*n+1)) = heap n)
    (mem : Nat → α) :
    (schedule l).foldl (step pair parent) mem (indexSlot l i) = heap (localNode i) := by
  have h := simulation heap pair parent pairs parents (schedule l) _ mem (schedule_valid l)
    (by intro _ h; exact False.elim (h rfl)) (indexSlot l i) (by rw [root_tag l i hi];unfold localNode;split <;> omega)
  rwa [root_tag l i hi] at h

end CommitGolfCandidate.W64.Slots
