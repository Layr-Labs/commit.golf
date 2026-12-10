import CommitGolfCandidate.F64Interface

set_option Elab.async false
namespace CommitGolfCandidate.F64

/-- One adjacent pair of replies is always sufficient to derive an L1 node. -/
structure Row where
  height : Nat
  index : Nat
  input : Nat
  dest : Nat
  deriving DecidableEq, Repr

def rows : List Row := [
  ⟨1,23,0,3⟩,
  ⟨1,22,0,2⟩,
  ⟨2,11,2,2⟩,
  ⟨1,20,0,0⟩,
  ⟨1,21,0,1⟩,
  ⟨2,10,0,1⟩,
  ⟨3,5,1,1⟩,
  ⟨1,17,0,7⟩,
  ⟨1,16,0,6⟩,
  ⟨2,8,6,6⟩,
  ⟨1,19,0,8⟩,
  ⟨1,18,0,7⟩,
  ⟨2,9,7,7⟩,
  ⟨3,4,6,0⟩,
  ⟨4,2,0,0⟩,
  ⟨1,31,0,4⟩,
  ⟨1,30,0,3⟩,
  ⟨2,15,3,3⟩,
  ⟨1,28,0,1⟩,
  ⟨1,29,0,2⟩,
  ⟨2,14,1,2⟩,
  ⟨3,7,2,2⟩,
  ⟨1,25,0,8⟩,
  ⟨1,24,0,7⟩,
  ⟨2,12,7,7⟩,
  ⟨1,27,0,9⟩,
  ⟨1,26,0,8⟩,
  ⟨2,13,8,8⟩,
  ⟨3,6,7,1⟩,
  ⟨4,3,1,1⟩,
  ⟨5,1,0,1⟩,
  ⟨1,7,0,11⟩,
  ⟨1,6,0,10⟩,
  ⟨2,3,10,10⟩,
  ⟨1,4,0,8⟩,
  ⟨1,5,0,9⟩,
  ⟨2,2,8,9⟩,
  ⟨3,1,9,9⟩,
  ⟨1,1,0,8⟩,
  ⟨1,0,0,7⟩,
  ⟨2,0,7,7⟩,
  ⟨1,2,0,13⟩,
  ⟨1,3,0,14⟩,
  ⟨2,1,13,8⟩,
  ⟨3,0,7,8⟩,
  ⟨4,0,8,8⟩,
  ⟨1,15,0,12⟩,
  ⟨1,14,0,11⟩,
  ⟨2,7,11,11⟩,
  ⟨1,12,0,9⟩,
  ⟨1,13,0,10⟩,
  ⟨2,6,9,10⟩,
  ⟨3,3,10,10⟩,
  ⟨1,9,0,16⟩,
  ⟨1,8,0,15⟩,
  ⟨2,4,15,15⟩,
  ⟨1,11,0,17⟩,
  ⟨1,10,0,16⟩,
  ⟨2,5,16,16⟩,
  ⟨3,2,15,9⟩,
  ⟨4,1,9,9⟩,
  ⟨5,0,8,0⟩,
  ⟨6,0,0,0⟩]

def node {α : Type} (parent : Nat → α → α → α) (leaves : Nat → α) : Nat → Nat → α
  | 0, i => leaves i
  | h+1, i => parent (h+1) (node parent leaves h (2*i)) (node parent leaves h (2*i+1))

def runRow {α : Type} (parent : Nat → α → α → α) (leaves cells : Nat → α)
    (r : Row) : Nat → α := fun k =>
  if k = r.dest then
    if r.height=1 then parent 1 (leaves (2*r.index)) (leaves (2*r.index+1))
    else parent r.height (cells r.input) (cells (r.input+1))
  else cells k

/- Symbolic validation of all 63 hashes with arbitrary initial scratch contents,
arbitrary leaf values and an arbitrary projection at each height. -/
set_option maxRecDepth 32000 in
set_option maxHeartbeats 2500000 in
theorem groupRoot {α : Type} (parent : Nat → α → α → α) (leaves initial : Nat → α) :
    rows.foldl (runRow parent leaves) initial 0 = node parent leaves 6 0 := by rfl

theorem rowCount : rows.length = 63 := by decide
theorem rowBounds : ∀ r ∈ rows, r.dest ≤ 17 ∧ (r.height=1 ∨ r.input+1 ≤ 17) := by decide

theorem groupFrame {α : Type} (parent : Nat → α → α → α) (leaves initial : Nat → α)
    (k : Nat) (outside : 17 < k) : rows.foldl (runRow parent leaves) initial k = initial k := by
  have frame (rs : List Row) (bounded : ∀ r ∈ rs, r.dest ≤ 17) (cells : Nat → α) :
      rs.foldl (runRow parent leaves) cells k = cells k := by
    induction rs generalizing cells with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldl_cons, ih (fun v hv => bounded v (List.mem_cons_of_mem _ hv))]
      have hd := bounded r (List.mem_cons_self ..)
      simp [runRow,show k ≠ r.dest by omega]
  exact frame rows (fun r hr => (rowBounds r hr).1) initial

theorem fullGroup (i : Fin (2^24)) : 64*(i.val/64)+63 < 2^24 := by
  have h := i.isLt
  omega

end CommitGolfCandidate.F64
