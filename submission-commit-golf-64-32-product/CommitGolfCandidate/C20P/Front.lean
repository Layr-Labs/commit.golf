import CommitGolfCandidate.C20P.Edges
import CommitGolfCandidate.C18.CapSpec

/-! # C20-P. The DFS edge list emits exactly `capFrontier655 g` under exact group marks (pure). -/
namespace C20P
open GradedParent.P93 GradedTwoPermutation.Sampling GradedParent
set_option autoImplicit false
set_option maxRecDepth 100000

def bin (n : Nat) : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | d + 1 => (n, 2 * n, 2) :: bin (2 * n) d ++ ((n, 2 * n + 1, 2) :: bin (2 * n + 1) d)

def structEdges : List (Nat × Nat × Nat) :=
  (List.range 5).flatMap (fun k => (1, 16 + k, 1) :: (uChildren k).flatMap (fun j =>
    (16 + k, 32 + j, 1) :: (tChildren j).flatMap (fun c => (32 + j, 128 + c, 0) :: bin (128 + c) 2)))

set_option maxHeartbeats 40000000 in
theorem edges_struct : edges = structEdges := by decide +kernel

/-- Emission under a Boolean mark function. -/
def emB (F : Nat → Bool) : List (Nat × Nat × Nat) → List Nat
  | [] => []
  | e :: es => (if F e.1 = F e.2.1 then [] else [e.2.1]) ++ emB F es

theorem emB_append (F : Nat → Bool) (a b : List (Nat × Nat × Nat)) : emB F (a ++ b) = emB F a ++ emB F b := by
  induction a with
  | nil => rfl
  | cons e a ih => simp only [List.cons_append, emB, ih, List.append_assoc]

theorem emB_flatMap (F : Nat → Bool) (l : List Nat) (f : Nat → List (Nat × Nat × Nat)) :
    emB F (l.flatMap f) = l.flatMap (fun x => emB F (f x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons, emB_append, ih]

/-- Exact marks of the P93 cap tree for groups `g`. -/
def mk (g : List Nat) (n : Nat) : Bool :=
  if n = 1 then !g.isEmpty
  else if 16 ≤ n ∧ n < 21 then uMarked g (n - 16)
  else if 32 ≤ n ∧ n < 54 then tMarked g (n - 32)
  else if 128 ≤ n ∧ n < 256 then capIsMarked g n 2
  else if 256 ≤ n ∧ n < 512 then capIsMarked g n 1
  else if 512 ≤ n ∧ n < 1024 then capIsMarked g n 0
  else false

theorem mk0 (g : List Nat) (n : Nat) (a : 512 ≤ n) (b : n < 1024) : mk g n = capIsMarked g n 0 := by
  unfold mk; split_ifs <;> first | rfl | omega
theorem mk1 (g : List Nat) (n : Nat) (a : 256 ≤ n) (b : n < 512) : mk g n = capIsMarked g n 1 := by
  unfold mk; split_ifs <;> first | rfl | omega
theorem mk2 (g : List Nat) (n : Nat) (a : 128 ≤ n) (b : n < 256) : mk g n = capIsMarked g n 2 := by
  unfold mk; split_ifs <;> first | rfl | omega
theorem mkT (g : List Nat) (j : Nat) (b : j < 22) : mk g (32 + j) = tMarked g j := by
  unfold mk; split_ifs <;> first | (congr 1; omega) | omega
theorem mkU (g : List Nat) (k : Nat) (b : k < 5) : mk g (16 + k) = uMarked g k := by
  unfold mk; split_ifs <;> first | (congr 1; omega) | omega
theorem mkR (g : List Nat) (h : g ≠ []) : mk g 1 = true := by
  unfold mk; cases g with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- Child edge into a height-0 node. -/
theorem edge0 (g : List Nat) (p c : Nat) (k : Nat) (hp : mk g p = true) (a : 512 ≤ c) (b : c < 1024) :
    emB (mk g) [(p, c, k)] = capFrontierNodes g c 0 := by
  simp only [emB, hp, mk0 g c a b, capFrontierNodes, List.append_nil]
  cases capIsMarked g c 0 <;> rfl

theorem sub1 (g : List Nat) (c : Nat) (a : 256 ≤ c) (b : c < 512) :
    emB (mk g) (bin c 1) = if capIsMarked g c 1 then capFrontierNodes g c 1 else [] := by
  have ch := cap_marked_children g c 0
  have e0 := mk0 g (2 * c) (by omega) (by omega)
  have e1 := mk0 g (2 * c + 1) (by omega) (by omega)
  have ec := mk1 g c a b
  simp only [bin, emB, List.cons_append, List.nil_append, List.append_nil, ec, e0, e1, capFrontierNodes]
  cases h : capIsMarked g c 1 <;> cases h0 : capIsMarked g (2 * c) 0 <;>
    cases h1 : capIsMarked g (2 * c + 1) 0 <;> simp_all

theorem edge1 (g : List Nat) (p c k : Nat) (hp : mk g p = true) (a : 256 ≤ c) (b : c < 512) :
    emB (mk g) ((p, c, k) :: bin c 1) = capFrontierNodes g c 1 := by
  have s := sub1 g c a b
  rw [show (p, c, k) :: bin c 1 = [(p, c, k)] ++ bin c 1 from rfl, emB_append, s]
  simp only [emB, hp, mk1 g c a b, List.append_nil]
  cases h : capIsMarked g c 1
  · simp [capFrontierNodes, h]
  · simp

theorem sub2 (g : List Nat) (c : Nat) (a : 128 ≤ c) (b : c < 256) :
    emB (mk g) (bin c 2) = if capIsMarked g c 2 then capFrontierNodes g c 2 else [] := by
  have ch := cap_marked_children g c 1
  have ec := mk2 g c a b
  have l := sub1 g (2 * c) (by omega) (by omega)
  have r := sub1 g (2 * c + 1) (by omega) (by omega)
  have el := mk1 g (2 * c) (by omega) (by omega)
  have er := mk1 g (2 * c + 1) (by omega) (by omega)
  rw [show bin c 2 = [(c, 2 * c, 2)] ++ bin (2 * c) 1 ++ ([(c, 2 * c + 1, 2)] ++ bin (2 * c + 1) 1) from rfl,
    emB_append, emB_append, emB_append, l, r]
  simp only [emB, ec, el, er, List.append_nil]
  rw [capFrontierNodes]
  cases h : capIsMarked g c 2 <;> cases h0 : capIsMarked g (2 * c) 1 <;>
    cases h1 : capIsMarked g (2 * c + 1) 1 <;> simp_all [capFrontierNodes]

theorem edge2 (g : List Nat) (p c k : Nat) (hp : mk g p = true) (a : 128 ≤ c) (b : c < 256) :
    emB (mk g) ((p, c, k) :: bin c 2) = capFrontierNodes g c 2 := by
  have s := sub2 g c a b
  rw [show (p, c, k) :: bin c 2 = [(p, c, k)] ++ bin c 2 from rfl, emB_append, s]
  simp only [emB, hp, mk2 g c a b, List.append_nil]
  cases h : capIsMarked g c 2
  · simp [capFrontierNodes, h]
  · simp

theorem tch_lt (j c : Nat) (h : c ∈ tChildren j) : c < 128 := by
  unfold tChildren at h; simp at h; omega
theorem uch_lt (k j : Nat) (h : j ∈ uChildren k) : j < 22 := by
  unfold uChildren at h; simp at h; omega

theorem tsub (g : List Nat) (j : Nat) (hj : j < 22) :
    ((tChildren j).flatMap (fun c => emB (mk g) ((32 + j, 128 + c, 0) :: bin (128 + c) 2))) =
      if tMarked g j then (tChildren j).flatMap (subFrontier g) else [] := by
  cases ht : tMarked g j
  · -- all children unmarked
    have z : ∀ c ∈ tChildren j, capIsMarked g (128 + c) 2 = false := by
      intro c hc
      cases e : capIsMarked g (128 + c) 2
      · rfl
      · have : tMarked g j = true := by unfold tMarked; exact List.any_eq_true.mpr ⟨c, hc, e⟩
        rw [ht] at this; exact absurd this (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply List.flatMap_eq_nil_iff.mpr
    intro c hc
    have cl := tch_lt j c hc
    rw [show (32 + j, 128 + c, 0) :: bin (128 + c) 2 = [(32 + j, 128 + c, 0)] ++ bin (128 + c) 2 from rfl,
      emB_append, sub2 g (128 + c) (by omega) (by omega), z c hc]
    simp [emB, mkT g j hj, ht, mk2 g (128 + c) (by omega) (by omega), z c hc]
  · simp only [↓reduceIte]
    apply List.flatMap_congr
    intro c hc
    have cl := tch_lt j c hc
    rw [edge2 g _ _ _ (by rw [mkT g j hj]; exact ht) (by omega) (by omega)]
    rfl

theorem usub (g : List Nat) (k : Nat) (hk : k < 5) :
    ((uChildren k).flatMap (fun j => emB (mk g) ((16 + k, 32 + j, 1) :: (tChildren j).flatMap
      (fun c => (32 + j, 128 + c, 0) :: bin (128 + c) 2)))) =
      if uMarked g k then (uChildren k).flatMap (tFrontier g) else [] := by
  have one : ∀ j, j < 22 → emB (mk g) ((16 + k, 32 + j, 1) :: (tChildren j).flatMap
      (fun c => (32 + j, 128 + c, 0) :: bin (128 + c) 2)) =
      (if mk g (16 + k) = tMarked g j then [] else [32 + j]) ++
        (if tMarked g j then (tChildren j).flatMap (subFrontier g) else []) := by
    intro j hj
    rw [emB, emB_flatMap, tsub g j hj, mkT g j hj]
  cases hu : uMarked g k
  · have z : ∀ j ∈ uChildren k, tMarked g j = false := by
      intro j hj
      cases e : tMarked g j
      · rfl
      · have : uMarked g k = true := by unfold uMarked; exact List.any_eq_true.mpr ⟨j, hj, e⟩
        rw [hu] at this; exact absurd this (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply List.flatMap_eq_nil_iff.mpr
    intro j hj
    rw [one j (uch_lt k j hj), mkU g k hk, hu, z j hj]; rfl
  · simp only [↓reduceIte]
    apply List.flatMap_congr
    intro j hj
    rw [one j (uch_lt k j hj), mkU g k hk, hu]
    unfold tFrontier
    cases tMarked g j <;> rfl

theorem emB_frontier (g : List Nat) (h : g ≠ []) : emB (mk g) edges = capFrontier655 g := by
  rw [edges_struct, structEdges, emB_flatMap, capFrontier655]
  apply List.flatMap_congr
  intro k hk
  have hk' := List.mem_range.mp hk
  rw [show (1, 16 + k, 1) :: (uChildren k).flatMap (fun j => (16 + k, 32 + j, 1) :: (tChildren j).flatMap
      (fun c => (32 + j, 128 + c, 0) :: bin (128 + c) 2)) = [(1, 16 + k, 1)] ++ (uChildren k).flatMap
      (fun j => (16 + k, 32 + j, 1) :: (tChildren j).flatMap (fun c => (32 + j, 128 + c, 0) :: bin (128 + c) 2))
      from rfl, emB_append, emB_flatMap, usub g k hk']
  simp only [emB, mkR g h, mkU g k hk', List.append_nil]
  unfold uFrontier
  cases uMarked g k <;> rfl

end C20P
