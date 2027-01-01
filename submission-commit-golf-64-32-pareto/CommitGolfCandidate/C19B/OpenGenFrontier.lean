import CommitGolfCandidate.C19B.OpenGenLoop
import CommitGolfCandidate.C18.CapSpec

namespace C19B.Op
open CommitGolf GradedTwoPermutation.Sampling P93.Open
open GradedParent.P93 (tChildren uChildren tMarked uMarked tFrontier uFrontier capFrontier655 subFrontier)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The ids queued by G are the P93 cap frontier: `lcat (uQ gs) 0 5 = capFrontier655 gs`. Pure. -/

theorem cfn_one (g : List Nat) (n : Nat) : capFrontierNodes g n 1 =
    if capIsMarked g n 1 then capFrontierNodes g (2*n) 0 ++ capFrontierNodes g (2*n+1) 0 else [n] := rfl
theorem cfn_two (g : List Nat) (n : Nat) : capFrontierNodes g n 2 =
    if capIsMarked g n 2 then capFrontierNodes g (2*n) 1 ++ capFrontierNodes g (2*n+1) 1 else [n] := rfl
theorem cfn_zero (g : List Nat) (n : Nat) : capFrontierNodes g n 0 = if capIsMarked g n 0 then [] else [n] := rfl

theorem leafQ_marked (gs : List Nat) (n : Nat) (hm : capIsMarked gs n 1 = true) :
    leafQ gs n = capFrontierNodes gs n 1 := by
  have ch : capIsMarked gs n 1 = (capIsMarked gs (2*n) 0 || capIsMarked gs (2*n+1) 0) := cap_marked_children gs n 0
  rw [hm] at ch
  unfold leafQ leafE
  rw [if_pos hm,cfn_one,if_pos hm,cfn_zero,cfn_zero]
  cases m0 : capIsMarked gs (2*n) 0 <;> cases m1 : capIsMarked gs (2*n+1) 0
  · rw [m0,m1] at ch; exact absurd ch (by decide)
  · simp [neq,bt]
  · simp [neq,bt]
  · simp [neq,bt]

theorem leafQ_unmarked (gs : List Nat) (n : Nat) (hm : capIsMarked gs n 1 = false) : leafQ gs n = [] := by
  unfold leafQ leafE; rw [hm]; rfl

theorem cfn_unmarked1 (gs : List Nat) (n : Nat) (hm : capIsMarked gs n 1 = false) :
    capFrontierNodes gs n 1 = [n] := by rw [cfn_one,hm]; rfl

theorem cQ_true (gs : List Nat) (c : Nat) : cQ gs true c = capFrontierNodes gs (128+c) 2 := by
  have ch : capIsMarked gs (128+c) 2 = (capIsMarked gs (2*(128+c)) 1 || capIsMarked gs (2*(128+c)+1) 1) :=
    cap_marked_children gs (128+c) 1
  rw [show 2*(128+c) = 256+2*c by omega,show 256+2*c+1 = 257+2*c by omega] at ch
  unfold cQ e238 cMk cA cB
  rw [cfn_two,ch,show 2*(128+c) = 256+2*c by omega,show 256+2*c+1 = 257+2*c by omega,
    show 256+2*c+0 = 256+2*c by omega]
  cases mA : capIsMarked gs (256+2*c) 1 <;> cases mB : capIsMarked gs (257+2*c) 1
  · rw [leafQ_unmarked gs _ mA,leafQ_unmarked gs _ mB]; simp [neq,bt]
  · rw [leafQ_unmarked gs _ mA,leafQ_marked gs _ mB,cfn_unmarked1 gs _ mA]; simp [neq,bt]
  · rw [leafQ_marked gs _ mA,leafQ_unmarked gs _ mB,cfn_unmarked1 gs _ mB]; simp [neq,bt]; all_goals omega
  · rw [leafQ_marked gs _ mA,leafQ_marked gs _ mB]; simp [neq,bt]

theorem cQ_quiet (gs : List Nat) (c : Nat) (t : Bool) (h : cMk gs c = false) (ht : t = false) : cQ gs t c = [] := by
  have ch : capIsMarked gs (128+c) 2 = (capIsMarked gs (2*(128+c)) 1 || capIsMarked gs (2*(128+c)+1) 1) :=
    cap_marked_children gs (128+c) 1
  unfold cMk at h
  rw [h,show 2*(128+c) = 256+2*c by omega,show 256+2*c+1 = 257+2*c by omega] at ch
  have both := Bool.or_eq_false_iff.mp ch.symm
  subst ht
  unfold cQ e238 cA cB
  rw [show 256+2*c+0 = 256+2*c by omega,show 256+2*c+1 = 257+2*c by omega,
    leafQ_unmarked gs _ both.1,leafQ_unmarked gs _ both.2,both.1,both.2]
  simp [neq]

theorem any_congr_mem {l : List Nat} {f g : Nat → Bool} (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.any_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem flatMap_congr_mem {l : List Nat} {F G : Nat → List Nat} (h : ∀ x ∈ l, F x = G x) :
    l.flatMap F = l.flatMap G := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem lcat_flatMap (F : Nat → List Nat) (c0 : Nat) : ∀ m, lcat F c0 m = (List.range' c0 m).flatMap F
  | 0 => rfl
  | m+1 => by rw [lcat,lcat_flatMap F c0 m,List.range'_concat,List.flatMap_append]; simp

theorem tChildren_eq : ∀ j, j < 22 → tChildren j = List.range' (6*j) (P93.Open.nC j) := by decide
theorem uChildren_eq : ∀ u, u < 5 → uChildren u = List.range' (5*u) (P93.Open.nT u) := by decide

theorem tMarked_eq (gs : List Nat) (j : Nat) (hj : j < 22) : tMarked gs j = tMk gs j := by
  unfold tMarked tMk cMk
  rw [tChildren_eq j hj,List.range'_eq_map_range,List.any_map]
  rfl

theorem uMarked_eq (gs : List Nat) (u : Nat) (hu : u < 5) : uMarked gs u = uMk gs u := by
  unfold uMarked uMk
  rw [uChildren_eq u hu,List.range'_eq_map_range,List.any_map]
  apply any_congr_mem
  intro i hi
  have : 5*u+i < 22 := by
    have := List.mem_range.mp hi; unfold P93.Open.nT at this; omega
  exact tMarked_eq gs _ this

theorem flatMap_nil_of {F : Nat → List Nat} {l : List Nat} (h : ∀ x ∈ l, F x = []) : l.flatMap F = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem tMk_quiet (gs : List Nat) (j : Nat) (h : tMk gs j = false) :
    ∀ c ∈ List.range' (6*j) (P93.Open.nC j), cMk gs c = false := by
  intro c hc
  unfold tMk at h
  rw [List.range'_eq_map_range] at hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  have := List.any_eq_false.mp h i hi
  simpa using this

theorem uMk_quiet (gs : List Nat) (u : Nat) (h : uMk gs u = false) :
    ∀ j ∈ List.range' (5*u) (P93.Open.nT u), tMk gs j = false := by
  intro j hj
  unfold uMk at h
  rw [List.range'_eq_map_range] at hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  have := List.any_eq_false.mp h i hi
  simpa using this

theorem tQ_quiet (gs : List Nat) (j : Nat) (h : tMk gs j = false) : tQ gs false j = [] := by
  unfold tQ tE
  rw [h,lcat_flatMap,flatMap_nil_of (fun c hc => cQ_quiet gs c false (tMk_quiet gs j h c hc) rfl)]
  simp

theorem tQ_true (gs : List Nat) (j : Nat) (hj : j < 22) : tQ gs true j = tFrontier gs j := by
  unfold tQ tFrontier tE
  rw [tMarked_eq gs j hj,lcat_flatMap,tChildren_eq j hj]
  cases m : tMk gs j
  · rw [flatMap_nil_of (fun c hc => cQ_quiet gs c false (tMk_quiet gs j m c hc) rfl)]
    simp
  · simp only [Bool.true_eq_false,and_false,↓reduceIte,List.replicate_zero,List.nil_append]
    apply flatMap_congr_mem
    intro c _
    rw [cQ_true]; rfl

theorem uQ_eq (gs : List Nat) (u : Nat) (hu : u < 5) : uQ gs u = uFrontier gs u := by
  unfold uQ uFrontier uE
  rw [uMarked_eq gs u hu,lcat_flatMap,uChildren_eq u hu]
  cases m : uMk gs u
  · rw [flatMap_nil_of (fun j hj => tQ_quiet gs j (uMk_quiet gs u m j hj))]
    simp [bt]
  · simp only [Bool.not_true,bt,↓reduceIte,List.replicate_zero,List.nil_append]
    apply flatMap_congr_mem
    intro j hj
    have : j < 22 := by
      rw [List.mem_range'] at hj; unfold P93.Open.nT at hj; omega
    exact tQ_true gs j this

/-- **The ids queued by G, in order, are the P93 cap frontier.** -/
theorem gen_queue_frontier (gs : List Nat) : lcat (uQ gs) 0 5 = capFrontier655 gs := by
  rw [lcat_flatMap,capFrontier655,show List.range' 0 5 = List.range 5 from rfl]
  apply flatMap_congr_mem
  intro u hu
  exact uQ_eq gs u (List.mem_range.mp hu)

end C19B.Op
