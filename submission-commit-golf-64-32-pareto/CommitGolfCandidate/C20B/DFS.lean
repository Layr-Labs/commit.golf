import CommitGolfCandidate.C20B.Slot

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem picked_leaf (g : List Nat) (n : Nat) : picked g n 0 = selectedNodes g n 0 := by
  unfold picked selectedNodes
  cases capIsMarked g (n/2) (0+1) <;> cases e : capIsMarked g n 0 <;> simp [capFrontierNodes,e]

theorem picked_branch (g : List Nat) (n d : Nat) :
    picked g n (d+1) =
      selectedNodes g n (d+1) ++ (picked g (2*n) d ++ picked g (2*n+1) d) := by
  unfold picked selectedNodes
  rw [show 2*n/2=n by omega,show (2*n+1)/2=n by omega]
  have cl : capIsMarked g n (d+1) = true → capIsMarked g (n/2) (d+1+1) = true := by
    rw [cap_marked_children g (n/2),Bool.or_eq_true]
    intro hm
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with h|h
    · left; rwa [← h]
    · right; rwa [← h]
  cases hm : capIsMarked g n (d+1)
  · cases capIsMarked g (n/2) (d+1+1) <;> simp [capFrontierNodes,hm]
  · rw [cl hm];simp [capFrontierNodes,hm]

theorem high_trans {s t v : MachineState} (h : high s t) (k : high t v) : high s v :=
  fun x l => (k x l).trans (h x l)

/-- The induction tracks the list itself along with both counters.
All stores, selected or discarded, are below the shared read-only area. -/
theorem dfs_values (o : Oracle) {s : MachineState} {g ns : List Nat} {k p n : Nat} (d : Nat)
    (pc : At p s) (cov : covers p (C19B.Op.dfs n d) = true) (h : Scanning k g ns s)
    (lim : k ≤ 16777216) (space : 8*ns.length+(C19B.Op.dfs n d).length ≤ 8000)
    (hd : d < 8) (b : lvl d n) :
    Reaches o s (fun v => At (p+(C19B.Op.dfs n d).length) v ∧
      Scanning k g (ns++picked g n d) v ∧ high s v ∧ 8*(picked g n d).length ≤ (C19B.Op.dfs n d).length) := by
  induction d generalizing s ns p n with
  | zero =>
    rw [C19B.Op.dfs] at cov space ⊢
    rw [picked_leaf]
    apply (scan_slot o pc cov h lim (by omega) hd b).imp
    rintro v ⟨pv,sv,mem⟩
    refine ⟨pv,sv,mem,?_⟩
    have len : 8 ≤ (C19B.Op.scanStep n).length := by unfold C19B.Op.scanStep;split <;> simp [C19B.Op.scanHead]
    rw [(selected_length g n 0).1]
    unfold addSlot; split <;> omega
  | succ d ih =>
    have len : 8 ≤ (C19B.Op.scanStep n).length := by unfold C19B.Op.scanStep;split <;> simp [C19B.Op.scanHead]
    have sel : (selectedNodes g n (d+1)).length ≤ 1 := by unfold selectedNodes;split <;> simp
    rw [C19B.Op.dfs,covers_append] at cov
    simp only [covers_append] at cov
    rw [C19B.Op.dfs,List.length_append,List.length_append] at space ⊢
    obtain ⟨lb,rb⟩ := child_bounds hd b
    refine (scan_slot o pc cov.1 h lim (by omega) hd b).bind ?_
    rintro v ⟨pv,hv,mem⟩
    refine (ih pv cov.2.1 hv (by rw [List.length_append];omega) (by omega) lb).bind ?_
    rintro t ⟨pt,ht,mt,c⟩
    apply (ih pt cov.2.2 ht (by simp only [List.length_append];omega) (by omega) rb).imp
    rintro u ⟨pu,hu,mu,c'⟩
    rw [picked_branch]
    refine ⟨by unfold At at *;omega,?_,high_trans (high_trans mem mt) mu,?_⟩
    · simpa only [List.append_assoc] using hu
    · simp only [List.length_append];omega

theorem scan_both (o : Oracle) {s : MachineState} {k : Nat} {g : List Nat}
    (pc : At 38 s) (lim : k ≤ 16777216) (h : Scanning k g [] s)
    (root : capIsMarked g 1 8 = true) :
    Reaches o s (fun t => At 4374 t ∧ Scanning k g (capFrontierNodes g 1 8) t ∧ high s t) := by
  have l := dfs_values o 7 pc left_code h lim (by rw [left_len];decide)
    (by decide) (by unfold lvl;decide)
  rw [left_len] at l
  refine l.bind ?_
  rintro v ⟨pv,hv,mv,bound⟩
  rw [List.nil_append] at hv
  have r := dfs_values o 7 (show At 2206 v from pv) right_code hv lim (by rw [right_len];omega)
    (by decide) (by unfold lvl;decide)
  rw [right_len] at r
  apply r.imp
  rintro t ⟨pt,ht,mt,_⟩
  have e : capFrontierNodes g 1 8 = picked g 2 7 ++ picked g 3 7 := by
    rw [show (8:Nat) = 7+1 by rfl,capFrontierNodes,ite_eq_left root,picked,picked,
      ite_eq_left root,ite_eq_left root]
  rw [e]
  exact ⟨pt,ht,high_trans mv mt⟩

end C20B
