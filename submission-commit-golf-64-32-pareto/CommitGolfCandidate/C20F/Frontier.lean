import CommitGolfCandidate.C20E.Prefix

/-! Translate the checked DFS queue and occupancy invariant into facts about
the machine addresses on each requested position's path. -/
namespace C20F
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C C20E GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (proofBase)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open C19B.Op (lvl Marks)

theorem requested {p : Positions} {i : Index} (hi : i ∈ p) :
    nodeAt i.val 15 ∈ sortedGroups p := by
  have mem : (⟨i,hi⟩ : {i // i ∈ p}) ∈ ordered p := by simp [ordered]
  exact List.mem_map.mpr ⟨⟨i,hi⟩,mem,rfl⟩

private theorem cap_level (i : Index) (d : Nat) (hd : d ≤ 9) :
    lvl d (nodeAt i.val (15+d)) := by
  induction d with
  | zero =>
    have small : i.val < 16777216 := i.isLt
    change 512 ≤ (16777216+i.val)/32768 ∧ (16777216+i.val)/32768 < 1024
    omega
  | succ d ih =>
    rw [← Nat.add_assoc,← nodeAt_succ]
    exact C19B.Op.parent_lvl (by omega) (ih (by omega))

theorem occupied {p : Positions} {s : MachineState} (m : Marks s (sortedGroups p))
    (i : Index) (hi : i ∈ p) (h : Nat) (lo : 15 ≤ h) (up : h ≤ 24) :
    s.getByte (bv (1024 + nodeAt i.val h)) ≠ 0 := by
  let d := h-15
  have bd : d ≤ 9 := by unfold d; omega
  have eq : 15+d = h := by unfold d; omega
  have level := cap_level i d bd
  rw [eq] at level
  have hit : capIsMarked (sortedGroups p) (nodeAt i.val h) d = true := by
    simp only [capIsMarked,List.any_eq_true,beq_iff_eq]
    exact ⟨_,requested hi,by rw [nodeAt_div,eq]⟩
  change C19B.Op.flag s (nodeAt i.val h) ≠ 0
  rw [m _ _ bd level,hit]
  decide

/-- An internal frontier element is below 512. At height zero a requested
group is marked, so the DFS cannot emit it. -/
theorem unlisted {g : List Nat} {q : Nat} (mem : q ∈ g) (lo : 512 ≤ q)
    (d n : Nat) (bound : (n+1)*2^d ≤ 1024) : q ∉ capFrontierNodes g n d := by
  induction d generalizing n with
  | zero =>
    by_cases eq : n=q
    · subst n
      have hit : capIsMarked g q 0 = true := by
        simp only [capIsMarked,List.any_eq_true,beq_iff_eq]
        exact ⟨q,mem,by simp⟩
      simp [capFrontierNodes,hit]
    · simp [capFrontierNodes,Ne.symm eq]
  | succ d ih =>
    have two : 2 ≤ 2^(d+1) := by
      rw [pow_succ]
      have : 0 < (2:Nat)^d := by positivity
      omega
    have small := (Nat.mul_le_mul_left (n+1) two).trans bound
    have ne : q ≠ n := by omega
    have right : (2*n+1+1)*2^d ≤ 1024 := by
      rw [show (2*n+1+1)*2^d = (n+1)*2^(d+1) by rw [pow_succ]; ring]
      exact bound
    have left := (Nat.mul_le_mul_right (2^d) (by omega : 2*n+1 ≤ 2*n+1+1)).trans right
    rw [capFrontierNodes]
    split
    · exact fun hm => (List.mem_append.mp hm).elim (ih _ left) (ih _ right)
    · simpa only [List.mem_singleton] using ne

theorem queue_member {s : MachineState} {a : Nat} {ns : List Nat}
    (h : C20B.Queue s a ns) (t : Nat) (ht : t < ns.length) :
    (s.getHalfword (bv (a+2*t))).toNat ∈ ns := by
  induction ns generalizing a t with
  | nil => simp at ht
  | cons n ns ih =>
    rw [C20B.Queue] at h
    cases t with
    | zero => simp [h.1]
    | succ t =>
      rw [show a+2*(t+1)=a+2+2*t by omega]
      exact List.mem_cons_of_mem _ (ih h.2 t (by simpa using ht))

theorem listed {p : Positions} {s : MachineState} (q : C20B.Queue s 8192 (frontier p))
    (t : Nat) (ht : t < (frontier p).length) :
    (s.getHalfword (bv (8192+2*t))).toNat < 1024 ∧
    ∀ i ∈ p, (s.getHalfword (bv (8192+2*t))).toNat ≠ nodeAt i.val 15 := by
  have mem := queue_member q t ht
  refine ⟨(frontier_range (sortedGroups p) 9 1 le_rfl (by decide) _ mem).2,?_⟩
  intro i hi eq
  have lo : 512 ≤ nodeAt i.val 15 := (cap_level i 0 (by decide)).1
  rw [eq] at mem
  exact unlisted (requested hi) lo 9 1 (by decide) mem

end C20F
