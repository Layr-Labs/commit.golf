import CommitGolfCandidate.C20E.Heap
import CommitGolfCandidate.C20B.DFS
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open C19B.Op (lvl parent_lvl Marks lvl_lt)
set_option maxHeartbeats 3000000

theorem root_set (p : Positions) (pos : 0 < p.card) :
    capIsMarked (sortedGroups p) 1 9 = true := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  have hi' : i.val < 16777216 := i.isLt
  have mem : (⟨i,hi⟩ : {i // i ∈ p}) ∈ ordered p := by simp [ordered]
  simp only [capIsMarked,List.any_eq_true,beq_iff_eq]
  refine ⟨c4Group i,List.mem_map.mpr ⟨⟨i,hi⟩,mem,rfl⟩,?_⟩
  change (16777216+i.val)/32768/512=1
  omega

theorem inside_cap (g : List Nat) {d n : Nat} (he : d ≤ 9) (b : lvl d n)
    (hit : capIsMarked g n d = true) :
    ∀ m ∈ capFrontierNodes g n d, m ∈ capFrontierNodes g 1 9 := by
  by_cases eq : d=9
  · subst d
    have : n=1 := by norm_num [lvl] at b;omega
    subst n;exact fun _ h => h
  have hb := parent_lvl (by omega : d < 9) b
  have par : capIsMarked g (n/2) (d+1) = true := by
    rw [cap_marked_children,Bool.or_eq_true]
    rcases indices n with ⟨_,e,_⟩|⟨_,_,e⟩
    · left;rw [e];exact hit
    · right;rw [e];exact hit
  intro m hm
  apply inside_cap g (by omega) hb par
  rw [capFrontierNodes,ite_eq_left par,List.mem_append]
  rcases indices n with ⟨_,e,_⟩|⟨_,_,e⟩
  · left;rw [e];exact hm
  · right;rw [e];exact hm
termination_by 9-d

def addr (n : Nat) := 16384 + 32*n
def Stored (f : Nat → Digest) (s : MachineState) (n : Nat) :=
  nw s (addr n) 4 = (f n).toNat

/-- At the descending loop cursor, frontier words and all higher marked
nodes are available. No predicate is imposed on untouched subtrees. -/
structure Ready (f : Nat → Digest) (g : List Nat) (s : MachineState) (j : Nat) : Prop where
  supplied : ∀ n ∈ capFrontierNodes g 1 9, Stored f s n
  computed : ∀ d n, d ≤ 9 → lvl d n → j < n → capIsMarked g n d = true → Stored f s n

theorem start_cap {f : Nat → Digest} {g : List Nat} {s : MachineState}
    (groups : ∀ n ∈ g, Stored f s n)
    (supplied : ∀ n ∈ capFrontierNodes g 1 9, Stored f s n) :
    Ready f g s 511 := by
  refine ⟨supplied,?_⟩
  intro d n hd b hn hit
  have : d = 0 := by
    unfold lvl at b
    interval_cases d <;> norm_num at b ⊢ <;> omega
  subst d
  apply groups
  simpa [capIsMarked] using hit

theorem Ready.children {f : Nat → Digest} {g : List Nat} {s : MachineState}
    {d n : Nat} (h : Ready f g s n)
    (he : d+1 ≤ 9) (b : lvl (d+1) n) (hit : capIsMarked g n (d+1) = true) :
    Stored f s (2*n) ∧ Stored f s (2*n+1) := by
  have both : lvl d (2*n) ∧ lvl d (2*n+1) := by
    unfold lvl at b ⊢
    rw [show 2^(9-d) = 2*2^(9-(d+1)) by
      rw [show 9-d=9-(d+1)+1 by omega,pow_succ,Nat.mul_comm]]
    omega
  have pos : 0 < n := lt_of_lt_of_le (by positivity) b.1
  have each (m : Nat) (br : lvl d m) (choice : m=2*n ∨ m=2*n+1) : Stored f s m := by
    cases e : capIsMarked g m d with
    | true => exact h.computed _ _ (by omega) br (by omega) e
    | false =>
      have mem : m ∈ capFrontierNodes g m d := by
        cases d <;> simp [capFrontierNodes,e]
      apply h.supplied
      apply inside_cap g he b hit
      rw [capFrontierNodes,ite_eq_left hit,List.mem_append]
      rcases choice with rfl|rfl
      · exact .inl mem
      · exact .inr mem
  exact ⟨each _ both.1 (.inl rfl),each _ both.2 (.inr rfl)⟩

theorem cap_parent {c : Compression} {d : DigestTape} {s : MachineState} {n : Nat}
    (pos : 0 < n) (lim : n < 256) (l : Stored (gradedHeap c d) s (2*n))
    (r : Stored (gradedHeap c d) s (2*n+1)) :
    (c (cin s (addr (2*n)))).toNat % 2^239 = (gradedHeap c d n).toNat := by
  have pair : cin s (addr (2*n)) =
      gradedHeap c d (2*n+1) ++ gradedHeap c d (2*n) := by
    apply BitVec.eq_of_toNat_eq
    rw [cin_nw s _ (by unfold addr;omega) (by unfold addr;omega),nw_split,
      show addr (2*n)+32=addr (2*n+1) by unfold addr;omega,app_toNat,l,r]
  have ok : 0 < n ∧ n < LENGTH := ⟨pos,lt_trans lim (by decide)⟩
  conv_rhs => rw [gradedHeap]
  have size : LENGTH = 16777216 := rfl
  have htrim : ∀ x : BitVec 256,
      x.toNat % 2 ^ 239 = ((0#17) ++ BitVec.extractLsb' 0 239 x).toNat := by
    intro x
    rw [app_toNat, BitVec.extractLsb'_toNat]
    simp
  rw [pair,dite_eq_left ok,ite_eq_right (by omega),
    ite_eq_left (by omega : n < LENGTH / 2),ite_eq_left (by omega : n < 524288),combine]
  exact htrim _

theorem cap_parent_high {c : Compression} {d : DigestTape} {n : Nat}
    (lo : 256 ≤ n) (lim : n < 512) :
    (hardParent c (hardIndex n) (gradedHeap c d (2*n)) (gradedHeap c d (2*n+1))).toNat =
      (gradedHeap c d n).toNat := by
  have ok : 0 < n ∧ n < LENGTH := ⟨by omega, lt_trans lim (by decide)⟩
  conv_rhs => rw [gradedHeap]
  rw [dite_eq_left ok, ite_eq_left (by omega)]

end C20E
