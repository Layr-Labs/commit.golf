import CommitGolfCandidate.C20B.MarkStep
import CommitGolfCandidate.C20B.DFS

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048


theorem bump_mark (o : Oracle) {s : MachineState} {k j : Nat} {gs : List Nat}
    (pc : At 20 s) (h : MarkInv k j s) (m : LowMarks s gs) (ne : gs ≠ [])
    (lt : j < k) (lim : k ≤ 16777216) :
    Reaches o s (fun v => At 21 v ∧ MarkInv k (j+1) v ∧ LowMarks v gs ∧ high s v) := by
  have ok : linearOK s bumpE := by
    simp only [bumpE,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  apply (fixedStraight pc bumpE_code ok).reaches.imp
  rintro _ ⟨pv,rfl⟩
  refine ⟨pv,⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.tag,?_,h.left,⟨gs,m,fun _ => ne⟩⟩,m,
    fun _ _ => rfl⟩
  exact (congrArg (· + signExtend12 8) h.ptr).trans (addr8 j)

theorem mark_latch (o : Oracle) {s : MachineState} {k j : Nat} {gs : List Nat}
    (pc : At 21 s) (h : MarkInv k j s) (m : LowMarks s gs)
    (lt : j ≤ k) (lim : k ≤ 16777216) :
    Reaches o s (fun t => At (if j=k then 22 else 15) t ∧ MarkInv k j t ∧ LowMarks t gs ∧ high s t) := by
  apply (fixedOrd (i := .BNE .x1 .x2 8168) (t := execInstrBr s (.BNE .x1 .x2 8168))
    pc rfl (by simp) rfl).reaches.imp
  rintro _ rfl
  have eq : s.getReg .x1 = s.getReg .x2 ↔ j=k := by
    rw [h.ptr,h.left]
    constructor
    · intro e
      have he := congrArg BitVec.toNat e
      simp only [w,BitVec.toNat_ofNat,two_pow_64] at he; omega
    · intro e; rw [e]
  have keep (x : Word) : MarkInv k j (s.setPC x) := by
    obtain ⟨g,mg,ne⟩ := h.flags
    exact ⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.tag,h.ptr,h.left,⟨g,mg,ne⟩⟩
  have flags (x : Word) : LowMarks (s.setPC x) gs := m
  simp only [execInstrBr,bne_iff_ne,ne_eq,eq]
  by_cases same : j=k
  · subst j; simp only [not_true_eq_false,↓reduceIte]
    exact ⟨pc_next pc (by decide),keep _,flags _,fun _ _ => rfl⟩
  · simp only [same,not_false_eq_true,↓reduceIte]
    exact ⟨pc_branch pc (signExtend13 8168) rfl rfl,keep _,flags _,fun _ _ => rfl⟩

theorem mark_iteration (o : Oracle) {s : MachineState} {k j : Nat} {gs : List Nat} {i : Index}
    (pc : At 15 s) (h : MarkInv k j s) (m : LowMarks s gs)
    (lt : j < k) (lim : k ≤ 16777216) (idx : wordAt s (17179869184+8*j) = bv i.val) :
    Reaches o s (fun t => At (if j+1=k then 22 else 15) t ∧ MarkInv k (j+1) t ∧
      LowMarks t (gs++[c4Group i]) ∧ high s t) := by
  refine (group_read o pc h m lt lim idx).bind ?_
  rintro t ⟨pt,ht,mt,reg,ft⟩
  refine (group_walk o pt ht mt lim reg).bind ?_
  rintro u ⟨pu,hu,mu,fu⟩
  refine (bump_mark o pu hu mu (List.cons_ne_nil _ _) lt lim).bind ?_
  rintro v ⟨pv,hv,mv,fv⟩
  apply (mark_latch o pv hv mv lt lim).imp
  rintro z ⟨pz,hz,mz,fz⟩
  refine ⟨pz,hz,⟨?_,mz.2.1,?_⟩,high_trans ft (high_trans fu (high_trans fv fz))⟩
  · intro d n hd b
    rw [mz.1 _ _ hd b]
    simp [capIsMarked,Bool.or_comm]
  · intro g hg
    exact mz.2.2 g (by simp at hg ⊢; tauto)

theorem mark_all (o : Oracle) {s : MachineState} {k j : Nat} {gs : List Nat} {xs : List Index}
    (pc : At 15 s) (h : MarkInv k j s) (m : LowMarks s gs)
    (lim : k ≤ 16777216) (idx : Indices s j xs) (count : j+xs.length=k) (pos : 0 < xs.length) :
    Reaches o s (fun t => At 22 t ∧ MarkInv k k t ∧ LowMarks t (gs++xs.map c4Group) ∧ high s t) := by
  induction xs generalizing s j gs with
  | nil => simp at pos
  | cons i xs ih =>
    rw [List.length_cons] at count
    rw [List.map_cons,← List.singleton_append,← List.append_assoc]
    by_cases done : xs.length=0
    · rw [List.eq_nil_of_length_eq_zero done,List.map_nil,List.append_nil]
      apply (mark_iteration o (i := i) pc h m (by omega) lim (idx 0 (by simp))).imp
      rintro v ⟨pv,hv,mv,fv⟩
      rw [ite_eq_left (by omega : j+1=k)] at pv
      rw [show j+1 = k by omega] at hv
      exact ⟨pv,hv,mv,fv⟩
    refine (mark_iteration o (i := i) pc h m (by omega) lim (idx 0 (by simp))).bind ?_
    rintro v ⟨pv,hv,mv,fv⟩
    rw [ite_eq_right (by omega : j+1≠k)] at pv
    have next : Indices v (j+1) xs := idx.tail.move (by omega) (fun z lo _ => fv z (by omega))
    apply (ih pv hv mv next (by omega) (by omega)).imp
    rintro t ⟨pt,bt,mt,ft⟩
    exact ⟨pt,bt,mt,high_trans fv ft⟩

/-- The derivation block after the loop completes the marking. -/
theorem derive_marks (o : Oracle) {s : MachineState} {k : Nat} {gs : List Nat}
    (pc : At 22 s) (h : Base k s) (m : LowMarks s gs) (lim : k ≤ 16777216) :
    Reaches o s (fun t => At 144 t ∧ Base k t ∧ WideMarks t gs ∧ high s t) := by
  obtain ⟨ok,base,full,hmem⟩ := derived h m lim
  have run := fixedStraight (o := o) pc fill_code ok
  rw [fill_len.1] at run
  apply run.reaches.imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,base,full,hmem⟩

end C20B
