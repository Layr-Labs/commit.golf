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
    (pc : At 33 s) (h : MarkInv k j s) (m : Marks s gs)
    (lt : j < k) (lim : k ≤ 16777216) :
    Reaches o s (fun v => At 35 v ∧ MarkInv k (j+1) v ∧ Marks v gs ∧ high s v) := by
  have ok : linearOK s bump := by
    simp only [bump,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  apply (fixedStraight pc bump_code ok).reaches.imp
  rintro _ ⟨pv,rfl⟩
  refine ⟨pv,⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.tag,?_,?_,⟨gs,m⟩⟩,m,fun _ _ => rfl⟩
  · exact (congrArg (· + signExtend12 8) h.ptr).trans (addr8 j)
  · exact (congrArg (· + signExtend12 4095) h.left).trans (sub1 k j lt lim)

theorem mark_latch (o : Oracle) {s : MachineState} {k j : Nat} {gs : List Nat}
    (pc : At 35 s) (h : MarkInv k j s) (m : Marks s gs)
    (lt : j ≤ k) (lim : k ≤ 16777216) :
    Reaches o s (fun t => At (if j=k then 36 else 11) t ∧ MarkInv k j t ∧ Marks t gs ∧ high s t) := by
  apply (fixedOrd (i := .BNE .x2 .x0 8096) (t := execInstrBr s (.BNE .x2 .x0 8096))
    pc rfl (by simp) rfl).reaches.imp
  rintro _ rfl
  have eq : s.getReg .x2 = s.getReg .x0 ↔ j=k := by
    rw [h.left]
    change w (k-j) = 0#64 ↔ _
    constructor
    · intro e
      have he := congrArg BitVec.toNat e
      change (k-j)%18446744073709551616 = 0 at he; omega
    · intro e; rw [e,Nat.sub_self]
  have keep (x : Word) : MarkInv k j (s.setPC x) :=
    ⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.tag,h.ptr,h.left,⟨gs,m⟩⟩
  have flags (x : Word) : Marks (s.setPC x) gs := m
  simp only [execInstrBr,bne_iff_ne,ne_eq,eq]
  by_cases same : j=k
  · subst j; simp only [not_true_eq_false,↓reduceIte]
    exact ⟨pc_next pc (by decide),keep _,flags _,fun _ _ => rfl⟩
  · simp only [same,not_false_eq_true,↓reduceIte]
    exact ⟨pc_branch pc (signExtend13 8096) rfl rfl,keep _,flags _,fun _ _ => rfl⟩

theorem mark_iteration (o : Oracle) {s : MachineState} {k j : Nat} {gs : List Nat} {i : Index}
    (pc : At 11 s) (h : MarkInv k j s) (m : Marks s gs)
    (lt : j < k) (lim : k ≤ 16777216) (idx : wordAt s (17179869184+8*j) = bv i.val) :
    Reaches o s (fun t => At (if j+1=k then 36 else 11) t ∧ MarkInv k (j+1) t ∧
      Marks t (gs++[c4Group i]) ∧ high s t) := by
  refine (group_read o pc h m lt lim idx).bind ?_
  rintro t ⟨pt,ht,mt,reg,ft⟩
  refine (group_walk o pt ht mt lim reg).bind ?_
  rintro u ⟨pu,hu,mu,fu⟩
  refine (bump_mark o pu hu mu lt lim).bind ?_
  rintro v ⟨pv,hv,mv,fv⟩
  apply (mark_latch o pv hv mv lt lim).imp
  rintro z ⟨pz,hz,mz,fz⟩
  refine ⟨pz,hz,?_,high_trans ft (high_trans fu (high_trans fv fz))⟩
  intro d n hd b
  rw [mz _ _ hd b]
  simp [capIsMarked,Bool.or_comm]

theorem mark_all (o : Oracle) {s : MachineState} {k j : Nat} {gs : List Nat} {xs : List Index}
    (pc : At 11 s) (h : MarkInv k j s) (m : Marks s gs)
    (lim : k ≤ 16777216) (idx : Indices s j xs) (count : j+xs.length=k) (pos : 0 < xs.length) :
    Reaches o s (fun t => At 36 t ∧ Base k t ∧ Marks t (gs++xs.map c4Group) ∧ high s t) := by
  induction xs generalizing s j gs with
  | nil => simp at pos
  | cons i xs ih =>
    rw [List.length_cons] at count
    refine (mark_iteration o (i := i) pc h m (by omega) lim (idx 0 (by simp))).bind ?_
    rintro v ⟨pv,hv,mv,fv⟩
    rw [List.map_cons,← List.singleton_append,← List.append_assoc]
    by_cases done : xs.length=0
    · rw [ite_eq_left (by omega : j+1=k)] at pv
      rw [List.eq_nil_of_length_eq_zero done,List.map_nil,List.append_nil]
      exact ⟨0,0,0,v,⟨pv,hv.toBase,mv,fv⟩,fun _ => by simp [Execution.charge]⟩
    rw [ite_eq_right (by omega : j+1≠k)] at pv
    have next : Indices v (j+1) xs := idx.tail.move (by omega) (fun z lo _ => fv z (by omega))
    apply (ih pv hv mv next (by omega) (by omega)).imp
    rintro t ⟨pt,bt,mt,ft⟩
    exact ⟨pt,bt,mt,high_trans fv ft⟩

end C20B
