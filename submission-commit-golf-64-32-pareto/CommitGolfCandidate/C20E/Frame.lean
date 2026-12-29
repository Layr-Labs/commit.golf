import CommitGolfCandidate.C20E.Initial
import CommitGolfCandidate.C20E.Save
import CommitGolfCandidate.C20E.DFS
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open C19B.Op (Marks lvl_lt)
open C20B (Queue)
set_option maxHeartbeats 2600000

theorem queue_frame {s t : MachineState} {a : Nat} {ns : List Nat}
    (h : Queue s a ns) (lo : 8192 ≤ a) (hi : a+2*ns.length ≤ 8704) (al : a%2=0)
    (mem : ∀ x, 8192 ≤ x → x < 8704 → t.getByte (bv x) = s.getByte (bv x)) :
    Queue t a ns := by
  induction ns generalizing a with
  | nil => trivial
  | cons n ns ih =>
    rw [Queue] at h ⊢
    rw [List.length_cons] at hi
    refine ⟨?_,ih h.2 (by omega) (by omega) (by omega)⟩
    rw [← h.1,getHalfword_bytes _ al (by omega),getHalfword_bytes _ al (by omega),
      mem _ lo (by omega),mem _ (by omega) (by omega)]

theorem byte_move {s t : MachineState} {x : Nat} (h : x < W64)
    (e : t.getMem (bv (8*(x/8))) = s.getMem (bv (8*(x/8)))) :
    t.getByte (bv x) = s.getByte (bv x) := by
  rw [getByte_bv _ h,getByte_bv _ h,show x-x%8=8*(x/8) by omega,e]

theorem Saved.move {f : Nat → Digest} {g : List Nat} {s t : MachineState}
    (h : Saved f g s) (bound : ∀ n ∈ g, 512 ≤ n ∧ n < 1024)
    (e : ∀ x, 512 ≤ x → (x < 4096 ∨ 4304 ≤ x) → x < 49152 → t.getByte (bv x) = s.getByte (bv x)) :
    Saved f g t := by
  constructor
  · intro n a b;unfold flagAt;rw [e _ (by omega) (Or.inl (by omega)) (by omega)];exact h.marks n a b
  · intro n hn
    have b := bound n hn
    apply Eq.trans _ (h.values n hn)
    apply nw_copy <;> unfold addr <;> try omega
    intro j hj;apply e <;> first | exact Or.inr (by omega) | omega

theorem Put.saved {f : Nat → Digest} {g : List Nat} {s t : MachineState} {n : Nat}
    (p : Put s t n) (value : nw s 128 4 = (f n).toNat)
    (a : 512 ≤ n) (b : n < 1024) (h : Saved f g s) (bound : ∀ m ∈ g, 512 ≤ m ∧ m < 1024) :
    Saved f (n::g) t := by
  constructor
  · intro m lo hi
    by_cases eq : m=n
    · subst m;exact iff_of_true p.flag (by simp)
    · rw [List.mem_cons,or_iff_right eq,← h.marks m lo hi]
      unfold flagAt;rw [p.other _ (by omega) (by omega) (.inl (by unfold addr;omega))]
  · intro m hm
    by_cases eq : m=n
    · subst m;exact p.cell.trans value
    · have mem := (List.mem_cons.mp hm).resolve_left eq
      have lim := bound m mem
      apply Eq.trans _ (h.values m mem)
      apply nw_copy <;> unfold addr <;> try omega
      intro j hj;apply p.other <;> first | omega | unfold addr;omega

/-- Memory shared by the record and cap loops. -/
structure Locked (f : Nat → Digest) (p : Positions) (s : MachineState) : Prop where
  marks : Marks s (sortedGroups p)
  root : nw s 4294971392 4 = (f 1).toNat

theorem Locked.move {f : Nat → Digest} {p : Positions} {s t : MachineState}
    (h : Locked f p s)
    (flags : ∀ x, 1024 ≤ x → x < 2048 → t.getByte (bv x) = s.getByte (bv x))
    (root : ∀ x, 4294971392 ≤ x → x < 4294971424 → t.getByte (bv x) = s.getByte (bv x)) :
    Locked f p t := by
  constructor
  · intro d n hd b
    exact (flags (1024+n) (by omega) (by have := lvl_lt b;omega)).trans (h.marks _ _ hd b)
  · exact (nw_copy (by decide) (by decide) (by decide) (by decide)
      (fun j hj => root (4294971392+j) (by omega) (by omega))).trans h.root

structure Incoming (m : Message) (s : MachineState) (j : Nat)
    {p : Positions} (xs : List {i // i ∈ p}) : Prop where
  index : ∀ k (hk : k < xs.length), s.getMem (bv (ix (j+k))) = bv xs[k].val.val
  value : ∀ k (hk : k < xs.length), ∀ u < 32,
    (s.getMem (bv (valptr (j+k)+8*u))).toNat = (m xs[k].val).toNat/2^(64*u)%2^64

theorem Incoming.tail {m : Message} {s t : MachineState} {j : Nat} {p : Positions}
    {i : {i // i ∈ p}} {xs : List {i // i ∈ p}}
    (h : Incoming m s j (i::xs)) (lim : j+(i::xs).length ≤ 16777216)
    (e : ∀ a, a%8=0 → 49152 ≤ a → a+8 ≤ proofBase → (a+8 ≤ valptr j ∨ valptr j+256 ≤ a) →
      t.getMem (bv a) = s.getMem (bv a)) :
    Incoming m t (j+1) xs := by
  rw [List.length_cons] at lim
  constructor
  · intro k hk
    have v := h.index (k+1) (by simp;omega)
    rw [List.getElem_cons_succ,show j+(k+1)=j+1+k by omega] at v
    rw [e,v] <;> simp only [ix,valptr,proofBase] <;> omega
  · intro k hk u hu
    have v := h.value (k+1) (by simp;omega) u hu
    rw [List.getElem_cons_succ,show j+(k+1)=j+1+k by omega] at v
    rw [e,v] <;> simp only [valptr,proofBase] <;> omega

end C20E
