import CommitGolfCandidate.C20A.Mask

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! A completed upper band keeps every previously written descendant.
Only the new node and the private 32-byte scratch block may change. -/
attribute [local irreducible] rd put

/-- Right children of hardened parents keep the parent's first-call tag in their top
16 bits; only their low 240 bits are tracked. -/
def TagC (n : Nat) : Prop := n % 2 = 1 ∧ 512 ≤ n ∧ n < 131072
instance (n : Nat) : Decidable (TagC n) := by unfold TagC; infer_instance

def Known (tree : Tree) (m : Mem) (n : Nat) :=
  (if TagC n then rd m (nodeAt n) 240 = (tree n).extractLsb' 0 240 else Node tree m n) ∧ Clean (tree n)

theorem Known.ofNode {tree : Tree} {m : Mem} {n : Nat} (h : Node tree m n) (c : Clean (tree n)) :
    Known tree m n := by
  refine ⟨?_,c⟩
  split
  · simpa using part h 0 (by decide)
  · exact h

theorem Known.frame {tree : Tree} {m m' : Mem} {a z n : Nat} (e : Frame m m' a z)
    (h : Known tree m n) (dis : nodeAt n + 32 ≤ a ∨ z ≤ nodeAt n) : Known tree m' n := by
  refine ⟨?_,h.2⟩
  have h1 := h.1
  by_cases t : TagC n
  · simp only [t,if_true] at h1 ⊢
    rw [e.read (by omega)];exact h1
  · simp only [t,if_false] at h1 ⊢
    exact e.node h1 dis

theorem Known.tagged {tree : Tree} {m m' : Mem} {n : Nat}
    (e : Frame m m' (nodeAt n + 30) (nodeAt n + 32)) (t : TagC n)
    (h : Known tree m n) : Known tree m' n := by
  refine ⟨?_,h.2⟩
  have h1 := h.1
  simp only [t,if_true] at h1 ⊢
  rw [e.read (by omega)];exact h1

structure Band (b : Ctx) (msg : MessageAt) (tree : Tree) (n : Nat) (m : Mem) (q : Nat) : Prop where
  endTape : q = 16777216
  pad : rd m 32 240 = 0
  saved : ∀ i, i < 16777216 → Saved b msg m i
  heap : ∀ j, n ≤ j → j < 524288 → Known tree m j

structure Layer (b : Ctx) (msg : MessageAt) (tree : Tree) (n h i : Nat) (m : Mem) (q : Nat) : Prop where
  below : Band b msg tree (2*n) m q
  done : ∀ j, n ≤ j → j < n+i → Known tree m j
  tag : h ≠ 0 → rd m 62 16 = BitVec.ofNat 16 (h+257)

variable {b : Ctx} {msg : MessageAt} {tree : Tree} {m y : Mem} {q n i h : Nat}

theorem Layer.close (p : Layer b msg tree n h n m q) : Band b msg tree n m q := by
  refine ⟨p.below.endTape,p.below.pad,p.below.saved,?_⟩
  intro j lo hi
  by_cases ge : 2*n ≤ j
  · exact p.below.heap _ ge hi
  exact p.done _ lo (by omega)

theorem simpleStart (b : Ctx) (msg : MessageAt) (tree : Tree) (n : Nat) :
    Maps b 0 0 [] (Band b msg tree (2*n)) (Layer b msg tree n 0 0) := by
  intro d p
  exact ⟨p,fun _ _ _ => by omega,fun h => False.elim (h rfl)⟩

theorem hardStart (b : Ctx) (msg : MessageAt) (tree : Tree) (n h : Nat) (hh : h ≤ 16) :
    Maps b 0 0 (headerOps h) (Band b msg tree (2*n)) (Layer b msg tree n h 0) := by
  intro d p
  simp only [play,List.foldl_cons,List.foldl_nil,tick,headerOps,
    val_con (n:=62) (by decide),val_con (n:=h+257) (by unfold modulus;omega)]
  have f : Frame d.m (put d.m 62 (BitVec.ofNat 16 (h+257))) 62 64 := Frame.write le_rfl (by decide)
  refine ⟨⟨p.endTape,(f.read (by decide)).trans p.pad,?_,?_⟩,fun _ _ _ => by omega,fun _ => selfRead _ _ _⟩
  · intro j hi
    exact f.saved (p.saved j hi) (by unfold spanAt;omega)
  · intro j lo hi
    exact (p.heap j lo hi).frame f (by unfold nodeAt;omega)

structure Produced (m y : Mem) (n : Nat) (v : Dg) : Prop where
  node : rd y (nodeAt n) 256 = v
  clean : Clean v
  frame : ∃ z0 z, (z0 = m ∨ (TagC (2*n+1) ∧
      Frame m z0 (nodeAt (2*n+1)+30) (nodeAt (2*n+1)+32))) ∧
    Frame z0 z 0 32 ∧ Frame z y (nodeAt n) (nodeAt n+32)

theorem Layer.update (p : Layer b msg tree n h i m q) (bound : n ≤ 131072) (hi : i < n)
    (r : Produced m y (n+i) (tree (n+i))) : Layer b msg tree n h (i+1) y q := by
  obtain ⟨z0,z,t,a,f⟩ := r.frame
  have far0 : ∀ (k : Nat), 8*k+256 ≤ 8*nodeAt 0 → rd z0 k 256 = rd m k 256 ∧ rd z0 k 16 = rd m k 16 ∧
      rd z0 k 240 = rd m k 240 ∧ rd z0 k 64 = rd m k 64 := by
    intro k hk
    rcases t with e|⟨_,t⟩
    · subst e;exact ⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨t.read (by unfold nodeAt at *;omega),t.read (by unfold nodeAt at *;omega),
        t.read (by unfold nodeAt at *;omega),t.read (by unfold nodeAt at *;omega)⟩
  have frame0 : ∀ j, j ≠ n+i → Known tree m j → Known tree z0 j := by
    intro j _ kj
    rcases t with e|⟨tc,t⟩
    · subst e;exact kj
    · by_cases ej : j = 2*(n+i)+1
      · subst ej;exact kj.tagged t tc
      · exact kj.frame t (by unfold nodeAt;omega)
  have old : ∀ j, j ≠ n+i → Known tree m j → Known tree y j := by
    intro j ne kj
    exact ((frame0 j ne kj).frame a (by unfold nodeAt;omega)).frame f (by unfold nodeAt;omega)
  refine ⟨⟨p.below.endTape,?_,?_,?_⟩,?_,?_⟩
  · rw [f.read (by unfold nodeAt;omega),a.read (by omega),(far0 32 (by unfold nodeAt;omega)).2.2.1,p.below.pad]
  · intro j hj
    have s0 : Saved b msg z0 j := by
      rcases t with e|⟨_,t⟩
      · subst e;exact p.below.saved j hj
      · exact t.saved (p.below.saved j hj) (by unfold spanAt nodeAt;omega)
    exact f.saved (a.saved s0 (by unfold spanAt;omega)) (by unfold spanAt nodeAt;omega)
  · intro j lo lim
    exact old j (by omega) (p.below.heap _ lo lim)
  · intro j lo lim
    by_cases e : j=n+i
    · subst j;exact Known.ofNode r.node r.clean
    exact old j e (p.done _ lo (by omega))
  · intro pos
    rw [f.read (by unfold nodeAt;omega),a.read (by omega),(far0 62 (by unfold nodeAt;omega)).2.1,p.tag pos]

theorem Layer.kids (p : Layer b msg tree n h i m q) (bound : n ≤ 131072) (hi : i < n) :
    rd m (nodeAt (2*(n+i))) 256 = tree (2*(n+i)) ∧
    rd m (nodeAt (2*(n+i))+32) 240 = (tree (2*(n+i)+1)).extractLsb' 0 240 := by
  rw [show nodeAt (2*(n+i))+32 = nodeAt (2*(n+i)+1) by unfold nodeAt;omega]
  have l := (p.below.heap (2*(n+i)) (by omega) (by omega)).1
  have r := (p.below.heap (2*(n+i)+1) (by omega) (by omega)).1
  have nl : ¬ TagC (2*(n+i)) := by unfold TagC;omega
  simp only [nl,if_false] at l
  refine ⟨l,?_⟩
  by_cases t : TagC (2*(n+i)+1)
  · simp only [t,if_true] at r;exact r
  · simp only [t,if_false] at r;simpa using part r 0 (by decide)

theorem Layer.kidsExact (p : Layer b msg tree n h i m q) (bound : n ≤ 131072) (hi : i < n)
    (nt : ¬ TagC (2*(n+i)+1)) :
    rd m (nodeAt (2*(n+i))) 256 = tree (2*(n+i)) ∧
    rd m (nodeAt (2*(n+i))+32) 256 = tree (2*(n+i)+1) ∧ Clean (tree (2*(n+i)+1)) := by
  rw [show nodeAt (2*(n+i))+32 = nodeAt (2*(n+i)+1) by unfold nodeAt;omega]
  have l := (p.below.heap (2*(n+i)) (by omega) (by omega))
  have r := (p.below.heap (2*(n+i)+1) (by omega) (by omega))
  have nl : ¬ TagC (2*(n+i)) := by unfold TagC;omega
  have l1 := l.1
  have r1 := r.1
  simp only [nl,if_false] at l1
  simp only [nt,if_false] at r1
  exact ⟨l1,r1,r.2⟩

end C20A
