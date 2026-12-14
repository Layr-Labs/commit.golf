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

def Known (tree : Tree) (m : Mem) (n : Nat) := Node tree m n ∧ Clean (tree n)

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
    exact f.saved (p.saved j hi) (by unfold outAt;omega)
  · intro j lo hi
    obtain ⟨x,y⟩ := p.heap j lo hi
    exact ⟨f.node x (by unfold nodeAt;omega),y⟩

structure Produced (m y : Mem) (n : Nat) (v : Dg) : Prop where
  node : rd y (nodeAt n) 256 = v
  clean : Clean v
  frame : ∃ z, Frame m z 0 32 ∧ Frame z y (nodeAt n) (nodeAt n+32)

theorem Layer.update (p : Layer b msg tree n h i m q) (bound : n ≤ 131072) (hi : i < n)
    (r : Produced m y (n+i) (tree (n+i))) : Layer b msg tree n h (i+1) y q := by
  obtain ⟨z,a,f⟩ := r.frame
  have old : ∀ j, j ≠ n+i → Known tree m j → Known tree y j := by
    rintro j ne ⟨e,c⟩
    exact ⟨f.node (a.node e (by unfold nodeAt;omega)) (by unfold nodeAt;omega),c⟩
  refine ⟨⟨p.below.endTape,?_,?_,?_⟩,?_,?_⟩
  · rw [f.read (by unfold nodeAt;omega),a.read (by omega),p.below.pad]
  · intro j hj
    exact f.saved (a.saved (p.below.saved j hj) (by unfold outAt;omega)) (by unfold outAt nodeAt;omega)
  · intro j lo lim
    exact old j (by omega) (p.below.heap _ lo lim)
  · intro j lo lim
    by_cases e : j=n+i
    · subst j;exact ⟨r.node,r.clean⟩
    exact old j e (p.done _ lo (by omega))
  · intro pos
    rw [f.read (by unfold nodeAt;omega),a.read (by omega),p.tag pos]

theorem Layer.kids (p : Layer b msg tree n h i m q) (bound : n ≤ 131072) (hi : i < n) :
    rd m (nodeAt (2*(n+i))) 256 = tree (2*(n+i)) ∧
    rd m (nodeAt (2*(n+i))+32) 256 = tree (2*(n+i)+1) ∧ Clean (tree (2*(n+i)+1)) := by
  rw [show nodeAt (2*(n+i))+32 = nodeAt (2*(n+i)+1) by unfold nodeAt;omega]
  exact ⟨(p.below.heap _ (by omega) (by omega)).1,p.below.heap _ (by omega) (by omega)⟩

end C20A
