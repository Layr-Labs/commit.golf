import CommitGolfCandidate.C20A.Mask

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! A completed upper band keeps every previously written descendant.
Only the new node may change in Wave 1B's uniform binary compression tree. -/
attribute [local irreducible] rd put

def Known (tree : Tree) (m : Mem) (n : Nat) := Node tree m n

structure Band (b : Ctx) (msg : MessageAt) (tree : Tree) (n : Nat) (m : Mem) (q : Nat) : Prop where
  endTape : q = 16777216
  pad : rd m 32 240 = 0
  saved : ∀ i, i < 16777216 → Saved b msg m i
  heap : ∀ j, n ≤ j → j < 524288 → Known tree m j

structure Layer (b : Ctx) (msg : MessageAt) (tree : Tree) (n i : Nat) (m : Mem) (q : Nat) : Prop where
  below : Band b msg tree (2*n) m q
  done : ∀ j, n ≤ j → j < n+i → Known tree m j

variable {b : Ctx} {msg : MessageAt} {tree : Tree} {m y : Mem} {q n i : Nat}

theorem Layer.close (p : Layer b msg tree n n m q) : Band b msg tree n m q := by
  refine ⟨p.below.endTape,p.below.pad,p.below.saved,?_⟩
  intro j lo hi
  by_cases ge : 2*n ≤ j
  · exact p.below.heap _ ge hi
  exact p.done _ lo (by omega)

theorem simpleStart (b : Ctx) (msg : MessageAt) (tree : Tree) (n : Nat) :
    Maps b 0 0 [] (Band b msg tree (2*n)) (Layer b msg tree n 0) := by
  intro d p
  exact ⟨p,fun _ _ _ => by omega⟩

structure Produced (m y : Mem) (n : Nat) (v : Dg) : Prop where
  node : rd y (nodeAt n) 256 = v
  frame : Frame m y (nodeAt n) (nodeAt n+32)

theorem Layer.update (p : Layer b msg tree n i m q) (bound : n ≤ 131072) (hi : i < n)
    (r : Produced m y (n+i) (tree (n+i))) : Layer b msg tree n (i+1) y q := by
  have f := r.frame
  have old : ∀ j, j ≠ n+i → Known tree m j → Known tree y j := by
    rintro j ne e
    exact f.node e (by unfold nodeAt; omega)
  refine ⟨⟨p.below.endTape,?_,?_,?_⟩,?_⟩
  · rw [f.read (by unfold nodeAt; omega), p.below.pad]
  · intro j hj
    exact f.saved (p.below.saved j hj) (by unfold leafLo nodeAt; omega)
  · intro j lo lim
    exact old j (by omega) (p.below.heap _ lo lim)
  · intro j lo lim
    by_cases e : j=n+i
    · subst j; exact r.node
    exact old j e (p.done _ lo (by omega))

theorem Layer.kids (p : Layer b msg tree n i m q) (bound : n ≤ 131072) (hi : i < n) :
    rd m (nodeAt (2*(n+i))) 256 = tree (2*(n+i)) ∧
    rd m (nodeAt (2*(n+i))+32) 256 = tree (2*(n+i)+1) := by
  rw [show nodeAt (2*(n+i))+32 = nodeAt (2*(n+i)+1) by unfold nodeAt; omega]
  exact ⟨p.below.heap _ (by omega) (by omega), p.below.heap _ (by omega) (by omega)⟩

end C20A
