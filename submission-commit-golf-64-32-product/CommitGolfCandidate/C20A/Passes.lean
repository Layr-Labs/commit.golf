import CommitGolfCandidate.C20A.Pair
import CommitGolfCandidate.C20A.Prefix
import CommitGolfCandidate.C20A.TileCode

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

attribute [local irreducible] rd put
variable {b : Ctx} {msg : MessageAt} {tree : Tree} {m : Mem} {s l g : Nat}

theorem Record.finish (p : Record b msg tree m s l g) (h : Salted b msg m l)
    (lt : l < s) (lim : s ≤ 16777216) (gl : g ≤ 262144) :
    Record b msg tree (finishLeaf b m l) s (l+1) g := by
  have tags := tagFrame m l
  have p' := p.entry tags (by unfold msgAt;omega) (by unfold msgAt;omega) (by unfold msgAt;omega)
  obtain ⟨own,frame⟩ := finishSpec h
  refine ⟨(frame.read (by unfold spanAt;omega)).trans p'.pad,?_,?_,?_⟩
  · intro i hi bound
    exact frame.literal (p'.raw i hi bound) (by unfold msgAt spanAt;omega)
  · intro i hi
    by_cases eq : i=l
    · subst i;exact own
    exact frame.saved (p'.past i (by omega)) (by unfold spanAt;omega)
  · intro i hi
    exact frame.node (p'.level i hi) (by unfold spanAt nodeAt;omega)

theorem futureSalt {n : Nat} (h : Salted b msg m l) (pre : Salted b msg m n)
    (lt : l < n) (lim : n < 16777216) : Salted b msg (finishLeaf b m l) n := by
  exact (finishSpec h).2.salted ((tagFrame m l).salted pre (by unfold msgAt;omega))
    (by unfold msgAt spanAt;omega)

theorem firstMapD (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat)
    (ht : t ≤ 4094) (hj : j ≤ 8191) :
    Maps b t j firstOps (pass1 b msg tree t j) (pass1 b msg tree t (j+1)) := by
  rintro d ⟨eq,p,prev⟩
  obtain ⟨q,own,e⟩ := firstStep b msg t j (by omega) hj d (p.raw _ le_rfl (by omega))
  refine ⟨q.trans eq,(p.drop _ (by omega)).entry e (by unfold msgAt;omega)
    (by unfold msgAt;omega) (by unfold msgAt;omega),?_⟩
  intro n lo hi
  by_cases hn : n=4096*t+j
  · subst n;exact own
  exact e.mixed (prev n lo (by omega)) (by unfold msgAt;omega)

theorem secondMapD (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat)
    (ht : t ≤ 4094) (hj : j ≤ 8191) :
    Maps b t j coinOps (pass2D b msg tree t j) (pass2D b msg tree t (j+1)) := by
  rintro d ⟨eq,p,todo',prev⟩
  obtain ⟨q,own,e⟩ := coinStep b msg t j (by omega) (by omega) d (todo' _ le_rfl (by omega)) eq
  refine ⟨by omega,p.entry e (by unfold msgAt;omega)
    (by unfold msgAt;omega) (by unfold msgAt;omega),?_,?_⟩
  · intro n lo hi
    exact e.mixed (todo' n (by omega) hi) (by unfold msgAt;omega)
  · intro n lo hi
    by_cases hn : n=4096*t+j
    · subst n;exact own
    exact e.salted (prev n lo (by omega)) (by unfold msgAt;omega)

theorem thirdMapD (b : Ctx) (msg : MessageAt) (tree : Tree) (L g t j : Nat)
    (ht : t ≤ 4095) (hj : j ≤ 2047) (hL : 4096*t+2*j+2 ≤ L) (hL2 : L ≤ 16777216)
    (hg : g ≤ 262144) :
    Maps b t j pairOps (pass3D b msg tree L g t j) (pass3D b msg tree L g t (j+1)) := by
  rintro d ⟨eq,p,rem⟩
  obtain ⟨em,eq'⟩ := pairStep b t j ht hj d
  have u := rem (4096*t+2*j) le_rfl (by omega)
  have v := futureSalt u (rem (4096*t+2*j+1) (by omega) (by omega)) (by omega) (by omega)
  unfold pass3D
  rw [em,show 4096*t+2*(j+1)=4096*t+2*j+1+1 by omega]
  refine ⟨eq'.trans eq,(p.finish u (by omega) (by omega) (by omega)).finish v
    (by omega) (by omega) (by omega),?_⟩
  intro n lo hi
  exact futureSalt v (futureSalt u (rem n (by omega) hi) (by omega) (by omega)) (by omega) (by omega)

theorem tailMap {b : Ctx} {t r : Nat} {ops : List Act} {P Q : Inv}
    (h : Maps b t r ops P Q) : Maps b t 0 (ops.map (subAct 0 r)) P Q := by
  intro d hd
  rw [play_subAct, show 0 * 0 + r = r by omega]
  exact h d hd

theorem firstMapG (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat)
    (ht : t ≤ 4094) (hj : j ≤ 8191) :
    Maps b t j firstOps (gPass1 b msg tree t j) (gPass1 b msg tree t (j+1)) := by
  rintro d ⟨eq,p,prev⟩
  obtain ⟨q,own,e⟩ := firstStep b msg t j (by omega) hj d (p.raw _ le_rfl (by omega))
  refine ⟨q.trans eq,(p.drop _ (by omega)).entry e (by unfold msgAt;omega)
    (by unfold msgAt;omega) (by unfold msgAt;omega),?_⟩
  intro n hi
  by_cases hn : n=4096*t+j
  · subst n;exact own
  exact e.mixed (prev n (by omega)) (by unfold msgAt;omega)

theorem secondMapG (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat)
    (ht : t ≤ 4092) (hj : j ≤ 16383) :
    Maps b t j coinOps (gPass2 b msg tree t j) (gPass2 b msg tree t (j+1)) := by
  rintro d ⟨eq,p,todo',prev⟩
  obtain ⟨q,own,e⟩ := coinStep b msg t j (by omega) (by omega) d (todo' _ le_rfl (by omega)) eq
  refine ⟨by omega,p.entry e (by unfold msgAt;omega)
    (by unfold msgAt;omega) (by unfold msgAt;omega),?_,?_⟩
  · intro n lo hi
    exact e.mixed (todo' n (by omega) hi) (by unfold msgAt;omega)
  · intro n hi
    by_cases hn : n=4096*t+j
    · subst n;exact own
    exact e.salted (prev n (by omega)) (by unfold msgAt;omega)

end C20A
