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
  have p' : Record b msg tree (tagMem m l) s l g :=
    p.entry tags (by split <;> unfold msgAt <;> omega)
      (by split <;> unfold msgAt <;> omega) (by split <;> unfold msgAt <;> omega)
  obtain ⟨own,frame⟩ := finishSpec h
  refine ⟨(frame.read (by unfold spanAt;omega)).trans p'.pad,?_,?_,?_⟩
  · intro i hi bound
    exact frame.literal (p'.raw i hi bound) (by unfold msgAt spanAt;omega)
  · intro i hi
    by_cases eq : i=l
    · subst i;exact own
    exact frame.saved (p'.past i (by omega)) (by have := span_mono (i := i) (l := l) (by omega);omega)
  · intro i hi
    obtain ⟨v,c⟩ := p'.level i hi
    exact ⟨frame.node v (by have := span_node l (262144+i);omega), c.move frame (by
      have sp := spanIn l
      unfold cellBase blockAt at *
      rcases Nat.lt_trichotomy (l/128) (i/2) with h|h|h <;> omega)⟩

theorem futureSalt {n : Nat} (h : Salted b msg m l) (pre : Salted b msg m n)
    (lt : l < n) (lim : n < 16777216) : Salted b msg (finishLeaf b m l) n := by
  have hs : Salted b msg (tagMem m l) n := (tagFrame m l).salted pre (by
    by_cases hl : l%2=0 <;> by_cases hn : n%2=0 <;> simp only [hl,hn,↓reduceIte] <;>
      unfold msgAt <;> omega)
  exact (finishSpec h).2.salted hs (by
    by_cases hn : n%2=0 <;> simp only [hn,↓reduceIte] <;> unfold msgAt spanAt <;> omega)

theorem thirdStep (b : Ctx) (msg : MessageAt) (tree : Tree) (L g t j r : Nat)
    (ht : t ≤ 4095) (hj : j ≤ 31) (hr : r < 64) (hL : 4096*t+128*j+2*r+2 ≤ L) (hL2 : L ≤ 16777216)
    (hg : g ≤ 262144) :
    Maps b t j (pairOps r) (pass3D b msg tree L g t (64*j+r)) (pass3D b msg tree L g t (64*j+r+1)) := by
  rintro d ⟨eq,p,rem⟩
  obtain ⟨em,eq'⟩ := pairStep b t j r ht hj hr d
  rw [show 4096*t+128*j+2*r = 4096*t+2*(64*j+r) by omega] at em
  have u := rem (4096*t+2*(64*j+r)) le_rfl (by omega)
  have v := futureSalt u (rem (4096*t+2*(64*j+r)+1) (by omega) (by omega)) (by omega) (by omega)
  unfold pass3D
  rw [em,show 4096*t+2*(64*j+r+1)=4096*t+2*(64*j+r)+1+1 by omega]
  refine ⟨eq'.trans eq,(p.finish u (by omega) (by omega) (by omega)).finish v
    (by omega) (by omega) (by omega),?_⟩
  intro n lo hi
  exact futureSalt v (futureSalt u (rem n (by omega) hi) (by omega) (by omega)) (by omega) (by omega)

/-- One 64-pair block of the permutation pass. -/
theorem thirdMapD (b : Ctx) (msg : MessageAt) (tree : Tree) (L g t j : Nat)
    (ht : t ≤ 4095) (hj : j ≤ 31) (hL : 4096*t+128*j+128 ≤ L) (hL2 : L ≤ 16777216)
    (hg : g ≤ 262144) :
    Maps b t j blockOps (pass3D b msg tree L g t (64*j)) (pass3D b msg tree L g t (64*(j+1))) := by
  have h := rangeMap (b := b) (t := t) (i := j) (f := pairOps)
    (P := fun k => pass3D b msg tree L g t (64*j+k)) 64
    (fun k hk => thirdStep b msg tree L g t j k ht hj hk (by omega) hL2 hg)
  rw [Nat.mul_succ]
  exact h

theorem tailMap {b : Ctx} {t r : Nat} {ops : List Act} {P Q : Inv}
    (h : Maps b t r ops P Q) : Maps b t 0 (ops.map (subAct 0 r)) P Q := by
  intro d hd
  rw [play_subAct, show 0 * 0 + r = r by omega]
  exact h d hd

theorem firstMapG (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat)
    (ht : t ≤ 4094) (hj : j ≤ 4095) :
    Maps b t j pairFirstOps (gPass1 b msg tree t (2*j)) (gPass1 b msg tree t (2*(j+1))) := by
  rintro d ⟨eq,p,prev⟩
  obtain ⟨q,own0,own1,e⟩ := pairFirstStep b msg t j (by omega) hj d
    (p.raw _ le_rfl (by omega)) (p.raw _ (by omega) (by omega))
  refine ⟨q.trans eq, (p.drop _ (by omega)).entry e (by unfold msgAt; omega)
    (by unfold msgAt; omega) (by unfold msgAt; omega), ?_⟩
  intro n hi
  by_cases hn0 : n = 4096*t+2*j
  · subst n; exact own0
  by_cases hn1 : n = 4096*t+2*j+1
  · subst n; exact own1
  exact e.mixed (prev n (by omega)) (by
    by_cases hn : n%2=0 <;> simp only [hn,↓reduceIte] <;> unfold msgAt <;> omega)

theorem secondMapG (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat)
    (ht : t ≤ 4088) (hj : j ≤ 16383) :
    Maps b t j coinOps (gPass2 b msg tree t (2*j)) (gPass2 b msg tree t (2*(j+1))) := by
  rintro d ⟨eq,p,todo',prev⟩
  obtain ⟨q,own0,own1,e⟩ := coinPairStep b msg t j (by omega) hj d
    (todo' _ le_rfl (by omega)) (todo' _ (by omega) (by omega)) eq
  refine ⟨by omega, p.entry e (by unfold msgAt; omega) (by unfold msgAt; omega)
    (by unfold msgAt; omega), ?_, ?_⟩
  · intro n lo hi
    exact e.mixed (todo' n (by omega) hi) (by
      by_cases hn : n%2=0 <;> simp only [hn,↓reduceIte] <;> unfold msgAt <;> omega)
  · intro n hi
    by_cases hn0 : n = 4096*t+2*j
    · subst n; exact own0
    by_cases hn1 : n = 4096*t+2*j+1
    · subst n; exact own1
    exact e.salted (prev n (by omega)) (by
      by_cases hn : n%2=0 <;> simp only [hn,↓reduceIte] <;> unfold msgAt <;> omega)

end C20A
