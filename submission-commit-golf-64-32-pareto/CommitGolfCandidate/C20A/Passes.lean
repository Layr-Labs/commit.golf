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
  refine ⟨(frame.read (by unfold leafLo;omega)).trans p'.pad,?_,?_,?_⟩
  · intro i hi bound
    exact frame.literal (p'.raw i hi bound) (by unfold msgAt leafLo;omega)
  · intro i hi
    by_cases eq : i=l
    · subst i;exact own
    exact frame.saved (p'.past i (by omega)) (by unfold leafLo;omega)
  · intro i hi
    exact frame.node (p'.level i hi) (by unfold leafLo nodeAt;omega)

theorem futureSalt {n : Nat} (h : Salted b msg m l) (pre : Salted b msg m n)
    (lt : l < n) (lim : n < 16777216) : Salted b msg (finishLeaf b m l) n := by
  have hs : Salted b msg (tagMem m l) n := (tagFrame m l).salted pre (by
    by_cases hl : l%2=0 <;> by_cases hn : n%2=0 <;> simp only [hl,hn,↓reduceIte] <;>
      unfold msgAt <;> omega)
  exact (finishSpec h).2.salted hs (by
    by_cases hn : n%2=0 <;> simp only [hn,↓reduceIte] <;> unfold msgAt leafLo <;> omega)

theorem firstMap (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat)
    (ht : t ≤ 4095) (hj : j ≤ 2047) :
    Maps b t j pairFirstOps (pass1 b msg tree t (2*j)) (pass1 b msg tree t (2*(j+1))) := by
  rintro d ⟨eq,p,prev⟩
  obtain ⟨q,own0,own1,e⟩ := pairFirstStep b msg t j ht (by omega) d
    (p.raw _ le_rfl (by omega)) (p.raw _ (by omega) (by omega))
  refine ⟨q.trans eq, (p.drop _ (by omega)).entry e (by unfold msgAt; omega)
    (by unfold msgAt; omega) (by unfold msgAt; omega), ?_⟩
  intro n lo hi
  by_cases hn0 : n = 4096*t+2*j
  · subst n; exact own0
  by_cases hn1 : n = 4096*t+2*j+1
  · subst n; exact own1
  exact e.mixed (prev n lo (by omega)) (by
    by_cases hn : n%2=0 <;> simp only [hn,↓reduceIte] <;> unfold msgAt <;> omega)

theorem secondMap (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat)
    (ht : t ≤ 4095) (hj : j ≤ 2047) :
    Maps b t j coinOps (pass2 b msg tree t (2*j)) (pass2 b msg tree t (2*(j+1))) := by
  rintro d ⟨eq,p,todo',prev⟩
  obtain ⟨q,own0,own1,e⟩ := coinPairStep b msg t j ht (by omega) d
    (todo' _ le_rfl (by omega)) (todo' _ (by omega) (by omega)) eq
  refine ⟨by omega, p.entry e (by unfold msgAt; omega) (by unfold msgAt; omega)
    (by unfold msgAt; omega), ?_, ?_⟩
  · intro n lo hi
    exact e.mixed (todo' n (by omega) hi) (by
      by_cases hn : n%2=0 <;> simp only [hn,↓reduceIte] <;> unfold msgAt <;> omega)
  · intro n lo hi
    by_cases hn0 : n = 4096*t+2*j
    · subst n; exact own0
    by_cases hn1 : n = 4096*t+2*j+1
    · subst n; exact own1
    exact e.salted (prev n lo (by omega)) (by
      by_cases hn : n%2=0 <;> simp only [hn,↓reduceIte] <;> unfold msgAt <;> omega)

theorem thirdMap (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat)
    (ht : t ≤ 4095) (hj : j ≤ 2047) :
    Maps b t j pairOps (pass3 b msg tree t j) (pass3 b msg tree t (j+1)) := by
  rintro d ⟨eq,p,rem⟩
  obtain ⟨em,eq'⟩ := pairStep b t j ht hj d
  have u := rem (4096*t+2*j) le_rfl (by omega)
  have v := futureSalt u (rem (4096*t+2*j+1) (by omega) (by omega)) (by omega) (by omega)
  unfold pass3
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

theorem passes (b : Ctx) (msg : MessageAt) (tree : Tree) (t : Nat) (ht : t ≤ 4095) :
    Way b t tile groups64 249865 (start b msg tree t) (pass4 b msg tree t 0) := by
  have c := check_compEntry b t ht (start b msg tree t) (pass1 b msg tree t 0)
    (fun _ p => ⟨p.1,p.2,fun _ _ _ => by omega⟩)
  have f := check_compPath b t ht (fun j => pass1 b msg tree t (2*j))
    (fun j hj => firstMap b msg tree t j ht (by omega))
  have ft := check_compTail b t ht (pass1 b msg tree t (2*2047)) (pass1 b msg tree t (2*(2047+1)))
    (tailMap (firstMap b msg tree t 2047 ht le_rfl))
  have d := check_drawEntry b t ht (pass1 b msg tree t 4096) (pass2 b msg tree t 0)
    (fun _ p => ⟨p.1,p.2.1,p.2.2,fun _ _ _ => by omega⟩)
  have g := check_drawPath b t ht (fun j => pass2 b msg tree t (2*j))
    (fun j hj => secondMap b msg tree t j ht (by omega))
  have gt := check_drawTail b t ht (pass2 b msg tree t (2*2047)) (pass2 b msg tree t (2*(2047+1)))
    (tailMap (secondMap b msg tree t 2047 ht le_rfl))
  have gj := check_drawJump b t ht (pass2 b msg tree t 4096) (pass2 b msg tree t 4096)
    (skip b t 0 _)
  have e := check_permEntry b t ht (pass2 b msg tree t 4096) (pass3 b msg tree t 0)
    (fun _ p => ⟨p.1,p.2.1,p.2.2.2⟩)
  have r := check_permPath b t ht (pass3 b msg tree t) (fun j hj => thirdMap b msg tree t j ht (by omega))
  have rt := check_permTail b t ht (pass3 b msg tree t 2047) (pass3 b msg tree t 2048)
    (tailMap (thirdMap b msg tree t 2047 ht le_rfl))
  have l := check_groupEntry b t ht (pass3 b msg tree t 2048) (pass4 b msg tree t 0)
    (fun _ p => ⟨p.1,p.2.1⟩)
  exact ((((((((((c.join f).join ft).join d).join g).join gt).join gj).join e).join r).join rt).join l)

end C20A
