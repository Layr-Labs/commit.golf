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
  refine ⟨(frame.read (by unfold outAt;omega)).trans p'.pad,?_,?_,?_⟩
  · intro i hi bound
    exact frame.literal (p'.raw i hi bound) (by unfold msgAt outAt;omega)
  · intro i hi
    by_cases eq : i=l
    · subst i;exact own
    have sep : outAt i+200 ≤ outAt l ∧ savedAt i+8 ≤ savedAt l := by
      unfold outAt savedAt;omega
    obtain ⟨r,u⟩ := p'.past i (by omega)
    unfold finishLeaf
    dsimp only
    have w : win l ≤ 168 := by unfold win;split <;> omega
    have other : outAt l + 200 ≤ savedAt l := by unfold outAt savedAt;omega
    have gap : savedAt i + 8 ≤ outAt l ∨ outAt l + 200 ≤ savedAt i := by
      unfold savedAt outAt;by_cases e : i/2 < l/2 <;> omega
    have pw : PERMUTATION_WIDTH = 1600 := rfl
    constructor
    · rw [far _ _ (by omega),far _ _ (by omega),far _ _ (by omega),r]
    · rw [far _ _ (by omega),far _ _ (by omega),far _ _ (by omega),u]
  · intro i hi
    exact frame.node (p'.level i hi) (by unfold outAt nodeAt;omega)

theorem futureSalt {n : Nat} (h : Salted b msg m l) (pre : Salted b msg m n)
    (lt : l < n) (lim : n < 16777216) : Salted b msg (finishLeaf b m l) n := by
  exact (finishSpec h).2.salted ((tagFrame m l).salted pre (by unfold msgAt;omega))
    (by unfold msgAt outAt;omega)

theorem firstMap (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat)
    (ht : t ≤ 4095) (hj : j ≤ 4095) :
    Maps b t j firstOps (pass1 b msg tree t j) (pass1 b msg tree t (j+1)) := by
  rintro d ⟨eq,p,prev⟩
  obtain ⟨q,own,e⟩ := firstStep b msg t j ht hj d (p.raw _ le_rfl (by omega))
  refine ⟨q.trans eq,(p.drop _ (by omega)).entry e (by unfold msgAt;omega)
    (by unfold msgAt;omega) (by unfold msgAt;omega),?_⟩
  intro n lo hi
  by_cases hn : n=4096*t+j
  · subst n;exact own
  exact e.mixed (prev n lo (by omega)) (by unfold msgAt;omega)

theorem secondMap (b : Ctx) (msg : MessageAt) (tree : Tree) (t j : Nat)
    (ht : t ≤ 4095) (hj : j ≤ 4095) :
    Maps b t j coinOps (pass2 b msg tree t j) (pass2 b msg tree t (j+1)) := by
  rintro d ⟨eq,p,todo',prev⟩
  obtain ⟨q,own,e⟩ := coinStep b msg t j ht hj d (todo' _ le_rfl (by omega)) eq
  refine ⟨by omega,p.entry e (by unfold msgAt;omega)
    (by unfold msgAt;omega) (by unfold msgAt;omega),?_,?_⟩
  · intro n lo hi
    exact e.mixed (todo' n (by omega) hi) (by unfold msgAt;omega)
  · intro n lo hi
    by_cases hn : n=4096*t+j
    · subst n;exact own
    exact e.salted (prev n lo (by omega)) (by unfold msgAt;omega)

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
    Way b t tile groups64 258056 (start b msg tree t) (pass4 b msg tree t 0) := by
  have c := check_compEntry b t ht (start b msg tree t) (pass1 b msg tree t 0)
    (fun _ p => ⟨p.1,p.2,fun _ _ _ => by omega⟩)
  have f := check_compPath b t ht (pass1 b msg tree t) (fun j hj => firstMap b msg tree t j ht (by omega))
  have ft := check_compTail b t ht (pass1 b msg tree t 4095) (pass1 b msg tree t 4096)
    (tailMap (firstMap b msg tree t 4095 ht le_rfl))
  have d := check_drawEntry b t ht (pass1 b msg tree t 4096) (pass2 b msg tree t 0)
    (fun _ p => ⟨p.1,p.2.1,p.2.2,fun _ _ _ => by omega⟩)
  have g := check_drawPath b t ht (pass2 b msg tree t) (fun j hj => secondMap b msg tree t j ht (by omega))
  have gt := check_drawTail b t ht (pass2 b msg tree t 4095) (pass2 b msg tree t 4096)
    (tailMap (secondMap b msg tree t 4095 ht le_rfl))
  have e := check_permEntry b t ht (pass2 b msg tree t 4096) (pass3 b msg tree t 0)
    (fun _ p => ⟨p.1,p.2.1,p.2.2.2⟩)
  have r := check_permPath b t ht (pass3 b msg tree t) (fun j hj => thirdMap b msg tree t j ht (by omega))
  have rt := check_permTail b t ht (pass3 b msg tree t 2047) (pass3 b msg tree t 2048)
    (tailMap (thirdMap b msg tree t 2047 ht le_rfl))
  have l := check_groupEntry b t ht (pass3 b msg tree t 2048) (pass4 b msg tree t 0)
    (fun _ p => ⟨p.1,p.2.1⟩)
  exact (((((((((c.join f).join ft).join d).join g).join gt).join e).join r).join rt).join l)


theorem passesB (b : Ctx) (msg : MessageAt) (tree : Tree) (t : Nat) (ht : t ≤ 4095) :
    Way b t (tile.sh 86346) (groups64.sh 86346) 258056 (start b msg tree t) (pass4 b msg tree t 0) := by
  have c := check_compEntryB b t ht (start b msg tree t) (pass1 b msg tree t 0)
    (fun _ p => ⟨p.1,p.2,fun _ _ _ => by omega⟩)
  have f := check_compPathB b t ht (pass1 b msg tree t) (fun j hj => firstMap b msg tree t j ht (by omega))
  have ft := check_compTailB b t ht (pass1 b msg tree t 4095) (pass1 b msg tree t 4096)
    (tailMap (firstMap b msg tree t 4095 ht le_rfl))
  have d := check_drawEntryB b t ht (pass1 b msg tree t 4096) (pass2 b msg tree t 0)
    (fun _ p => ⟨p.1,p.2.1,p.2.2,fun _ _ _ => by omega⟩)
  have g := check_drawPathB b t ht (pass2 b msg tree t) (fun j hj => secondMap b msg tree t j ht (by omega))
  have gt := check_drawTailB b t ht (pass2 b msg tree t 4095) (pass2 b msg tree t 4096)
    (tailMap (secondMap b msg tree t 4095 ht le_rfl))
  have e := check_permEntryB b t ht (pass2 b msg tree t 4096) (pass3 b msg tree t 0)
    (fun _ p => ⟨p.1,p.2.1,p.2.2.2⟩)
  have r := check_permPathB b t ht (pass3 b msg tree t) (fun j hj => thirdMap b msg tree t j ht (by omega))
  have rt := check_permTailB b t ht (pass3 b msg tree t 2047) (pass3 b msg tree t 2048)
    (tailMap (thirdMap b msg tree t 2047 ht le_rfl))
  have l := check_groupEntryB b t ht (pass3 b msg tree t 2048) (pass4 b msg tree t 0)
    (fun _ p => ⟨p.1,p.2.1⟩)
  exact (((((((((c.join f).join ft).join d).join g).join gt).join e).join r).join rt).join l)

end C20A
