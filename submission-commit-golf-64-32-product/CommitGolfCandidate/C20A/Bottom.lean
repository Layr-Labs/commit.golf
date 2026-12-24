import CommitGolfCandidate.C20A.Rows

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

attribute [local irreducible] rd put
variable {b : Ctx} {msg : MessageAt} {tree : Tree} {t i : Nat}

def normalized (m : Mem) (a h : Nat) :=
  if h = 1 then m else if h = 6 then trunc238 m a else put m (a+30) (0 : BitVec 16)

theorem rowEval (b : Ctx) (ht : t ≤ 4095) (hi : i ≤ 63) (d : Data)
    {r : Row} {c : Cells} (ok : valid c r = true) :
    let g := 64*t+i
    let e := play b t i d (rowOps r)
    e.q = d.q ∧ e.m = normalized (hashAt b d.m (src g r) (cell g r.d)) (cell g r.d) r.h := by
  obtain ⟨_,_,hd,hj,child⟩ := of_decide_eq_true ok
  have a := cellAddr ht hi r.d 0 hd (by decide)
  simp only [add_zero] at a
  have u : (if r.h = 1 then evenF r.j else cellF (32*r.k)).val t i = src (64*t+i) r := by
    unfold src;split
    · rename_i e;exact digAddr ht hi _ (by simpa [e,factor] using hj)
    · rename_i e;simpa using cellAddr ht hi r.k 0 (by have := (child e).1;omega) (by decide)
  simp only [play,rowOps,List.foldl_cons,tick,u,a]
  by_cases one : r.h=1
  · simp only [one,ite_true,normalized,List.foldl_nil,hashAt]; exact ⟨trivial,rfl⟩
  by_cases six : r.h=6
  · simp only [ite_eq_right one,ite_eq_left six,normalized,List.foldl_cons,List.foldl_nil,tick,
      cellAddr ht hi _ 28 hd (by decide),hashAt,trunc238]
    rw [val_con (n:=32767) (by decide)]
    exact ⟨trivial,rfl⟩
  · simp only [ite_eq_right one,ite_eq_right six,normalized,List.foldl_cons,List.foldl_nil,tick,
      cellAddr ht hi _ 30 hd (by decide),hashAt]
    rw [val_con (n:=0) (by decide)]
    exact ⟨trivial,rfl⟩

theorem rowResult (law : Bottom b msg tree) (ht : t ≤ 4095) (hi : i ≤ 63)
    (d : Data) {r : Row} {c : Cells} (ok : valid c r = true)
    (p : Pairs (64*t+i) tree d.m) (l : Labels (64*t+i) tree d.m c) :
    let g := 64*t+i
    let e := play b t i d (rowOps r)
    e.q = d.q ∧ rd e.m (cell g r.d) 256 = tree (labelAt g (factor r.h) r.j) ∧
      Frame d.m e.m (cell g r.d) (cell g r.d + 32) := by
  obtain ⟨q,em⟩ := rowEval b ht hi d ok
  refine ⟨q,?_⟩
  rw [em]
  obtain ⟨lo,hi',_,hj,_⟩ := of_decide_eq_true ok
  let g := 64*t+i
  let a := cell g r.d
  have inp := rowHash b ok p l
  have y := (hashRead b d.m (src g r) a).trans inp
  have f := hashFrame b d.m (src g r) a
  have rng := rowRange (g := g) (by unfold g;omega) lo hi' hj
  unfold normalized
  split
  · rename_i hz;rw [ite_eq_left hz] at rng
    exact ⟨y.trans (law.full _ rng.1 rng.2).symm,f⟩
  · rename_i hn;rw [ite_eq_right hn] at rng
    split
    · rename_i he;rw [ite_eq_left he] at rng
      exact ⟨(cut238 y).trans (law.six _ rng.1 rng.2).symm,f.more (by unfold a g;omega) (by unfold a g;omega)⟩
    · rename_i he;rw [ite_eq_right he] at rng
      exact ⟨(cut240 y).trans (law.low _ rng.1 rng.2).symm,f.more (by unfold a g;omega) (by unfold a g;omega)⟩

theorem runRows (law : Bottom b msg tree) (ht : t ≤ 4095) (hi : i ≤ 63)
    (rs : List Row) (d : Data) {c : Cells} (ok : schedule rs c = true)
    (p : Pairs (64*t+i) tree d.m) (l : Labels (64*t+i) tree d.m c) :
    let g := 64*t+i
    let e := play b t i d (rs.flatMap rowOps)
    e.q = d.q ∧ Node tree e.m (262144+g) ∧
      Frame d.m e.m (nodeAt (262144+g)) (nodeAt (262144+g)+576) := by
  induction rs generalizing c d with
  | nil =>
    have u := l 0 1 0 (of_decide_eq_true ok)
    simp only [cell,mul_zero,add_zero,labelAt,one_mul] at u
    exact ⟨rfl,u,fun _ _ => rfl⟩
  | cons r rs ih =>
    obtain ⟨hr,rest⟩ := Bool.and_eq_true_iff.mp ok
    have hd := (of_decide_eq_true hr).2.2.1
    let g := 64*t+i
    let z := play b t i d (rowOps r)
    obtain ⟨q,own,fr⟩ := rowResult law ht hi d hr p l
    have all : Frame d.m z.m (nodeAt (262144+g)) (nodeAt (262144+g)+576) :=
      fr.grow (by unfold cell g;omega) (by unfold cell g;omega)
    have p' : Pairs g tree z.m := by
      intro j hj
      have lim : g ≤ 262143 := by unfold g;omega
      rw [all.read (by unfold dig nodeAt;omega),all.read (by unfold dig nodeAt;omega)]
      exact p _ hj
    have l' : Labels g tree z.m (next c r) := by
      intro k a j h
      unfold next at h
      split at h
      · rename_i e;subst k;cases h;exact own
      · have h₀ := l _ _ _ h
        have dis : 8*cell g k+256 ≤ 8*cell g r.d ∨ cell g r.d+32 ≤ cell g k := by
          unfold cell;omega
        exact (fr.read dis).trans h₀
    obtain ⟨eq,node,ef⟩ := ih z rest p' l'
    simp only [List.flatMap_cons,play_add]
    exact ⟨eq.trans q,node,all.chain ef⟩

theorem groupMap (law : Bottom b msg tree) (ht : t ≤ 4095) (hi : i ≤ 63) :
    Maps b t i bottomOps (pass4 b msg tree t i) (pass4 b msg tree t (i+1)) := by
  rintro d ⟨q,rec⟩
  have p := fromPairs law (m := d.m) (g := 64*t+i) (by omega)
    (fun j hj => rec.past j (by omega))
  obtain ⟨e,h,fr⟩ := runRows law ht hi rows d verifiedSchedule p (by intro _ _ _ a;contradiction)
  unfold pass4 bottomOps
  refine ⟨e.trans q,?_⟩
  change Record b msg tree (play b t i d (rows.flatMap rowOps)).m _ _ _
  refine ⟨(fr.read (by unfold nodeAt;omega)).trans rec.pad,?_,?_,?_⟩
  · intro j lo hi'
    exact fr.literal (rec.raw j lo hi') (by unfold nodeAt msgAt;omega)
  · intro j hj
    exact fr.saved (rec.past j hj) (by unfold nodeAt spanAt;omega)
  · intro j hj
    by_cases eq : j=64*t+i
    · subst j;exact h
    exact fr.node (rec.level j (by omega)) (by unfold nodeAt;omega)

theorem groupMapD (law : Bottom b msg tree) (L : Nat) (ht : t ≤ 4095) (hi : i ≤ 63)
    (hL : 4096*t+4096 ≤ L) (hL2 : L ≤ 16777216) :
    Maps b t i bottomOps (pass4D b msg tree L t i) (pass4D b msg tree L t (i+1)) := by
  rintro d ⟨q,rec⟩
  have p := fromPairs law (m := d.m) (g := 64*t+i) (by omega)
    (fun j hj => rec.past j (by omega))
  obtain ⟨e,h,fr⟩ := runRows law ht hi rows d verifiedSchedule p (by intro _ _ _ a;contradiction)
  unfold pass4D bottomOps
  refine ⟨e.trans q,?_⟩
  change Record b msg tree (play b t i d (rows.flatMap rowOps)).m _ _ _
  refine ⟨(fr.read (by unfold nodeAt;omega)).trans rec.pad,?_,?_,?_⟩
  · intro j lo hi'
    exact fr.literal (rec.raw j lo hi') (by unfold nodeAt msgAt;omega)
  · intro j hj
    exact fr.saved (rec.past j hj) (by unfold nodeAt spanAt;omega)
  · intro j hj
    by_cases eq : j=64*t+i
    · subst j;exact h
    exact fr.node (rec.level j (by omega)) (by unfold nodeAt;omega)

end C20A
