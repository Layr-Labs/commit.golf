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
  if h = 1 then m else if h = 6 then trunc238 m a else put m (a+22) (0 : BitVec 16)

theorem rowEval (b : Ctx) {cf ef : Nat → F} {g : Nat} (ad : Addr cf ef t i g) (d : Data)
    {r : Row} {c : Cells} (ok : valid c r = true) :
    let e := play b t i d (rowOps cf ef r)
    e.q = d.q ∧ e.m = normalized (hashAt b d.m (src g r) (cell g r.d)) (cell g r.d) r.h := by
  obtain ⟨_,_,hd,hj,child⟩ := of_decide_eq_true ok
  have a := ad.cell r.d 0 hd (by decide)
  simp only [add_zero] at a
  have u : (if r.h = 1 then ef r.j else cf (32*r.k)).val t i = src g r := by
    unfold src;split
    · rename_i e;exact ad.dig _ (by simpa [e,factor] using hj)
    · rename_i e;simpa using ad.cell r.k 0 (by have := (child e).1;omega) (by decide)
  simp only [play,rowOps,List.foldl_cons,tick,u,a]
  by_cases one : r.h=1
  · simp only [one,ite_true,normalized,List.foldl_nil,hashAt]; exact ⟨trivial,rfl⟩
  by_cases six : r.h=6
  · simp only [ite_eq_right one,ite_eq_left six,normalized,List.foldl_cons,List.foldl_nil,tick,
      ad.cell _ 20 hd (by decide),hashAt,trunc238]
    rw [val_con (n:=16383) (by decide)]
    exact ⟨trivial,rfl⟩
  · simp only [ite_eq_right one,ite_eq_right six,normalized,List.foldl_cons,List.foldl_nil,tick,
      ad.cell _ 22 hd (by decide),hashAt]
    rw [val_con (n:=0) (by decide)]
    exact ⟨trivial,rfl⟩

theorem rowResult (law : Bottom b msg tree) {cf ef : Nat → F} {g : Nat} (ad : Addr cf ef t i g)
    (hg : g < 262144)
    (d : Data) {r : Row} {c : Cells} (ok : valid c r = true)
    (p : Pairs g tree d.m) (l : Labels g tree d.m c) :
    let e := play b t i d (rowOps cf ef r)
    e.q = d.q ∧ rd e.m (cell g r.d) 256 = tree (labelAt g (factor r.h) r.j) ∧
      Frame d.m e.m (cell g r.d) (cell g r.d + 32) := by
  obtain ⟨q,em⟩ := rowEval b ad d ok
  refine ⟨q,?_⟩
  rw [em]
  obtain ⟨lo,hi',_,hj,_⟩ := of_decide_eq_true ok
  let a := cell g r.d
  have inp := rowHash b ok p l
  have y := (hashRead b d.m (src g r) a).trans inp
  have f := hashFrame b d.m (src g r) a
  have rng := rowRange (g := g) hg lo hi' hj
  unfold normalized
  split
  · rename_i hz;rw [ite_eq_left hz] at rng
    exact ⟨y.trans (law.full _ rng.1 rng.2).symm,f⟩
  · rename_i hn;rw [ite_eq_right hn] at rng
    split
    · rename_i he;rw [ite_eq_left he] at rng
      exact ⟨(cut238 y).trans (law.six _ rng.1 rng.2).symm,f.more (by unfold a;omega) (by unfold a;omega)⟩
    · rename_i he;rw [ite_eq_right he] at rng
      exact ⟨(cut240 y).trans (law.low _ rng.1 rng.2).symm,f.more (by unfold a;omega) (by unfold a;omega)⟩

theorem runRows (law : Bottom b msg tree) {cf ef : Nat → F} {g : Nat} (ad : Addr cf ef t i g)
    (hg : g < 262144)
    (rs : List Row) (d : Data) {c : Cells} (ok : schedule (rootIx g) rs c = true)
    (p : Pairs g tree d.m) (l : Labels g tree d.m c) :
    let e := play b t i d (rs.flatMap (rowOps cf ef))
    e.q = d.q ∧ (Node tree e.m (262144+g) ∧ Cached tree e.m g) ∧
      Frame d.m e.m (cellBase g) (cellBase g+576) := by
  induction rs generalizing c d with
  | nil =>
    simp only [schedule,decide_eq_true_eq] at ok
    obtain ⟨root,c8,c9,c5⟩ := ok
    have u := l (rootIx g) 1 0 root
    simp only [labelAt,one_mul,add_zero] at u
    rw [rootCell] at u
    refine ⟨rfl,⟨u,?_⟩,fun _ _ => rfl⟩
    have x := l _ _ _ c8
    have y := l _ _ _ c9
    have z := l _ _ _ c5
    unfold Cached siblingIndex
    rcases (show g%2=0 ∨ g%2=1 by omega) with h|h <;>
      simp [labelAt,rootIx,h] at x y z ⊢ <;>
      exact ⟨x.trans (congrArg tree (by omega)),y.trans (congrArg tree (by omega)),
        z.trans (congrArg tree (by omega))⟩
  | cons r rs ih =>
    obtain ⟨hr,rest⟩ := Bool.and_eq_true_iff.mp ok
    have hd := (of_decide_eq_true hr).2.2.1
    let z := play b t i d (rowOps cf ef r)
    obtain ⟨q,own,fr⟩ := rowResult law ad hg d hr p l
    have all : Frame d.m z.m (cellBase g) (cellBase g+576) :=
      fr.grow (by unfold cell;omega) (by unfold cell;omega)
    have ci := cellIn g
    have p' : Pairs g tree z.m := by
      intro j hj
      rw [all.read (by unfold dig;omega),all.read (by unfold dig;omega)]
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
    obtain ⟨eq,node,ef'⟩ := ih z rest p' l'
    simp only [List.flatMap_cons,play_add]
    exact ⟨eq.trans q,node,all.chain ef'⟩

/-- One group: `g` groups are done before, `g+1` after. -/
theorem groupStep (law : Bottom b msg tree) (L : Nat) {cf ef : Nat → F} {g : Nat}
    (ad : Addr cf ef t i g) (hg : g < 262144) (hL : 64*g+64 ≤ L) (hL2 : L ≤ 16777216)
    (rs : List Row) (ok : schedule (rootIx g) rs (fun _ => none) = true) (d : Data)
    (h : d.q = L ∧ Record b msg tree d.m L L g) :
    (play b t i d (rs.flatMap (rowOps cf ef))).q = L ∧
      Record b msg tree (play b t i d (rs.flatMap (rowOps cf ef))).m L L (g+1) := by
  obtain ⟨q,rec⟩ := h
  have p := fromPairs law (m := d.m) (g := g) hg (fun j hj => rec.past j (by omega))
  obtain ⟨e,hn,fr⟩ := runRows law ad hg rs d ok p (by intro _ _ _ a;contradiction)
  have ci := cellIn g
  refine ⟨e.trans q,?_⟩
  refine ⟨(fr.read (by unfold blockAt at ci;omega)).trans rec.pad,?_,?_,?_⟩
  · intro j lo hi'
    exact fr.literal (rec.raw j lo hi') (by unfold blockAt at ci;unfold msgAt;omega)
  · intro j hj
    have sp := spanIn j
    exact fr.saved (rec.past j hj) (by
      rcases Nat.lt_trichotomy (j/128) (g/2) with c|c|c
      · unfold blockAt at *; omega
      · rw [c] at sp; omega
      · unfold blockAt at *; omega)
  · intro j hj
    by_cases eq : j=g
    · subst j;exact hn
    have ns := nodeSix j
    obtain ⟨v,c⟩ := rec.level j (by omega)
    refine ⟨fr.node v (by
      rcases Nat.lt_trichotomy (j/2) (g/2) with c|c|c
      · unfold blockAt at *; omega
      · rw [c] at ns; unfold cellBase; omega
      · omega),c.move fr (by unfold cellBase blockAt;omega)⟩

theorem groupMapO (law : Bottom b msg tree) (L : Nat) (ht : t ≤ 4095) (hi : i ≤ 31)
    (hL : 4096*t+4096 ≤ L) (hL2 : L ≤ 16777216) :
    Maps b t i bottomOpsO (pass4D b msg tree L t (2*i+1)) (pass4D b msg tree L t (2*i+2)) := by
  intro d h
  have r := groupStep law L (addrO ht hi) (by omega) (by omega) hL2 rows
    (by rw [show rootIx (64*t+2*i+1) = 0 by unfold rootIx; rw [if_neg (by omega)]]
        exact verifiedSchedule) d
    (by unfold pass4D at h; rw [show 64*t+2*i+1 = 64*t+(2*i+1) by omega]; exact h)
  unfold pass4D bottomOpsO
  rw [show 64*t+(2*i+2) = 64*t+2*i+1+1 by omega]
  exact r

theorem groupMapE (law : Bottom b msg tree) (L : Nat) (ht : t ≤ 4095) (hi : i ≤ 31)
    (hL : 4096*t+4096 ≤ L) (hL2 : L ≤ 16777216) :
    Maps b t i bottomOpsE (pass4D b msg tree L t (2*i)) (pass4D b msg tree L t (2*i+1)) := by
  intro d h
  have r := groupStep law L (addrE ht hi) (by omega) (by omega) hL2 rowsE
    (by rw [show rootIx (64*t+2*i) = 17 by unfold rootIx; rw [if_pos (by omega)]]
        exact verifiedScheduleE) d
    (by unfold pass4D at h; rw [show 64*t+2*i = 64*t+(2*i) by omega]; exact h)
  unfold pass4D bottomOpsE
  rw [show 64*t+(2*i+1) = 64*t+2*i+1 by omega]
  exact r

end C20A
