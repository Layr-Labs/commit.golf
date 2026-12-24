import CommitGolfCandidate.C18.Early

/-! A delayed mask (Win #2 parity-aware buckets). -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent OracleSpec OracleComp.DeferredSampling GradedParent.C2.T.Rows
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2100
noncomputable section

def partialProbe (a : Nat) (i : Index) : Probe :=
  probeF 191 1408 rfl (fun h _ w => unchanged i w = unchanged i (outputAt h a))
    (fun _ _ => partial_fibre i _)

def lateProbe (last other : Nat) (i : Index) (b : Bool) (j : Fin 3) : Probe :=
  probeC 240 16 rfl (fun h u =>
    retainedB b u = projP (inputAt h last) ∧
    win i (outputAt h last) ^^^ maskB b u =
      win i (outputAt h other) ^^^ maskB b (pick b h (projP (inputAt h other)) j))
    (fun _ => late_fibre b _ _ _)

abbrev LateIndex (T : Nat) := Fin T × Fin T × Fin T × Bool × Bool × Fin 3

def lateSchedule {T : Nat} (t : LateIndex T) : Schedule :=
  let a := t.1.val
  let b := t.2.1.val
  let k := t.2.2.1.val
  let i := side t.2.2.2.1
  let left := t.2.2.2.2.1
  let j := t.2.2.2.2.2
  [(b,partialProbe a i),(k,lateProbe (if left then a else b) (if left then b else a) i (!t.2.2.2.1) j)]

theorem last_hit {T : Nat} {l : Log} (ok : Legal T l) (safe : ¬ Overflow l)
    {i : Index} {x y z w : Block} {u v : BitVec 256} {a b m n : Nat} {p : Bool}
    (ax : First l (.permutation x y) a) (bz : First l (.permutation z w) b)
    (cu : ∃ k, First l (.compression k u) m) (cv : ∃ k, First l (.compression k v) n)
    (pu : retainedB p u = projP x) (pv : retainedB p v = projP z)
    (eq : win i y ^^^ maskB p u = win i w ^^^ maskB p v) (am : a < m) (bm : b < m) (nm : n < m) :
    m < T ∧ ∃ j, Hit (clean l) (m,lateProbe a b i p j) := by
  obtain ⟨j,hj⟩ := column (n := m) ok safe cv nm pv
  obtain ⟨k,ck⟩ := cu
  refine ⟨first_lt ok ck,j,comp_hit _ ck ?_⟩
  let H := (clean l).take m
  change retainedB p u = projP (inputAt H a) ∧ win i (outputAt H a) ^^^ maskB p u =
      win i (outputAt H b) ^^^ maskB p (pick p H (projP (inputAt H b)) j)
  unfold H
  rw [readX ax am,readY ax am,readX bz bm,readY bz bm,hj]
  exact ⟨pu,eq⟩

theorem late_ordered {T : Nat} {l : Log} (ok : Legal T l) (safe : ¬ Overflow l)
    {i : Index} {x y z w : Block} {u v : BitVec 256} {a b m n : Nat}
    (pair : PairAt l i x y z w u v a b m n) (ab : a < b)
    (ne : m ≠ n) (after : max a b < max m n) :
    ∃ t : LateIndex T, ticket (lateSchedule t) l := by
  obtain ⟨_,ox,oz,fx,_,fz,dz,cu,cv,pu,pv,top,eq⟩ := pair
  obtain ⟨o,orientation,hb⟩ := two_windows' i
  have hox : oddSide x = !o := ox.trans hb.symm
  have hoz : oddSide z = !o := oz.trans hb.symm
  have first : Hit (clean l) (b,partialProbe a (side o)) := by
    refine forward_hit _ fz dz ?_
    change unchanged (side o) w = unchanged (side o) (outputAt ((clean l).take b) a)
    rw [readY fx ab]
    unfold unchanged
    rw [orientation]
    exact top.symm
  rw [← orientation, hox, hoz] at eq
  rw [hox] at pu; rw [hoz] at pv
  rcases lt_or_gt_of_ne ne with mn|nm
  · obtain ⟨nt,j,last⟩ := last_hit ok safe fz fx cv cu pv pu eq.symm (by omega) (by omega) mn
    let t : LateIndex T := (⟨a,first_lt ok fx⟩,⟨b,first_lt ok fz⟩,⟨n,nt⟩,o,false,j)
    refine ⟨t,?_,?_⟩
    · change [b,n].Nodup
      simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,List.nodup_nil,
        and_self,and_true]
      omega
    · exact hit_cons first (hit_one last)
  · obtain ⟨mt,j,last⟩ := last_hit ok safe fx fz cu cv pu pv eq (by omega) (by omega) nm
    let t : LateIndex T := (⟨a,first_lt ok fx⟩,⟨b,first_lt ok fz⟩,⟨m,mt⟩,o,true,j)
    refine ⟨t,?_,?_⟩
    · change [b,m].Nodup
      simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,List.nodup_nil,
        and_self,and_true]
      omega
    · exact hit_cons first (hit_one last)

theorem late_witness {T : Nat} {l : Log} (ok : Legal T l) (bad : Late l) :
    ∃ t : LateIndex T, ticket (lateSchedule t) l := by
  obtain ⟨safe,i,x,y,z,w,u,v,a,b,m,n,pair,_,ne,after⟩ := bad
  rcases lt_or_gt_of_ne pair.times with ab|ba
  · exact late_ordered ok safe pair ab ne after
  · exact late_ordered ok safe pair.flip ba ne.symm (by omega)

theorem late_bound : CostOf Late (fun T => 24*T^3/2^432) := by
  apply of_frames
  intro f
  refine (f.cover Late (fun t : LateIndex f.T => ticket (lateSchedule t)) 431
    (fun _ ok bad => late_witness ok bad) (fun t => ticket_price f 431 (lateSchedule t) rfl)).trans_eq ?_
  simp only [LateIndex,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  congr 1; ring
end
end GradedTwoPermutation.Sampling.C18
