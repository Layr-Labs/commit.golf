import CommitGolfCandidate.C18.History

/-! Four distinct keys in one bucket. Select the first exposure of each
key and move the earliest of the four slots to the head. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent OracleSpec OracleComp.DeferredSampling GradedParent.C2.T.Rows
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2100
noncomputable section


def ticket (S : Schedule) (l : Log) : Prop :=
  (S.map Prod.fst).Nodup ∧ AllHit (clean l) S

theorem ticket_price (f : Frame) (d : Nat) (S : Schedule) (bits : points S = d) :
    f.risk (ticket S) ≤ rate d := by
  classical
  by_cases ok : (S.map Prod.fst).Nodup
  · exact f.pay _ d S ok bits (fun _ a => a.2)
  · exact f.impossible _ d (fun _ a => ok a.1)

def sameBucket (b : Bool) (t : Nat) : Probe :=
  probeC 176 80 rfl (fun h u => retainedB b u = retainedB b (cmpAt h t))
    (fun _ => bucket_fibre b _)

def quad {T : Nat} (b : Bool) (t : Fin 4 → Fin T) : Schedule :=
  [((t 1).val,sameBucket b (t 0)), ((t 2).val,sameBucket b (t 0)), ((t 3).val,sameBucket b (t 0))]

theorem quad_witness {l : Log} {T : Nat} (ok : Legal T l) (bad : Overflow l) :
    ∃ p : Bool × (Fin 4 → Fin T), ticket (quad p.1 p.2) l := by
  classical
  obtain ⟨b,k,u,a,inj,all⟩ := bad
  choose m first using fun j => earliest (all j).1
  have mi : Function.Injective m := by
    intro i j eq
    have r := first i
    rw [eq] at r
    have e := unique_at r (first j)
    exact inj (by injection e)
  obtain ⟨j,_,small⟩ := Finset.univ.exists_min_image m Finset.univ_nonempty
  let σ := Equiv.swap (0 : Fin 4) j
  let t (i : Fin 4) : Fin T := ⟨m (σ i),first_lt ok (first (σ i))⟩
  have ti : Function.Injective (fun i => (t i).val) := mi.comp σ.injective
  have least (i : Fin 4) (nz : i ≠ 0) : (t 0).val < (t i).val := by
    apply lt_of_le_of_ne
    · change m (σ 0) ≤ m (σ i)
      rw [show σ 0 = j from Equiv.swap_apply_left _ _]
      exact small _ (Finset.mem_univ _)
    · exact fun e => nz (ti e.symm)
  have paid (i : Fin 4) (nz : i ≠ 0) :
      Hit (clean l) ((t i).val,sameBucket b (t 0)) := by
    refine comp_hit _ (first (σ i)) ?_
    change retainedB b (u (σ i)) = retainedB b (cmpAt ((clean l).take (m (σ i))) (m (σ 0)))
    rw [readC (first (σ 0)) (least i nz),(all (σ i)).2,(all (σ 0)).2]
  refine ⟨(b, t),?_, hit_cons (paid 1 (by decide)) (hit_cons (paid 2 (by decide))
    (hit_one (paid 3 (by decide))))⟩
  have nod := List.Nodup.map ti (show ([1,2,3] : List (Fin 4)).Nodup by decide)
  exact nod

theorem overflow_bound : CostOf Overflow (fun T => 2 * T^4/2^528) := by
  apply of_frames
  intro f
  have h := f.cover Overflow (fun p : Bool × (Fin 4 → Fin f.T) => ticket (quad p.1 p.2)) 528
    (fun _ ok bad => quad_witness ok bad) (fun p => ticket_price f 528 (quad p.1 p.2) rfl)
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h

end
end GradedTwoPermutation.Sampling.C18
