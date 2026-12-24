import CommitGolfCandidate.C18.Buckets

/-! At the later forward slot there is one raw target or a pair of prefix column choices.
Win #2 parity-aware version: `side o` has `c3pEven (side o) = o`, so `oddSide = !o`. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent OracleSpec OracleComp.DeferredSampling GradedParent.C2.T.Rows
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2100
noncomputable section

abbrev Selection := Option (Fin 3 × Fin 3)

theorem two_windows' (i : Index) : ∃ o : Bool, win (side o) = win i ∧ (!o) = !decide (c3pEven i) := by
  by_cases e : c3pEven i
  · refine ⟨true, ?_, by simp [e]⟩
    funext y
    simp only [win,window,c3pDigestWindow,e,(show c3pEven (side true) by decide),↓reduceIte]
  · refine ⟨false, ?_, by simp [e]⟩
    funext y
    simp only [win,window,c3pDigestWindow,e,(show ¬ c3pEven (side false) by decide),↓reduceIte]

def forecast (a : Nat) (i : Index) (b : Bool) (s : Selection) (h : Log) (z : Block) : BitVec 256 :=
  let prev := win i (outputAt h a)
  match s with
  | none => prev
  | some (j,k) =>
    (prev ^^^ maskB b (pick b h (projP (inputAt h a)) j)) ^^^ maskB b (pick b h (projP z) k)

def fullProbe (a : Nat) (i : Index) (b : Bool) (s : Selection) : Probe :=
  probeF 255 1344 rfl (fun h z w => win i w = forecast a i b s h z)
    (fun _ _ => forward_fibre i _)

abbrev EarlyIndex (T : Nat) := Fin T × Fin T × Bool × Selection

def earlySchedule {T : Nat} (t : EarlyIndex T) : Schedule :=
  [(t.2.1.val,fullProbe t.1.val (side t.2.2.1) (!t.2.2.1) t.2.2.2)]

theorem early_ordered {T : Nat} {l : Log} (ok : Legal T l) (safe : ¬ Overflow l)
    {i : Index} {x y z w : Block} {u v : BitVec 256} {a b m n : Nat}
    (pair : PairAt l i x y z w u v a b m n) (ab : a < b)
    (cond : win i y = win i w ∨ max m n < max a b) :
    ∃ t : EarlyIndex T, ticket (earlySchedule t) l := by
  obtain ⟨_,ox,oz,fx,_,fz,dz,cu,cv,pu,pv,_,eq⟩ := pair
  obtain ⟨o,orientation,hb⟩ := two_windows' i
  have hox : oddSide x = !o := ox.trans hb.symm
  have hoz : oddSide z = !o := oz.trans hb.symm
  have target : ∃ s, win (side o) w = forecast a (side o) (!o) s ((clean l).take b) z := by
    rcases cond with raw | before
    · refine ⟨none,?_⟩
      simp only [forecast,readY fx ab,orientation,raw]
    · rw [hox] at pu; rw [hoz] at pv; rw [hox, hoz] at eq
      obtain ⟨j,hj⟩ := column (n := b) ok safe cu (by omega) pu
      obtain ⟨k,hk⟩ := column (n := b) ok safe cv (by omega) pv
      refine ⟨some (j,k),?_⟩
      simp only [forecast,readY fx ab,readX fx ab,orientation,hj,hk,eq,
        BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  obtain ⟨s,hs⟩ := target
  let t : EarlyIndex T := (⟨a,first_lt ok fx⟩,⟨b,first_lt ok fz⟩,o,s)
  refine ⟨t,by simp [earlySchedule],?_⟩
  exact hit_one (forward_hit (fullProbe a (side o) (!o) s) fz dz hs)

theorem early_witness {T : Nat} {l : Log} (ok : Legal T l) (bad : Early l) :
    ∃ t : EarlyIndex T, ticket (earlySchedule t) l := by
  obtain ⟨safe,i,x,y,z,w,u,v,a,b,m,n,pair,cond⟩ := bad
  rcases lt_or_gt_of_ne pair.times with ab|ba
  · exact early_ordered ok safe pair ab cond
  · apply early_ordered ok safe pair.flip ba
    rcases cond with e|c
    · exact Or.inl e.symm
    · exact Or.inr (by omega)

theorem early_bound : CostOf Early (fun T => 40*T^2/2^256) := by
  apply of_frames
  intro f
  refine (f.cover Early (fun t : EarlyIndex f.T => ticket (earlySchedule t)) 255
    (fun _ ok bad => early_witness ok bad) (fun t => ticket_price f 255 (earlySchedule t) rfl)).trans_eq ?_
  simp only [EarlyIndex,Selection,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_option,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  congr 1; ring

end
end GradedTwoPermutation.Sampling.C18
