import CommitGolfCandidate.C18.Overflow

/-! An inverse-first row and two supporting compression slots (parity-aware Win #2).
The witness space includes `b : Bool` for `oddSide x`, matching `4 * T^3 / 2^416`. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent OracleSpec OracleComp.DeferredSampling GradedParent.C2.T.Rows
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2100
noncomputable section

def beforeBoth (b : Bool) (m k : Nat) : Probe :=
  probeI 415 1184 rfl
    (fun h x => projP x = retainedB b (cmpAt h m) ∧ projV x = low240 (cmpAt h k))
    (fun _ => inverse_both _ _)

def beforeP (b : Bool) (m : Nat) : Probe :=
  probeI 175 1424 rfl (fun h x => projP x = retainedB b (cmpAt h m))
    (fun _ => inverse_P _)

def beforeV (k : Nat) : Probe :=
  probeI 239 1360 rfl (fun h x => projV x = low240 (cmpAt h k))
    (fun _ => inverse_V _)

def futureShared (b : Bool) : Probe :=
  probeI 175 1424 rfl
    (fun _ x => projP x = if b then (projV x).extractLsb' 64 128 ++ (projV x).extractLsb' 0 48
      else hi 176 64 (projV x))
    (fun _ => by cases b <;> [exact inverse_reused; exact inverse_reused_odd])

def afterP (b : Bool) (n : Nat) : Probe :=
  probeC 176 80 rfl (fun h u => retainedB b u = projP (inputAt h n))
    (fun _ => bucket_fibre b _)

def afterV (n : Nat) : Probe :=
  probeC 240 16 rfl (fun h v => low240 v = projV (inputAt h n))
    (fun _ => low_fibre _)

def InverseAt (b : Bool) (n m k : Nat) (l : Log) : Prop :=
  ∃ x y j u t v, oddSide x = b ∧ First l (.permutation x y) n ∧ l[n]? = some (.inverse x y) ∧
    First l (.compression j u) m ∧ First l (.compression t v) k ∧
    projP x = retainedB b u ∧ projV x = low240 v

theorem inv_hit {l : Log} {x y : Block} {n : Nat} (P : Probe)
    (a : First l (.permutation x y) n) (e : l[n]? = some (.inverse x y))
    (h : P.test ((clean l).take n) (.inverse x y)) : Hit (clean l) (n,P) :=
  first_hit (r := .inverse x y) P a e h

theorem cross_ne {l : Log} {x y : Block} {j : BitVec 512} {v : BitVec 256} {a b : Nat}
    (f : First l (.permutation x y) a) (c : First l (.compression j v) b) : a ≠ b := by
  intro eq; subst b; cases unique_at f c

theorem inverse_at_price (f : Frame) (b : Bool) (n m k : Nat) :
    f.risk (InverseAt b n m k) ≤ rate 415 := by
  by_cases nm : n = m
  · subst m
    apply f.impossible
    rintro l ⟨x,y,j,u,t,v,_,a,_,b',_⟩
    exact cross_ne a b' rfl
  by_cases nk : n = k
  · subst k
    apply f.impossible
    rintro l ⟨x,y,j,u,t,v,_,a,_,_,c,_⟩
    exact cross_ne a c rfl
  rcases lt_or_gt_of_ne nm with n_m | m_n
  · rcases lt_or_gt_of_ne nk with n_k | k_n
    · by_cases mk : m = k
      · subst k
        refine f.pay _ 415 [(n,futureShared b),(m,afterV n)] (by simp [nm]) rfl ?_
        rintro l ⟨x,y,j,u,t,v,hb,a,e,b',c,P,V⟩
        have eq := unique_at b' c
        have uv : u = v := by injection eq
        refine hit_cons (inv_hit _ a e ?_) (hit_one (comp_hit _ c ?_))
        · change projP x = if b then (projV x).extractLsb' 64 128 ++ (projV x).extractLsb' 0 48
            else hi 176 64 (projV x)
          rw [P,V,uv]
          cases b
          · simp only [retainedB, Bool.false_eq_true, ↓reduceIte]
          · simp only [retainedB, ↓reduceIte]
            apply BitVec.eq_of_getLsbD_eq; intro idx hidx
            simp only [low240, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
            by_cases h : idx < 48
            · simp [h, show idx < 240 by omega]
            · simp [h, show idx - 48 < 128 by omega, show 64 + (idx - 48) < 240 by omega]
        · change low240 v = projV (inputAt ((clean l).take m) n)
          rw [readX a n_m,V]
      · have tighter : rate 416 ≤ rate 415 := by
          apply ENNReal.ofReal_le_ofReal
          norm_num
        refine le_trans (f.pay _ 416 [(m,afterP b n),(k,afterV n)] (by simp [mk]) rfl ?_) tighter
        rintro l ⟨x,y,j,u,t,v,_,a,_,b',c,P,V⟩
        refine hit_cons (comp_hit _ b' ?_) (hit_one (comp_hit _ c ?_))
        · change retainedB b u = projP (inputAt ((clean l).take m) n)
          rw [readX a n_m,P]
        · change low240 v = projV (inputAt ((clean l).take k) n)
          rw [readX a n_k,V]
    · refine f.pay _ 415 [(n,beforeV k),(m,afterP b n)] (by simp [nm]) rfl ?_
      rintro l ⟨x,y,j,u,t,v,_,a,e,b',c,P,V⟩
      refine hit_cons (inv_hit _ a e ?_) (hit_one (comp_hit _ b' ?_))
      · change projV x = low240 (cmpAt ((clean l).take n) k)
        rw [readC c k_n,V]
      · change retainedB b u = projP (inputAt ((clean l).take m) n)
        rw [readX a n_m,P]
  · rcases lt_or_gt_of_ne nk with n_k | k_n
    · refine f.pay _ 415 [(n,beforeP b m),(k,afterV n)] (by simp [nk]) rfl ?_
      rintro l ⟨x,y,j,u,t,v,_,a,e,b',c,P,V⟩
      refine hit_cons (inv_hit _ a e ?_) (hit_one (comp_hit _ c ?_))
      · change projP x = retainedB b (cmpAt ((clean l).take n) m)
        rw [readC b' m_n,P]
      · change low240 v = projV (inputAt ((clean l).take k) n)
        rw [readX a n_k,V]
    · refine f.pay _ 415 [(n,beforeBoth b m k)] (by simp) rfl ?_
      rintro l ⟨x,y,j,u,t,v,_,a,e,b',c,P,V⟩
      refine hit_one (inv_hit _ a e ?_)
      change projP x = retainedB b (cmpAt ((clean l).take n) m) ∧
        projV x = low240 (cmpAt ((clean l).take n) k)
      rw [readC b' m_n,readC c k_n,P,V]
      exact ⟨rfl,rfl⟩

theorem inverse_bound : CostOf Back (fun T => 4*T^3/2^416) := by
  apply of_frames
  intro f
  let X (t : Bool × Fin f.T × Fin f.T × Fin f.T) := InverseAt t.1 t.2.1 t.2.2.1 t.2.2.2
  refine (f.cover Back X 415 ?_ (fun t => inverse_at_price f _ _ _ _)).trans_eq ?_
  · rintro l ok ⟨x,y,n,u,a,e,⟨j,ju⟩,p,t,v,tv,w⟩
    obtain ⟨m,b'⟩ := earliest ju
    obtain ⟨k,c⟩ := earliest tv
    exact ⟨(oddSide x,⟨n,first_lt ok a⟩,⟨m,first_lt ok b'⟩,⟨k,first_lt ok c⟩),
      x,y,j,u,t,v,rfl,a,e,b',c,p.symm,w.symm⟩
  · simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    congr 1; ring

end
end GradedTwoPermutation.Sampling.C18
