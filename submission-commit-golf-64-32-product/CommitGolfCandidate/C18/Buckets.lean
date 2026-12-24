import CommitGolfCandidate.C18.Overflow

/-! Three predictable columns. The enumeration is fixed for every history,
including histories where the bucket is large. Non-overflow is used only
in the deterministic proof that a desired column is present. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent OracleSpec OracleComp.DeferredSampling GradedParent.C2.T.Rows
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2100
noncomputable section


def inBucket (b : Bool) (h : Log) (p : BitVec 176) (u : BitVec 256) : Prop :=
  retainedB b u = p ∧ ∃ k, PublicRow.compression k u ∈ h.map MarkedRow.erase

abbrev Bucket (b : Bool) (h : Log) (p : BitVec 176) := {u // inBucket b h p u}

@[instance_reducible] def number (b : Bool) (h : Log) (p : BitVec 176) := Fintype.ofFinite (Bucket b h p)

def rank (b : Bool) (h : Log) (p : BitVec 176) : Bucket b h p ≃ Fin (@Fintype.card _ (number b h p)) :=
  @Fintype.equivFin _ (number b h p)

def pick (b : Bool) (h : Log) (p : BitVec 176) (j : Fin 3) : BitVec 256 :=
  if a : j.val < @Fintype.card _ (number b h p)
  then ((rank b h p).symm ⟨j.val,a⟩).val else 0

theorem short_bucket {T : Nat} {l : Log} (ok : Legal T l) (safe : ¬ Overflow l)
    (b : Bool) (n : Nat) (p : BitVec 176) :
    @Fintype.card _ (number b ((clean l).take n) p) ≤ 3 := by
  classical
  let h := (clean l).take n
  by_contra! large
  have four : 4 ≤ @Fintype.card _ (number b h p) := large
  let v (i : Fin 4) := (rank b h p).symm (Fin.castLE four i)
  have inj : Function.Injective v := (rank b h p).symm.injective.comp (Fin.castLE_injective four)
  choose key hit using fun i => (v i).property.2
  have mem (i : Fin 4) : PublicRow.compression (key i) (v i).val ∈ l.map MarkedRow.erase := by
    have a := hit i
    unfold h at a
    rw [List.map_take,clean_map] at a
    exact List.mem_of_mem_take a
  apply safe
  refine ⟨b,key,fun i => (v i).val,p,?_,fun i => ⟨mem i,(v i).property.1⟩⟩
  obtain ⟨c,consistent⟩ := ok.consistent
  intro i j e
  apply inj
  apply Subtype.ext
  have a := consistent _ _ (mem i)
  rw [e] at a
  exact a.symm.trans (consistent _ _ (mem j))

theorem column {T : Nat} {l : Log} (ok : Legal T l) (safe : ¬ Overflow l)
    {b : Bool} {m n : Nat} {u : BitVec 256} {p : BitVec 176}
    (seen : ∃ k, First l (.compression k u) m) (lt : m < n) (value : retainedB b u = p) :
    ∃ j : Fin 3, pick b ((clean l).take n) p j = u := by
  obtain ⟨k,a⟩ := seen
  let h := (clean l).take n
  let member : Bucket b h p := ⟨u,value,k,List.mem_of_getElem? (prefix_read a lt)⟩
  let i := rank b h p member
  refine ⟨Fin.castLE (short_bucket ok safe b n p) i,?_⟩
  change pick b h p ⟨i.val,_⟩ = u
  rw [pick,dite_eq_left i.isLt]
  change ((rank b h p).symm (rank b h p member)).val = u
  rw [Equiv.symm_apply_apply]

def side (b : Bool) : Index := if b then ⟨0,by decide⟩ else ⟨1,by decide⟩

theorem two_windows (i : Index) : ∃ b, win (side b) = win i := by
  by_cases e : c3pEven i
  · refine ⟨true,?_⟩
    funext y
    simp only [win,window,c3pDigestWindow,e,(show c3pEven (side true) by decide),↓reduceIte]
  · refine ⟨false,?_⟩
    funext y
    simp only [win,window,c3pDigestWindow,e,(show ¬ c3pEven (side false) by decide),↓reduceIte]

variable {l : Log} {i : Index} {x y z w : Block} {u v : BitVec 256} {a b m n : Nat}

theorem PairAt.times (h : PairAt l i x y z w u v a b m n) : a ≠ b := by
  obtain ⟨ne,_,_,fx,_,fz,_⟩ := h
  intro e; subst b
  have eq := unique_at fx fz
  exact ne (by injection eq)

theorem PairAt.flip (h : PairAt l i x y z w u v a b m n) :
    PairAt l i z w x y v u b a n m := by
  obtain ⟨ne,ox,oz,fx,dx,fz,dz,cu,cv,pu,pv,top,eq⟩ := h
  exact ⟨ne.symm,oz,ox,fz,dz,fx,dx,cv,cu,pv,pu,top.symm,eq.symm⟩

theorem forward_hit (P : Probe) (a : First l (.permutation x y) n) (e : l[n]? = some (.forward x y))
    (h : P.test ((clean l).take n) (.forward x y)) : Hit (clean l) (n,P) :=
  first_hit (r := .forward x y) P a e h

end
end GradedTwoPermutation.Sampling.C18
