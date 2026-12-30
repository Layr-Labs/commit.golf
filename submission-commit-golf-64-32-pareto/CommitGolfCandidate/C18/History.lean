import CommitGolfCandidate.C18.Schedule

/-! The recorded public horizon, consistency, and transport from actual
marked rows to predictable tests on the marker-free history. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent OracleSpec OracleComp.DeferredSampling GradedParent.C2.T.Rows
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2100
noncomputable section


structure Legal (T : Nat) (l : Log) : Prop where
  size : l.length ≤ T
  consistent : ∃ c : Compression, ∀ k v, PublicRow.compression k v ∈ l.map MarkedRow.erase → c k = v

theorem recorded (o : Oracle) (p : OracleComp World Unit) (T : Nat)
    (bounded : PublicQueryBound p T) (z : Unit × List PublicRow)
    (hz : z ∈ support (fixedOracleRun o (recordRows p))) :
    z.2.length ≤ T ∧ ∀ k v, PublicRow.compression k v ∈ z.2 → o.compression k = v := by
  induction p using OracleComp.inductionOn generalizing T z with
  | pure u =>
    rw [record_rows_pure,fixed_oracle_run_pure,support_pure,Set.mem_singleton_iff] at hz
    subst z; simp
  | query_bind q k ih =>
    change Oracle.callCost q ≤ T ∧
      (∀ a, PublicQueryBound (k a) (T - Oracle.callCost q)) at bounded
    rw [record_rows_query] at hz
    rcases q with i|q
    · rw [fixed_oracle_run_private] at hz
      obtain ⟨v,_,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [fixed_oracle_run_map,support_map] at hz
      obtain ⟨z,hin,rfl⟩ := Set.mem_image _ _ _ |>.mp hz
      exact ih v T (by simpa only [Oracle.callCost,Nat.sub_zero] using bounded.2 v) z hin
    · rw [fixed_oracle_run_public,fixed_oracle_run_map,support_map] at hz
      obtain ⟨z,hin,rfl⟩ := Set.mem_image _ _ _ |>.mp hz
      have one : 1 ≤ T := bounded.1
      obtain ⟨size,co⟩ := ih (o.answer (m := Id) q) (T-1)
        (bounded.2 (o.answer (m := Id) q)) z hin
      constructor
      · rcases q with k|x|y <;> simp only [queryRows,List.length_append,List.length_singleton] <;> omega
      · intro k v a
        rcases List.mem_append.mp a with first|late
        · rcases q with x|x|y <;> simp only [queryRows,List.mem_singleton] at first <;> cases first
          rfl
        · exact co _ _ late

structure Frame where
  p : OracleComp World Unit
  T : Nat
  bounded : PublicQueryBound p T
  room : T ≤ 2^121

set_option linter.constructorNameAsVariable false in
theorem Frame.legal (f : Frame) (z : Unit × List MarkedRow) (hz : z ∈ support (law f.p)) :
    Legal f.T z.2 := by
  unfold law at hz
  rw [support_bind] at hz
  obtain ⟨o,hs⟩ := Set.mem_iUnion.mp hz
  obtain ⟨_,h⟩ := Set.mem_iUnion.mp hs
  have m : (z.1,z.2.map MarkedRow.erase) ∈ support (fixedOracleRun o (recordRows f.p)) := by
    rw [← marked_rows_erase,support_map]
    exact ⟨z,h,rfl⟩
  obtain ⟨sz,ok⟩ := recorded o f.p f.T f.bounded _ m
  exact ⟨by simpa using sz,o.compression,ok⟩

def Frame.risk (f : Frame) (E : Log → Prop) : ENNReal := Pr{let z ← law f.p}[E z.2]

theorem Frame.pay (f : Frame) (E : Log → Prop) (d : Nat) (S : Schedule)
    (uniq : (S.map Prod.fst).Nodup) (bits : points S = d)
    (charge : ∀ l, E l → AllHit (clean l) S) : f.risk E ≤ rate d := by
  rw [← bits]
  exact (prEvent_mono _ _ _ (fun z e => charge z.2 e)).trans
    (scheduled f.p f.T f.bounded f.room S uniq)

theorem Frame.impossible (f : Frame) (E : Log → Prop) (d : Nat)
    (bad : ∀ l, E l → False) : f.risk E ≤ rate d :=
  (prEvent_eq_zero_of_forall_mem_support (law f.p) _ (fun z _ e => bad z.2 e)).le.trans zero_le

set_option linter.constructorNameAsVariable false in
theorem Frame.cover {ι : Type} [Fintype ι] (f : Frame) (E : Log → Prop)
    (X : ι → Log → Prop) (d : Nat)
    (hit : ∀ l, Legal f.T l → E l → ∃ i, X i l)
    (each : ∀ i, f.risk (X i) ≤ rate d) :
    f.risk E ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) / 2^d) := by
  have union := prEvent_exists_le_card_mul (law f.p) (fun i z => X i z.2) each
  have h1 : f.risk E ≤ Pr{let z ← law f.p}[∃ i, X i z.2] := by
    unfold risk
    have g := f.legal
    generalize law f.p = mx at g ⊢
    exact prEvent_mono_of_support _ _ _ (fun z hz h => hit _ (g z hz) h)
  refine h1.trans (union.trans_eq ?_)
  unfold rate
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),mul_one_div]

theorem of_frames (E : Log → Prop) (g : ℝ → ℝ)
    (proof : ∀ f : Frame, f.risk E ≤ ENNReal.ofReal (g (f.T : ℝ))) : CostOf E g := by
  intro p q k _ small cap bounded
  let f : Frame := ⟨p,q + 2^32,bounded.mono cap,by omega⟩
  have e : (f.T : ℝ) = (q : ℝ) + 2^32 := by change ((q+2^32 : Nat) : ℝ) = _; rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  rw [← e]
  exact proof f

theorem clean_map (l : Log) : (clean l).map MarkedRow.erase = l.map MarkedRow.erase := by
  have e : MarkedRow.erase ∘ scrub = MarkedRow.erase := by funext r; cases r <;> rfl
  rw [clean,List.map_map,e]

theorem first_lt {T : Nat} {l : Log} {r : PublicRow} {n : Nat}
    (legal : Legal T l) (first : First l r n) : n < T := by
  have h := (List.getElem?_eq_some_iff.mp first.1).choose
  rw [List.length_map] at h
  exact h.trans_le legal.size

theorem first_fresh {l : Log} {r : PublicRow} {n : Nat} (a : First l r n) :
    r ∉ ((clean l).take n).map MarkedRow.erase := by
  rw [List.map_take,clean_map]
  intro mem
  obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_take] at e
  split at e
  · exact a.2 i (by assumption) e
  · cases e

theorem first_hit {l : Log} {r : MarkedRow} {n : Nat} (P : Probe)
    (a : First l r.erase n) (e : l[n]? = some r) (h : P.test ((clean l).take n) (scrub r)) :
    Hit (clean l) (n,P) := by
  refine ⟨scrub r,?_,?_,h⟩
  · simp [clean,e]
  · have he : (scrub r).erase = r.erase := by cases r <;> rfl
    rw [he]; exact first_fresh a

theorem comp_hit {l : Log} {k : BitVec 512} {v : BitVec 256} {n : Nat} (P : Probe)
    (a : First l (.compression k v) n)
    (h : P.test ((clean l).take n) (.compression k v 0)) :
    Hit (clean l) (n,P) := by
  have e := a.1
  rw [List.getElem?_map] at e
  cases hr : l[n]? with
  | none => simp [hr] at e
  | some r =>
    cases r <;> simp [hr,MarkedRow.erase] at e
    obtain ⟨rfl,rfl⟩ := e
    refine first_hit P ?_ hr h
    exact a

def cmpAt (h : Log) (t : Nat) : BitVec 256 :=
  match (h.map MarkedRow.erase)[t]? with
  | some (.compression _ v) => v
  | _ => 0

def inputAt (h : Log) (t : Nat) : Block :=
  match (h.map MarkedRow.erase)[t]? with
  | some (.permutation x _) => x
  | _ => 0

def outputAt (h : Log) (t : Nat) : Block :=
  match (h.map MarkedRow.erase)[t]? with
  | some (.permutation _ y) => y
  | _ => 0

theorem prefix_read {l : Log} {r : PublicRow} {m n : Nat} (a : First l r m) (lt : m < n) :
    (((clean l).take n).map MarkedRow.erase)[m]? = some r := by
  rw [List.map_take,clean_map,List.getElem?_take_of_lt lt,a.1]

theorem readC {l : Log} {k : BitVec 512} {v : BitVec 256} {m n : Nat}
    (a : First l (.compression k v) m) (lt : m < n) : cmpAt ((clean l).take n) m = v := by
  rw [cmpAt,prefix_read a lt]

theorem readX {l : Log} {x y : Block} {m n : Nat}
    (a : First l (.permutation x y) m) (lt : m < n) : inputAt ((clean l).take n) m = x := by
  rw [inputAt,prefix_read a lt]

theorem readY {l : Log} {x y : Block} {m n : Nat}
    (a : First l (.permutation x y) m) (lt : m < n) : outputAt ((clean l).take n) m = y := by
  rw [outputAt,prefix_read a lt]

theorem hit_one {l : Log} {i : Slot} (a : Hit l i) : AllHit l [i] := by
  intro j hj; rw [List.mem_singleton] at hj; subst j; exact a

theorem hit_cons {l : Log} {i : Slot} {S : Schedule} (a : Hit l i) (b : AllHit l S) :
    AllHit l (i::S) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|h
  · exact a
  · exact b j h
end
end GradedTwoPermutation.Sampling.C18
