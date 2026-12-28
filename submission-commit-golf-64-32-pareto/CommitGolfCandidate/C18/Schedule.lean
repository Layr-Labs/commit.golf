import CommitGolfCandidate.C18.Prices

/-! Fixed slot indices, adaptive prefix tests. The order in which a witness
lists its tests need not be their chronological order. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp GradedParent OracleSpec OracleComp.DeferredSampling GradedParent.C2.T.Rows
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2100
noncomputable section

abbrev Slot := Nat × Probe
abbrev Schedule := List Slot

def points (S : Schedule) := (S.map (fun i => i.2.bits)).sum

def Hit (l : Log) (i : Slot) : Prop :=
  ∃ r, l[i.1]? = some r ∧ Trial i.2.test (l.take i.1) r

def AllHit (l : Log) (S : Schedule) := ∀ i ∈ S, Hit l i

def Pending (h : Log) (S : Schedule) : Prop :=
  (S.map Prod.fst).Nodup ∧ ∀ i ∈ S, h.length ≤ i.1

theorem hit_current (h : Log) (r : MarkedRow) (tail : Log) (i : Slot)
    (now : i.1 = h.length) (hit : Hit (h ++ r :: tail) i) :
    Trial i.2.test h r := by
  obtain ⟨x,a,b⟩ := hit
  rw [now,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero] at a
  cases a
  rwa [now,List.take_left] at b

theorem schedule_step (s : Tables) (h : Log) (past : Past s h) (room : h.length ≤ 2^121)
    (q : PublicSpec.Domain) (K : PublicSpec.Range q × Tables → ProbComp Log)
    (ih : ∀ z ∈ support (s.step q), ∀ S : Schedule, Pending (h ++ [emitRow q z.1]) S →
      Pr{let rest ← K z}[AllHit ((h ++ [emitRow q z.1]) ++ rest) S] ≤ rate (points S))
    (S : Schedule) (wait : Pending h S) :
    Pr{let l ← (s.step q >>= fun z => List.cons (emitRow q z.1) <$> K z)}[
      AllHit (h ++ l) S] ≤ rate (points S) := by
  classical
  by_cases present : ∃ i ∈ S, i.1 = h.length
  · obtain ⟨i,hi,time⟩ := present
    let tail := S.erase i
    have π : S.Perm (i :: tail) := List.perm_cons_erase hi
    have parts := (π.map Prod.fst).nodup_iff.mp wait.1
    rw [List.map_cons,List.nodup_cons] at parts
    have later (r : MarkedRow) : Pending (h ++ [r]) tail := by
      refine ⟨parts.2,?_⟩
      intro j hj
      have ne : i.1 ≠ j.1 := fun e => parts.1 (List.mem_map.mpr ⟨j,hj,e.symm⟩)
      have ge := wait.2 j (π.mem_iff.mpr (List.mem_cons_of_mem _ hj))
      rw [List.length_append,List.length_singleton]
      omega
    have eq : points S = i.2.bits + points tail := by
      unfold points; rw [(π.map (fun j => j.2.bits)).sum_eq,List.map_cons,List.sum_cons]
    rw [eq,← rate_add]
    refine (prEvent_bind_le_prEvent_mul_of_forall_le_of_support (s.step q) _
      (fun z => Trial i.2.test h (emitRow q z.1)) _ (ε := rate (points tail)) ?_ ?_).trans
        (mul_le_mul_of_nonneg_right (i.2.price s h past room q) zero_le)
    · intro z hz _
      rw [prEvent_map]
      refine (prEvent_mono _ _ _ ?_).trans (ih z hz tail (later _))
      intro l all j hj
      rw [← List.append_cons]
      exact all j (π.mem_iff.mpr (List.mem_cons_of_mem _ hj))
    · intro z _ miss
      rw [prEvent_map]
      exact prEvent_eq_zero_of_forall_mem_support _ _ (fun l _ all =>
        miss (hit_current h _ l i time (all i hi)))
  · apply prEvent_bind_le_of_forall_le_of_support
    intro z hz
    rw [prEvent_map]
    refine (prEvent_mono _ _ _ ?_).trans (ih z hz S ⟨wait.1,?_⟩)
    · intro l a; rw [← List.append_cons]; exact a
    intro j hj
    have ne : j.1 ≠ h.length := fun e => present ⟨j,hj,e⟩
    have ge := wait.2 j hj
    rw [List.length_append,List.length_singleton]
    omega

theorem pending_bound (p : OracleComp World Unit) (n : Nat) (bounded : PublicQueryBound p n)
    (s : Tables) (h : Log) (past : Past s h) (room : h.length + n ≤ 2^121)
    (S : Schedule) (wait : Pending h S) :
    Pr{let l ← post s p}[AllHit (h ++ l) S] ≤ rate (points S) := by
  induction p using OracleComp.inductionOn generalizing s h n S with
  | pure u =>
    rw [(post_pure s u).prEvent_eq]
    cases S with
    | nil => rw [show points [] = 0 from rfl,rate_zero]; exact prEvent_le_one _
    | cons i L =>
      refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le.trans zero_le
      intro l mem sat
      simp only [support_pure,Set.mem_singleton_iff] at mem
      subst l
      rw [List.append_nil] at sat
      obtain ⟨r,a,_⟩ := sat i List.mem_cons_self
      rw [List.getElem?_eq_none (wait.2 i List.mem_cons_self)] at a
      cases a
  | query_bind q k ih =>
    change Oracle.callCost q ≤ n ∧
      (∀ v, PublicQueryBound (k v) (n - Oracle.callCost q)) at bounded
    rcases q with coins|q
    · rw [(post_coins s coins k).prEvent_eq]
      apply prEvent_bind_le_of_forall_le_of_support
      intro a _
      exact ih a n (by simpa only [Oracle.callCost,Nat.sub_zero] using bounded.2 a) s h past room S wait
    · rw [(post_public s q k).prEvent_eq]
      refine schedule_step s h past (by omega) q (fun z => post z.2 (k z.1)) ?_ S wait
      intro z hz L hl
      have one : 1 ≤ n := bounded.1
      refine ih z.1 (n-1) (bounded.2 z.1) z.2 _ (past.advance q z hz) ?_ L hl
      rw [List.length_append,List.length_singleton]
      omega

theorem scheduled (p : OracleComp World Unit) (T : Nat) (bounded : PublicQueryBound p T)
    (room : T ≤ 2^121) (S : Schedule) (unique : (S.map Prod.fst).Nodup) :
    Pr{let z ← law p}[AllHit (clean z.2) S] ≤ rate (points S) := by
  have prior := pending_bound p T bounded initial [] past0 (by simpa) S
    ⟨unique,fun _ _ => Nat.zero_le _⟩
  have e := (start_eq p).prEvent_eq (fun l => AllHit l S)
  rw [prEvent_map] at e
  exact e.le.trans prior

end
end GradedTwoPermutation.Sampling.C18
