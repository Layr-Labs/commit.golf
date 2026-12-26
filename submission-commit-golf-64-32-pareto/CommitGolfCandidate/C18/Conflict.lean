import CommitGolfCandidate.C18.Leaf
import CommitGolfCandidate.GradedReference.C7Tag.GPaths

/-! Deterministic conflict extraction for a checker transcript (`drop22_23` / `swapW23` layout).
Both even and odd leaves expose `drop240` of `q` and `r`, eliminating `mid240` completely. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf CommitGolf.Riscv OracleComp GradedParent GradedParent.ShortTree
open GradedTwoPermutation.Checker GradedTwoPermutation.RV64
open GradedParent.C2.T GradedParent.C2.T.Rows
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

theorem unpack (v w : Words 32) (e : middle v = middle w)
    (q : c3pQInput v = c3pQInput w) (r : c3pRInput v = c3pRInput w) : v = w := by
  have p0 := pack_words8_injective q
  have p1 := pack_words8_injective (sep e).2
  have p2 := pack_words8_injective (sep e).1
  have p3 := pack_words8_injective r
  funext k
  fin_cases k
  · exact congrFun p0 (0 : Fin 8)
  · exact congrFun p0 (1 : Fin 8)
  · exact congrFun p0 (2 : Fin 8)
  · exact congrFun p0 (3 : Fin 8)
  · exact congrFun p0 (4 : Fin 8)
  · exact congrFun p0 (5 : Fin 8)
  · exact congrFun p0 (6 : Fin 8)
  · exact congrFun p0 (7 : Fin 8)
  · exact congrFun p1 (0 : Fin 8)
  · exact congrFun p1 (1 : Fin 8)
  · exact congrFun p1 (2 : Fin 8)
  · exact congrFun p1 (3 : Fin 8)
  · exact congrFun p1 (4 : Fin 8)
  · exact congrFun p1 (5 : Fin 8)
  · exact congrFun p1 (6 : Fin 8)
  · exact congrFun p1 (7 : Fin 8)
  · exact congrFun p2 (0 : Fin 8)
  · exact congrFun p2 (1 : Fin 8)
  · exact congrFun p2 (2 : Fin 8)
  · exact congrFun p2 (3 : Fin 8)
  · exact congrFun p2 (4 : Fin 8)
  · exact congrFun p2 (5 : Fin 8)
  · exact congrFun p2 (6 : Fin 8)
  · exact congrFun p2 (7 : Fin 8)
  · exact congrFun p3 (0 : Fin 8)
  · exact congrFun p3 (1 : Fin 8)
  · exact congrFun p3 (2 : Fin 8)
  · exact congrFun p3 (3 : Fin 8)
  · exact congrFun p3 (4 : Fin 8)
  · exact congrFun p3 (5 : Fin 8)
  · exact congrFun p3 (6 : Fin 8)
  · exact congrFun p3 (7 : Fin 8)

theorem unpack_odd (v w : Words 32) (e : middleOdd v = middleOdd w)
    (q : c3pRInput v = c3pRInput w) (r : packWords8 (midB v) = packWords8 (midB w)) : v = w := by
  exact unpack v w (by unfold middle; rw [r, (sep e).1]) (sep e).2 q

theorem drop240_of_drop240Raw {a c : BitVec 256} (h : drop240Raw a = drop240Raw c) :
    drop240 a = drop240 c := by
  obtain ⟨h192, h0⟩ := sep h
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [drop240, drop240, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hj, decide_true, Bool.true_and, Nat.zero_add]
  rw [swapW23_getLsbD _ j (by omega), swapW23_getLsbD _ j (by omega)]
  by_cases h1 : j < 128
  · simp only [h1, ↓reduceIte]
    simpa [BitVec.getLsbD_extractLsb', show j < 176 by omega] using
      congrArg (fun u : BitVec 176 => u.getLsbD j) h0
  · by_cases h2 : j < 192
    · simp only [h1, h2, ↓reduceIte]
      simpa [BitVec.getLsbD_extractLsb', show j - 128 < 64 by omega,
        show 192 + (j - 128) = j + 64 by omega] using
        congrArg (fun u : BitVec 64 => u.getLsbD (j - 128)) h192
    · simp only [h1, h2, ↓reduceIte]
      simpa [BitVec.getLsbD_extractLsb', show j - 64 < 176 by omega] using
        congrArg (fun u : BitVec 176 => u.getLsbD (j - 64)) h0

theorem drop240Raw_of_retained_feed (b : Bool) {a c : BitVec 256}
    (hr : retainedB b a = retainedB b c) (hf : feedB b a = feedB b c) :
    drop240Raw a = drop240Raw c := by
  cases b
  · simp only [retainedB, feedB, Bool.false_eq_true, ↓reduceIte] at hr hf
    obtain ⟨h192, h64⟩ := sep hr
    unfold drop240Raw
    rw [h192]
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    by_cases h1 : j < 64
    · simpa [BitVec.getLsbD_extractLsb', h1, hj] using congrArg (fun u : BitVec 64 => u.getLsbD j) hf
    · simpa [BitVec.getLsbD_extractLsb', show j - 64 < 112 by omega,
        show 64 + (j - 64) = j by omega, hj] using
        congrArg (fun u : BitVec 112 => u.getLsbD (j - 64)) h64
  · simp only [retainedB, feedB, ↓reduceIte] at hr hf
    unfold drop240Raw
    rw [hf, hr]

theorem drop240Raw_of_embed240 {t1 t2 : BitVec 16} {a c : BitVec 256}
    (h : embed240 t1 a = embed240 t2 c) : drop240Raw a = drop240Raw c := by
  obtain ⟨h192, hlow⟩ := sep h
  unfold drop240Raw
  rw [h192, (sep hlow).2]

theorem same_input_even {c : Compression} {p : Block → Block} {i : Index} (he : c3pEven i)
    {s t : Salt120} {v w : Words 32} (h : input c i v s = input c i w t)
    (e : digest c p i v s = digest c p i w t) :
    middle v = middle w ∧ drop240 (qDig c i v) = drop240 (qDig c i w) ∧
      drop240 (rDig c i v) = drop240 (rDig c i w) := by
  have heq := h
  rw [input_even_of he, input_even_of he] at h
  unfold inputEven at h
  have pair := sep (sep h).2
  have hm := sep pair.1
  have hqpart := sep pair.2
  have hq192 := hqpart.1
  have hq64 := (sep hqpart.2).2
  unfold digest at e
  rw [heq] at e
  have hh : maskB (!decide (c3pEven i)) (qDig c i v) = maskB (!decide (c3pEven i)) (qDig c i w) :=
    (BitVec.xor_right_inj _).mp (rot_injective i e)
  have hu : feedB false (c3pQ c v) = feedB false (c3pQ c w) := by
    simp only [he, decide_true, Bool.not_true, maskB, qDig, qInput, ↓reduceIte] at hh
    exact (sep hh).2
  have hret : retainedB false (c3pQ c v) = retainedB false (c3pQ c w) := by
    simp only [retainedB, Bool.false_eq_true, ↓reduceIte, hq192, hq64]
  have hqv : qDig c i v = c3pQ c v := by simp only [qDig, qInput, c3pQ, he, ↓reduceIte]; rfl
  have hqw : qDig c i w = c3pQ c w := by simp only [qDig, qInput, c3pQ, he, ↓reduceIte]; rfl
  have hrv : rDig c i v = c3pR c v := by simp only [rDig, rInput, c3pR, he, ↓reduceIte]; rfl
  have hrw : rDig c i w = c3pR c w := by simp only [rDig, rInput, c3pR, he, ↓reduceIte]; rfl
  refine ⟨hm.2, ?_, ?_⟩
  · rw [hqv, hqw]
    exact drop240_of_drop240Raw (drop240Raw_of_retained_feed false hret hu)
  · rw [hrv, hrw]
    exact drop240_of_drop240Raw (drop240Raw_of_embed240 hm.1)

theorem same_input_odd {c : Compression} {p : Block → Block} {i : Index} (ho : ¬c3pEven i)
    {s t : Salt120} {v w : Words 32} (h : input c i v s = input c i w t)
    (e : digest c p i v s = digest c p i w t) :
    middleOdd v = middleOdd w ∧ drop240 (qDig c i v) = drop240 (qDig c i w) ∧
      drop240 (rDig c i v) = drop240 (rDig c i w) := by
  have heq := h
  rw [input_odd_of ho, input_odd_of ho] at h
  unfold inputOdd at h
  have htop := (sep (sep h).1).1
  have hmid := (sep (sep h).1).2
  have hq0 := (sep htop).2
  have hrm := sep hmid
  unfold digest at e
  rw [heq] at e
  have hh : maskB (!decide (c3pEven i)) (qDig c i v) = maskB (!decide (c3pEven i)) (qDig c i w) :=
    (BitVec.xor_right_inj _).mp (rot_injective i e)
  have hu : feedB true (qDig c i v) = feedB true (qDig c i w) := by
    simp only [ho, decide_false, Bool.not_false, maskB] at hh
    exact (sep hh).2
  have hret : retainedB true (qDig c i v) = retainedB true (qDig c i w) := by
    simp only [retainedB, ↓reduceIte, hq0]
  refine ⟨hrm.2, ?_, ?_⟩
  · exact drop240_of_drop240Raw (drop240Raw_of_retained_feed true hret hu)
  · exact drop240_of_drop240Raw (drop240Raw_of_embed240 hrm.1)

structure Trace (rs : List PublicRow) (c : Compression) (p : Block → Block)
    (i : Index) (s : Salt120) (v : Words 32) : Prop where
  q : PublicRow.compression (qInput i v) (qDig c i v) ∈ rs
  r : PublicRow.compression (rInput i v) (rDig c i v) ∈ rs
  final : PublicRow.permutation (input c i v s) (p (input c i v s)) ∈ rs

theorem Trace.mono {rs us : List PublicRow} (inc : ∀ x ∈ rs, x ∈ us)
    {c : Compression} {p : Block → Block} {i : Index} {s : Salt120} {v : Words 32}
    (h : Trace rs c p i s v) : Trace us c p i s v :=
  ⟨inc _ h.q, inc _ h.r, inc _ h.final⟩

def MaskEvent (rs : List PublicRow) : Prop :=
  ∃ (c : Compression) (p : Block → Block) (i : Index) (s t : Salt120) (v w : Words 32),
    Trace rs c p i s v ∧ Trace rs c p i t w ∧ input c i v s ≠ input c i w t ∧
      digest c p i v s = digest c p i w t

def Evidence (rs : List PublicRow) := GradedTreeWitness rs ∨ MaskEvent rs

theorem event_mono {rs us : List PublicRow} (inc : ∀ x ∈ rs, x ∈ us)
    (h : Evidence rs) : Evidence us := by
  rcases h with h | ⟨c,p,i,s,t,v,w,l,r,n,e⟩
  · exact Or.inl (tree_mono inc h)
  · exact Or.inr ⟨c,p,i,s,t,v,w,l.mono inc,r.mono inc,n,e⟩

theorem leaf_conflict (rs : List PublicRow) (c : Compression) (p : Block → Block)
    (i : Index) (s t : Salt120) (v w : Words 32)
    (l : Trace rs c p i s v) (r : Trace rs c p i t w)
    (e : digest c p i v s = digest c p i w t) (n : v ≠ w) : Evidence rs := by
  by_cases same : input c i v s = input c i w t
  · by_cases he : c3pEven i
    · obtain ⟨em,eq,er⟩ := same_input_even he same e
      apply Or.inl; apply Or.inr; apply Or.inl
      by_cases hq : qInput i v = qInput i w
      · exact ⟨_,_,_,_,l.r,r.r,fun hr => n (unpack v w em (by simpa [qInput, he] using hq)
          (by simpa [rInput, he] using hr)),er⟩
      · exact ⟨_,_,_,_,l.q,r.q,hq,eq⟩
    · obtain ⟨em,eq,er⟩ := same_input_odd he same e
      apply Or.inl; apply Or.inr; apply Or.inl
      by_cases hq : qInput i v = qInput i w
      · exact ⟨_,_,_,_,l.r,r.r,fun hr => n (unpack_odd v w em (by simpa [qInput, he] using hq)
          (by simpa [rInput, he] using hr)),er⟩
      · exact ⟨_,_,_,_,l.q,r.q,hq,eq⟩
  · exact Or.inr ⟨c,p,i,s,t,v,w,l,r,same,e⟩

structure Opening (o : Oracle) (i : Index) (e : Entry) (root : Commitment)
    (rs : List PublicRow) where
  salt : Salt120
  leaf : Trace rs o.compression o.permutation i salt (entryWords e)
  path : Path (GradedStep rs) (LENGTH + i.val) 0 LOG_LENGTH
    (digest o.compression o.permutation i (entryWords e) salt) root

theorem conflict (o : Oracle) (i : Index) (root : Commitment)
    (a b : Entry) (ne : a ≠ b) (rs us : List PublicRow)
    (l : Opening o i a root rs) (r : Opening o i b root us) : Evidence (rs ++ us) := by
  have inc₀ : ∀ v ∈ rs, v ∈ rs ++ us := fun _ h => List.mem_append_left _ h
  have inc₁ : ∀ v ∈ us, v ∈ rs ++ us := fun _ h => List.mem_append_right _ h
  rcases path_compare (rs ++ us) (GradedStep (rs ++ us)) (graded_local_compare _)
      (l.path.mono_step (fun _ _ _ _ s => gradedStep_mono inc₀ s))
      (r.path.mono_step (fun _ _ _ _ s => gradedStep_mono inc₁ s)) with hit | same
  · exact Or.inl hit
  · exact leaf_conflict _ _ _ _ _ _ _ _ (l.leaf.mono inc₀) (r.leaf.mono inc₁) same
      (fun h => ne (entry_words_injective h))

def AcceptedTrace (s : Submission) : Prop :=
  ∀ (oracle : Oracle) (x : CheckInput), let obs := checkObservation s oracle x
    obs.1.1.exit = .success → obs.2 ≤ 2^31 ∧
      ∀ i : {i // i ∈ x.positions},
        Nonempty (Opening oracle i.val (x.values i) x.commitment obs.1.2)

theorem extracts (s : Submission) (spec : AcceptedTrace s)
    (o : Oracle) (claim : Scheme.Claim) (br : s.scheme.Breaks o claim) :
    ∀ result ∈ support (fixedOracleRun o (recordRows (checkerReplay_R32 s claim))),
      Evidence result.2 := by
  obtain ⟨⟨i,ma,mb,n⟩,a,b⟩ := br
  obtain ⟨fa,pa⟩ := spec o (leftCheck claim) (checked_acceptance s o (leftCheck claim) a)
  obtain ⟨fb,pb⟩ := spec o (rightCheck claim) (checked_acceptance s o (rightCheck claim) b)
  rw [checker_replay_recorded_R32 s o claim fa fb]
  intro result found
  simp only [support_pure, Set.mem_singleton_iff] at found
  subst result
  exact (pa ⟨i,ma⟩).elim fun l => (pb ⟨i,mb⟩).elim fun r =>
    conflict o i claim.root _ _ n _ _ l r

def replay (s : Submission) (spec : AcceptedTrace s) :
    BindingReplayEvidenceR s.scheme Evidence (2^32) :=
  ⟨checkerReplay_R32 s, checker_replay_bounded_R32 s, extracts s spec⟩

end GradedTwoPermutation.Sampling.C18
