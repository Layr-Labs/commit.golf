import CommitGolfCandidate.C18.Leaf
import CommitGolfCandidate.Wave1B.BinarySpec

/-! Deterministic conflict extraction for a checker transcript.
Path comparison and the replay reduction use `BinStep` over the uniform 256-bit
binary tree, reducing any tree collision to a raw 256-bit `CompressionWitness`. -/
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

theorem join_projection (a : BitVec 256) : retained a ++ feed a = low240 a :=
  BitVec.extractLsb'_append_extractLsb'

theorem same_input {c : Compression} {p : Block → Block} {i : Index}
    {s t : BitVec 128} {v w : Words 32} (h : input c i v s = input c i w t)
    (e : digest c p i v s = digest c p i w t) :
    middle v = middle w ∧ low240 (c3pQ c v) = low240 (c3pQ c w) ∧
      low240 (c3pR c v) = low240 (c3pR c w) := by
  have pair := sep (sep h).2
  have hm := sep pair.1
  have hp := (sep pair.2).2
  unfold digest at e
  rw [h] at e
  replace e := post_inj i e
  have hh : mask (c3pQ c v) = mask (c3pQ c w) := (BitVec.xor_right_inj _).mp e
  have hu := (sep hh).2
  refine ⟨hm.2,?_,(sep hm.1).2⟩
  rw [← join_projection, ← join_projection (c3pQ c w), hp, hu]

structure Trace (rs : List PublicRow) (c : Compression) (p : Block → Block)
    (i : Index) (s : BitVec 128) (v : Words 32) : Prop where
  q : PublicRow.compression (c3pQInput v) (c3pQ c v) ∈ rs
  r : PublicRow.compression (c3pRInput v) (c3pR c v) ∈ rs
  final : PublicRow.permutation (input c i v s) (p (input c i v s)) ∈ rs

theorem Trace.mono {rs us : List PublicRow} (inc : ∀ x ∈ rs, x ∈ us)
    {c : Compression} {p : Block → Block} {i : Index} {s : BitVec 128} {v : Words 32}
    (h : Trace rs c p i s v) : Trace us c p i s v :=
  ⟨inc _ h.q, inc _ h.r, inc _ h.final⟩

def MaskEvent (rs : List PublicRow) : Prop :=
  ∃ (c : Compression) (p : Block → Block) (i : Index) (s t : BitVec 128) (v w : Words 32),
    Trace rs c p i s v ∧ Trace rs c p i t w ∧ input c i v s ≠ input c i w t ∧
      digest c p i v s = digest c p i w t

def Evidence (rs : List PublicRow) := GradedTreeWitness rs ∨ MaskEvent rs

theorem event_mono {rs us : List PublicRow} (inc : ∀ x ∈ rs, x ∈ us)
    (h : Evidence rs) : Evidence us := by
  rcases h with h | ⟨c,p,i,s,t,v,w,l,r,n,e⟩
  · exact Or.inl (tree_mono inc h)
  · exact Or.inr ⟨c,p,i,s,t,v,w,l.mono inc,r.mono inc,n,e⟩

theorem leaf_conflict (rs : List PublicRow) (c : Compression) (p : Block → Block)
    (i : Index) (s t : BitVec 128) (v w : Words 32)
    (l : Trace rs c p i s v) (r : Trace rs c p i t w)
    (e : digest c p i v s = digest c p i w t) (n : v ≠ w) : Evidence rs := by
  by_cases same : input c i v s = input c i w t
  · obtain ⟨em,eq,er⟩ := same_input same e
    apply Or.inl
    apply Or.inr
    apply Or.inl
    by_cases hq : c3pQInput v = c3pQInput w
    · exact ⟨_,_,_,_,l.r,r.r,fun hr => n (unpack v w em hq hr),er⟩
    · exact ⟨_,_,_,_,l.q,r.q,hq,eq⟩
  · exact Or.inr ⟨c,p,i,s,t,v,w,l,r,same,e⟩

open GradedTwoPermutation.Sampling.Wave1B

structure Opening (o : Oracle) (i : Index) (e : Entry) (root : Commitment)
    (rs : List PublicRow) where
  salt : BitVec 128
  leaf : Trace rs o.compression o.permutation i salt (entryWords e)
  path : Path (BinStep rs) (LENGTH + i.val) 0 LOG_LENGTH
    (digest o.compression o.permutation i (entryWords e) salt) root

theorem conflict (o : Oracle) (i : Index) (root : Commitment)
    (a b : Entry) (ne : a ≠ b) (rs us : List PublicRow)
    (l : Opening o i a root rs) (r : Opening o i b root us) : Evidence (rs ++ us) := by
  have inc₀ : ∀ v ∈ rs, v ∈ rs ++ us := fun _ h => List.mem_append_left _ h
  have inc₁ : ∀ v ∈ us, v ∈ rs ++ us := fun _ h => List.mem_append_right _ h
  rcases path_compare (rs ++ us) (BinStep (rs ++ us)) (bin_local_compare _)
      (l.path.mono_step (fun _ _ _ _ s => binStep_mono inc₀ s))
      (r.path.mono_step (fun _ _ _ _ s => binStep_mono inc₁ s)) with hit | same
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
