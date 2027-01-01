import CommitGolfCandidate.C18.CapWindow
import CommitGolfCandidate.C18.Binding

/-! # P93 — binding through the 6/5/5 permutation cap

An accepted P93 opening of position `i` consists of R1's leaf trace, a 17-step graded path from
leaf `LENGTH + i` to the height-17 node value `mid` (node `128 + c`, `c = i / 2^17`), and three cap
steps: level 1 (window of `T_{c/6}`, slot `c % 6`), level 2 (window of `U_{c/30}`, slot `(c/6) % 5`),
level 3 (root window, slot `c/30`). A cap step is a recorded permutation row on a well-formed window
whose first 256 reply bits are the parent.

`conflict93`: two openings of different entries under one root give R1's `Evidence` (graded tree
witness or leaf mask event) or a `CapCollision`. `replay_budget93`: the three events together cost at
most `q / 2^120` (tree `811033/819200`, mask `1/256`, cap `≤ 4967/819200`). `binding93` is the
P93 analogue of `C18.binding`. -/
namespace GradedTwoPermutation.Sampling.C18
open CommitGolf CommitGolf.Riscv OracleComp GradedParent GradedParent.ShortTree
open GradedTwoPermutation.Checker GradedTwoPermutation.RV64
open GradedParent.C2.T GradedParent.C2.T.Rows
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

def CapStep (rs : List PublicRow) (level j : Nat) (child parent : BitVec 256) : Prop :=
  ∃ cs : List (BitVec 256), cs.getD j 0 = child ∧ CapWF level cs ∧
    ∃ y, PublicRow.permutation (GradedParent.P93.capWindow level cs) y ∈ rs ∧ parent = capTop y

theorem CapStep.mono {rs us : List PublicRow} (inc : ∀ v ∈ rs, v ∈ us) {level j : Nat}
    {a p : BitVec 256} (h : CapStep rs level j a p) : CapStep us level j a p := by
  obtain ⟨cs, e, w, y, m, t⟩ := h
  exact ⟨cs, e, w, y, inc _ m, t⟩

theorem cap_compare (rs : List PublicRow) {level j : Nat} {a b p : BitVec 256} (hj : j < 6)
    (l : CapStep rs level j a p) (r : CapStep rs level j b p) : CapCollision CapValid rs ∨ a = b := by
  obtain ⟨cs, ea, wa, y, ma, pa⟩ := l
  obtain ⟨ds, eb, wb, z, mb, pb⟩ := r
  by_cases same : GradedParent.P93.capWindow level cs = GradedParent.P93.capWindow level ds
  · exact Or.inr (ea.symm.trans ((capWindow_slot same j hj).trans eb))
  · exact Or.inl ⟨_, _, _, _, ma, mb, same, valid_of_wf wa, valid_of_wf wb, pa.symm.trans pb⟩

/-- The cap part of an accepted path, for height-17 node `128 + c`. -/
def CapPath (rs : List PublicRow) (c : Nat) (mid root : BitVec 256) : Prop :=
  ∃ T U, CapStep rs 1 (c % 6) mid T ∧ CapStep rs 2 (c / 6 % 5) T U ∧ CapStep rs 3 (c / 30) U root

theorem CapPath.mono {rs us : List PublicRow} (inc : ∀ v ∈ rs, v ∈ us) {c : Nat}
    {a p : BitVec 256} (h : CapPath rs c a p) : CapPath us c a p := by
  obtain ⟨T, U, s1, s2, s3⟩ := h
  exact ⟨T, U, s1.mono inc, s2.mono inc, s3.mono inc⟩

theorem cap_path_compare (rs : List PublicRow) {c : Nat} (hc : c < 128) {a b root : BitVec 256}
    (l : CapPath rs c a root) (r : CapPath rs c b root) : CapCollision CapValid rs ∨ a = b := by
  obtain ⟨T, U, s1, s2, s3⟩ := l
  obtain ⟨T', U', t1, t2, t3⟩ := r
  rcases cap_compare rs (by omega) s3 t3 with hit | rfl
  · exact Or.inl hit
  rcases cap_compare rs (by omega) s2 t2 with hit | rfl
  · exact Or.inl hit
  exact cap_compare rs (by omega) s1 t1

def Evidence93 (rs : List PublicRow) : Prop := Evidence rs ∨ CapCollision CapValid rs

theorem event93_mono {rs us : List PublicRow} (inc : ∀ x ∈ rs, x ∈ us)
    (h : Evidence93 rs) : Evidence93 us := by
  rcases h with h | h
  · exact Or.inl (event_mono inc h)
  · exact Or.inr (capCollision_mono _ inc h)

structure Opening93 (o : Oracle) (i : Index) (e : Entry) (root : Commitment)
    (rs : List PublicRow) where
  salt : Salt120
  leaf : Trace rs o.compression o.permutation i salt (entryWords e)
  mid : BitVec 256
  path : Path (GradedStep rs) (LENGTH + i.val) 0 17
    (digest o.compression o.permutation i (entryWords e) salt) mid
  cap : CapPath rs (i.val / 2^17) mid root

theorem index_cap (i : Index) : i.val / 2^17 < 128 := by
  have h : i.val < 2^24 := i.isLt
  omega

theorem conflict93 (o : Oracle) (i : Index) (root : Commitment)
    (a b : Entry) (ne : a ≠ b) (rs us : List PublicRow)
    (l : Opening93 o i a root rs) (r : Opening93 o i b root us) : Evidence93 (rs ++ us) := by
  have inc₀ : ∀ v ∈ rs, v ∈ rs ++ us := fun _ h => List.mem_append_left _ h
  have inc₁ : ∀ v ∈ us, v ∈ rs ++ us := fun _ h => List.mem_append_right _ h
  rcases cap_path_compare (rs ++ us) (index_cap i) (l.cap.mono inc₀) (r.cap.mono inc₁) with hit | same
  · exact Or.inr hit
  have lp := l.path.mono_step (fun _ _ _ _ s => gradedStep_mono inc₀ s)
  have rp := r.path.mono_step (fun _ _ _ _ s => gradedStep_mono inc₁ s)
  rw [← same] at rp
  rcases path_compare (rs ++ us) (GradedStep (rs ++ us)) (graded_local_compare _) lp rp with hit | eq
  · exact Or.inl (Or.inl hit)
  · exact Or.inl (leaf_conflict _ _ _ _ _ _ _ _ (l.leaf.mono inc₀) (r.leaf.mono inc₁) eq
      (fun h => ne (entry_words_injective h)))

def AcceptedTrace93 (s : Submission) : Prop :=
  ∀ (oracle : Oracle) (x : CheckInput), let obs := checkObservation s oracle x
    obs.1.1.exit = .success → obs.2 ≤ 2^31 ∧
      ∀ i : {i // i ∈ x.positions},
        Nonempty (Opening93 oracle i.val (x.values i) x.commitment obs.1.2)

theorem extracts93 (s : Submission) (spec : AcceptedTrace93 s)
    (o : Oracle) (claim : Scheme.Claim) (br : s.scheme.Breaks o claim) :
    ∀ result ∈ support (fixedOracleRun o (recordRows (checkerReplay_R32 s claim))),
      Evidence93 result.2 := by
  obtain ⟨⟨i,ma,mb,n⟩,a,b⟩ := br
  obtain ⟨fa,pa⟩ := spec o (leftCheck claim) (checked_acceptance s o (leftCheck claim) a)
  obtain ⟨fb,pb⟩ := spec o (rightCheck claim) (checked_acceptance s o (rightCheck claim) b)
  rw [checker_replay_recorded_R32 s o claim fa fb]
  intro result found
  simp only [support_pure, Set.mem_singleton_iff] at found
  subst result
  exact (pa ⟨i,ma⟩).elim fun l => (pb ⟨i,mb⟩).elim fun r =>
    conflict93 o i claim.root _ _ n _ _ l r

def replay93 (s : Submission) (spec : AcceptedTrace93 s) :
    BindingReplayEvidenceR s.scheme Evidence93 (2^32) :=
  ⟨checkerReplay_R32 s, checker_replay_bounded_R32 s, extracts93 s spec⟩

theorem cap_bound_valid : CapBound CapValid := by
  classical
  exact cap_bound CapValid capValid_card

theorem replay_budget93 (bound : MaskBound) (program : OracleComp World Unit) (q calls : Nat)
    (positive : 1 ≤ q) (small : q ≤ 2^120) (limit : calls ≤ q+2^32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    Pr{let z ← (Oracle.sample >>= fun o => fixedOracleRun o (recordRows program))}[
      Evidence93 z.2] ≤ (q : ENNReal) / 2^120 := by
  have leaf := bound program q calls positive small limit bounded
  have cap := cap_bound_valid program q calls positive small limit bounded
  have tree : Pr{let z ← (Oracle.sample >>= fun o => fixedOracleRun o (recordRows program))}[
      GradedTreeWitness z.2] ≤ (811033 : ENNReal) / 819200 * ((q : ENNReal) / 2^120) := by
    have exchanged := EvalDistEq.of_evalDist_eq
      (distribution_bind_comm ($ᵗ Compression) ($ᵗ Perm) (fun compress perm =>
        fixedOracleRun ⟨compress, perm⟩ (recordRows program)))
    simp only [Oracle.sample, bind_assoc, pure_bind]
    rw [exchanged.prEvent_eq (fun z => GradedTreeWitness z.2)]
    exact prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ =>
      graded_tree_bound_official p program q calls positive small limit bounded
  have total : (811033 : ENNReal) / 819200 * ((q : ENNReal) / 2^120) +
      ENNReal.ofReal (charge ((q : ℝ) + 2^32)) + ENNReal.ofReal (capCost ((q : ℝ) + 2^32)) ≤
        (q : ENNReal) / 2^120 := by
    have share := ofReal_share 811033 819200 q (by norm_num)
    push_cast at share
    have c0 : 0 ≤ charge ((q : ℝ) + 2^32) := by unfold charge; positivity
    have c1 : 0 ≤ capCost ((q : ℝ) + 2^32) := by unfold capCost; positivity
    have s0 : 0 ≤ (811033 : ℝ) / 819200 * ((q : ℝ) / 2^120) := by positivity
    rw [← share, ← ENNReal.ofReal_add s0 c0, ← ENNReal.ofReal_add (add_nonneg s0 c0) c1]
    have eq := ofReal_share 1 1 q (by decide)
    simp only [Nat.cast_one, div_one, one_mul] at eq
    rw [← eq]
    apply ENNReal.ofReal_le_ofReal
    have a := real_budget q (by exact_mod_cast positive) (by exact_mod_cast small)
    have c := cap_cost_budget q (by exact_mod_cast positive) (by exact_mod_cast small)
    have t := cap_total_share' ((q : ℝ) / 2^120)
    linarith
  unfold Evidence93 Evidence
  refine (prEvent_or_le _ _ _).trans ((add_le_add ((prEvent_or_le _ _ _).trans
    (add_le_add tree leaf)) cap).trans total)

/-- **P93 binding**: from the P93 accepted trace (openings through the permutation cap) and R1's
mask bound; the cap event bound is proved (`cap_bound_valid`), not assumed. -/
theorem binding93 (s : Submission) (trace : AcceptedTrace93 s) (bound : MaskBound) :
    s.scheme.Binding :=
  scheme_binding_of_replay_with_R s.scheme (replay93 s trace)
    (fun inc h => event93_mono inc h) (replay_budget93 bound)

theorem binding93' (s : Submission) (trace : AcceptedTrace93 s) : s.scheme.Binding :=
  binding93 s trace CommitGolf.Challenge.masking

end GradedTwoPermutation.Sampling.C18
