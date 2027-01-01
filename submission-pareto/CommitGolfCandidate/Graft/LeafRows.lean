import CommitGolfCandidate.Graft.LeafBound
import CommitGolfCandidate.C18.Binding

/-!
# Graft: the two-permutation leaf under the graded tree's row-recording binding reduction

`GraftLeafEvent rows`: the recorded public rows contain two evaluations of the two-permutation leaf
hash (`s3First`, `s3Second`) on different values with one 256-bit digest (salts and pointers free).
`graft_mask_bound` bounds its probability by `graftLeafCharge (q + 2^32)` for every program with at
most `q + 2^32` recorded public calls, and `graft_replay_budget` adds the graded tree's share:
tree witness or leaf event has probability at most `q / 2^120`.
-/

set_option exponentiation.threshold 2100
set_option maxRecDepth 8192

namespace CommitGolfCandidate.Graft

open CommitGolf OracleComp OracleSpec
open CommitGolfCandidate CommitGolfCandidate.Permutation
open GradedTwoPermutation.Sampling (PublicRow recordRows queryRows record_rows_query record_rows_pure)

/-- One recorded leaf evaluation: both permutation rows are present. -/
def LeafTrace (rs : List PublicRow) (salt : BitVec 256) (value : Entry) (digest : BitVec 256) : Prop :=
  ∃ a b : BitVec PERMUTATION_WIDTH, PublicRow.permutation (s3First value) a ∈ rs ∧
    PublicRow.permutation (s3Second salt a value) b ∈ rs ∧ digest = BitVec.ofNat 256 b.toNat

theorem LeafTrace.mono {rs us : List PublicRow} (inc : ∀ x ∈ rs, x ∈ us) {salt : BitVec 256}
    {value : Entry} {digest : BitVec 256} (h : LeafTrace rs salt value digest) :
    LeafTrace us salt value digest := by
  obtain ⟨a, b, ha, hb, hd⟩ := h
  exact ⟨a, b, inc _ ha, inc _ hb, hd⟩

/-- Two recorded leaf evaluations on different values with one digest. -/
def GraftLeafEvent (rs : List PublicRow) : Prop :=
  ∃ (s t : BitVec 256) (v w : Entry) (d : BitVec 256),
    LeafTrace rs s v d ∧ LeafTrace rs t w d ∧ v ≠ w

theorem GraftLeafEvent.mono {rs us : List PublicRow} (inc : ∀ x ∈ rs, x ∈ us)
    (h : GraftLeafEvent rs) : GraftLeafEvent us := by
  obtain ⟨s, t, v, w, d, l, r, n⟩ := h
  exact ⟨s, t, v, w, d, l.mono inc, r.mono inc, n⟩

/-- Every recorded permutation row is an entry of the lazy permutation table. -/
def RowsIn (rs : List PublicRow) (t : Trace PermState) : Prop :=
  ∀ x y : PermState, PublicRow.permutation x y ∈ rs → ∃ e ∈ t, e.inp = x ∧ e.out = y

theorem rowsIn_append {front rs : List PublicRow} {t : Trace PermState}
    (hf : RowsIn front t) (h : RowsIn rs t) : RowsIn (front ++ rs) t := by
  intro x y hm
  rcases List.mem_append.1 hm with h1 | h2
  · exact hf x y h1
  · exact h x y h2

theorem record_rows_post (compression : Compression) {α : Type} (program : OracleComp World α)
    (s : PState PermState) (hs : s.trace.WF) :
    (toStrat compression (recordRows program)).post s (fun v s' => RowsIn v.2 s'.trace) := by
  induction program using OracleComp.inductionOn generalizing s with
  | pure value =>
    rw [record_rows_pure, to_strat_pure]
    exact fun x y h => absurd h List.not_mem_nil
  | query_bind query next ih =>
    rw [record_rows_query]
    rcases query with coins | input | input | input
    · rw [to_strat_coins]
      refine fun answer => ?_
      beta_reduce
      rw [to_strat_map]
      refine Strat.post_bind (Strat.post_mono ?_ (ih answer s hs))
      intro v s' h
      exact rowsIn_append (fun x y hm => absurd hm List.not_mem_nil) h
    · rw [to_strat_compress, to_strat_map]
      refine Strat.post_bind (Strat.post_mono ?_ (ih (compression input) s hs))
      intro v s' h
      refine rowsIn_append (fun x y hm => ?_) h
      simp [queryRows] at hm
    · rw [to_strat_permute]
      refine fun answer hanswer => ?_
      beta_reduce
      rw [to_strat_map]
      have hwf := hs.stepF hanswer
      refine Strat.post_bind (Strat.post_mono ?_
        (Strat.post_and (ih answer ⟨s.trace.stepF input answer, s.count + 1⟩ hwf)
          (Strat.post_inv _ ⟨s.trace.stepF input answer, s.count + 1⟩ hwf)))
      rintro v s' ⟨h, -, hsuf, -⟩
      refine rowsIn_append (fun x y hm => ?_) h
      simp only [queryRows, List.mem_singleton, PublicRow.permutation.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨e, he, h1, h2⟩ := Trace.mem_stepF_of_mem_fwdAns hanswer
      exact ⟨e, hsuf.subset he, h1, h2⟩
    · rw [to_strat_inverse]
      refine fun answer hanswer => ?_
      beta_reduce
      rw [to_strat_map]
      have hwf := hs.stepI hanswer
      refine Strat.post_bind (Strat.post_mono ?_
        (Strat.post_and (ih answer ⟨s.trace.stepI answer input, s.count + 1⟩ hwf)
          (Strat.post_inv _ ⟨s.trace.stepI answer input, s.count + 1⟩ hwf)))
      rintro v s' ⟨h, -, hsuf, -⟩
      refine rowsIn_append (fun x y hm => ?_) h
      simp only [queryRows, List.mem_singleton, PublicRow.permutation.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨e, he, h1, h2⟩ := Trace.mem_stepI_of_mem_invAns hanswer
      exact ⟨e, hsuf.subset he, h1, h2⟩

theorem leafTrace_evaluates {rs : List PublicRow} {t : Trace PermState} (hrows : RowsIn rs t)
    {s : BitVec 256} {v : Entry} {d : BitVec 256} (h : LeafTrace rs s v d) :
    s3PinCall.Evaluates t (s3Input (s, v)) d := by
  obtain ⟨a, b, ha, hb, hd⟩ := h
  obtain ⟨⟨dr1, i1, o1⟩, he1, hi1, ho1⟩ := hrows _ _ ha
  obtain ⟨⟨dr2, i2, o2⟩, he2, hi2, ho2⟩ := hrows _ _ hb
  dsimp only at hi1 ho1 hi2 ho2
  subst hi1 ho1 hi2 ho2
  refine ⟨_, he1, _, he2, ?_, ?_, ?_⟩
  · exact s3_first_eq (s, v)
  · exact (s3_second_eq (s, v) o1).trans (by rw [← s3_first_eq (s, v)])
  · exact hd.symm

/-- Strategy-level bound: the recorded rows of a program with at most `calls` public queries hold
a leaf collision with probability at most `4 calls^2 / 2^256 + calls / 2^700`. -/
theorem graft_event_prob_le (compression : Compression) {α : Type} (program : OracleComp World α)
    (calls : ℕ) (bounded : CommitGolfCandidate.PublicQueryBound (recordRows program) calls)
    (small : calls ≤ 2 ^ 128) :
    (toStrat compression (recordRows program)).prob PState.init
        (fun v _ => GraftLeafEvent v.2) ≤
      4 * (calls : ℝ) ^ 2 / 2 ^ 256 + (calls : ℝ) / 2 ^ 700 := by
  have hQB := to_strat_QB compression bounded
  have hQ : calls < Fintype.card S3State := by
    rw [s3_card_state]
    exact lt_of_le_of_lt small (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have hpost := Strat.post_and
    (record_rows_post compression program PState.init Trace.WF.nil)
    (Strat.post_QB hQB PState.init)
  have h := s3PinCall.prob_bad_le_inv (2 ^ 1344) (2 ^ 896) (2 ^ 1344) (2 ^ 896)
    (2 ^ 1345 + 2 ^ 897) calls hQ s3_trunc_fiber s3_chop_fiber s3_pin_fiber s3_second_inputs
    (by norm_num) (by norm_num) (toStrat compression (recordRows program)) calls hQB.toIQB
  refine (Strat.prob_le_prob_of_post hpost ?_).trans (h.trans ?_)
  · rintro v s' ⟨hrows, -, hc⟩ ⟨s, t, x, w, d, l, r, hne⟩
    exact ⟨s3PinCall.collision_imp_bad (s3_input_ne (leaf := (s, x)) (leaf' := (t, w)) hne)
      (leafTrace_evaluates hrows l) (leafTrace_evaluates hrows r),
      by simpa [PState.init] using hc⟩
  · have u := graft_union_bound_le calls 0 (by rw [Nat.mul_zero, Nat.add_zero]; exact small)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.cast_zero, mul_zero, add_zero] at u
    exact u

/-- The same in the contract's eager experiment, for every fixed compression function. -/
theorem graft_fixed_compression_bound (compression : Compression) {α : Type}
    (program : OracleComp World α) (calls : ℕ)
    (bounded : CommitGolfCandidate.PublicQueryBound (recordRows program) calls)
    (small : calls ≤ 2 ^ 128) :
    prEvent ((fun z : α × List PublicRow => GraftLeafEvent z.2) <$> (($ᵗ Perm) >>= fun permutation =>
        CommitGolfCandidate.fixedOracleRun ⟨compression, permutation⟩ (recordRows program))) ≤
      ENNReal.ofReal (4 * (calls : ℝ) ^ 2 / 2 ^ 256 + (calls : ℝ) / 2 ^ 700) := by
  rw [perm_sampling_prob]
  exact ENNReal.ofReal_le_ofReal (graft_event_prob_le compression program calls bounded small)

end CommitGolfCandidate.Graft

namespace GradedTwoPermutation.Sampling.C18
open CommitGolf OracleComp OracleComp.DeferredSampling GradedParent GradedParent.C2.T.Rows
open CommitGolfCandidate.Graft

/-- The `MaskBound`-shaped statement for the grafted leaf. -/
def GraftMaskBound : Prop :=
  ∀ (program : OracleComp World Unit) (q calls : Nat),
    1 ≤ q → q ≤ 2^120 → calls ≤ q + 2^32 → PublicQueryBound (recordRows program) calls →
      Pr{let z ← (Oracle.sample >>= fun o => fixedOracleRun o (recordRows program))}[
        GraftLeafEvent z.2] ≤ ENNReal.ofReal (CommitGolfCandidate.graftLeafCharge ((q : ℝ) + 2^32))

theorem graft_charge_mono (q calls : Nat) (limit : calls ≤ q + 2^32) :
    4 * (calls : ℝ) ^ 2 / 2 ^ 256 + (calls : ℝ) / 2 ^ 700 ≤
      CommitGolfCandidate.graftLeafCharge ((q : ℝ) + 2^32) := by
  have hcr : (calls : ℝ) ≤ (q : ℝ) + 2^32 := by exact_mod_cast limit
  have h0 : (0 : ℝ) ≤ calls := Nat.cast_nonneg _
  unfold CommitGolfCandidate.graftLeafCharge
  have sq : (calls : ℝ) ^ 2 ≤ ((q : ℝ) + 2^32 + 4) ^ 2 := by nlinarith
  have d1 : (calls : ℝ) / 2 ^ 700 ≤ ((q : ℝ) + 2^32) / 2 ^ 700 :=
    div_le_div_of_nonneg_right hcr (by positivity)
  have d2 : 4 * (calls : ℝ) ^ 2 / 2 ^ 256 ≤ 4 * ((q : ℝ) + 2^32 + 4) ^ 2 / 2 ^ 256 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **The grafted leaf meets the mask bound**, with no premise. -/
theorem graft_mask_bound : GraftMaskBound := by
  intro program q calls positive small limit bounded
  have hc : calls ≤ 2 ^ 128 :=
    le_trans limit (le_trans (Nat.add_le_add_right small _) (by norm_num))
  simp only [Oracle.sample, bind_assoc, pure_bind]
  refine (prEvent_bind_le_of_forall_le_of_support _ _ _ fun compress _ => ?_).trans
    (ENNReal.ofReal_le_ofReal (graft_charge_mono q calls limit))
  exact graft_fixed_compression_bound compress program calls bounded hc

/-- **Binding budget of the graft**: graded-tree witness or leaf collision among the recorded rows
has probability at most `q / 2^120` (tree share 811033/819200, leaf share at most 1/256). -/
theorem graft_replay_budget (program : OracleComp World Unit) (q calls : Nat)
    (positive : 1 ≤ q) (small : q ≤ 2^120) (limit : calls ≤ q+2^32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    Pr{let z ← (Oracle.sample >>= fun o => fixedOracleRun o (recordRows program))}[
      GradedTreeWitness z.2 ∨ GraftLeafEvent z.2] ≤ (q : ENNReal) / 2^120 := by
  have leaf := (graft_mask_bound program q calls positive small limit bounded).trans
    (ENNReal.ofReal_le_ofReal (CommitGolfCandidate.graft_real_budget q
      (by exact_mod_cast positive) (by exact_mod_cast small)))
  have share := ofReal_share 1 256 q (by norm_num)
  push_cast at share
  rw [share] at leaf
  have total : (811033 : ENNReal) / 819200 * ((q : ENNReal) / 2^120) +
      1 / 256 * ((q : ENNReal) / 2^120) ≤ (q : ENNReal) / 2^120 := by
    have tree := ofReal_share 811033 819200 q (by norm_num)
    push_cast at tree
    rw [← tree, ← share, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have eq := ofReal_share 1 1 q (by decide)
    simp only [Nat.cast_one, div_one,one_mul] at eq
    rw [← eq]
    apply ENNReal.ofReal_le_ofReal
    linarith [Nat.cast_nonneg (α := ℝ) q]
  refine (prEvent_or_le _ _ _).trans ((add_le_add ?_ leaf).trans total)
  have exchanged := EvalDistEq.of_evalDist_eq
    (distribution_bind_comm ($ᵗ Compression) ($ᵗ Perm) (fun compress perm =>
      fixedOracleRun ⟨compress, perm⟩ (recordRows program)))
  simp only [Oracle.sample, bind_assoc, pure_bind]
  rw [exchanged.prEvent_eq (fun z => GradedTreeWitness z.2)]
  exact prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ =>
    graded_tree_bound_official p program q calls positive small limit bounded

end GradedTwoPermutation.Sampling.C18
