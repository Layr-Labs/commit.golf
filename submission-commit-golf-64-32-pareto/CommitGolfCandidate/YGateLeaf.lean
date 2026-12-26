import CommitGolfCandidate.YGateBound

/-! Y-gate: the leaf case of the binding reduction (report section 4.1) in joint-state form.

A Y leaf for value `E` (blocks `E[0:64)`, `E[64:192)`, `E[192:256)`) uses
`q = C(E[0:64))`, `r = C(E[192:256))`, a window `W` with `wF W = f(q)`, `wG W = low248 r`,
`wMid W = E[64:192)`, and the digest `masked (P W) q = P(W)[0:240) ⊕ (ff(q) ‖ 0)`.
Two recorded leaf evaluations with equal digests and different values violate `GoodY`. -/

namespace CommitGolfCandidate.YGate
open CommitGolf OracleComp OracleSpec CommitGolfCandidate.JointOracle241
open CommitGolfCandidate.Permutation CommitGolfCandidate.Reconstruction.Binding

/-- Two Y-leaf evaluations recorded in the joint state (compression answers in the cache, window
permutation pairs in the trace) with equal 240-bit digests and different values. -/
def YLeafWitness (s : State) : Prop :=
  ∃ (k1 k2 k1' k2' : BitVec 512) (q r q' r' : BitVec 256) (e e' : Entry PermState),
    s.cache k1 = some q ∧ s.cache k2 = some r ∧ s.cache k1' = some q' ∧ s.cache k2' = some r' ∧
    e ∈ s.trace ∧ e' ∈ s.trace ∧
    wF e.inp = fOf q ∧ wG e.inp = low248 r ∧ wF e'.inp = fOf q' ∧ wG e'.inp = low248 r' ∧
    masked e.out q = masked e'.out q' ∧
    (k1 ≠ k1' ∨ k2 ≠ k2' ∨ wMid e.inp ≠ wMid e'.inp)

/-- Section 4.1: equal window gives a G2 violation; distinct windows give G3 (an
inverse-created window) or G5 (two forward-created windows). -/
theorem witness_not_goodY {s : State} (w : YLeafWitness s) : ¬ GoodY s := by
  obtain ⟨k1, k2, k1', k2', q, r, q', r', e, e', h1, h2, h1', h2', he, he', f1, g1, f1', g1',
    dig, diff⟩ := w
  rintro ⟨_, _, g2, g3, g5⟩
  by_cases same : e = e'
  · subst same
    have lq : low248 q = low248 q' := masked_low248 dig rfl (f1.symm.trans f1')
    have lr : low248 r = low248 r' := g1.symm.trans g1'
    rcases diff with d | d | d
    · exact g2 k1 k1' q q' h1 h1' d lq
    · exact g2 k2 k2' r r' h2 h2' d lr
    · exact d rfl
  · by_cases inv : e.dir = Dir.inv
    · exact g3 e he inv r (mem_ans.2 ⟨k2, h2⟩) g1.symm
    by_cases inv' : e'.dir = Dir.inv
    · exact g3 e' he' inv' r' (mem_ans.2 ⟨k2', h2'⟩) g1'.symm
    have fw : e.dir = Dir.fwd := by
      cases hd : e.dir
      · rfl
      · exact (inv hd).elim
    have fw' : e'.dir = Dir.fwd := by
      cases hd : e'.dir
      · rfl
      · exact (inv' hd).elim
    exact (g5 e he e' he' fw fw' same).1 q (mem_M.2 ⟨mem_ans.2 ⟨k1, h1⟩, f1.symm⟩)
      q' (mem_M.2 ⟨mem_ans.2 ⟨k1', h1'⟩, f1'.symm⟩) dig

/-- **Y leaf binding in the joint lazy model.** -/
theorem y_leaf_binding {α : Type} (program : OracleComp World α) (q Q : Nat) (positive : 1 ≤ q)
    (replayed : Q ≤ q+2^32) (bounded : PublicQueryBound program Q) :
    Pr{let r ← model.run program State.empty}[YLeafWitness r.2] ≤ (q:ENNReal)/2^120 :=
  (prEvent_mono _ _ _ fun _ w => witness_not_goodY w).trans
    (lazy_replay_bound_Y program q Q positive replayed bounded)

end CommitGolfCandidate.YGate
