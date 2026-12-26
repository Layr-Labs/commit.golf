import CommitGolfCandidate.ReconstructedBindingProbability
import CommitGolfCandidate.JointOracle241Sampling
import CommitGolfCandidate.TwoPermutationPinnedLeafWidth
import CommitGolfCandidate.TwoPermutationPinnedPeerLayout
import CommitGolfCandidate.ReconstructedYLeaf
import CommitGolfCandidate.YGateLeaf

namespace CommitGolfCandidate.Reconstruction.Binding
open CommitGolf OracleComp OracleSpec CommitGolfCandidate.JointOracle241 TwoPermutationPrototype.Sampling
set_option exponentiation.threshold 2100
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def compressionRow : PublicRow → Option (Key × Digest)
  | .compression k y => some (decodeKey k,unpack y)
  | .permutation _ _ => none

def history (rows : List PublicRow) : History := rows.filterMap compressionRow

theorem mem_history (rows : List PublicRow) (k : Key) (v : Digest) :
    (k,v) ∈ history rows ↔ PublicRow.compression (encodeKey k) (pack v) ∈ rows := by
  constructor
  · intro hr
    obtain ⟨row,mem,eq⟩ := List.mem_filterMap.1 hr
    cases row with
    | compression a b =>
      change some (decodeKey a,unpack b) = some (k,v) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      simpa using mem
    | permutation _ _ => cases eq
  · intro mem
    exact List.mem_filterMap.2 ⟨.compression (encodeKey k) (pack v),mem,by simp [compressionRow]⟩

private theorem read_history {s : State} {rows : List PublicRow}
    (stored : ∀ row ∈ rows, Stores s row) {k : Key} {v : Digest} (h : (k,v) ∈ history rows) :
    table s k = some v := by
  have hv : cacheFn s (encodeKey k) = some (pack v) := stored _ ((mem_history rows k v).1 h)
  simp [table,hv]

private theorem read_probe {m : Table} {C : Compress} {k : Key} (n : Nat)
    (reads : ∀ j, j < n → m (lastKey C k j) = some (C (lastKey C k j))) :
    probe m k n = some (lastKey C k n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih (fun j hj => reads j (by omega))
    simp [probe,lastKey,hp,reads n (by omega)]

private theorem finish_recorded {s : State} {rows : List PublicRow} {C : Compress}
    (stored : ∀ row ∈ rows, Stores s row)
    (seed : Seed) (trace : recorded (history rows) C seed.key (work seed.depth-1)) :
    finish (table s) seed = some (C (lastKey C seed.key (work seed.depth-1))) := by
  apply Option.bind_eq_some_iff.2
  refine ⟨_,read_probe _ (fun j h => read_history stored (trace j (by omega))),?_⟩
  exact read_history stored (trace _ le_rfl)

/-- A conflict witnessed by two complete authenticated paths or two Y leaves.
The compression function is quantified because only its recorded evaluations are used. -/
def ReplayWitness (rows : List PublicRow) : Prop :=
  FullCollision (history rows) ∨ (∃ (C : Compress) (d : Fin 24), PaidCollision (history rows) C d) ∨
    YLeafRows rows

/-- Recorded Y-leaf rows give the joint-state Y-leaf witness of the Y gate: compression rows are cache
entries (`Stores`), the permutation rows are trace entries, `y_window_fields` gives the f/g/mid fields,
`y_reply_digest` the masked digest and `y_keys_injective` the value difference.
Model: `pinned_witness_bad_width` (TwoPermutationPinnedLeafWidth.lean) for the row-to-trace step. -/
theorem y_rows_witness {s : State} {rows : List PublicRow}
    (stored : ∀ row ∈ rows, Stores s row) (leaf : YLeafRows rows) : YGate.YLeafWitness s := by
  obtain ⟨perm, compress, index, salt₀, salt₁, e₀, e₁, r₀, r₁, dig, ne⟩ := leaf
  have mem : ∀ salt e, (∀ row ∈ yRows perm compress index salt e, row ∈ rows) →
      s.cache (yQKey e) = some (compress (yQKey e)) ∧ s.cache (yRKey e) = some (compress (yRKey e)) ∧
      ∃ t ∈ s.trace, t.inp = yInput compress index salt e ∧ t.out = perm (yInput compress index salt e) := by
    intro salt e h
    exact ⟨stored (.compression (yQKey e) (compress (yQKey e))) (h _ (by simp [yRows])),
      stored (.compression (yRKey e) (compress (yRKey e))) (h _ (by simp [yRows])),
      stored (.permutation (yInput compress index salt e) (perm (yInput compress index salt e))) (h _ (by simp [yRows]))⟩
  obtain ⟨hq₀, hr₀, t₀, ht₀, in₀, out₀⟩ := mem salt₀ e₀ r₀
  obtain ⟨hq₁, hr₁, t₁, ht₁, in₁, out₁⟩ := mem salt₁ e₁ r₁
  obtain ⟨f₀, g₀, m₀⟩ := y_window_fields index salt₀ (compress (yQKey e₀)) (compress (yRKey e₀)) (yMid e₀)
  obtain ⟨f₁, g₁, m₁⟩ := y_window_fields index salt₁ (compress (yQKey e₁)) (compress (yRKey e₁)) (yMid e₁)
  refine ⟨yQKey e₀, yRKey e₀, yQKey e₁, yRKey e₁, _, _, _, _, t₀, t₁, hq₀, hr₀, hq₁, hr₁, ht₀, ht₁,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [in₀]; exact f₀
  · rw [in₀]; exact g₀
  · rw [in₁]; exact f₁
  · rw [in₁]; exact g₁
  · rw [out₀, out₁]
    rw [y_reply_digest, y_reply_digest] at dig
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have e := congrArg (fun t => t.getLsbD i) dig
    simpa [BitVec.getLsbD_setWidth, hi, show i < 256 by omega] using e
  · rcases y_keys_injective ne with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ?_)
      rw [in₀, in₁]
      change YGate.wMid (yWindow _ _ _ _ (yMid e₀)) ≠ YGate.wMid (yWindow _ _ _ _ (yMid e₁))
      rw [m₀, m₁]
      exact h

theorem witness_bad {s : State} {rows : List PublicRow}
    (stored : ∀ row ∈ rows, Stores s row) (hit : ReplayWitness rows) : ¬ YGate.GoodY s := by
  intro good
  rcases hit with ⟨a,b,v,ne,ha,hb⟩ | ⟨C,d,l,r,l',r',cl,cr,cl',cr',ha,hb,ne,eq⟩ | leaf
  · exact ne (good.1 a b v (read_history stored ha) (read_history stored hb))
  · let a := Seed.ofPair d l r cr
    let b := Seed.ofPair d l' r' cr'
    have diff : a ≠ b := fun e => ne (congrArg (fun t : Seed => lastKey C t.key (work d-1)) e)
    exact good.2.1 ⟨a,b,_,_,diff,rfl,finish_recorded stored a ha,finish_recorded stored b hb,eq⟩
  · exact YGate.witness_not_goodY (y_rows_witness stored leaf) good

/-- Joint random-function / random-permutation probability for an adaptive adversary
and both checker replays. The event includes all 24 compression depths. -/
theorem joint_replay_bound {α : Type} (program : OracleComp World α) (q Q : Nat) (positive : 1 ≤ q)
    (replayed : Q ≤ q+2^32) (bounded : PublicQueryBound (recordRows program) Q) :
    Pr{let r ← (Oracle.sample >>= fun oracle => fixedOracleRun oracle (recordRows program))}[
       ReplayWitness r.2] ≤ (q:ENNReal)/2^120 := by
  simp only [Oracle.sample,bind_assoc,pure_bind]
  rw [joint_sampling_probability]
  unfold lazyOut
  rw [prEvent_map]
  change Pr{let r ← model.run (recordRows program) State.empty}[ReplayWitness r.1.2] ≤ _
  refine (prEvent_mono_of_support _ _ _ (fun r hr hit =>
    witness_bad (recorded_stores program State.empty r hr).2 hit)).trans ?_
  exact YGate.lazy_replay_bound_Y (recordRows program) q Q positive replayed bounded

end CommitGolfCandidate.Reconstruction.Binding
