import CommitGolfCandidate.BinaryCounterSecurity
import CommitGolfCandidate.GradedReference.C8Spec

/-! Graft hiding: yukonautominer's counter-mode hiding theorem (`scheme_hiding_of_counter`, b25c6dcf) instantiated
with our graded tree builder `c4Builder120`.

* The rival's `TranscriptBuilder` and our `c4Builder120` have the same type after unfolding the abbreviations
  `OpenedSalts`/`DigestTape` (both sides are built from the contract's `Compression`, `Positions`, `Index`,
  `Commitment`, `Proof`), so the adapter `graftBuilder` is the identity.
* The honest view of the graft is the rival's `pinnedHonestView`: leaf digests are the rival's two-permutation
  digests `pinnedFullLeafDigests`, salts are `CounterSalt.salts π k` for a uniform 192-bit key `k`.
  The commitment is `gradedHeap c d 1` and the proof `c4Proof120 (gradedHeap c d) p salts` (`graft_view_eq`).
* What the images must provide is split into a commit obligation and an opening obligation
  (`GraftCommitMeaning`, `GraftOpenMeaning`) around an invariant `Inv` on the trapdoor that the image proof
  chooses freely. `graft_counter_refines` turns them into `CounterTranscriptRefines`; this mirrors
  `P4OpenClosing.p4_refines` of b25c6dcf. -/

namespace CommitGolfCandidate.Graft
open CommitGolf OracleComp CommitGolfCandidate
open CommitGolfCandidate.Permutation.NonceChain (Key)

set_option autoImplicit false
set_option maxRecDepth 8192

local instance graftHidingDiscrete {α : Type} : MeasurableSpace α := ⊤

/-- Our tree builder at the rival's builder type. -/
def graftBuilder : TwoPermutationPrototype.Sampling.TranscriptBuilder := GradedParent.C8.c4Builder120

/-- The oracle permutation as the rival's bi-permutation. -/
def graftPerm (o : Oracle) :
    TwoPermutationPrototype.Sampling.BiPermutation TwoPermutationPrototype.Sampling.Block :=
  TwoPermutationPrototype.Sampling.BiPermutation.equiv TwoPermutationPrototype.Sampling.Block o.permutation

/-- Counter-mode salts of key `k` (one per position). -/
noncomputable def graftSalts (o : Oracle) (k : Key) : TwoPermutationPrototype.Sampling.CompleteSaltTape :=
  Permutation.CounterSalt.salts o.permutation k

/-- The leaf digest tape of the graft: the rival's two-permutation leaf digests. -/
noncomputable def graftDigests (o : Oracle) (m : Message) (k : Key) : TwoPermutationPrototype.Sampling.DigestTape :=
  TwoPermutationPrototype.Sampling.pinnedFullLeafDigests (graftPerm o) m (graftSalts o k)

/-- Our graded heap over the graft leaf digests. -/
noncomputable def graftHeap (o : Oracle) (m : Message) (k : Key) : Nat → GradedParent.Digest :=
  GradedParent.C8.gradedHeap o.compression (graftDigests o m k)

noncomputable def graftRoot (o : Oracle) (m : Message) (k : Key) : Commitment := graftHeap o m k 1

noncomputable def graftProof (o : Oracle) (m : Message) (k : Key) (p : Positions) : Proof :=
  GradedParent.C8.c4Proof120 (graftHeap o m k) p (fun i => graftSalts o k i.val)

theorem graft_view_eq (o : Oracle) (m : Message) (p : Positions) (k : Key) :
    TwoPermutationPrototype.Sampling.pinnedHonestView graftBuilder o.compression
      (TwoPermutationPrototype.Sampling.BiPermutation.equiv TwoPermutationPrototype.Sampling.Block o.permutation)
      m p (Permutation.CounterSalt.salts o.permutation k) = (graftRoot o m k, graftProof o m k p) := rfl

/-! ### Image obligations -/

/-- **Commit obligation.** The commit image draws one uniform 192-bit key, and for each key publishes the graft
root and a trapdoor satisfying the image's invariant `Inv`. -/
def GraftCommitMeaning (s : Submission) (Inv : Oracle → Message → Key → s.scheme.Trapdoor → Prop) : Prop :=
  ∀ (o : Oracle) (m : Message), ∃ trap : Key → s.scheme.Trapdoor,
    (fixedOracleRun o (s.scheme.commit m) =ᵈ
      (($ᵗ Key) >>= fun k => (pure (graftRoot o m k, trap k) : ProbComp (Commitment × s.scheme.Trapdoor)))) ∧
    ∀ k, Inv o m k (trap k)

/-- **Opening obligation.** On a trapdoor satisfying `Inv`, the opening image is coin-free and returns exactly our
proof encoding `c4Proof120` of the graft heap with the counter-mode salts of the opened positions. -/
def GraftOpenMeaning (s : Submission) (Inv : Oracle → Message → Key → s.scheme.Trapdoor → Prop) : Prop :=
  ∀ (o : Oracle) (m : Message) (k : Key) (td : s.scheme.Trapdoor), Inv o m k td →
    ∀ p : Positions, fixedOracleRun o (s.scheme.opening td p) =ᵈ (pure (graftProof o m k p) : ProbComp Proof)

theorem graft_counter_refines (s : Submission) (Inv : Oracle → Message → Key → s.scheme.Trapdoor → Prop)
    (commit : GraftCommitMeaning s Inv) (opening : GraftOpenMeaning s Inv) :
    TwoPermutationPrototype.Sampling.CounterTranscriptRefines s.scheme graftBuilder := by
  intro o m p
  obtain ⟨trap, run, inv⟩ := commit o m
  unfold TwoPermutationPrototype.Sampling.executableTranscript
  rw [fixed_oracle_run_bind]
  apply (run.bind_left _).trans
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro k
  rw [fixed_oracle_run_bind]
  apply ((opening o m k (trap k) (inv k) p).bind_left
    (fun proof => fixedOracleRun o (pure (graftRoot o m k, proof)))).trans
  simp only [pure_bind, fixed_oracle_run_pure]
  rfl

/-- **Hiding of the graft** from the two image obligations, at the contract's error. -/
theorem graft_hiding (s : Submission) (Inv : Oracle → Message → Key → s.scheme.Trapdoor → Prop)
    (commit : GraftCommitMeaning s Inv) (opening : GraftOpenMeaning s Inv) :
    s.scheme.Hiding HIDING_ERROR := by
  have error : HIDING_ERROR = fun (_ budget : Nat) => min 1 (((budget : ℝ) + 1) / 2 ^ 120) := by
    funext q t
    rfl
  rw [error]
  exact TwoPermutationPrototype.Sampling.scheme_hiding_of_counter s.scheme graftBuilder
    (graft_counter_refines s Inv commit opening)

end CommitGolfCandidate.Graft
