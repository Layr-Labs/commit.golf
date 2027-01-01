import CommitGolfCandidate.C19B.Semantics
import CommitGolfCandidate.P93.Trapdoor

/-! # P93 — the view refinement from the commit and opening meanings (`C19B/Semantics.lean` tail)

R1's `Matches` / `CommitMeaning` / `OpenMeaning` / `sparse_fields` / `sparse_refinement`, with the P93
trapdoor contract `Fits93` and encoder `reconstruct93`. Reuses R1's `CoinFree`, `output`, `one_phase`,
`output_empty`, `sparse` (trapdoor layout unchanged: node `n < 262144` at byte `32 n`, so the cap
slots 1, `16 + k`, `32 + j` are read by `sparse … |>.high`).

Result: `refinement93 : CommitMeaning93 → OpenMeaning93 → Refinement93 candidate.scheme`
(given `CoinFree`, which is R1's `coin_free` for the image in this build). -/

namespace C19B.Op
open CommitGolf CommitGolf.Riscv OracleComp
open GradedParent GradedParent.C18Machine GradedTwoPermutation.Sampling GradedParent.P93
set_option autoImplicit false

def Matches93 (o : Oracle) (m : Message) (s : GradedTwoPermutation.Sampling.C18.CompleteSaltTape120)
    (r : Published) : Prop :=
  r.1 = (sparse r.2).high 1 ∧
  Fits93 (sparse r.2) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) m s

def CommitMeaning93 : Prop :=
  ∀ (o : Oracle) (m : Message), ∃ result : GradedTwoPermutation.Sampling.C18.CompleteSaltTape120 → Published,
    (fixedOracleRun o (candidate.scheme.commit m) =ᵈ
      (GradedTwoPermutation.Sampling.C18.sampleCompleteSaltTape120 >>= fun t => pure (result t))) ∧
    ∀ salts, Matches93 o m salts (result salts)

def OpenMeaning93 : Prop :=
  ∀ (o : Oracle) (m : Message) (s : GradedTwoPermutation.Sampling.C18.CompleteSaltTape120) (r : Published),
    Matches93 o m s r → ∀ p : Positions, 0 < p.card →
    output o r.2 p = reconstruct93 (sparse r.2) o.compression
      (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) p

theorem sparse_fields93 (values : OpenMeaning93) {o : Oracle} {m : Message}
    {s : GradedTwoPermutation.Sampling.C18.CompleteSaltTape120}
    {r : Published} (ok : Matches93 o m s r) (p : Positions) :
    (r.1, output o r.2 p) = honestView93 builder93 o.compression
      (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) m p s := by
  rw [← sparse_view93 ok.2]
  apply Prod.ext
  · exact ok.1
  change output o r.2 p = reconstruct93 (sparse r.2) o.compression
    (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) p
  by_cases z : p.card = 0
  · rw [output_empty _ _ _ z, reconstruct93, ite_eq_left z]
  · exact values o m s r ok p (by omega)

section
local instance bridgeDiscrete93 {α : Type} : MeasurableSpace α := ⊤

theorem sparse_refinement93 (free : CoinFree) (commit : CommitMeaning93) (values : OpenMeaning93) :
    Refinement93 candidate.scheme := by
  intro o m p
  obtain ⟨result, run, ok⟩ := commit o m
  rw [one_phase free]
  apply (run.bind_left (fun r : Published => (pure (r.1, output o r.2 p) : ProbComp _))).trans
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro salts
  rw [sparse_fields93 values (ok salts) p]
end

theorem refinement93 (q : RecordsKeepQueue) (commit : CommitMeaning93) (values : OpenMeaning93) :
    Refinement93 candidate.scheme :=
  sparse_refinement93 (coin_free q) commit values

#print axioms refinement93

end C19B.Op
