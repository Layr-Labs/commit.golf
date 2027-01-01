import CommitGolfCandidate.C19B.NoRandom
import CommitGolfCandidate.C19B.OpenBound
import CommitGolfCandidate.C19B.OpenRecordProof
import CommitGolfCandidate.Graft.OpenSparse
import CommitGolfCandidate.GradedReference.HidingDistribution

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

/-! Graft build A opener: reduction of the opening to its deterministic evaluator (the image never asks for
private coins), and the value statement `OpenMeaning` that the C20B machine proof supplies. -/
open GradedParent GradedParent.C18Machine GradedTwoPermutation.Sampling

abbrev candidate := Artifact.submission

def CoinFree : Prop :=
  ∀ (d : candidate.scheme.Trapdoor) (p : Positions),
    candidate.run .opening (d,p) =
      execute (candidate.image .opening) (candidate.steps .opening)
        (candidate.initialState .opening (d,p)) false

def output (o : Oracle) (d : candidate.scheme.Trapdoor) (p : Positions) : Proof :=
  candidate.readProof (checkEvaluation o (candidate.run .opening (d,p))).1

theorem fixed_open (free : CoinFree) (o : Oracle) (d : candidate.scheme.Trapdoor) (p : Positions) :
    fixedOracleRun o (candidate.scheme.opening d p) = pure (output o d p) := by
  change fixedOracleRun o (candidate.readProof <$> candidate.run .opening (d,p)) = _
  rw [fixed_oracle_run_map]
  unfold output fixedOracleRun
  rw [free,execute_check_evaluation,map_pure,map_pure]

theorem output_empty (o : Oracle) (d : candidate.scheme.Trapdoor) (p : Positions) (z : p.card=0) :
    output o d p = [] :=
  (gopen_empty d p z _ (check_evaluation_support o (candidate.run .opening (d,p)))).2.2.2.2

theorem coin_free : CoinFree := by
  intro d p
  by_cases z : p.card = 0
  ·
    let s := candidate.initialState .opening (d,p)
    have pc : At 0 s := rfl
    have c : s.getReg .x16 = 0 := by change BitVec.ofNat 64 p.card = 0; rw [z];rfl
    have g : GEnds gOi s (1099511627771+5) 5 false := by
      apply gzero_start (u := 32) pc (gopen_fetch pc (by decide) rfl) c
      intro n hn _
      exact gempty_suffix hn (by decide)
        (fun _ v => gopen_fetch v (by decide) rfl) (fun _ v => gopen_fetch v (by decide) rfl)
        (fun _ v => gopen_fetch v (by decide) rfl) (fun _ v => gopen_fetch v (by decide) rfl) _
    obtain ⟨t,_,g⟩ := g
    have eq := enable_of_success gOi (1099511627771+5) s (by
      intro e he;rw [g,support_pure,Set.mem_singleton_iff] at he;subst e;rfl)
    rw [gas_open]
    exact eq
  · rw [gas_open]
    exact enable_of_success im 1099511627776 (init d p)
      (fun e he => (enabled_run false record_body d p (by omega) e he).1)

theorem deterministic (o : Oracle) (d : candidate.scheme.Trapdoor) (p : Positions) :
    fixedOracleRun o (candidate.scheme.opening d p) = pure (output o d p) :=
  fixed_open coin_free o d p

/-! The value statement. -/
open CommitGolfCandidate.Graft
open CommitGolfCandidate.Permutation.NonceChain (Key)

abbrev Published := Commitment × candidate.scheme.Trapdoor

/-- The opener only needs the trapdoor invariant (row, stored heap, key). -/
def Matches (o : Oracle) (m : Message) (k : Key) (r : Published) : Prop := GraftInv o m k r.2

def OpenMeaning : Prop :=
  ∀ (o : Oracle) (m : Message) (k : Key) (r : Published),
    Matches o m k r → ∀ p : Positions, 0 < p.card →
    output o r.2 p = greconstruct (gsparse r.2) o.compression o.permutation p

theorem graft_proof_empty (o : Oracle) (m : Message) (k : Key) (p : Positions) (z : p.card = 0) :
    graftProof o m k p = [] := by
  unfold graftProof
  rw [GradedParent.C8.c4Proof120_eq, if_pos z]

/-- `openMeaning` of `GraftObligations` from the machine value statement. -/
theorem graft_open_meaning (values : OpenMeaning) : GraftOpenMeaning candidate (Inv candidate) := by
  intro o m k td inv p
  change GradedParent.fixedOracleRun o (candidate.scheme.opening td p) =ᵈ _
  rw [deterministic]
  have e : output o td p = graftProof o m k p := by
    by_cases z : p.card = 0
    · rw [output_empty o td p z, graft_proof_empty o m k p z]
    · rw [values o m k (default, td) inv p (by omega)]
      exact greconstruct_eq inv p
  rw [e]

end C19B.Op
