import CommitGolfCandidate.C19B.NoRandom
import CommitGolfCandidate.C19B.OpenBound
import CommitGolfCandidate.C19B.OpenRecordProof
import CommitGolfCandidate.C18.Trapdoor

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

/-! Reduction of transcripts to a single randomized phase. The choice of
public oracle is arbitrary. The opening computation is projected to its
actual deterministic evaluator, including the original byte extraction. -/
open GradedParent GradedParent.C18Machine GradedTwoPermutation.Sampling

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
  (open_empty d p z _ (check_evaluation_support o (candidate.run .opening (d,p)))).2.2.2.2

theorem one_phase (free : CoinFree) (o : Oracle) (m : Message) (p : Positions) :
    fixedOracleRun o (executableTranscript candidate.scheme m p) =
      (fixedOracleRun o (candidate.scheme.commit m) >>= fun r =>
        pure (r.1,output o r.2 p)) := by
  unfold executableTranscript
  rw [fixed_oracle_run_bind]
  apply bind_congr
  rintro ⟨root,d⟩
  rw [fixed_oracle_run_bind,fixed_open free,pure_bind,fixed_oracle_run_pure]

/-! The actual opening program never requests private randomness, for
arbitrary trapdoor bytes, public replies, or position sets. -/
open GradedParent GradedTwoPermutation.Sampling

theorem coin_free : CoinFree := by
  intro d p
  by_cases z : p.card = 0
  ·
    let s := candidate.initialState .opening (d,p)
    have pc : At 0 s := rfl
    have c : s.getReg .x16 = 0 := by change BitVec.ofNat 64 p.card = 0; rw [z];rfl
    have g : Ends oi s (1099511627771+5) 5 false := by
      apply zero_start (u := 20) pc (open_fetch pc (by decide) rfl) c
      intro n hn _
      exact empty_suffix hn (by decide)
        (fun _ v => open_fetch v (by decide) rfl) (fun _ v => open_fetch v (by decide) rfl)
        (fun _ v => open_fetch v (by decide) rfl) (fun _ v => open_fetch v (by decide) rfl) _
    obtain ⟨t,_,g⟩ := g
    have eq := enable_of_success oi (1099511627771+5) s (by
      intro e he;rw [g,support_pure,Set.mem_singleton_iff] at he;subst e;rfl)
    rw [as_open]
    exact eq
  · rw [as_open]
    exact enable_of_success im 1099511627776 (init d p)
      (fun e he => (enabled_run false record_body d p (by omega) e he).1)

theorem deterministic (o : Oracle) (d : candidate.scheme.Trapdoor) (p : Positions) :
    fixedOracleRun o (candidate.scheme.opening d p) = pure (output o d p) :=
  fixed_open coin_free o d p

theorem transcript (o : Oracle) (m : Message) (p : Positions) :
    fixedOracleRun o (executableTranscript candidate.scheme m p) =
      (fixedOracleRun o (candidate.scheme.commit m) >>= fun r =>
        pure (r.1,output o r.2 p)) := one_phase coin_free o m p

/-! Direct byte addressing for the C18 split trapdoor and a sufficient
refinement criterion. The two value-level premises below are explicit. -/
open GradedParent GradedParent.C8 GradedTwoPermutation GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
local instance bridgeDiscrete {α : Type} : MeasurableSpace α := ⊤

def pairAt (i : Index) := 536870912 + 416*(i.val/2)
def replyAt (i : Index) := pairAt i + 200*(i.val%2)
def extraAt (i : Index) := pairAt i + 400 + 8*(i.val%2)
def digestAt (i : Index) := pairAt i + 168 + 32*(i.val%2)

def sparse (d : BitVec (8*candidate.sizes.trapdoor)) : Sparse where
  stored i := d.extractLsb' (8*replyAt i) 1600
  lowWord i := d.extractLsb' (8*extraAt i) 64
  high n := d.extractLsb' (8*(32*n)) 256

theorem layout (i : Index) :
    536870912 ≤ replyAt i ∧ replyAt i+200 ≤ extraAt i ∧ extraAt i+8 ≤ candidate.sizes.trapdoor ∧
    replyAt i ≤ digestAt i ∧ digestAt i+32 ≤ replyAt i+200 := by
  have lim : i.val < 16777216 := i.isLt
  rw [show candidate.sizes.trapdoor=4026531840 from rfl]
  unfold replyAt extraAt digestAt pairAt;omega

theorem window (d : BitVec (8*candidate.sizes.trapdoor)) (i : Index) :
    leaves (sparse d) i = d.extractLsb' (8*digestAt i) 256 := by
  unfold leaves c3pDigestWindow
  split
  · rename_i hi;unfold c3pEven at hi
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro j hj
    have bound : 1344+j < 1600 := by omega
    change ((d.extractLsb' (8*replyAt i) 1600).extractLsb' 1344 256).getLsbD j =
      (d.extractLsb' (8*digestAt i) 256).getLsbD j
    simp only [BitVec.getLsbD_extractLsb',decide_eq_true hj,
      decide_eq_true bound,Bool.true_and]
    rw [show 8*replyAt i+(1344+j)=8*digestAt i+j by unfold replyAt digestAt; omega]
  · rename_i hi;unfold c3pEven at hi
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro j hj
    have bound : 0+j < 1600 := by omega
    change ((d.extractLsb' (8*replyAt i) 1600).extractLsb' 0 256).getLsbD j =
      (d.extractLsb' (8*digestAt i) 256).getLsbD j
    simp only [BitVec.getLsbD_extractLsb',decide_eq_true hj,
      decide_eq_true bound,Bool.true_and]
    rw [show 8*replyAt i+(0+j)=8*digestAt i+j by unfold replyAt digestAt; omega]

abbrev PackedSalts := BitVec (128*LENGTH)
abbrev Published := Commitment × candidate.scheme.Trapdoor
def Matches (o : Oracle) (m : Message) (s : CompleteSaltTape) (r : Published) : Prop :=
  r.1 = (sparse r.2).high 1 ∧
  Fits (sparse r.2) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) m s

def CommitMeaning : Prop :=
  ∀ (o : Oracle) (m : Message), ∃ result : CompleteSaltTape → Published,
    (fixedOracleRun o (candidate.scheme.commit m) =ᵈ
      (($ᵗ PackedSalts) >>= fun w => pure (result (splitBlocks 128 LENGTH w)))) ∧
    ∀ salts, Matches o m salts (result salts)

def OpenMeaning : Prop :=
  ∀ (o : Oracle) (m : Message) (s : CompleteSaltTape) (r : Published),
    Matches o m s r → ∀ p : Positions, 0 < p.card →
    output o r.2 p = reconstruct (sparse r.2) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) p

theorem sparse_fields (values : OpenMeaning) {o : Oracle} {m : Message} {s : CompleteSaltTape}
    {r : Published} (ok : Matches o m s r) (p : Positions) :
    (r.1,output o r.2 p) = GradedTwoPermutation.Sampling.C18.honestView c4Builder o.compression
      (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) m p s := by
  rw [← sparse_view ok.2]
  apply Prod.ext
  · exact ok.1
  change output o r.2 p = reconstruct (sparse r.2) o.compression
    (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) p
  by_cases z : p.card=0
  · rw [output_empty _ _ _ z,reconstruct,ite_eq_left z]
  · exact values o m s r ok p (by omega)

theorem sparse_refinement (free : CoinFree) (commit : CommitMeaning) (values : OpenMeaning) :
    TranscriptRefinesView candidate.scheme (GradedTwoPermutation.Sampling.C18.honestView c4Builder) := by
  intro o m p
  obtain ⟨result,run,ok⟩ := commit o m
  rw [one_phase free]
  apply (run.bind_left (fun r : Published => (pure (r.1,output o r.2 p) : ProbComp _))).trans
  simp only [bind_assoc,pure_bind]
  apply (packed_salt_tape_uniform (fun t =>
    (pure ((result t).1,output o (result t).2 p) : ProbComp _))).trans
  apply EvalDistEq.bind_right
  intro salts
  rw [sparse_fields values (ok salts) p]

theorem refinement (commit : CommitMeaning) (values : OpenMeaning) :
    TranscriptRefinesView candidate.scheme (GradedTwoPermutation.Sampling.C18.honestView c4Builder) :=
  sparse_refinement coin_free commit values

end C19B.Op
