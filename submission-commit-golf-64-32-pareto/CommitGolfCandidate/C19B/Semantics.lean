import CommitGolfCandidate.C19B.NoRandom
import CommitGolfCandidate.C19B.OpenBound93
import CommitGolfCandidate.C19B.Residual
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

/-- P93: the positive-card opener run comes from OPEN's `enabled93`, which assumes `RecordsKeepQueue`. -/
theorem coin_free (q : RecordsKeepQueue) : CoinFree := by
  intro d p
  by_cases z : p.card = 0
  ·
    let s := candidate.initialState .opening (d,p)
    have pc : At 0 s := rfl
    have c : s.getReg .x16 = 0 := by change BitVec.ofNat 64 p.card = 0; rw [z];rfl
    have g : Ends oi s (1099511627771+5) 5 false := by
      apply zero_start (u := 32) pc (open_fetch pc (by decide) rfl) c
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
      (fun e he => (enabled93 false q d p (by omega) e he).1)

theorem deterministic (q : RecordsKeepQueue) (o : Oracle) (d : candidate.scheme.Trapdoor) (p : Positions) :
    fixedOracleRun o (candidate.scheme.opening d p) = pure (output o d p) :=
  fixed_open (coin_free q) o d p

theorem transcript (q : RecordsKeepQueue) (o : Oracle) (m : Message) (p : Positions) :
    fixedOracleRun o (executableTranscript candidate.scheme m p) =
      (fixedOracleRun o (candidate.scheme.commit m) >>= fun r =>
        pure (r.1,output o r.2 p)) := one_phase (coin_free q) o m p

/-! Direct byte addressing for the C18 split trapdoor and a sufficient
refinement criterion. The two value-level premises below are explicit. -/
open GradedParent GradedParent.C8 GradedTwoPermutation GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
local instance bridgeDiscrete {α : Type} : MeasurableSpace α := ⊤

/-- Pair records: every 128-leaf block is two runs of 32 records split by a 64 KiB hole. -/
def pairAt (i : Index) := 536870912 + 416*(i.val/2) + 65536*((i.val+64)/128)
def replyAt (i : Index) := pairAt i + 216*(i.val%2)
def extraAt (i : Index) := pairAt i + 200 + 8*(i.val%2)
def digestAt (i : Index) := pairAt i + 176 + 32*(i.val%2)
/-- Heap nodes: `32*n` below height 6; the height-6 root `262144+g` sits in the hole of block
`g/2` (even root just below the odd root). Written with truncated subtraction instead of `if`:
`32*n - 32*(n-262144)` is `32*min n 262144`, `(n-262143)-(n-262144)` indicates `262144 ≤ n`. -/
def nodeOff (n : Nat) :=
  (32*n - 32*(n-262144)) + 528528336*((n-262143)-(n-262144)) +
    92160*((n-262144)/2) + 32*((n-262144)%2)

theorem nodeOff_low {n : Nat} (h : n < 262144) : nodeOff n = 32*n := by unfold nodeOff; omega
theorem nodeOff_six (g : Nat) :
    nodeOff (262144+g) = 536870912 + 92160*(g/2) + 46032 + 32*(g%2) := by unfold nodeOff; omega

def sparse (d : BitVec (8*candidate.sizes.trapdoor)) : Sparse where
  stored i := d.extractLsb' (8*replyAt i) 1600
  lowWord i := d.extractLsb' (8*extraAt i) 64
  high n := d.extractLsb' (8*nodeOff n) 256

theorem layout (i : Index) :
    536870912 ≤ replyAt i ∧ replyAt i+200 ≤ pairAt i+416 ∧ extraAt i+8 ≤ pairAt i+416 ∧
    pairAt i+416 ≤ candidate.sizes.trapdoor := by
  have lim : i.val < 16777216 := i.isLt
  rw [show candidate.sizes.trapdoor=12616466432 from rfl]
  unfold replyAt extraAt pairAt;omega

theorem even_window {N : Nat} (d : BitVec N) (P : Nat) :
    rotr (hi 192 64 ((d.extractLsb' (8*P) 1600).extractLsb' 1344 256) ++ d.extractLsb' (8*(P+200)) 64)
      = d.extractLsb' (8*(P+176)) 256 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [rotr, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : j < 192
  · simp only [h, ↓reduceIte]
    rw [ite_eq_right_iff.mpr (by omega)]
    simp [show 64 + j - 64 = j by omega, show j < 192 from h, hj, show 64+j < 256 by omega,
      show 1344 + (64 + j) < 1600 by omega, show 8*P + (1344+(64+j)) = 8*(P+176)+j by omega]
  · simp only [h, ↓reduceIte]
    simp [show j - 192 < 64 by omega, hj, show 8*(P+200)+(j-192) = 8*(P+176)+j by omega]

theorem odd_window {N : Nat} (d : BitVec N) (P : Nat) :
    (hi 192 64 (rotl ((d.extractLsb' (8*(P+216)) 1600).extractLsb' 0 256)) ++ d.extractLsb' (8*(P+208)) 64)
      = d.extractLsb' (8*(P+208)) 256 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [rotl, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : j < 64
  · simp [h, hj]
  · simp only [h, ↓reduceIte]
    simp [show j - 64 < 192 by omega, hj, show ¬ 64 + (j-64) < 64 by omega, show j-64 < 256 by omega,
      show j - 64 < 1600 by omega, show 8*(P+216) + (j-64) = 8*(P+208)+j by omega]

theorem leaves_window (d : BitVec (8*candidate.sizes.trapdoor)) (i : Index) :
    leaves (sparse d) i = d.extractLsb' (8*digestAt i) 256 := by
  unfold leaves rot C18.window c3pDigestWindow
  by_cases ev : c3pEven i
  · simp only [ev, ↓reduceIte]
    have := even_window d (pairAt i)
    unfold c3pEven at ev
    unfold c3pEvenDigest
    change rotr (hi 192 64 ((d.extractLsb' (8*replyAt i) 1600).extractLsb' 1344 256) ++
      d.extractLsb' (8*extraAt i) 64) = _
    rw [show replyAt i = pairAt i by unfold replyAt; simp [ev],
      show extraAt i = pairAt i + 200 by unfold extraAt; simp [ev],
      show digestAt i = pairAt i + 176 by unfold digestAt; simp [ev]]
    exact this
  · simp only [ev, ↓reduceIte]
    have := odd_window d (pairAt i)
    unfold c3pEven at ev
    unfold outputDigest
    change hi 192 64 (rotl ((d.extractLsb' (8*replyAt i) 1600).extractLsb' 0 256)) ++
      d.extractLsb' (8*extraAt i) 64 = _
    have o : i.val%2 = 1 := by omega
    rw [show replyAt i = pairAt i + 216 by unfold replyAt; simp [o],
      show extraAt i = pairAt i + 208 by unfold extraAt; simp [o],
      show digestAt i = pairAt i + 208 by unfold digestAt; simp [o]]
    exact this

abbrev Published := Commitment × candidate.scheme.Trapdoor
def Matches (o : Oracle) (m : Message) (s : CompleteSaltTape120) (r : Published) : Prop :=
  r.1 = (sparse r.2).high 1 ∧
  Fits (sparse r.2) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) m s

def CommitMeaning : Prop :=
  ∀ (o : Oracle) (m : Message), ∃ result : CompleteSaltTape120 → Published,
    (fixedOracleRun o (candidate.scheme.commit m) =ᵈ
      (sampleCompleteSaltTape120 >>= fun t => pure (result t))) ∧
    ∀ salts, Matches o m salts (result salts)

def OpenMeaning : Prop :=
  ∀ (o : Oracle) (m : Message) (s : CompleteSaltTape120) (r : Published),
    Matches o m s r → ∀ p : Positions, 0 < p.card →
    output o r.2 p = reconstruct (sparse r.2) o.compression (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) p

theorem sparse_fields (values : OpenMeaning) {o : Oracle} {m : Message} {s : CompleteSaltTape120}
    {r : Published} (ok : Matches o m s r) (p : Positions) :
    (r.1,output o r.2 p) = GradedTwoPermutation.Sampling.C18.honestView c4Builder120 o.compression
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
    TranscriptRefinesView120 candidate.scheme (GradedTwoPermutation.Sampling.C18.honestView c4Builder120) := by
  intro o m p
  obtain ⟨result,run,ok⟩ := commit o m
  rw [one_phase free]
  apply (run.bind_left (fun r : Published => (pure (r.1,output o r.2 p) : ProbComp _))).trans
  simp only [bind_assoc,pure_bind]
  apply EvalDistEq.bind_right
  intro salts
  rw [sparse_fields values (ok salts) p]

theorem refinement (q : RecordsKeepQueue) (commit : CommitMeaning) (values : OpenMeaning) :
    TranscriptRefinesView120 candidate.scheme (GradedTwoPermutation.Sampling.C18.honestView c4Builder120) :=
  sparse_refinement (coin_free q) commit values

end C19B.Op
