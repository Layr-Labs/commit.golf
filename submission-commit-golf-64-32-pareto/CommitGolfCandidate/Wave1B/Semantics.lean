import CommitGolf.Artifact
import CommitGolfCandidate.C18.Trapdoor
import CommitGolfCandidate.C18.Machines
import CommitGolfCandidate.GradedReference.TwoPermutationHidingBridge

/-! # Wave 1B semantic interface

Minimal coin-free opening projection and sparse-trapdoor refinement criterion for Wave 1B,
free of legacy C19B/C20B-G graded-tree opening dependencies. -/

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedParent GradedParent.C8 GradedParent.C18Machine
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18 GradedTwoPermutation.Sampling.Wave1B

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

abbrev candidate : CommitGolf.Submission := Artifact.submission

theorem enable_of_success (image : Image) (fuel : Nat) (s : MachineState)
    (total : ∀ e ∈ support (execute image fuel s false), e.exit = .success) :
    execute image fuel s true = execute image fuel s false := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [execute] at total
    simp only [execute]
    split
    · rfl
    · rename_i h
      rw [h] at total
      split
      · rename_i tag
        simp only [tag, ↓reduceIte] at total
        split
        · rfl
        · rename_i input hy
          rw [hy] at total
          congr 1
          funext y
          have rest := ih (writeOracleAnswer s (s.getReg .x12) input y) (by
            intro e he
            apply total (e.charge (oracleCycles input) 1)
            exact (mem_support_bind_iff _ _ _).mpr ⟨y, mem_support_query _ _,
              (mem_support_bind_iff _ _ _).mpr ⟨e, he, by simp⟩⟩)
          rw [rest]
      · rename_i nt
        split
        · rfl
        · rename_i nh
          simp only [nt, nh, Bool.false_and, Bool.false_eq_true, ↓reduceIte, support_pure,
            Set.mem_singleton_iff, forall_eq] at total
          contradiction
    · rename_i ins ne h
      rw [h] at total
      simp only at total
      split
      · rfl
      · rename_i t step
        rw [step] at total
        have rest := ih t (by
          intro e he
          apply total (e.charge (instructionCycles ins) 0)
          exact (mem_support_bind_iff _ _ _).mpr ⟨e, he, by simp⟩)
        rw [rest]

def CoinFree : Prop :=
  ∀ (d : candidate.scheme.Trapdoor) (p : Positions),
    candidate.run .opening (d, p) =
      execute (candidate.image .opening) (candidate.steps .opening)
        (candidate.initialState .opening (d, p)) false

def output (o : Oracle) (d : candidate.scheme.Trapdoor) (p : Positions) : Proof :=
  candidate.readProof (checkEvaluation o (candidate.run .opening (d, p))).1

theorem fixed_open (free : CoinFree) (o : Oracle) (d : candidate.scheme.Trapdoor) (p : Positions) :
    fixedOracleRun o (candidate.scheme.opening d p) = pure (output o d p) := by
  change fixedOracleRun o (candidate.readProof <$> candidate.run .opening (d, p)) = _
  rw [fixed_oracle_run_map]
  unfold output fixedOracleRun
  rw [free, execute_check_evaluation, map_pure, map_pure]

theorem one_phase (free : CoinFree) (o : Oracle) (m : Message) (p : Positions) :
    fixedOracleRun o (executableTranscript candidate.scheme m p) =
      (fixedOracleRun o (candidate.scheme.commit m) >>= fun r =>
        pure (r.1, output o r.2 p)) := by
  unfold executableTranscript
  rw [fixed_oracle_run_bind]
  apply bind_congr
  rintro ⟨root, d⟩
  rw [fixed_oracle_run_bind, fixed_open free, pure_bind, fixed_oracle_run_pure]

local instance bridgeDiscrete {α : Type} : MeasurableSpace α := ⊤

def pairAt (i : Index) := 536870912 + 416 * (i.val / 2)
def replyAt (i : Index) := pairAt i + 216 * (i.val % 2)
def extraAt (i : Index) := pairAt i + 200 + 8 * (i.val % 2)
def digestAt (i : Index) := pairAt i + 176 + 32 * (i.val % 2)

def sparse (d : BitVec (8 * candidate.sizes.trapdoor)) : Sparse where
  stored i := d.extractLsb' (8 * replyAt i) 1600
  fold i := d.extractLsb' (8 * extraAt i) 64
  high n := d.extractLsb' (8 * (32 * n)) 256

theorem layout (i : Index) :
    536870912 ≤ pairAt i ∧ pairAt i + 416 ≤ candidate.sizes.trapdoor ∧
    replyAt i = pairAt i + 216 * (i.val % 2) ∧ extraAt i = pairAt i + 200 + 8 * (i.val % 2) := by
  have lim : i.val < 16777216 := i.isLt
  rw [show candidate.sizes.trapdoor = 4026531840 from rfl]
  unfold replyAt extraAt pairAt
  omega

theorem window (d : BitVec (8 * candidate.sizes.trapdoor)) (i : Index) :
    leaves (sparse d) i = d.extractLsb' (8 * digestAt i) 256 := by
  unfold leaves place
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases hi : c3pEven i
  · rw [if_pos hi]
    unfold c3pEven at hi
    change ((d.extractLsb' (8 * extraAt i) 64) ++
        (d.extractLsb' (8 * replyAt i) 1600).extractLsb' 1408 192).getLsbD j =
      (d.extractLsb' (8 * digestAt i) 256).getLsbD j
    rw [BitVec.getLsbD_append]
    by_cases a : j < 192
    · rw [if_pos a, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
        decide_eq_true a, decide_eq_true (show 1408 + j < 1600 by omega), decide_eq_true hj]
      simp only [Bool.true_and]
      congr 1; unfold replyAt digestAt; omega
    · rw [if_neg a, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
        decide_eq_true (show j - 192 < 64 by omega), decide_eq_true hj]
      simp only [Bool.true_and]
      congr 1; unfold extraAt digestAt; omega
  · rw [if_neg hi]
    unfold c3pEven at hi
    change ((d.extractLsb' (8 * replyAt i) 1600).extractLsb' 0 192 ++
        d.extractLsb' (8 * extraAt i) 64).getLsbD j =
      (d.extractLsb' (8 * digestAt i) 256).getLsbD j
    rw [BitVec.getLsbD_append]
    by_cases a : j < 64
    · rw [if_pos a, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
        decide_eq_true a, decide_eq_true hj]
      simp only [Bool.true_and]
      congr 1; unfold extraAt digestAt; omega
    · rw [if_neg a, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
        decide_eq_true (show j - 64 < 192 by omega), decide_eq_true (show 0 + (j - 64) < 1600 by omega),
        decide_eq_true hj]
      simp only [Bool.true_and]
      congr 1; unfold replyAt digestAt; omega

abbrev PackedSalts := BitVec (128 * LENGTH)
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
    Matches o m s r → ∀ p : Positions,
    output o r.2 p = reconstruct (sparse r.2) o.compression
      (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) p

theorem sparse_fields (values : OpenMeaning) {o : Oracle} {m : Message} {s : CompleteSaltTape}
    {r : Published} (ok : Matches o m s r) (p : Positions) :
    (r.1, output o r.2 p) = GradedTwoPermutation.Sampling.C18.honestView binBuilder o.compression
      (BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation) m p s := by
  rw [← sparse_view ok.2]
  exact Prod.ext ok.1 (values o m s r ok p)

theorem sparse_refinement (free : CoinFree) (commit : CommitMeaning) (values : OpenMeaning) :
    TranscriptRefinesView candidate.scheme (GradedTwoPermutation.Sampling.C18.honestView binBuilder) := by
  intro o m p
  obtain ⟨result, run, ok⟩ := commit o m
  rw [one_phase free]
  apply (run.bind_left (fun r : Published => (pure (r.1, output o r.2 p) : ProbComp _))).trans
  simp only [bind_assoc, pure_bind]
  apply (packed_salt_tape_uniform (fun t =>
    (pure ((result t).1, output o (result t).2 p) : ProbComp _))).trans
  apply EvalDistEq.bind_right
  intro salts
  rw [sparse_fields values (ok salts) p]

theorem refinement (free : CoinFree) (commit : CommitMeaning) (values : OpenMeaning) :
    TranscriptRefinesView candidate.scheme (GradedTwoPermutation.Sampling.C18.honestView binBuilder) :=
  sparse_refinement free commit values

end C19B.Op
