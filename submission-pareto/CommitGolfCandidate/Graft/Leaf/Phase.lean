import CommitGolfCandidate.Graft.Leaf.Seed
import CommitGolfCandidate.Graft.Leaf.KeyLive
import CommitGolfCandidate.Graft.CommitGlue
import CommitGolfCandidate.TwoPermutationHeapInvariant
import CommitGolfCandidate.HidingDistribution

/-! Build A commit run, leaf half: the key prologue (words 0..20, one RANDOM of 24 bytes), the entry jump at
word 21 (`jal x0,+4`), and the rival grouped leaf scan over all 2^24 leaves (words 22..90199), ending at the
group prepath (word 90200). For a fixed oracle the scan is deterministic (`fixedScan`), so the commit run is
"draw the key, then run our tree phases from `seededLeaves o m k`", and that state is `LeafGood`.
(yukonautominer b25c6dcf `P4Commit`/`P4Physical`, moved to build A's words and the f2349aa1 layout.) -/

namespace CommitGolfCandidate.Graft.Leaf
open TwoPermutationPrototype
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Sampling
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

abbrev actual : Submission := Artifact.submission

theorem entry (m : Message) : GEntry (actual.initialState .commit m) := ⟨rfl, rfl, rfl, rfl⟩

def seededLeaves (o : Oracle) (m : Message) (k : Key) :=
  fixedScan o N 0 (enter (keyReady (actual.initialState .commit m) k))

private theorem fixed_supported (o : Oracle) (s : MachineState) (n j : Nat) (b : j+n≤N) :
    fixedScan o n j s ∈ support (scan n j s) := by
  let z : MachineState × Nat := (fixedScan o n j s, Q (j+n)-Q j)
  have hit : z ∈ support (o.run (scan n j s)) := by
    rw [fixed_scan_run o n j s b, support_pure, Set.mem_singleton_iff]
  exact writer_support (o.world.withAddCost Oracle.callCost) (scan n j s) z hit

private theorem seeded_summary (o : Oracle) (m : Message) (k : Key) (s : MachineState) (n : Nat) (bound : n≤N)
    (start : Live s 0) (good : Good o k m (memoryView s) 0) :
    Live (fixedScan o n 0 s) n ∧ Good o k m (memoryView (fixedScan o n 0 s)) n := by
  have b : 0+n≤N := by omega
  have live := scan_post n 0 s (fixedScan o n 0 s) b start (fixed_supported o s n 0 b)
  have endGood := scan_content o k m n 0 s b start good (by intro h; exact False.elim ((Nat.lt_irrefl 0) h))
  simpa only [Nat.zero_add] using And.intro live endGood

private theorem view_enter (s : MachineState) : memoryView (enter s) = memoryView s := rfl

theorem seeded_content (o : Oracle) (m : Message) (k : Key) :
    Live (seededLeaves o m k) N ∧ Good o k m (memoryView (seededLeaves o m k)) N := by
  unfold seededLeaves
  exact seeded_summary o m k _ N le_rfl (ready_live _ (entry m) k) (by rw [view_enter]; exact initially_good o k m)

/-! ### Execution -/

theorem entry_fetch (ready : MachineState) (pc : ready.pc = wordPC 21) :
    fetch image ready = some (.base (.JAL .x0 4)) :=
  fetch_decoded ready 21 (by decide) pc _ (by decide +kernel)

theorem entry_jump (ready : MachineState) (pc : ready.pc = wordPC 21) :
    ordinaryStep ready (.base (.JAL .x0 4)) = some (enter ready) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, enter, pc, MachineState.setPC,
    MachineState.setReg] <;> rfl

theorem S_N : S (0+N) - S 0 = 184684543 := by decide
theorem C_N : C (0+N) - C 0 = 430260223 := by decide
theorem Q_N : Q (0+N) - Q 0 = 35082240 := by decide

/-- Fuel left for the tree phases. -/
def REST : Nat := 2147483648 - 21 - 1 - 184684543

theorem leaf_run (ready : MachineState) (pc : ready.pc = wordPC 21) (r : Live (enter ready) 0) (fuel : Nat) :
    execute image (1 + (184684543 + fuel)) ready true =
      (do let leaves ← scan N 0 (enter ready)
          let z ← execute image fuel leaves true
          return (z.charge 430260223 35082240).charge 1 0) := by
  rw [Nat.add_comm 1, execute_ordinary_step _ _ _ _ _ _ (entry_fetch ready pc) (entry_jump ready pc)]
  have scanned := run_scan N 0 (enter ready) (by decide) r fuel
  rw [S_N, C_N, Q_N] at scanned
  rw [scanned]
  simp only [bind_assoc, pure_bind, instructionCycles]

/-- The commit run of any submission with build A's commit image, the f2349aa1 entry registers and at least
2^31 steps (generic in the submission, so the artifact constant is never unfolded). -/
theorem commit_of_image (program : Submission) (im : program.image .commit = image)
    (steps : program.steps .commit = 21 + (1 + (184684543 + REST))) (m : Message)
    (e : GEntry (program.initialState .commit m)) :
    program.run .commit m =
      (liftM ($ᵗ BitVec 192 : ProbComp (BitVec 192)) : OracleComp World (BitVec 192)) >>= fun k =>
        (do let result ← execute image (1 + (184684543 + REST)) (keyReady (program.initialState .commit m) k) true
            return result.charge 24 0) := by
  change execute (program.image .commit) (program.steps .commit) _ true = _
  rw [im, steps]
  exact prologue_run _ e _

theorem actual_steps : actual.steps .commit = 21 + (1 + (184684543 + REST)) := by decide

theorem commit_run (m : Message) :
    actual.run .commit m =
      (liftM ($ᵗ BitVec 192 : ProbComp (BitVec 192)) : OracleComp World (BitVec 192)) >>= fun k =>
        (do let result ← execute image (1 + (184684543 + REST)) (keyReady (actual.initialState .commit m) k) true
            return result.charge 24 0) :=
  commit_of_image _ exact_image.symm actual_steps m (entry m)

theorem state_charge (z : Execution) (c q : Nat) : (z.charge c q).state = z.state := by
  cases z; rfl

theorem read_charge (s : Submission) (z : Execution) (c q : Nat) : s.readCommit (z.charge c q) = s.readCommit z := by
  unfold Submission.readCommit; rw [state_charge]

theorem leaf_meaning_native (o : Oracle) (m : Message) (k : Key) :
    fixedOracleRun o (actual.readCommit <$>
        (do let result ← execute image (1 + (184684543 + REST)) (keyReady (actual.initialState .commit m) k) true
            return result.charge 24 0)) =
      fixedOracleRun o (actual.readCommit <$> execute image REST (seededLeaves o m k) true) := by
  have ready := ready_pc (actual.initialState .commit m) (entry m) k
  have live := ready_live (actual.initialState .commit m) (entry m) k
  have fx : fixedOracleRun o (scan N 0 (enter (keyReady (actual.initialState .commit m) k))) =
      pure (seededLeaves o m k) := by
    unfold fixedOracleRun seededLeaves
    rw [fixed_scan_run o N 0 _ (by decide), map_pure]
  rw [leaf_run _ ready live REST, fixed_oracle_run_map, fixed_oracle_run_map]
  simp only [bind_assoc, pure_bind]
  rw [fixed_oracle_run_bind, fx, pure_bind, fixed_oracle_run_bind]
  simp only [fixed_oracle_run_pure, map_bind, map_pure, read_charge]
  rw [map_eq_bind_pure_comp]
  rfl

theorem leaf_meaning (o : Oracle) (m : Message) (k : Key) :
    fixedOracleRun o (actual.readCommit <$>
        (do let result ← execute image (1 + (184684543 + REST)) (keyReady (actual.initialState .commit m) k) true
            return result.charge 24 0) : OracleComp World (Commitment × actual.scheme.Trapdoor)) =
      fixedOracleRun o (actual.readCommit <$> execute image REST (seededLeaves o m k) true :
        OracleComp World (Commitment × actual.scheme.Trapdoor)) :=
  leaf_meaning_native o m k

/-! ### The hand-off state -/

theorem row_bytes (st : MachineState) (o : Oracle) (m : Message) (k : Key)
    (good : Good o k m (memoryView st) N) (i : Index) :
    readBuffer st (rowAddr i.val) 32 = graftDigests o m k i := by
  rw [show rowAddr i.val = 8 * gLeafDest i.val by unfold rowAddr trapdoorBase rowOffset gLeafDest; omega]
  apply aligned_buffer_eq st _ 32 (by decide)
  intro kk hk
  have value := congrFun (good.children i i.isLt) (⟨kk, hk⟩ : Fin 4)
  change memoryView st (gLeafDest i.val + kk) = _ at value
  rw [value]
  rfl

theorem key_bytes (st : MachineState) (o : Oracle) (m : Message) (k : Key)
    (good : Good o k m (memoryView st) N) :
    readBuffer st keyAddr 24 = k := by
  rw [show keyAddr = 8 * (keyWord + 1) by unfold keyAddr trapdoorBase keyOffset keyWord gLeafSalt; omega]
  apply aligned_buffer_eq st _ 24 (by decide)
  intro kk hk
  have intact := good.key (1+kk) (by omega) (by omega)
  rw [show keyWord + 1 + kk = keyWord + (1 + kk) by omega, intact, keyBlock, show 1 + kk - 1 = kk by omega]

theorem pad_bytes (st : MachineState) (o : Oracle) (m : Message) (k : Key)
    (good : Good o k m (memoryView st) N) : readBuffer st 32 32 = 0 := by
  apply aligned_buffer_eq st 4 32 (by decide)
  intro kk hk
  rw [good.low (4+kk) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp

theorem leaf_good (o : Oracle) (m : Message) (k : Key) : LeafGood o m k (seededLeaves o m k) := by
  obtain ⟨live, good⟩ := seeded_content o m k
  refine ⟨?_, live.selector, live.out, ?_, row_bytes _ o m k good, key_bytes _ o m k good,
    pad_bytes _ o m k good⟩
  · rw [live.pc]; rfl
  · rw [live.heapBase]; rfl

/-! ### Leaf half of `commitMeaning` -/

/-- `GraftCommitMeaning` for build A from the tree-phase statement alone: from any `LeafGood` state, the rest of
the commit run (fuel `REST`) publishes the graft root and a trapdoor satisfying `GraftInv`. -/
theorem commit_meaning_of_tree
    (tree : ∀ o m k st, LeafGood o m k st → ∃ td : actual.scheme.Trapdoor,
      (fixedOracleRun o (actual.readCommit <$> execute image REST st true :
          OracleComp World (Commitment × actual.scheme.Trapdoor)) =ᵈ
        (pure (graftRoot o m k, td) : ProbComp (Commitment × actual.scheme.Trapdoor))) ∧ Inv actual o m k td) :
    GraftCommitMeaning actual (Inv actual) :=
  commit_meaning_of_phases actual
    (fun m k => do
      let result ← execute image (1 + (184684543 + REST)) (keyReady (actual.initialState .commit m) k) true
      return result.charge 24 0)
    seededLeaves (fun st => execute image REST st true) commit_run leaf_meaning leaf_good tree

end CommitGolfCandidate.Graft.Leaf
