import CommitGolfCandidate.S16Model

/-! The rot6 reference tree under a fixed oracle, and the salts its opening reads.

`S16Model` gives the tree twice: as a monadic program, which the abstract scheme
runs, and as a pure function of the compression table. Under a fixed oracle the
program returns the pure tree. An opening reads the salt tape at the opened
positions only. Both facts are what the hiding argument needs from the tree's
shape, together with the list of inputs in `S16HidingIdeal`. -/
namespace CommitGolfCandidate.S16Hiding
open CommitGolf OracleComp OracleSpec
open CommitGolfCandidate.LateHiding (run_mapM run_hash run_leaf leafDigest leafLayer)

theorem run_parents (o : Oracle) (h : Nat) (xs : List Late.Digest) {α : Type}
    (k : List Late.Digest → OracleComp World α) :
    fixedOracleRun o (S16.parentsM Late.hash h xs >>= k) =
      fixedOracleRun o (k (S16.parents o.compression h xs)) := by
  unfold S16.parentsM S16.parents
  apply run_mapM
  intro p β rest
  exact run_hash o _ _

theorem run_levels (o : Oracle) (d : Nat) (xs : List Late.Digest) {α : Type}
    (k : Late.Levels → OracleComp World α) :
    fixedOracleRun o (S16.levelsM Late.hash d xs >>= k) =
      fixedOracleRun o (k (S16.levels o.compression d xs)) := by
  induction d generalizing xs k with
  | zero => simp only [S16.levelsM, S16.levels, pure_bind]
  | succ d ih =>
    simp only [S16.levelsM, S16.levels, bind_assoc, pure_bind]
    rw [run_parents]
    exact ih _ _

attribute [local irreducible] List.finRange S16.levelsM

theorem run_tree (o : Oracle) (m : Message) (s : Late.SaltTape) {α : Type}
    (k : Late.Levels → OracleComp World α) :
    fixedOracleRun o (S16.treeM Late.hash m s >>= k) =
      fixedOracleRun o (k (S16.tree o.compression m s)) := by
  unfold S16.treeM S16.tree leafLayer
  rw [bind_assoc, run_mapM o (List.finRange LENGTH) _
    (fun i => leafDigest o.compression (i.val.testBit 0) (s i) (m i))
    (fun i _ k => run_leaf o _ _ _ k), run_levels]

/-- The serialized proof reads salts only at the positions actually opened. -/
theorem opening_congr (t : Late.Levels) (a b : Late.SaltTape) (ps : Positions)
    (same : ∀ i ∈ ps, a i = b i) : S16.opening t a ps = S16.opening t b ps := by
  have records (batch : Bool) :
      (ps.sort (· ≤ ·)).flatMap (fun i => S16.record t a i batch) =
        (ps.sort (· ≤ ·)).flatMap (fun i => S16.record t b i batch) := by
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro i member
    have opened : i ∈ ps := by simpa only [Finset.mem_sort] using member
    unfold S16.record
    rw [same i opened]
  unfold S16.opening
  simp only [records]

end CommitGolfCandidate.S16Hiding
