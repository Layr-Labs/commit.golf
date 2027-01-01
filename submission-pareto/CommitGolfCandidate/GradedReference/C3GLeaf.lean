import CommitGolfCandidate.GradedReference.C3PPermWitnessBound
import CommitGolfCandidate.GradedReference.C2LCore.Leaf

/-! # C3 (O6): paired-leaf probability terms at the replay allowance `R = 2^32`

Probability part of the C2 draft `C2LeafAllowance`, compiled against the pinned official
`C3PPermWitnessBound` sources. The arithmetic premises `c3_square_bound_R32`,
`c3_table_margin_R32`, `c3_flag_margin_R32` are the C2-L checked ones (`C2LCore.Leaf`, statements
and proofs verbatim from the draft). Below the marker, the text is the draft's lines 75–188,
unchanged. The original official declarations (`shape_table_term`, `shape_flag_term`,
`shape_witness_bound_sharp`, `c3p_perm_witness_bound_sharp`, all at `2^31`) are untouched and are
NOT invoked with the `2^32` premise. -/
namespace GradedTwoPermutation.Sampling
open CommitGolf GradedParent GradedParent.Permutation OracleComp
  OracleComp.DeferredSampling
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 2100

-- ===== draft C2LeafAllowance.lean, lines 75–188 (verbatim) =====
/-- A witness without a raised flag, for every fixed compression function. -/
theorem shape_table_term_R32 (zField digest : Block → BitVec 256)
    (zFibre : ∀ c : BitVec 256, (Finset.univ.filter fun s : PermState => zField s = c).card ≤ 2 ^ 1344)
    (digestFibre : ∀ d : BitVec 256, (Finset.univ.filter fun s : PermState => digest s = d).card ≤ 2 ^ 1344)
    {α : Type} (compress : Compression) (program : OracleComp World α)
    (q calls : ℕ) (positive : 1 ≤ q) (small : q ≤ 2 ^ 120) (withReplay : calls ≤ q + 2 ^ 32)
    (bounded : PublicQueryBound program calls) :
    Pr{let result ← (do let p ← $ᵗ Perm
                        fixedOracleRun ⟨compress, p⟩ (markedRows program))}[
      C3PShapeWitness zField digest (shapeScan zField ScanState.init result.2).rows ∧
        ¬ (shapeScan zField ScanState.init result.2).flag] ≤ (q : ENNReal) / 2 ^ 134 := by
  have fits : calls < 2 ^ 1600 := by omega
  rw [perm_sampling_prob]
  refine (ENNReal.ofReal_le_ofReal
    ((shape_table_probability zField digest zFibre digestFibre compress program calls fits bounded).trans
      (c3_table_margin_R32 q calls positive small withReplay))).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- A raised flag, for every fixed permutation. -/
theorem shape_flag_term_R32 (zField : Block → BitVec 256) {α : Type} (p : Perm) (program : OracleComp World α)
    (q calls : ℕ) (positive : 1 ≤ q) (small : q ≤ 2 ^ 120) (withReplay : calls ≤ q + 2 ^ 32)
    (bounded : PublicQueryBound program calls) :
    Pr{let result ← (do let compress ← $ᵗ Compression
                        fixedOracleRun ⟨compress, p⟩ (markedRows program))}[
      (shapeScan zField ScanState.init result.2).flag] ≤ (q : ENNReal) / 2 ^ 134 :=
  (shape_fixed_permutation_flag_bound zField p program calls bounded).trans
    (c3_flag_margin_R32 q calls positive small withReplay)

/-! ### The bound -/

/-- **The cross-oracle event of one window shape.** For every program whose recorded public calls
number at most `calls ≤ q + 2^32`, with both oracles sampled uniformly, the recorded rows contain
a `C3PShapeWitness zField digest` with probability at most `q / 2^133`. -/
theorem shape_witness_bound_sharp_R32 (zField digest : Block → BitVec 256)
    (zFibre : ∀ c : BitVec 256, (Finset.univ.filter fun s : PermState => zField s = c).card ≤ 2 ^ 1344)
    (digestFibre : ∀ d : BitVec 256, (Finset.univ.filter fun s : PermState => digest s = d).card ≤ 2 ^ 1344)
    {α : Type} (program : OracleComp World α) (q calls : ℕ)
    (positive : 1 ≤ q) (small : q ≤ 2 ^ 120) (withReplay : calls ≤ q + 2 ^ 32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    Pr{let result ← (Oracle.sample >>= fun oracle => fixedOracleRun oracle (recordRows program))}[
      C3PShapeWitness zField digest result.2] ≤ (q : ENNReal) / 2 ^ 133 := by
  have plain : PublicQueryBound program calls := public_bound_of_record_rows bounded
  have rewritten : (Oracle.sample >>= fun oracle => fixedOracleRun oracle (recordRows program)) =
      (fun result : α × List MarkedRow => (result.1, result.2.map MarkedRow.erase)) <$>
        (Oracle.sample >>= fun oracle => fixedOracleRun oracle (markedRows program)) := by
    rw [map_bind]
    exact bind_congr fun oracle => (marked_rows_erase oracle program).symm
  have coupled :
      Pr{let result ← (Oracle.sample >>= fun oracle =>
          fixedOracleRun oracle (recordRows program))}[C3PShapeWitness zField digest result.2] =
      Pr{let result ← (Oracle.sample >>= fun oracle =>
          fixedOracleRun oracle (markedRows program))}[
        C3PShapeWitness zField digest (result.2.map MarkedRow.erase)] := by
    rw [rewritten, prEvent_map]
  have split :
      Pr{let result ← (Oracle.sample >>= fun oracle =>
          fixedOracleRun oracle (markedRows program))}[
        C3PShapeWitness zField digest (result.2.map MarkedRow.erase)] ≤
      Pr{let result ← (Oracle.sample >>= fun oracle =>
          fixedOracleRun oracle (markedRows program))}[
        (C3PShapeWitness zField digest (shapeScan zField ScanState.init result.2).rows ∧
          ¬ (shapeScan zField ScanState.init result.2).flag) ∨ (shapeScan zField ScanState.init result.2).flag] := by
    refine prEvent_mono _ _ _ fun result witness => ?_
    by_cases raised : (shapeScan zField ScanState.init result.2).flag
    · exact Or.inr raised
    · exact Or.inl ⟨shape_scan_witness zField digest result.2 witness, raised⟩
  have table :
      Pr{let result ← (Oracle.sample >>= fun oracle =>
          fixedOracleRun oracle (markedRows program))}[
        C3PShapeWitness zField digest (shapeScan zField ScanState.init result.2).rows ∧
          ¬ (shapeScan zField ScanState.init result.2).flag] ≤ (q : ENNReal) / 2 ^ 134 := by
    simp only [Oracle.sample, bind_assoc, pure_bind]
    exact prEvent_bind_le_of_forall_le_of_support _ _ _ fun compress _ =>
      shape_table_term_R32 zField digest zFibre digestFibre compress program q calls positive small withReplay plain
  have flag :
      Pr{let result ← (Oracle.sample >>= fun oracle =>
          fixedOracleRun oracle (markedRows program))}[
        (shapeScan zField ScanState.init result.2).flag] ≤ (q : ENNReal) / 2 ^ 134 := by
    have exchanged := EvalDistEq.of_evalDist_eq
      (distribution_bind_comm ($ᵗ Compression) ($ᵗ Perm) (fun compress perm =>
        fixedOracleRun ⟨compress, perm⟩ (markedRows program)))
    simp only [Oracle.sample, bind_assoc, pure_bind]
    rw [exchanged.prEvent_eq (fun result => (shapeScan zField ScanState.init result.2).flag)]
    exact prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ =>
      shape_flag_term_R32 zField p program q calls positive small withReplay plain
  rw [coupled]
  exact (split.trans (prEvent_or_le _ _ _)).trans
    ((add_le_add table flag).trans_eq (c3_budget_sum q))

/-- **The cross-oracle event of the paired 3c1p leaf**: `q / 2^133` for each of its two shapes. -/
theorem c3p_perm_witness_bound_sharp_R32 {α : Type} (program : OracleComp World α) (q calls : Nat)
    (positive : 1 ≤ q) (small : q ≤ 2 ^ 120) (withReplay : calls ≤ q + 2 ^ 32)
    (bounded : PublicQueryBound (recordRows program) calls) :
    Pr{let result ← (Oracle.sample >>= fun oracle => fixedOracleRun oracle (recordRows program))}[
      C3PPermWitness result.2] ≤ (q : ENNReal) / 2 ^ 132 := by
  unfold C3PPermWitness
  exact (prEvent_or_le _ _ _).trans ((add_le_add
    (shape_witness_bound_sharp_R32 c3pEvenZField c3pEvenDigest c3p_even_z_fibre c3p_even_digest_fibre
      program q calls positive small withReplay bounded)
    (shape_witness_bound_sharp_R32 c3pOddZField outputDigest c3p_odd_z_fibre c3_digest_fiber
      program q calls positive small withReplay bounded)).trans_eq (c3p_budget_sum q))


#print axioms c3_square_bound_R32
#print axioms c3_table_margin_R32
#print axioms c3_flag_margin_R32
#print axioms shape_table_term_R32
#print axioms shape_flag_term_R32
#print axioms shape_witness_bound_sharp_R32
#print axioms c3p_perm_witness_bound_sharp_R32

end GradedTwoPermutation.Sampling
