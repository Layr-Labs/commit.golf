import CommitGolfCandidate.W64C7CheckFinal

/-! # Honest-acceptance proof lemmas for `W64-C7+d14+d8`

Step A: exact length, record slices, bitstream slices, and zero pad bits for
`c7ProofOf o td p` (via `OpenLaw.c7_proofOf_honest` and `W64C7Format.unpackBytesLE_packBitsLE`). -/
namespace CommitGolfCandidate.W64C7.CheckHonest
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedParent
open TwoPermutationPrototype.Grouped (wordPC)
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckRec
open CommitGolfCandidate.W64C7.CheckCap CommitGolfCandidate.W64C7.CheckLoop2
open CommitGolfCandidate.W64C7.CheckTop CommitGolfCandidate.W64C7.CheckFinal

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode
  Artifact.commitCode Artifact.openingCode Artifact.checkCode
  Artifact.commitData Artifact.openingData Artifact.checkData

/-! ### Step A: `c7StreamBits` and `c7ProofOf` exact byte/bit specification -/

private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (hf : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = k * xs.length := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf x (List.mem_cons_self), ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))]
    ring

theorem c7StreamBits_length (heap : Nat → BitVec 256) (ordered : List Index) :
    (c7StreamBits heap ordered).length =
      334 * ordered.length + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length := by
  unfold c7StreamBits
  simp only [List.length_append]
  rw [length_flatMap_const ordered _ 334 (fun x _ => bandBTailsBits_length heap x),
      length_flatMap_const (capD8Nodes ordered) _ 229 (fun x _ => bitsOfNat_length 229 _),
      length_flatMap_const (capHiNodes ordered) _ 238 (fun x _ => bitsOfNat_length 238 _)]

theorem capD8Nodes_length_le (ordered : List Index) : (capD8Nodes ordered).length ≤ 256 := by
  unfold capD8Nodes
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem capHiNodes_length_le (ordered : List Index) : (capHiNodes ordered).length ≤ 254 := by
  unfold capHiNodes
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem c7ProofOf_eq_decomp (o : Oracle) (td : Commit.TD) (p : Positions) (hpos : 1 ≤ p.card) :
    let vt := W64.virtual o td p
    let ordered := p.sort (· ≤ ·)
    let records := ordered.flatMap (fun i => c7RecPrefixReal (OpenFixed.c7LeavesOf o vt) (OpenFixed.c7HeapOf o vt) i (OpenFixed.c7SaltOf o vt i))
    let streamBytes := packBitsLE (c7StreamBits (OpenFixed.c7HeapOf o vt) ordered)
    OpenFixed.c7ProofOf o td p = records ++ streamBytes ∧
    records.length = 488 * p.card ∧
    streamBytes.length =
      (334 * p.card + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length + 7) / 8 ∧
    (OpenFixed.c7ProofOf o td p).length ≤ PROOF_CAP := by
  intro vt ordered records streamBytes
  have hne : p.card ≠ 0 := by omega
  have heq : OpenFixed.c7ProofOf o td p = records ++ streamBytes := by
    unfold OpenFixed.c7ProofOf
    rw [ite_eq_right hne]
  have hord_len : ordered.length = p.card := Finset.length_sort _
  have hrec_len : records.length = 488 * p.card := by
    dsimp only [records]
    rw [length_flatMap_const ordered _ 488 (fun x _ => c7RecPrefixReal_length _ _ x _), hord_len]
  have hst_len : streamBytes.length =
      (334 * p.card + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length + 7) / 8 := by
    dsimp only [streamBytes]
    rw [packBitsLE_length, c7StreamBits_length, hord_len]
  have hcnt_le : p.card ≤ LENGTH := by
    have := Finset.card_le_univ p
    simpa [Fintype.card_fin, LENGTH, LOG_LENGTH] using this
  have hpl_le : (OpenFixed.c7ProofOf o td p).length ≤ PROOF_CAP := by
    rw [heq, List.length_append, hrec_len, hst_len]
    have hd8 := capD8Nodes_length_le ordered
    have hhi := capHiNodes_length_le ordered
    have hlen_val : LENGTH = 16777216 := rfl
    have hcap_val : PROOF_CAP = 8959041024 := rfl
    omega
  exact ⟨heq, hrec_len, hst_len, hpl_le⟩

theorem packBitsLE_tail_zero (bs : List Bool) (hmod : bs.length % 8 ≠ 0) :
    ((packBitsLE bs).getD (bs.length / 8) 0).toNat >>> (bs.length % 8) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, Nat.zero_testBit]
  by_cases hi : bs.length % 8 + i < 8
  · have hbyte_idx : bs.length / 8 < (packBitsLE bs).length := by
      rw [packBitsLE_length]; omega
    have hunp_idx : 8 * (bs.length / 8) + (bs.length % 8 + i) < (unpackBytesLE (packBitsLE bs)).length := by
      rw [unpackBytesLE_length]; omega
    have hbit : ((packBitsLE bs).getD (bs.length / 8) 0).toNat.testBit (bs.length % 8 + i) =
        (unpackBytesLE (packBitsLE bs)).getD (8 * (bs.length / 8) + (bs.length % 8 + i)) false := by
      have hget : ∀ (l : List Byte) (j k : Nat), j < l.length → k < 8 →
          (unpackBytesLE l).getD (8 * j + k) false = (l.getD j 0).toNat.testBit k := by
        intro l; induction l with
        | nil => intro j _ hj; simp at hj
        | cons b t ih =>
          intro j k hj hk
          cases j with
          | zero =>
            simp only [unpackBytesLE, List.flatMap_cons, Nat.mul_zero, Nat.zero_add,
              List.getD_cons_zero]
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, bitsOfNat_length]; omega),
                List.getElem_append_left (by rw [bitsOfNat_length]; exact hk)]
            simp [bitsOfNat]
          | succ j' =>
            simp only [unpackBytesLE, List.flatMap_cons, List.getD_cons_succ]
            have hlt_t : 8 * j' + k < (unpackBytesLE t).length := by
              rw [unpackBytesLE_length]; simp only [List.length_cons] at hj; omega
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, bitsOfNat_length]; change 8 * (j' + 1) + k < 8 + (unpackBytesLE t).length; omega),
                List.getElem_append_right (by rw [bitsOfNat_length]; omega)]
            have hsub : 8 * (j' + 1) + k - (bitsOfNat 8 b.toNat).length = 8 * j' + k := by
              rw [bitsOfNat_length]; omega
            simp only [hsub]
            rw [← List.getD_eq_getElem _ _ (by exact hlt_t)]
            exact ih j' k (by simp only [List.length_cons] at hj; omega) hk
      exact (hget (packBitsLE bs) (bs.length / 8) (bs.length % 8 + i) hbyte_idx hi).symm
    rw [hbit, unpackBytesLE_packBitsLE]
    have hidx_ge : bs.length ≤ 8 * (bs.length / 8) + (bs.length % 8 + i) := by omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_replicate]; omega),
        List.getElem_append_right hidx_ge, List.getElem_replicate]
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ((packBitsLE bs).getD (bs.length / 8) 0).isLt
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem c7_stream_ok_cond (heap : Nat → BitVec 256) (ordered : List Index)
    (streamBase proofLen : Nat)
    (hstream_end : PRF_B + proofLen = streamBase + (packBitsLE (c7StreamBits heap ordered)).length) :
    let total := 334 * ordered.length + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length
    let streamBytes := packBitsLE (c7StreamBits heap ordered)
    total ≤ 8 * streamBytes.length ∧
    streamBase + (total + 7) / 8 = PRF_B + proofLen ∧
    (total % 8 ≠ 0 → (streamBytes.getD (total / 8) 0).toNat >>> (total % 8) = 0) := by
  intro total streamBytes
  have hlen_bs : (c7StreamBits heap ordered).length = total := c7StreamBits_length heap ordered
  have hlen_sb : streamBytes.length = (total + 7) / 8 := by
    dsimp only [streamBytes]; rw [packBitsLE_length, hlen_bs]
  refine ⟨by omega, by rw [← hlen_sb]; exact hstream_end.symm, fun hmod => ?_⟩
  rw [← hlen_bs]
  exact packBitsLE_tail_zero (c7StreamBits heap ordered) (by rwa [hlen_bs])

end CommitGolfCandidate.W64C7.CheckHonest
