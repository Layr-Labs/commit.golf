import CommitGolfCandidate.C20E.Decode
import CommitGolfCandidate.GradedReference.InputMemory
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048



theorem card_bound (p : Positions) : p.card ≤ 16777216 := by
  change p.card ≤ LENGTH
  simpa [Index] using Finset.card_le_univ p

theorem proof_byte (x : CheckInput) (j : Nat) (bound : proofBase+j < 68719476736) :
    (candidate.initialState .check x).getByte (bv (proofBase+j)) = x.proof[j]?.getD 0 := by
  have cardinal := card_bound x.positions
  rw [bv,initial_input_byte candidate .check x _ (by omega)]
  have root : ¬ (candidate.layout.commitment ≤ proofBase+j ∧
      proofBase+j < candidate.layout.commitment+(DIGEST_BITS+7)/8) := by
    change ¬ (4294971392 ≤ 34359738368+j ∧ 34359738368+j < 4294971424)
    omega
  have indices : ¬ (candidate.layout.indices ≤ proofBase+j ∧
      proofBase+j < candidate.layout.indices+8*x.positions.card) := by
    change ¬ (17179869184 ≤ 34359738368+j ∧ 34359738368+j < 17179869184+8*x.positions.card)
    omega
  have values : ¬ (candidate.layout.values ≤ proofBase+j ∧
      proofBase+j < candidate.layout.values+(LEAF_SIZE/8)*x.positions.card) := by
    change ¬ (17314086912 ≤ 34359738368+j ∧ 34359738368+j < 17314086912+256*x.positions.card)
    omega
  have base : candidate.layout.proof = proofBase := rfl
  have db : dataBase (candidate.image .check) = 68719476736 := by
    simp only [dataBase,C20C.candidate,Artifact.submission,ArtifactEncoding.length_decode];rfl
  simp only [inputByte,Submission.inputBuffers,List.find?_cons,fixedBuffer,positionsBuffer,
    valuesBuffer,Finset.length_sort,Finset.card_attach,root,indices,values,decide_false,base,
    Nat.le_add_right,true_and,Nat.add_lt_add_iff_left,db,not_le.mpr bound,↓reduceIte]
  by_cases h : j < x.proof.length
  · simp [h]
  · simp [h]

theorem decoder_init (x : CheckInput) (fs : Fields)
    (eq : x.proof = encodeFields fs) (size : x.proof.length ≤ candidate.sizes.proof) :
    Decoder (candidate.initialState .check x) proofBase (8*slowBase fs) fs := by
  change x.proof.length ≤ 8589934592 at size
  rw [eq,encode_len] at size
  have fast := C20B.fast_length fs
  have slow : (slowBits fs).length = widths (· % 64) fs := (sections fs).2
  have alen : (bitsToBytes (fastBits fs)).length = 8*widths (· / 64) fs := by
    simp only [bitsToBytes,List.length_map,List.length_range,fast];omega
  have e : x.proof = bitsToBytes (fastBits fs) ++ bitsToBytes (slowBits fs) := eq
  unfold slowBase
  refine ⟨rfl,le_rfl,by omega,by unfold proofBase;omega,?_,?_⟩
  · intro j hj
    rw [bit_byte,show (8*proofBase+j)/8=proofBase+j/8 by omega,
      show (8*proofBase+j)%8=j%8 by omega,proof_byte _ _ (by unfold proofBase;omega),
      e,List.getElem?_append_left (by omega),bytes_bit]
  · intro j hj
    rw [bit_byte,show (8*(proofBase+8*widths (· / 64) fs)+j)/8=
        proofBase+((bitsToBytes (fastBits fs)).length+j/8) by omega,
      show (8*(proofBase+8*widths (· / 64) fs)+j)%8=j%8 by omega,
      proof_byte _ _ (by unfold proofBase;omega),e,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,bytes_bit]

end C20E
