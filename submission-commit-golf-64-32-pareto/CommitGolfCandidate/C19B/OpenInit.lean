import CommitGolfCandidate.C19B.OpenWalk
import CommitGolfCandidate.GradedReference.InputMemory

/-! The sorted-index loader argument is adapted from #712 GradedReference/OpeningInput.
The ABI addresses and lengths here are those of the C18 image. -/
namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 GradedParent OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem index_word (index : Index) :
    BitVec.ofNat 64 (∑ j ∈ Finset.range 8,
      (BitVec.ofNat 8 (index.val / 2 ^ (8 * j))).toNat * 2 ^ (8 * j)) =
        BitVec.ofNat 64 index.val := by
  congr 1
  have bounded : index.val < 16777216 := index.isLt
  norm_num [Finset.sum_range_succ, BitVec.toNat_ofNat]
  omega

/-- Reading an aligned serialized index recovers exactly the corresponding element
of the sorted position set, for every trapdoor and position set. -/
theorem opening_input_index (trapdoor : BitVec (8 * Artifact.submission.sizes.trapdoor))
    (positions : Positions) (offset : Nat) (bounded : offset < positions.card) :
    (Artifact.submission.initialState .opening (trapdoor, positions)).getMem
      (BitVec.ofNat 64 (Artifact.submission.layout.indices + 8 * offset)) =
        BitVec.ofNat 64 ((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).val := by
  let byteAt := fun address : Nat =>
    match (Artifact.submission.inputBuffers .opening (trapdoor, positions)).find?
        (fun b => decide (b.address ≤ address ∧ address < b.address + b.length)) with
    | some b => b.byteAt (address - b.address)
    | none => if dataBase (Artifact.submission.image .opening) ≤ address then
        (Artifact.submission.image .opening).data[address - dataBase (Artifact.submission.image .opening)]?.getD 0
      else 0
  have cardinal : positions.card ≤ LENGTH := by
    simpa [Index] using Finset.card_le_univ positions
  have addressNat : (BitVec.ofNat 64 (Artifact.submission.layout.indices + 8 * offset)).toNat =
      Artifact.submission.layout.indices + 8 * offset := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    change positions.card ≤ 16777216 at cardinal
    change 17179869184 + 8 * offset < 2 ^ 64
    omega
  change BitVec.ofNat 64 (∑ j ∈ Finset.range 8,
    (byteAt ((BitVec.ofNat 64 (Artifact.submission.layout.indices + 8 * offset)).toNat + j)).toNat *
      2 ^ (8 * j)) = _
  rw [addressNat]
  have bytes (j : Nat) (hj : j < 8) :
      byteAt (Artifact.submission.layout.indices + 8 * offset + j) =
        BitVec.ofNat 8 (((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).val /
          2 ^ (8 * j)) := by
    have before : ¬ (Artifact.submission.layout.trapdoor ≤ Artifact.submission.layout.indices + 8 * offset + j ∧
        Artifact.submission.layout.indices + 8 * offset + j <
          Artifact.submission.layout.trapdoor + (8 * Artifact.submission.sizes.trapdoor + 7) / 8) := by
      change ¬ (4311744512 ≤ 17179869184 + 8 * offset + j ∧
        17179869184 + 8 * offset + j < 4311744512 + 12616466432)
      omega
    have inside : Artifact.submission.layout.indices ≤ Artifact.submission.layout.indices + 8 * offset + j ∧
        Artifact.submission.layout.indices + 8 * offset + j <
          Artifact.submission.layout.indices + 8 * (positions.sort (· ≤ ·)).length := by
      rw [Finset.length_sort]
      omega
    have selected : (Artifact.submission.inputBuffers .opening (trapdoor, positions)).find?
        (fun b => decide (b.address ≤ Artifact.submission.layout.indices + 8 * offset + j ∧
          Artifact.submission.layout.indices + 8 * offset + j < b.address + b.length)) =
          some (positionsBuffer Artifact.submission.layout.indices positions) := by
      simp only [Submission.inputBuffers, List.find?_cons, fixedBuffer]
      simp only [before, decide_false]
      simp only [positionsBuffer, inside]
      rfl
    simp only [byteAt, selected, positionsBuffer]
    have quotient : (Artifact.submission.layout.indices + 8 * offset + j - Artifact.submission.layout.indices) / 8 = offset := by omega
    have remainder : (Artifact.submission.layout.indices + 8 * offset + j - Artifact.submission.layout.indices) % 8 = j := by omega
    rw [quotient, remainder, List.getElem?_eq_getElem (by simpa using bounded)]
  calc
    _ = BitVec.ofNat 64 (∑ j ∈ Finset.range 8,
        (BitVec.ofNat 8 (((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).val /
          2 ^ (8 * j))).toNat * 2 ^ (8 * j)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [bytes j (Finset.mem_range.mp hj)]
    _ = _ := index_word _



abbrev TD := BitVec (8 * Artifact.submission.sizes.trapdoor)
abbrev init (d : TD) (p : Positions) := Artifact.submission.initialState .opening (d,p)
def Loaded (s : MachineState) (k : Nat) : Prop :=
  ∀ j, j < k → (s.getMem (BitVec.ofNat 64 (17179869184+8*j))).toNat < 16777216

theorem load_init (d : TD) (p : Positions) : Loaded (init d p) p.card := by
  intro j hj
  have ht := opening_input_index d p j hj
  change (init d p).getMem (BitVec.ofNat 64 (17179869184+8*j)) = _ at ht
  rw [ht,BitVec.toNat_ofNat,two_pow_64]
  have b : ((p.sort (· ≤ ·))[j]'(by simpa using hj)).val < 16777216 :=
    ((p.sort (· ≤ ·))[j]'(by simpa using hj)).isLt
  omega

theorem clear_init (d : TD) (p : Positions) (n : Nat) (lt : n < 1024) :
    flag (init d p) n = 0 := by
  have h₁ : ¬ Artifact.submission.layout.trapdoor ≤ 1024+n := by change ¬4311744512 ≤ _; omega
  have h₂ : ¬ Artifact.submission.layout.indices ≤ 1024+n := by change ¬17179869184 ≤ _; omega
  have h₃ : ¬ dataBase im ≤ 1024+n := by
    have g : dataBase im = 68719476736 := by
      simp only [dataBase,im,Artifact.submission,ArtifactEncoding.length_decode]; rfl
    rw [g]; omega
  unfold flag mb init
  erw [initial_input_byte Artifact.submission .opening (d,p) (1024+n) (by omega)]
  unfold im at h₃
  simp [inputByte,Submission.inputBuffers,List.find?,fixedBuffer,positionsBuffer,h₁,h₂,h₃]

end C19B.Op
