import CommitGolfCandidate.QuadOpeningRecordsAPI

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open QOpening (OpeningLayout groupsBefore markBase trapdoorBase indicesBase proofBase nat_address_injective)

/-- The cap occupancy array begins zero in the trusted ABI before any record. -/
theorem initial_mark_word (s : Submission) (layout : OpeningLayout s)
    (image : s.image .opening = openingImage) (trapdoor : BitVec (8 * s.sizes.trapdoor))
    (positions : Positions) (node : Nat) (bounded : node < 512) :
    (s.initialState .opening (trapdoor, positions)).getMem
      (BitVec.ofNat 64 (markBase + 8 * node)) = 0 := by
  erw [initial_input_word s .opening (trapdoor, positions) _ (by
    unfold markBase
    omega)]
  have zero (j : Nat) (hj : j < 8) :
      inputByte s .opening (trapdoor, positions) (markBase + 8 * node + j) = 0 := by
    have before : ¬trapdoorBase ≤ markBase + 8 * node + j := by
      norm_num [markBase, trapdoorBase, LENGTH, LOG_LENGTH]
      omega
    have beforeIndices : ¬indicesBase ≤ markBase + 8 * node + j := by
      unfold indicesBase
      omega
    have beforeData : ¬dataBase openingImage ≤ markBase + 8 * node + j := by
      change ¬ MEMORY_BYTES ≤ markBase+8*node+j
      norm_num [MEMORY_BYTES, markBase]
      omega
    simp only [inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer, positionsBuffer,
      layout.trapdoor, layout.indices, before, beforeIndices, false_and, decide_false,
      List.find?_nil, image, beforeData, ite_false]
  have total : (∑ j ∈ Finset.range 8,
      (inputByte s .opening (trapdoor, positions) (markBase + 8 * node + j)).toNat *
        2 ^ (8 * j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [zero j (Finset.mem_range.mp hj)]
    simp
  rw [total]
  rfl

theorem nonempty_count (positions : Positions) (nonempty : 0 < positions.card) :
    BitVec.ofNat 64 positions.card ≠ 0#64 := by
  have cardinal : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  intro empty
  have zero := nat_address_injective (left := positions.card) (right := 0)
    (by norm_num [LENGTH, LOG_LENGTH] at cardinal; omega) (by decide) empty
  omega

theorem end_pointer (c : Nat) (bounded : c ≤ LENGTH) :
    (BitVec.ofNat 64 c <<< 3) + BitVec.ofNat 64 indicesBase = BitVec.ofNat 64 (indicesBase+8*c) := by
  have small : indicesBase+8*LENGTH < 2^64 := by
    unfold indicesBase trapdoorBase QOpening.trapdoorBytes LENGTH LOG_LENGTH; norm_num
  have cfit : c < 2^64 := by unfold LENGTH LOG_LENGTH at bounded; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt cfit]
  have : c*2^3 = 8*c := by omega
  rw [this, Nat.mod_eq_of_lt (by omega : 8*c < 2^64), Nat.mod_eq_of_lt (by omega : indicesBase < 2^64),
    Nat.mod_eq_of_lt (by omega : 8*c+indicesBase < 2^64), Nat.mod_eq_of_lt (by omega : indicesBase+8*c < 2^64)]
  omega

theorem opening_first_boundary (s : Submission) (layout : OpeningLayout s)
    (trapdoor : BitVec (8 * s.sizes.trapdoor)) (positions : Positions)
    (nonempty : 0 < positions.card) :
    let initial := s.initialState .opening (trapdoor, positions)
    RecordBoundary s trapdoor positions (setupPrefix initial 25) 0 := by
  let initial := s.initialState .opening (trapdoor, positions)
  have start : initial.pc = 0x1000 := rfl
  have trapPointer : initial.getReg .x12 = BitVec.ofNat 64 trapdoorBase :=
    congrArg (BitVec.ofNat 64) layout.trapdoor
  have indexPointer : initial.getReg .x13 = BitVec.ofNat 64 indicesBase :=
    congrArg (BitVec.ofNat 64) layout.indices
  have proofPointer : initial.getReg .x15 = BitVec.ofNat 64 proofBase :=
    congrArg (BitVec.ofNat 64) layout.proof
  have countValue : initial.getReg .x16 = BitVec.ofNat 64 positions.card := rfl
  have ⟨proofStart, dest, ordinal, heap, count, size, nonce, groups, one, capHeap, marks, capLeaves, quads, quad2s, split, scale, memory⟩ :=
    setup_registers initial
  refine ⟨?_, heap.trans trapPointer, ?_, ?_, ?_, size, ?_, ?_, marks, one,
    capHeap.trans trapPointer, capLeaves, proofStart.trans proofPointer, ?_, ?_, ?_, ?_, scale⟩
  · rw [ite_eq_right (show (0 : Nat) ≠ positions.card by omega)]
    exact setup_pc initial start (countValue ▸ nonempty_count positions nonempty)
  · simpa using ordinal.trans indexPointer
  · rw [nonce, trapPointer, ← BitVec.ofNat_add]
    rfl
  · simpa [recordBase] using dest.trans proofPointer
  · intro address _ _
    exact congrFun memory (BitVec.ofNat 64 address)
  · rw [count, countValue, indexPointer]
    exact end_pointer _ (by simpa [Index] using Finset.card_le_univ positions)
  · rw [groups, trapPointer, ← BitVec.ofNat_add]
    rfl
  · rw [quads, trapPointer, ← BitVec.ofNat_add]
    rfl
  · rw [quad2s, trapPointer, ← BitVec.ofNat_add]
    first | rfl | decide
  · exact split

theorem initial_record_marks (s : Submission) (layout : OpeningLayout s)
    (image : s.image .opening = openingImage) (trapdoor : BitVec (8 * s.sizes.trapdoor))
    (positions : Positions) :
    RecordMarks positions (setupPrefix (s.initialState .opening (trapdoor, positions)) 25) 0 := by
  let initial := s.initialState .opening (trapdoor, positions)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,memory⟩ := setup_registers initial
  intro node bounded
  have content : (setupPrefix initial 25).getMem (BitVec.ofNat 64 (markDword node)) =
      initial.getMem (BitVec.ofNat 64 (markDword node)) := congrFun memory _
  rw [machine_marks_dword _ node (by omega), content]
  have zero := initial_mark_word s layout image trapdoor positions (node/8) (by omega)
  change initial.getMem (BitVec.ofNat 64 (markBase + 8 * (node / 8))) = 0 at zero
  unfold markDword
  rw [zero]
  have e : extractByte (0 : Word) (node % 8) = 0 := by
    unfold extractByte; simp
  rw [e]
  simp [groupsBefore]

end TwoPermutationPrototype.QuadOpening
