import CommitGolfCandidate.C20F.ABI
import CommitGolfCandidate.C20C.Interface

/-! Convert the sorted ABI data to the two directions used by PreRecord. -/
namespace C20F
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C C20E GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (proofBase)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- The position at a particular ordinal and the exact entry claimed there. -/
theorem record_at {x : CheckInput} {s : MachineState}
    (h : Pending x s 0 (ordered x.positions))
    (j : Nat) (hj : j < (ordered x.positions).length) :
    let i := (ordered x.positions)[j]
    s.getMem (bv (ixAddr j)) = bv i.val.val ∧
    ∀ m, m < 32 → (s.getMem (bv (valAddr j + 8*m))).toNat = chunk (x.values i).toNat m := by
  have a := h.index j hj
  have b := h.value j hj
  rw [Nat.zero_add] at a
  simp only [Nat.zero_add,claimed_at] at b
  exact ⟨a,b⟩

theorem records_present {x : CheckInput} {s : MachineState}
    (h : Pending x s 0 (ordered x.positions)) (j : Nat) (hj : j < x.positions.card) :
    ∃ (i : Index) (e : CommitGolf.Entry), s.getMem (bv (ixAddr j)) = bv i.val ∧
      ∀ m, m < 32 → (s.getMem (bv (valAddr j + 8*m))).toNat = chunk e.toNat m := by
  have hj' : j < (ordered x.positions).length := by simpa [ordered] using hj
  let i := (ordered x.positions)[j]
  exact ⟨i.val,x.values i,record_at h j hj'⟩

theorem records_cover {x : CheckInput} {s : MachineState}
    (h : Pending x s 0 (ordered x.positions)) (i : {i // i ∈ x.positions}) :
    ∃ j, j < x.positions.card ∧ s.getMem (bv (ixAddr j)) = bv i.val.val ∧
      ∀ m, m < 32 → (s.getMem (bv (valAddr j + 8*m))).toNat = chunk (x.values i).toNat m := by
  have mem : i ∈ ordered x.positions := by simp [ordered]
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
  refine ⟨j,by simpa [ordered] using hj,?_⟩
  rw [← eq]
  exact record_at h j hj

/-- Between the end of the mark area and the first ABI buffer, input memory
is zero. The cap slots are entirely inside this gap. -/
private theorem unfilled (x : CheckInput) (a : Nat) (ha : a < 49152) :
    inputByte C20C.candidate .check x a = 0 := by
  have h₁ : ¬ C20C.candidate.layout.commitment ≤ a := by change ¬4294971392 ≤ a; omega
  have h₂ : ¬ C20C.candidate.layout.indices ≤ a := by change ¬17179869184 ≤ a; omega
  have h₃ : ¬ C20C.candidate.layout.values ≤ a := by change ¬17314086912 ≤ a; omega
  have h₄ : ¬ C20C.candidate.layout.proof ≤ a := by change ¬34359738368 ≤ a; omega
  have h₅ : ¬ dataBase (C20C.candidate.image .check) ≤ a := by
    have g : dataBase (C20C.candidate.image .check) = 68719476736 := by
      simp only [dataBase,C20C.candidate,Artifact.submission,ArtifactEncoding.length_decode]; rfl
    rw [g]; omega
  simp [inputByte,Submission.inputBuffers,List.find?,fixedBuffer,valuesBuffer,positionsBuffer,
    h₁,h₂,h₃,h₄,h₅]

theorem slots_zero {x : CheckInput} {s : MachineState}
    (h : C19B.Op.high (checkStart x) s) (n : Nat) (hn : n < 1024) :
    nw s (16384+32*n) 4 = 0 := by
  have blank (a : Nat) (lo : 16384 ≤ a) (hi : a+8 ≤ 49152) : s.getMem (bv a) = 0 := by
    rw [upper_words h _ lo (by omega),checkStart,bv,initial_input_word C20C.candidate .check x _ (by omega)]
    rw [Finset.sum_eq_zero]
    · rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [unfilled x _ (by omega)]
    simp
  rw [nw_four,blank _ (by omega) (by omega),blank _ (by omega) (by omega),
      blank _ (by omega) (by omega),blank _ (by omega) (by omega)]
  simp

end C20F
