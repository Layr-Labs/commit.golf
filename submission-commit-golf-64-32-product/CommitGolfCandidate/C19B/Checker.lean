import CommitGolfCandidate.C19B.Loops
import CommitGolfCandidate.C18.Machines

/-! Transfer the quantitative machine theorem to the recorded checker including
ABI initialization, out-of-capacity inputs, and exact oracle accounting. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000


open GradedParent GradedParent.C18Machine GradedTwoPermutation.Checker

def startByte (x : CheckInput) (a : Nat) : CommitGolf.Byte :=
  match (Artifact.submission.inputBuffers .check x).find?
      (fun b => decide (b.address ≤ a ∧ a < b.address + b.length)) with
  | some b => b.byteAt (a - b.address)
  | none => if dataBase image ≤ a then image.data[a - dataBase image]?.getD 0 else 0

theorem low_byte (x : CheckInput) (a : Nat) (ha : a < 4096) : startByte x a = 0 := by
  have h₁ : ¬ Artifact.submission.layout.commitment ≤ a := by change ¬4294971392 ≤ a; omega
  have h₂ : ¬ Artifact.submission.layout.indices ≤ a := by change ¬17179869184 ≤ a; omega
  have h₃ : ¬ Artifact.submission.layout.values ≤ a := by change ¬17314086912 ≤ a; omega
  have h₄ : ¬ Artifact.submission.layout.proof ≤ a := by change ¬34359738368 ≤ a; omega
  have h₅ : ¬ dataBase image ≤ a := by
    have g : dataBase image = 68719476736 := by
      simp only [dataBase,image,Artifact.submission,ArtifactEncoding.length_decode]; rfl
    rw [g]; omega
  simp [startByte,Submission.inputBuffers,List.find?,fixedBuffer,valuesBuffer,positionsBuffer,
    h₁,h₂,h₃,h₄,h₅]

theorem low_memory (x : CheckInput) (a : Word) (ha : a.toNat < 1280) :
    (Artifact.submission.initialState .check x).mem a = 0 := by
  change BitVec.ofNat 64 (∑ j ∈ Finset.range 8, (startByte x (a.toNat+j)).toNat * 2^(8*j)) = 0
  rw [Finset.sum_eq_zero]
  · rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [low_byte x _ (by omega)]
  simp

theorem clean (x : CheckInput) : cnt (Artifact.submission.initialState .check x) 255 = 0 := by
  unfold cnt flags
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  simp only [mb,MachineState.getByte,MachineState.getMem,
    low_memory x (alignToDword (BitVec.ofNat 64 (1024+i))) (by rw [align_toNat,BitVec.toNat_ofNat,two_pow_64]; omega),not_not]
  simp [extractByte]

theorem bound (x : CheckInput) :
    ∀ r ∈ support (execute image (Artifact.submission.steps .check)
      (Artifact.submission.initialState .check x) false),
      r.exit ≠ .unfinished ∧ r.oracleCalls ≤ 100*x.positions.card := by
  have lim : x.positions.card ≤ 16777216 := by
    change x.positions.card ≤ LENGTH
    simpa [Index] using Finset.card_le_univ x.positions
  have xr : regs (Artifact.submission.initialState .check x) .x16 = x.positions.card := by
    change (BitVec.ofNat 64 x.positions.card).toNat = _
    rw [BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  exact checker_entry (s := Artifact.submission.initialState .check x) (show At 0 _ from rfl)
    xr lim rfl (clean x) _ (by change _ < 1099511627776; omega)

theorem observed (o : Oracle) (x : CheckInput) :
    (checkObservation Artifact.submission o x).1.1.exit ≠ .unfinished ∧
    (checkObservation Artifact.submission o x).2 ≤ 100*x.positions.card := by
  let s := Artifact.submission
  suffices g : (checkEvaluation o (s.run .check x)).1.exit ≠ .unfinished ∧
      (checkEvaluation o (s.run .check x)).2 ≤ 100*x.positions.card by
    have e := check_record_erase o (s.run .check x)
    dsimp only at e
    rw [← e] at g
    exact g
  unfold Submission.run
  dsimp only
  split
  · have off : (Program.check != Program.check) = false := by decide
    rw [off]
    let z := execute (s.image .check) (s.steps .check) (s.initialState .check x) false
    have hz : checkEvaluation o z ∈ support (o.run z) := by
      unfold z
      rw [execute_check_evaluation]
      simp
    have calls := execute_counted_with_coins o _ _ _ false _ hz
    exact ⟨(bound x _ (check_evaluation_support o z)).1,
      calls ▸ (bound x _ (check_evaluation_support o z)).2⟩
  · rw [check_evaluation_pure]; simp

theorem termination : CheckTerminates Artifact.submission := fun o x => (observed o x).1

theorem checkCalls (o : Oracle) (x : CheckInput) :
    (checkObservation Artifact.submission o x).2 ≤ 100*x.positions.card :=
  (observed o x).2.trans (Nat.mul_le_mul_right _ (by decide))

end C19B
