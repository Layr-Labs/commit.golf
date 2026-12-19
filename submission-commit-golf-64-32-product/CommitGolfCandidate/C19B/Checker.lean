import CommitGolfCandidate.C19B.Loops
import CommitGolfCandidate.C18.Machines

/-! Transfer the quantitative machine theorem to the recorded checker including
ABI initialization, out-of-capacity inputs, and exact oracle accounting (100 * K). -/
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

theorem low_memory (x : CheckInput) (a : Word) (ha : a.toNat < 1536) :
    (Artifact.submission.initialState .check x).mem a = 0 := by
  change BitVec.ofNat 64 (∑ j ∈ Finset.range 8, (startByte x (a.toNat+j)).toNat * 2^(8*j)) = 0
  rw [Finset.sum_eq_zero]
  · rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [low_byte x _ (by omega)]
  simp

theorem clean (x : CheckInput) : wcnt (Artifact.submission.initialState .check x) 511 = 0 := by
  unfold wcnt cnt flags flagsA
  have h1 : (Finset.Icc 1 (min 511 255)).filter
      (fun j => mb (Artifact.submission.initialState .check x) (1024 + j) ≠ 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi
    rw [Finset.mem_Icc] at hi
    simp only [mb,MachineState.getByte,MachineState.getMem,
      low_memory x (alignToDword (BitVec.ofNat 64 (1024+i))) (by rw [align_toNat,BitVec.toNat_ofNat,two_pow_64]; omega),not_not]
    simp [extractByte]
  have h2 : (Finset.Icc 256 511).filter
      (fun j => mb (Artifact.submission.initialState .check x) (1024 + j) ≠ 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi
    rw [Finset.mem_Icc] at hi
    simp only [mb,MachineState.getByte,MachineState.getMem,
      low_memory x (alignToDword (BitVec.ofNat 64 (1024+i))) (by rw [align_toNat,BitVec.toNat_ofNat,two_pow_64]; omega),not_not]
    simp [extractByte]
  rw [h1, h2]
  simp

theorem pos_byte_zero (x : CheckInput) (a : Nat)
    (h1 : 17179869184 ≤ a) (h2 : a < 17314086912) (h3 : 3 ≤ a % 8) :
    startByte x a = 0 := by
  have h₁ : decide ((fixedBuffer Artifact.submission.layout.commitment x.commitment).address ≤ a ∧
      a < (fixedBuffer Artifact.submission.layout.commitment x.commitment).address +
          (fixedBuffer Artifact.submission.layout.commitment x.commitment).length) = false := by
    rw [decide_eq_false_iff_not]
    change ¬ (4294971392 ≤ a ∧ a < 4294971392 + 32)
    omega
  have h₃ : decide ((valuesBuffer Artifact.submission.layout.values x.positions x.values).address ≤ a ∧
      a < (valuesBuffer Artifact.submission.layout.values x.positions x.values).address +
          (valuesBuffer Artifact.submission.layout.values x.positions x.values).length) = false := by
    rw [decide_eq_false_iff_not]
    intro ⟨hlo, _⟩
    change 17314086912 ≤ a at hlo
    omega
  have h₄ : decide (Artifact.submission.layout.proof ≤ a ∧
      a < Artifact.submission.layout.proof + x.proof.length) = false := by
    rw [decide_eq_false_iff_not]
    intro ⟨hlo, _⟩
    change 34359738368 ≤ a at hlo
    omega
  have h₅ : ¬ dataBase image ≤ a := by
    have g : dataBase image = 68719476736 := by
      simp only [dataBase,image,Artifact.submission,ArtifactEncoding.length_decode]; rfl
    rw [g]; omega
  unfold startByte Submission.inputBuffers
  simp only [List.find?, h₁, h₃, h₄, Bool.false_eq_true, ↓reduceIte]
  by_cases h₂ : decide ((positionsBuffer Artifact.submission.layout.indices x.positions).address ≤ a ∧
      a < (positionsBuffer Artifact.submission.layout.indices x.positions).address +
          (positionsBuffer Artifact.submission.layout.indices x.positions).length) = true
  · simp only [h₂, ↓reduceIte]
    change (match (x.positions.sort (· ≤ ·))[(a - 17179869184) / 8]? with
      | none => (0 : CommitGolf.Byte)
      | some i => BitVec.ofNat 8 (i.val / 2 ^ (8 * ((a - 17179869184) % 8)))) = 0
    have hjmod : (a - 17179869184) % 8 = a % 8 := by omega
    cases hget : (x.positions.sort (· ≤ ·))[(a - 17179869184) / 8]? with
    | none => rfl
    | some i =>
      have hi : i.val < 16777216 := i.isLt
      have hpow : 16777216 ≤ 2 ^ (8 * ((a - 17179869184) % 8)) := by
        rw [hjmod]
        calc 16777216 = 2 ^ 24 := by decide
          _ ≤ 2 ^ (8 * (a % 8)) := Nat.pow_le_pow_right (by decide) (by omega)
      have hdiv : i.val / 2 ^ (8 * ((a - 17179869184) % 8)) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
  · simp only [h₂, ↓reduceIte, if_neg h₅]

theorem pos_ok (x : CheckInput) : PosOK (Artifact.submission.initialState .check x) := by
  intro a h1 h2 h3
  have eqm : (Artifact.submission.initialState .check x).getMem a =
      BitVec.ofNat 64 (∑ j ∈ Finset.range 8, (startByte x (a.toNat+j)).toNat * 2^(8*j)) := rfl
  rw [eqm, BitVec.toNat_ofNat, two_pow_64]
  have hsum : ∑ j ∈ Finset.range 8, (startByte x (a.toNat+j)).toNat * 2^(8*j) =
      ∑ j ∈ Finset.range 3, (startByte x (a.toNat+j)).toNat * 2^(8*j) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by decide : 3 ≤ 8))
    intro j hj hnot
    rw [Finset.mem_range] at hj hnot
    have hz := pos_byte_zero x (a.toNat + j) (by omega) (by omega) (by omega)
    simp [hz]
  rw [hsum]
  have hlt : ∑ j ∈ Finset.range 3, (startByte x (a.toNat+j)).toNat * 2^(8*j) < 16777216 := by
    have b0 : (startByte x (a.toNat+0)).toNat ≤ 255 := Nat.le_of_lt_succ (BitVec.isLt _)
    have b1 : (startByte x (a.toNat+1)).toNat ≤ 255 := Nat.le_of_lt_succ (BitVec.isLt _)
    have b2 : (startByte x (a.toNat+2)).toNat ≤ 255 := Nat.le_of_lt_succ (BitVec.isLt _)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hlt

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
    xr lim rfl rfl (clean x) (pos_ok x) _ (by change _ < 1099511627776; omega)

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
  (observed o x).2

end C19B
