import CommitGolfCandidate.QuadOpeningLevel
import CommitGolfCandidate.Counting
import CommitGolfCandidate.Machine

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 TwoPermutationPrototype.Sampling
open QOpening (OpeningLayout trapdoorBase proofBase nonceBase indicesBase)
open TwoPermutationPrototype.RV64
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

def bankBase : Nat → Nat
 | 0 => 68719033120
 | 1 => 68719376736
 | 2 => 3125
 | _ => 0

def Tables (s : MachineState) : Prop :=
  ∀ w < 55452, memoryView s (8589879140 + w) = BitVec.ofNat 64 (Banks.cell w)

private theorem data_projection (code : List (BitVec 32)) (d : List Byte) :
    (Image.mk code d).data = d := rfl
attribute [local irreducible] Banks.data in
theorem bank_data : openingImage.data = Banks.data := by
  unfold openingImage
  apply data_projection

theorem table_start : dataBase openingImage = 68719033120 := by
  rw [dataBase, bank_data, Banks.data_length]; rfl

theorem Tables.of_mem {s t : MachineState} (ok : Tables s) (eq : t.mem = s.mem) : Tables t := by
  intro w hw
  change t.mem _ = _
  rw [eq]
  exact ok w hw

private theorem digits (value count : Nat) :
    (∑ i ∈ Finset.range count, (value / 2^(8*i) % 256) * 2^(8*i)) = value % 2^(8*count) := by
  induction count with
  | zero => simp only [Finset.sum_range_zero, Nat.mul_zero, Nat.pow_zero, Nat.mod_one]
  | succ count ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Nat.pow_add, Nat.mod_mul]
    simp only [Nat.reducePow, Nat.mul_comm]

private theorem table_byte (i : Nat) (hi : i < 443616) :
    openingImage.data[i]?.getD 0 = Banks.octet i := by
  rw [bank_data]
  rw [List.getElem?_eq_getElem (by rw [Banks.data_length]; exact hi)]
  simp only [Banks.data, List.getElem_ofFn, Option.getD_some]

theorem initial_tables (s : Submission) (layout : OpeningLayout s)
    (img : s.image .opening = openingImage)
    (td : BitVec (8 * s.sizes.trapdoor)) (p : Positions) :
    Tables (s.initialState .opening (td,p)) := by
  intro w hw
  let a := 8 * (8589879140 + w)
  have size : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  change (s.initialState .opening (td,p)).getMem (BitVec.ofNat 64 a) = _
  rw [initial_input_word s .opening (td,p) a (by dsimp [a]; omega)]
  have read (j : Nat) (hj : j < 8) :
      inputByte s .opening (td,p) (a+j) = BitVec.ofNat 8 (Banks.cell w / 2^(8*j)) := by
    have noT : ¬(trapdoorBase ≤ a+j ∧ a+j < trapdoorBase + (8 * QOpening.trapdoorBytes + 7) / 8) := by
      change ¬(_ ∧ a+j < 6375350304); dsimp [a]; omega
    have noI : ¬(indicesBase ≤ a+j ∧ a+j < indicesBase + 8 * (p.sort (· ≤ ·)).length) := by
      rw [Finset.length_sort]
      change ¬(_ ∧ a+j < 6375350304 + 8 * p.card); dsimp [a]; omega
    have lower : 68719033120 ≤ a + j := by dsimp [a]; omega
    simp only [inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer, positionsBuffer,
      layout.trapdoor, layout.trapdoorSize, layout.indices, noT, noI, decide_false,
      List.find?_nil, img, table_start, lower, ite_true]
    rw [table_byte _ (by dsimp [a]; omega), Banks.octet,
      show (a+j-68719033120) / 8 = w by dsimp [a]; omega,
      show (a+j-68719033120) % 8 = j by dsimp [a]; omega, Nat.shiftRight_eq_div_pow]
  calc
    _ = BitVec.ofNat 64 (∑ j ∈ Finset.range 8,
        (Banks.cell w / 2^(8*j) % 256) * 2^(8*j)) := by
      apply congrArg (BitVec.ofNat 64)
      exact Finset.sum_congr rfl fun j hj => by rw [read j (Finset.mem_range.mp hj), BitVec.toNat_ofNat]
    _ = _ := by
      rw [digits]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, show 8*8 = 64 by rfl, Nat.mod_mod]

def hiRow (x : Nat) := 8589879140 + 8*(x/3125)
def loRow (x : Nat) := 8589922092 + 4*(x%3125)

theorem Tables.high {s : MachineState} (ok : Tables s) (x k : Nat) (hx : x < LENGTH) (hk : k < 7) :
    memoryView s (hiRow x + k) = BitVec.ofNat 64 (Banks.upper (x/3125) k) := by
  change x < 16777216 at hx
  have sm : 8*(x/3125)+k < 42952 := by omega
  unfold hiRow
  rw [Nat.add_assoc, ok _ (by omega), Banks.cell, if_pos sm,
    show (8*(x/3125)+k)%8 = k by omega, if_pos hk, show (8*(x/3125)+k)/8 = x/3125 by omega]

theorem Tables.low {s : MachineState} (ok : Tables s) (x k : Nat) (hk : k < 4) :
    memoryView s (loRow x + k) = BitVec.ofNat 64 (Banks.lower (x%3125) k) := by
  have sm : 42952+4*(x%3125)+k < 55452 := by omega
  rw [show loRow x+k = 8589879140+(42952+4*(x%3125)+k) by unfold loRow; omega,
    ok _ sm, Banks.cell, if_neg (by omega),
    show (42952+4*(x%3125)+k-42952)%4 = k by omega,
    show (42952+4*(x%3125)+k-42952)/4 = x%3125 by omega]

theorem bank_identity (x k : Nat) (hk : k < 7) :
    Banks.upper (x/3125) k + (if k < 4 then Banks.lower (x%3125) k else 0) =
      trapdoorBase+pentaGroupBase k+40+368*(x/5^(k+1)) := by
  have b : Banks.base k = trapdoorBase+pentaGroupBase k+40 := by interval_cases k <;> rfl
  unfold Banks.upper Banks.lower
  rw [b]
  interval_cases k <;> norm_num <;> omega
end TwoPermutationPrototype.QuadOpening
