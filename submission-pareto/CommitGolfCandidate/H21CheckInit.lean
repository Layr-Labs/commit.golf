import CommitGolfCandidate.Layout2Initial
import CommitGolfCandidate.Layout2TableBytes
import CommitGolfCandidate.Layout2TableData
import CommitGolfCandidate.TwoPermutationCollectInput
import CommitGolfCandidate.Layout2Invariant
import CommitGolfCandidate.H21Squeeze

/-! # H21: initial checker bytes split at the proof buffer

A checker input's initial byte at `q` is its proof byte when `q` lies in the proof buffer, and otherwise the byte of
the same input with the empty proof. -/
namespace CommitGolfCandidate.H21
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open CommitGolfCandidate.Layout2
set_option maxHeartbeats 1600000

theorem find_last' {α : Type} (P : α → Bool) (x1 x2 x3 y y' : α) (py : P y = false) (py' : P y' = false) :
    [x1, x2, x3, y].find? P = [x1, x2, x3, y'].find? P := by
  simp only [List.find?_cons, py, py', List.find?_nil]

theorem find_first3' {α : Type} (P : α → Bool) (x1 x2 x3 y : α) (p1 : P x1 = false) (p2 : P x2 = false)
    (p3 : P x3 = false) : [x1, x2, x3, y].find? P = if P y then some y else none := by
  simp only [List.find?_cons, p1, p2, p3, List.find?_nil]
  cases P y <;> rfl

def blank (i : CheckInput) : CheckInput := { i with proof := [] }

theorem initial_split (i : CheckInput) (q : Nat) (fit : q < 2^64) :
    byte (Layout2.candidate.initialState .check i) q =
      if proofBase ≤ q ∧ q < proofBase+i.proof.length then i.proof[q-proofBase]?.getD 0
      else byte (Layout2.candidate.initialState .check (blank i)) q := by
  have card : (i.positions.sort (· ≤ ·)).length=i.positions.card := Finset.length_sort _
  have vcard : (i.positions.attach.sort (fun a b => a.val ≤ b.val)).length=i.positions.card := by
    rw [Finset.length_sort, Finset.card_attach]
  have bound := TwoPermutationPrototype.Checker.checker_positions_bound i
  unfold byte
  rw [initial_input_byte Layout2.candidate .check i q fit, initial_input_byte Layout2.candidate .check (blank i) q fit]
  let P := fun (b : InputBuffer) => decide (b.address ≤ q ∧ q < b.address + b.length)
  have shape (x : CheckInput) : Layout2.candidate.inputBuffers .check x = [fixedBuffer Layout2.candidate.layout.commitment x.commitment,
      positionsBuffer Layout2.candidate.layout.indices x.positions, valuesBuffer Layout2.candidate.layout.values x.positions x.values,
      ⟨Layout2.candidate.layout.proof, x.proof.length, fun j => x.proof[j]?.getD 0⟩] := rfl
  unfold inputByte
  rw [shape, shape]
  have lay : Layout2.candidate.layout.proof = proofBase := rfl
  by_cases inside : proofBase ≤ q ∧ q < proofBase+i.proof.length
  · rw [if_pos inside]
    have f1 : P (fixedBuffer Layout2.candidate.layout.commitment i.commitment) = false := by
      simp [P, fixedBuffer, DIGEST_BITS, DIGEST_BYTES, show Layout2.candidate.layout.commitment = 4294971392 from rfl]; unfold proofBase at *; omega
    have f2 : P (positionsBuffer Layout2.candidate.layout.indices i.positions) = false := by
      simp [P, positionsBuffer, card, show Layout2.candidate.layout.indices = 9395245088 from rfl]; unfold proofBase at *; omega
    have f3 : P (valuesBuffer Layout2.candidate.layout.values i.positions i.values) = false := by
      simp [P, valuesBuffer, vcard, LEAF_SIZE, show Layout2.candidate.layout.values = 9529462880 from rfl]; unfold proofBase at *; omega
    rw [find_first3' P _ _ _ _ f1 f2 f3]
    simp only [P, lay, inside, decide_true, ite_true, InputBuffer.byteAt, and_self]
  · rw [if_neg inside]
    rw [find_last' P _ _ _ _ ⟨Layout2.candidate.layout.proof, (blank i).proof.length, fun j => (blank i).proof[j]?.getD 0⟩
      (by simp only [P, lay]; simpa using inside) (by simp [P, blank])]
    rfl

theorem blank_beyond (i : CheckInput) (q : Nat) (lo : proofBase ≤ q) (hi : q < tableBase) :
    byte (Layout2.candidate.initialState .check (blank i)) q = 0 := by
  have fit : q < 2^64 := by unfold tableBase at hi; omega
  have bound := TwoPermutationPrototype.Checker.checker_positions_bound i
  have card : (i.positions.sort (· ≤ ·)).length=i.positions.card := Finset.length_sort _
  have vcard : (i.positions.attach.sort (fun a b => a.val ≤ b.val)).length=i.positions.card := by
    rw [Finset.length_sort, Finset.card_attach]
  unfold byte
  rw [initial_input_byte Layout2.candidate .check (blank i) q fit]
  let P := fun (b : InputBuffer) => decide (b.address ≤ q ∧ q < b.address + b.length)
  have shape : Layout2.candidate.inputBuffers .check (blank i) = [fixedBuffer Layout2.candidate.layout.commitment i.commitment,
      positionsBuffer Layout2.candidate.layout.indices i.positions, valuesBuffer Layout2.candidate.layout.values i.positions i.values,
      ⟨Layout2.candidate.layout.proof, 0, fun j => ([] : Proof)[j]?.getD 0⟩] := rfl
  unfold inputByte
  rw [shape]
  have f1 : P (fixedBuffer Layout2.candidate.layout.commitment i.commitment) = false := by
    simp [P, fixedBuffer, DIGEST_BITS, DIGEST_BYTES, show Layout2.candidate.layout.commitment = 4294971392 from rfl]; unfold proofBase at *; omega
  have f2 : P (positionsBuffer Layout2.candidate.layout.indices i.positions) = false := by
    simp [P, positionsBuffer, card, show Layout2.candidate.layout.indices = 9395245088 from rfl]; unfold proofBase at *; omega
  have f3 : P (valuesBuffer Layout2.candidate.layout.values i.positions i.values) = false := by
    simp [P, valuesBuffer, vcard, LEAF_SIZE, show Layout2.candidate.layout.values = 9529462880 from rfl]; unfold proofBase at *; omega
  rw [find_first3' P _ _ _ _ f1 f2 f3]
  have nf : P ⟨Layout2.candidate.layout.proof, 0, fun j => ([] : Proof)[j]?.getD 0⟩ = false := by simp [P]
  rw [nf]
  simp only [Bool.false_eq_true, ite_false]
  rw [data_base]
  simp [Nat.not_le_of_lt hi]

end CommitGolfCandidate.H21
