import CommitGolfCandidate.C20E.Prefix

/-! Checker input correspondence for arbitrary claimed values. -/
namespace C20F
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C C20E GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (proofBase)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- Totalization only supplies the argument of E's reusable Incoming predicate.
No commitment, proof or unqueried value is inferred from this function. -/
def claimed (x : CheckInput) : Message :=
  fun i => if h : i ∈ x.positions then x.values ⟨i,h⟩ else 0

@[simp] theorem claimed_at (x : CheckInput) (i : {i // i ∈ x.positions}) :
    claimed x i.val = x.values i := by
  simp [claimed,i.property]

abbrev Pending (x : CheckInput) (s : MachineState) (j : Nat)
    (xs : List {i // i ∈ x.positions}) := Incoming (claimed x) s j xs

/-- Recover the exact sorted indices and all 32 words per supplied entry. -/
theorem pending_init (x : CheckInput) {s : MachineState}
    (h : C19B.Op.high (checkStart x) s) :
    Pending x s 0 (ordered x.positions) := by
  have lim := card_bound x.positions
  have len : (ordered x.positions).length = x.positions.card := by simp [ordered]
  constructor
  · intro k hk
    rw [Nat.zero_add]
    exact ix_high h k (by omega)
  · intro k hk u hu
    rw [Nat.zero_add,claimed_at,upper_words h _ (by unfold valptr;omega) (by unfold valptr;omega)]
    exact val_word x k (i := (ordered x.positions)[k]) (List.getElem?_eq_getElem hk) u hu

theorem pending_head {x : CheckInput} {s : MachineState} {j : Nat}
    {i : {i // i ∈ x.positions}} {xs : List {i // i ∈ x.positions}}
    (h : Pending x s j (i::xs)) :
    s.getMem (bv (ix j)) = bv i.val.val ∧
    ∀ k < 32, (s.getMem (bv (valptr j + 8*k))).toNat =
      (x.values i).toNat / 2^(64*k) % 2^64 := by
  refine ⟨h.index 0 (by simp),?_⟩
  intro k hk
  rw [← claimed_at x i]
  exact h.value 0 (by simp) k hk

/-- Recover proof bytes, including the zero extension used in the last word. -/
theorem proof_at {x : CheckInput} {s : MachineState}
    (h : C19B.Op.high (checkStart x) s) (j : Nat) (hj : proofBase+j < 68719476736) :
    s.getByte (bv (proofBase+j)) = x.proof[j]?.getD 0 := by
  refine Eq.trans (byte_move (by omega) (upper_words h _ ?_ ?_)) (proof_byte x j hj)
  all_goals unfold proofBase at *; omega

theorem root_at {x : CheckInput} {s : MachineState}
    (h : C19B.Op.high (checkStart x) s) : nw s 4294971392 4 = x.commitment.toNat :=
  (nw_congr (s := checkStart x) (fun k hk => upper_words h _ (by omega) (by omega))).trans
    (commitment_word x)

end C20F
