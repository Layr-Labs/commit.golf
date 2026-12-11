import CommitGolfCandidate.GradedReference.C6Front
import CommitGolfCandidate.GradedReference.C6Region
import CommitGolfCandidate.GradedReference.C5Machine

/-! # C6: `StructuralCheckBudget` for the concrete C4 submission

The invariant is the front invariant (words 0–4878, `C6Front`) or a table invariant (words
4879–5829, `C6Region`). The potential is `90K + min(255, 8K)` in the front, where `K` is the number of
opened positions, and the table potential `pot` of the current entry in the table region.

* An ordinary front step stays in the front, or enters the table at word 4879 with
  `pot = 90K + Cap ≤ 90K + min(255, 8K)` (`F_step`, `handoff`).
* The front makes no public call: its only `ECALL` (word 12, the empty opening) has `t0 = 1`
  (`F_noCall`).
* An ordinary table step does not raise `pot` (`A_step`); a public call from the table lowers it
  by at least one, at the call itself, for every reply (`A_call`).

The official reduction `C5.structural_budget_of_potential` turns this into `StructuralCheckBudget`
for every oracle and every check input, malformed and oversized proofs included, since the start
potential `90K + min(255, 8K) ≤ 98K ≤ 100K`. -/

namespace GradedParent.C6
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

set_option autoImplicit false
set_option maxRecDepth 65536

/-- The table-region invariant. -/
def TabAt (K : Nat) (st : MachineState) : Prop :=
  ∃ k e, Data.tab[k]? = some e ∧ st.pc.toNat = 4096 + 4 * (base + k) ∧ AInv K e st

/-- **The check-image invariant.** -/
def Inv (K : Nat) (st : MachineState) : Prop := FInv K st ∨ TabAt K st

/-- **The call potential.** -/
def Pot (K : Nat) (st : MachineState) : Nat :=
  if st.pc.toNat < 4096 + 4 * base then 90 * K + min 255 (8 * K)
  else match Data.tab[(st.pc.toNat - 4096) / 4 - base]? with
    | some e => pot K e.region e.w st
    | none => 0

theorem FInv_pc {K : Nat} {st : MachineState} (h : FInv K st) : st.pc.toNat < 4096 + 4 * base := by
  rw [show base = 4879 from rfl]
  rcases h with ⟨w, hw, hpc, -⟩ | ⟨w, i, -, h2, hpc, -⟩ | ⟨n, j, h1, h2, hj, hpc, -⟩ | ⟨j, hj, hpc, -⟩ |
      ⟨b, j, hb, hj, hpc, -⟩
  · omega
  · omega
  · omega
  · omega
  · have := fs_word_lt hb hj
    omega

theorem Pot_front {K : Nat} {st : MachineState} (h : FInv K st) : Pot K st = 90 * K + min 255 (8 * K) := by
  unfold Pot
  rw [ite_eq_left (FInv_pc h)]

theorem Pot_tab {K k : Nat} {e : Entry} {st : MachineState} (he : Data.tab[k]? = some e)
    (hpc : st.pc.toNat = 4096 + 4 * (base + k)) : Pot K st = pot K e.region e.w st := by
  unfold Pot
  rw [ite_eq_right (by omega), show (st.pc.toNat - 4096) / 4 - base = k by omega, he]

theorem tab_word {k : Nat} {e : Entry} (he : Data.tab[k]? = some e) : base + k < 5830 := by
  have := tab_lt he
  rw [show base = 4879 from rfl]
  omega

/-- **The concrete call potential** of the exact frozen check image, for `K` opened positions. -/
theorem potential (K : Nat) (hK : K ≤ 16777216) :
    C5.CallPotential (GradedReferenceImage.submission.image .check) (Inv K) (Pot K) where
  ordinary st instr nxt hI hf hstep := by
    rcases hI with hF | ⟨k, e, he, hpc, hA⟩
    · rcases F_step K hF hf hstep with hF' | ⟨k', e', he', hpc', hA', hp⟩
      · exact ⟨Or.inl hF', by rw [Pot_front hF', Pot_front hF]⟩
      · exact ⟨Or.inr ⟨k', e', he', hpc', hA'⟩, by rw [Pot_tab he' hpc', Pot_front hF]; exact hp⟩
    · rw [fetch_check st (base + k) (tab_word he) hpc] at hf
      rw [← Option.some.inj hf] at hstep
      obtain ⟨k', e', he', hpc', hA', hp⟩ := A_step K hK he hpc hA hstep
      exact ⟨Or.inr ⟨k', e', he', hpc', hA'⟩, by rw [Pot_tab he' hpc', Pot_tab he hpc]; exact hp⟩
  call st input answer hI hf hx5 _ := by
    rcases hI with hF | ⟨k, e, he, hpc, hA⟩
    · exact (F_noCall K hF hf hx5).elim
    · rw [fetch_check st (base + k) (tab_word he) hpc] at hf
      have hi : prog.getD (base + k) .ECALL = .ECALL := Instruction.base.inj (Option.some.inj hf)
      obtain ⟨k', e', he', hpc', hA', hp⟩ := A_call K he hpc hA hi hx5 input answer
      exact ⟨Or.inr ⟨k', e', he', hpc', hA'⟩, by rw [Pot_tab he' hpc', Pot_tab he hpc]; exact hp⟩

/-- The official initial check state satisfies the front invariant at word 0. -/
theorem initial_front (input : CheckInput) :
    FInv input.positions.card (GradedReferenceImage.submission.initialState .check input) := by
  have kb := C2.Rows.positions_card_le input
  refine Or.inl ⟨0, by norm_num, by rw [init_pc]; rfl, ?_⟩
  exact {
    g2 := init_G2 input
    zm := fun m hm => init_mb input (by omega)
    kb := kb
    r13 := by show (_ : Word).toNat = _; rw [init_x13]; rfl
    r16 := by
      show (_ : Word).toNat = _
      rw [init_x16, BitVec.toNat_ofNat, two_pow_64]
      omega
    r9 := nope (by decide)
    r18 := nope (by decide)
    r20a := nope (by decide)
    r20 := nope (by decide)
    k0 := nope (by decide)
    r5 := nope (by decide) }

theorem initial (input : CheckInput) : Inv input.positions.card (GradedReferenceImage.submission.initialState .check input) :=
  Or.inl (initial_front input)

theorem start_potential (input : CheckInput) :
    Pot input.positions.card (GradedReferenceImage.submission.initialState .check input) =
      90 * input.positions.card + min 255 (8 * input.positions.card) :=
  Pot_front (initial_front input)

/-- **Sharp call bound**: every supported coin-free check execution of the frozen image, for every
fuel, every reply sequence and every input, makes at most `90K + min(255, 8K)` public calls. -/
theorem check_calls_le (input : CheckInput) (steps : Nat) (result : Execution)
    (h : result ∈ support (execute (GradedReferenceImage.submission.image .check) steps
      (GradedReferenceImage.submission.initialState .check input) false)) :
    result.oracleCalls ≤ 90 * input.positions.card + min 255 (8 * input.positions.card) := by
  rw [← start_potential input]
  exact C5.execute_calls_le_potential (potential _ (C2.Rows.positions_card_le input)) steps _ (initial input) result h

/-- `90K + min(255, 8K) ≤ 98K ≤ 100K`. -/
theorem budget_chain (K : Nat) : 90 * K + min 255 (8 * K) ≤ 98 * K ∧ 98 * K ≤ 100 * K := by
  constructor <;> omega

/-- **O12-X1: the structural check budget of the concrete C4 submission**, for every oracle and every
check input. -/
theorem structuralCheckBudget : C2.Rows.StructuralCheckBudget GradedReferenceImage.submission :=
  C5.structural_budget_of_potential GradedReferenceImage.submission (fun input => Inv input.positions.card)
    (fun input => Pot input.positions.card) (fun input => potential _ (C2.Rows.positions_card_le input))
    initial (fun input => by rw [start_potential input]; omega)

end GradedParent.C6
