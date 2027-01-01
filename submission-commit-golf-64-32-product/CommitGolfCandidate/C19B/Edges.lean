import CommitGolfCandidate.C19B.Runs

/-! The remaining control, counter and load steps (preserving `wcnt`). -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000


theorem branch {s : MachineState} {p q T C : Nat} {a b : Reg} {off : BitVec 13}
    (nz : Bool) (hp : At p s) (small : p < 15367)
    (hi : instr p = some (if nz then .BNE a b off else .BEQ a b off))
    (dest : tgt p (signExtend13 off).toNat = some q)
    (take : (if nz then regs s a ≠ regs s b else regs s a = regs s b) →
      ∀ n : MachineState, At q n → (∀ r, regs n r = regs s r) →
        (∀ j, wcnt n j = wcnt s j) → (PosOK s → PosOK n) → Safe n T C)
    (fall : (if nz then regs s a = regs s b else regs s a ≠ regs s b) →
      ∀ n : MachineState, At (p+1) n → (∀ r, regs n r = regs s r) →
        (∀ j, wcnt n j = wcnt s j) → (PosOK s → PosOK n) → Safe n T C) : Safe s (T+1) C := by
  have tk := pc_branch hp (signExtend13 off) rfl dest
  have fl := pc_next hp (by omega)
  have eq : regs s a = regs s b ↔ s.getReg a = s.getReg b :=
    ⟨BitVec.eq_of_toNat_eq,congrArg BitVec.toNat⟩
  cases nz <;> simp only [Bool.false_eq_true, ↓reduceIte,ne_eq,eq] at hi take fall
  · apply ordinary hp hi rfl rfl
    intro _
    simp only [execInstrBr, beq_iff_eq]
    split
    · exact take ‹_› _ tk (fun _ => rfl) (fun _ => rfl) id
    · exact fall ‹_› _ fl (fun _ => rfl) (fun _ => rfl) id
  · apply ordinary hp hi rfl rfl
    intro _
    simp only [execInstrBr, bne_iff_ne]
    split
    · exact take ‹_› _ tk (fun _ => rfl) (fun _ => rfl) id
    · exact fall (by by_contra h; contradiction) _ fl (fun _ => rfl) (fun _ => rfl) id

theorem jump {s : MachineState} {p q T C : Nat} {off : BitVec 21}
    (hp : At p s) (hi : instr p = some (.JAL .x0 off))
    (dest : tgt p (signExtend21 off).toNat = some q)
    (tail : ∀ n : MachineState, At q n → (∀ r, regs n r = regs s r) →
        (∀ j, wcnt n j = wcnt s j) → Safe n T C) : Safe s (T+1) C := by
  apply ordinary hp hi rfl rfl
  intro _
  exact tail _ (pc_branch hp (signExtend21 off) rfl dest) (fun _ => rfl) (fun _ => rfl)

theorem bgeu {s : MachineState} {p q T C : Nat} {a b : Reg} {off : BitVec 13}
    (hp : At p s) (small : p < 15367)
    (hi : instr p = some (.BGEU a b off))
    (dest : tgt p (signExtend13 off).toNat = some q)
    (take : regs s b ≤ regs s a →
      ∀ n : MachineState, At q n → (∀ r, regs n r = regs s r) →
        (∀ j, wcnt n j = wcnt s j) → Safe n T C)
    (fall : regs s a < regs s b →
      ∀ n : MachineState, At (p+1) n → (∀ r, regs n r = regs s r) →
        (∀ j, wcnt n j = wcnt s j) → Safe n T C) : Safe s (T+1) C := by
  have tk := pc_branch hp (signExtend13 off) rfl dest
  have fl := pc_next hp (by omega)
  apply ordinary hp hi rfl rfl
  intro _
  simp only [execInstrBr]
  split
  · rename_i hge
    have hge' : regs s b ≤ regs s a := by
      simp only [BitVec.ult, decide_eq_true_eq, not_lt] at hge
      exact hge
    exact take hge' _ tk (fun _ => rfl) (fun _ => rfl)
  · rename_i hlt
    have hlt' : regs s a < regs s b := by
      simp only [BitVec.ult, decide_eq_true_eq, not_not] at hlt
      exact hlt
    exact fall hlt' _ fl (fun _ => rfl) (fun _ => rfl)

theorem bltu {s : MachineState} {p q T C : Nat} {a b : Reg} {off : BitVec 13}
    (hp : At p s) (small : p < 15367)
    (hi : instr p = some (.BLTU a b off))
    (dest : tgt p (signExtend13 off).toNat = some q)
    (take : regs s a < regs s b →
      ∀ n : MachineState, At q n → (∀ r, regs n r = regs s r) →
        (∀ j, wcnt n j = wcnt s j) → Safe n T C)
    (fall : regs s b ≤ regs s a →
      ∀ n : MachineState, At (p+1) n → (∀ r, regs n r = regs s r) →
        (∀ j, wcnt n j = wcnt s j) → Safe n T C) : Safe s (T+1) C := by
  have tk := pc_branch hp (signExtend13 off) rfl dest
  have fl := pc_next hp (by omega)
  apply ordinary hp hi rfl rfl
  intro _
  simp only [execInstrBr]
  split
  · rename_i hlt
    have hlt' : regs s a < regs s b := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt
      exact hlt
    exact take hlt' _ tk (fun _ => rfl) (fun _ => rfl)
  · rename_i hge
    have hge' : regs s b ≤ regs s a := by
      simp only [BitVec.ult, decide_eq_true_eq, not_lt] at hge
      exact hge
    exact fall hge' _ fl (fun _ => rfl) (fun _ => rfl)

theorem plus {s : MachineState} {p T C : Nat} {a b : Reg} {u : BitVec 12}
    (hp : At p s) (small : p < 15367) (hi : instr p = some (.ADDI a b u)) (ha : a ≠ .x0)
    (tail : ∀ n : MachineState, At (p+1) n →
        regs n a = (regs s b + (signExtend12 u).toNat) % 18446744073709551616 →
        (∀ r, r ≠ a → regs n r = regs s r) →
        (∀ j, wcnt n j = wcnt s j) → (PosOK s → PosOK n) → Safe n T C) : Safe s (T+1) C := by
  apply ordinary hp hi rfl rfl
  intro _
  apply tail
  · exact pc_next hp (by omega)
  · simp only [regs,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq ha, BitVec.toNat_add,two_pow_64]
  · intro r h
    simp only [regs,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]
  · intro j; simp only [execInstrBr,wcnt_pc,wcnt_reg]
  · intro h; exact posOK_pc _ _ (posOK_reg _ _ _ h)

theorem dec {s : MachineState} {p T C : Nat} {a : Reg}
    (hp : At p s) (small : p < 15367) (hi : instr p = some (.ADDI a a 4095)) (ha : a ≠ .x0)
    (positive : 0 < regs s a)
    (tail : ∀ n : MachineState, At (p+1) n → regs n a + 1 = regs s a →
        (∀ r, r ≠ a → regs n r = regs s r) →
        (∀ j, wcnt n j = wcnt s j) → (PosOK s → PosOK n) → Safe n T C) : Safe s (T+1) C := by
  apply plus hp small hi ha
  intro n hn h
  apply tail n hn
  have lt : regs s a < 18446744073709551616 := word_lt _
  rw [show (signExtend12 4095).toNat = 18446744073709551615 by decide] at h
  omega

@[simp] theorem zero (s : MachineState) : regs s .x0 = 0 := rfl

theorem flagLoadAt {s : MachineState} {p T C : Nat} (hp : At p s) (small : p < 15367)
    (hi : instr p = some (.LBU .x1 .x26 1024)) (_bound : regs s .x26 ≤ 511)
    (tail : ∀ n, At (p+1) n → regs n .x1 = (mb s (1024+regs s .x26)).toNat →
        regs n .x26 = regs s .x26 → regs n .x9 = regs s .x9 →
        (∀ j, wcnt n j = wcnt s j) → Safe n T C) :
    Safe s (T+1) C := by
  apply ordinary hp hi rfl rfl
  intro _
  apply tail
  · exact pc_next hp (by omega)
  · have addr : s.getReg .x26 + signExtend12 1024 = BitVec.ofNat 64 (1024+regs s .x26) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,show (signExtend12 1024).toNat = 1024 by decide]
      simp [regs,Nat.add_comm]
    simp only [execInstrBr,regs,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ .x0),addr,mb]
    exact BitVec.toNat_setWidth_of_le (by decide)
  · rfl
  · rfl
  · intro j; simp only [execInstrBr,wcnt_pc,wcnt_reg]

theorem flagLoad {s : MachineState} {T C : Nat} (hp : At 5296 s) (bound : regs s .x26 ≤ 255)
    (tail : ∀ n, At 5297 n → regs n .x1 = (mb s (1024+regs s .x26)).toNat →
        regs n .x26 = regs s .x26 → regs n .x9 = regs s .x9 →
        (∀ j, wcnt n j = wcnt s j) → Safe n T C) :
    Safe s (T+1) C :=
  flagLoadAt hp (by decide) rfl (by omega) tail

theorem indexLoad {s : MachineState} {T C : Nat} (hp : At 5224 s)
    (tail : ∀ n, At 5225 n → regs s .x20 + 2 ≤ 68719476736 →
        regs n .x26 ≤ 65535 → regs n .x20 = regs s .x20 → regs n .x9 = regs s .x9 →
        (∀ j, wcnt n j = wcnt s j) → Safe n T C) :
    Safe s (T+1) C := by
  apply ordinary (i := .LHU .x26 .x20 0) hp rfl rfl rfl
  intro ok
  apply tail
  · exact pc_next hp (by decide)
  · change accessValid (s.getReg .x20 + signExtend12 0) 2 = true at ok
    rw [show signExtend12 0 = 0#64 by decide,BitVec.add_zero] at ok
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  · simp only [execInstrBr,regs,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide : Reg.x26 ≠ .x0)]
    rw [BitVec.toNat_setWidth_of_le (by decide)]
    exact Nat.le_of_lt_succ (BitVec.isLt _)
  · rfl
  · rfl
  · intro j; simp only [execInstrBr,wcnt_pc,wcnt_reg]

end C19B
