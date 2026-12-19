import CommitGolfCandidate.C19B.Checked
import CommitGolfCandidate.C19B.Span

/-! Specialized block rules. Each conclusion uses the checked annotation for
the exact interval of C18 words and the universal supported-execution rule. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem holds_nil (s : MachineState) : Holds [] s := fun _ => Itv.mem_top _

theorem holds_pair {s : MachineState} {x y : Reg} {l h a b : Nat}
    (hx : l ≤ regs s x ∧ regs s x ≤ h) (hy : a ≤ regs s y ∧ regs s y ≤ b) :
    Holds [(x.toNat,⟨l,h⟩),(y.toNat,⟨a,b⟩)] s := by
  intro r
  simp only [aget]
  split
  · rename_i e; rw [← reg_toNat_inj e]; exact hx
  split
  · rename_i e; rw [← reg_toNat_inj e]; exact hy
  exact Itv.mem_top _

theorem get_fixed {s : MachineState} {a : AState} (h : Holds a s)
    (r : Reg) (v : Nat) (e : aget a r.toNat = ⟨v,v⟩) : regs s r = v := by
  have g := h r
  rw [e] at g
  exact Nat.le_antisymm g.2 g.1

theorem cnt_zero (s : MachineState) : cnt s 0 = 0 := by simp [cnt,flags]

theorem run_emptyB {s : MachineState} (pc : At 1 s) : Safe s 7 0 := by
  have z := span emptyB_valid (by decide) pc (holds_nil s) (t := 0) (by decide)
    (T := 2) (C := 0) le_rfl fun n hp h _ =>
      (stop hp rfl (get_fixed h .x5 1 rfl)).mono (by decide) (Nat.zero_le _)
  rw [cnt_zero] at z
  exact z

theorem run_startB {s : MachineState} {T C t : Nat} (pc : At 7 s)
    (ht : t ≤ 255) (hT : 2 ≤ T)
    (tail : ∀ n, At 11 n →
        regs n .x9 = 16384 →
        regs n .x14 = regs s .x14 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + cnt n t)) :
    Safe s (T + 4) (C + cnt s t) := by
  apply span startB_valid (by decide) pc _ ht hT (C := C)
  · intro n hp h g
    exact tail n hp (get_fixed h .x9 16384 rfl)
      (congrArg BitVec.toNat (g .x14 (by decide)))
      (congrArg BitVec.toNat (g .x16 (by decide)))
  · exact holds_nil s

theorem run_setup {s : MachineState} {T C t : Nat} (pc : At 12 s)
    (ht : t ≤ 255) (hT : 2 ≤ T)
    (tail : ∀ n, At 13 n →
        regs n .x2 = regs s .x2 →
        regs n .x9 = regs s .x9 →
        regs n .x14 = regs s .x14 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + cnt n t)) :
    Safe s (T + 1) (C + cnt s t) := by
  apply span setup_valid (by decide) pc _ ht hT (C := C)
  · intro n hp h g
    exact tail n hp
      (congrArg BitVec.toNat (g .x2 (by decide)))
      (congrArg BitVec.toNat (g .x9 (by decide)))
      (congrArg BitVec.toNat (g .x14 (by decide)))
      (congrArg BitVec.toNat (g .x16 (by decide)))
  · exact holds_nil s

theorem run_marks {s : MachineState} {T C t : Nat} (pc : At 13 s)
    (ht : t ≤ 255) (hT : 2 ≤ T)
    (tail : ∀ n, At 34 n →
        regs n .x2 = regs s .x2 →
        regs n .x9 = regs s .x9 →
        regs n .x14 = regs s .x14 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + cnt n t)) :
    Safe s (T + 21) (C + cnt s t + 8) := by
  apply span marks_valid (by decide) pc _ ht hT (C := C)
  · intro n hp h g
    exact tail n hp
      (congrArg BitVec.toNat (g .x2 (by decide)))
      (congrArg BitVec.toNat (g .x9 (by decide)))
      (congrArg BitVec.toNat (g .x14 (by decide)))
      (congrArg BitVec.toNat (g .x16 (by decide)))
  · exact holds_nil s

theorem run_scan {s : MachineState} {T C t : Nat} (pc : At 36 s)
    (ht : t ≤ 255) (hT : 2 ≤ T)
    (tail : ∀ n, At 4398 n →
        regs n .x9 = regs s .x9 →
        regs n .x14 = regs s .x14 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + cnt n t)) :
    Safe s (T + 4362) (C + cnt s t) := by
  apply span scan_valid (by decide) pc _ ht hT (C := C)
  · intro n hp h g
    exact tail n hp
      (congrArg BitVec.toNat (g .x9 (by decide)))
      (congrArg BitVec.toNat (g .x14 (by decide)))
      (congrArg BitVec.toNat (g .x16 (by decide)))
  · exact holds_nil s

private theorem jal_x0_regs (s : MachineState) (imm : BitVec 21) (r : Reg) :
    regs (execInstrBr s (.JAL .x0 imm)) r = regs s r := by
  simp [regs, execInstrBr, MachineState.getReg_setPC, MachineState.setReg]

private theorem jal_x0_cnt (s : MachineState) (imm : BitVec 21) (t : Nat) :
    cnt (execInstrBr s (.JAL .x0 imm)) t = cnt s t := by
  rfl

theorem run_recordB {s : MachineState} {T C t : Nat} (pc : At 4398 s)
    (h14 : 17179869184 ≤ regs s .x14 ∧ regs s .x14 ≤ 34359738368)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 255) (hT : 2 ≤ T)
    (tail : ∀ n, At 5216 n →
        regs n .x14 = regs s .x14 →
        regs n .x9 = regs s .x9 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + cnt n t)) :
    Safe s (T + 837) (C + cnt s t + 92) := by
  have ht1 : recordB1.time recordB1.first = 9 := by decide
  have hw1 : recordB1.weight recordB1.first = 2 := by decide
  have htr_t : trampB.time trampB.first = 22 := by decide
  have htr_w : trampB.weight trampB.first = 0 := by decide
  have ht2 : recordB2.time recordB2.first = 804 := by decide
  have hw2 : recordB2.weight recordB2.first = 90 := by decide
  have h1 := span recordB1_valid (by decide) pc
    (holds_pair (x := .x14) (y := .x9) h14 h9) ht (T := T + 828) (C := C + 90) (by omega) (by
      intro n1 hp1 _ g1
      have r14_1 : regs n1 .x14 = regs s .x14 := congrArg BitVec.toNat (g1 .x14 (by decide))
      have r9_1 : regs n1 .x9 = regs s .x9 := congrArg BitVec.toNat (g1 .x9 (by decide))
      have r16_1 : regs n1 .x16 = regs s .x16 := congrArg BitVec.toNat (g1 .x16 (by decide))
      rw [show T + 828 = (T + 827) + 1 by omega]
      apply ordinary (i := .JAL .x0 3636) hp1 rfl rfl rfl
      intro _
      have pt1 : At 5316 (execInstrBr n1 (.JAL .x0 3636)) :=
        pc_branch hp1 (signExtend21 3636) rfl rfl
      have htr := span trampB_valid (by decide) pt1
        (holds_pair (x := .x14) (y := .x9)
          (by rw [jal_x0_regs, r14_1]; exact h14)
          (by rw [jal_x0_regs, r9_1]; exact h9))
        ht (T := T + 805) (C := C + 90) (by omega) (by
          intro n2 hp2 _ g2
          have r14_2 : regs n2 .x14 = regs s .x14 :=
            (congrArg BitVec.toNat (g2 .x14 (by decide))).trans ((jal_x0_regs ..).trans r14_1)
          have r9_2 : regs n2 .x9 = regs s .x9 :=
            (congrArg BitVec.toNat (g2 .x9 (by decide))).trans ((jal_x0_regs ..).trans r9_1)
          have r16_2 : regs n2 .x16 = regs s .x16 :=
            (congrArg BitVec.toNat (g2 .x16 (by decide))).trans ((jal_x0_regs ..).trans r16_1)
          rw [show T + 805 = (T + 804) + 1 by omega]
          apply ordinary (i := .JAL .x0 (BitVec.ofNat 21 2093448)) hp2 rfl rfl rfl
          intro _
          have pt2 : At 4412 (execInstrBr n2 (.JAL .x0 (BitVec.ofNat 21 2093448))) :=
            pc_branch hp2 (signExtend21 (BitVec.ofNat 21 2093448)) rfl rfl
          have h2 := span recordB2_valid (by decide) pt2
            (holds_pair (x := .x14) (y := .x9)
              (by rw [jal_x0_regs, r14_2]; exact h14)
              (by rw [jal_x0_regs, r9_2]; exact h9))
            ht (T := T) (C := C) hT (by
              intro n3 hp3 _ g3
              exact tail n3 hp3
                ((congrArg BitVec.toNat (g3 .x14 (by decide))).trans ((jal_x0_regs ..).trans r14_2))
                ((congrArg BitVec.toNat (g3 .x9 (by decide))).trans ((jal_x0_regs ..).trans r9_2))
                ((congrArg BitVec.toNat (g3 .x16 (by decide))).trans ((jal_x0_regs ..).trans r16_2)))
          exact h2.mono (by rw [ht2]; try omega) (by rw [hw2, jal_x0_cnt]; try omega))
      exact htr.mono (by rw [htr_t]; try omega) (by rw [htr_w, jal_x0_cnt]; try omega))
  exact h1.mono (by rw [ht1]; try omega) (by rw [hw1]; try omega)

theorem run_advanceB {s : MachineState} {T C t : Nat} (pc : At 5217 s)
    (ht : t ≤ 255) (hT : 2 ≤ T)
    (tail : ∀ n, At 5218 n →
        regs n .x14 = regs s .x14 →
        regs n .x9 = regs s .x9 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + cnt n t)) :
    Safe s (T + 1) (C + cnt s t) := by
  apply span advanceB_valid (by decide) pc _ ht hT (C := C)
  · intro n hp h g
    exact tail n hp
      (congrArg BitVec.toNat (g .x14 (by decide)))
      (congrArg BitVec.toNat (g .x9 (by decide)))
      (congrArg BitVec.toNat (g .x16 (by decide)))
  · exact holds_nil s

theorem run_frontB {s : MachineState} {T C t : Nat} (pc : At 5223 s)
    (h26 : 0 ≤ regs s .x26 ∧ regs s .x26 ≤ 65535)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 255) (hT : 2 ≤ T)
    (tail : ∀ n, At 5272 n →
        regs n .x20 = regs s .x20 →
        regs n .x9 = regs s .x9 →
        Safe n T (C + cnt n t)) :
    Safe s (T + 27) (C + cnt s t) := by
  apply span frontB_valid (by decide) pc _ ht hT (C := C)
  · intro n hp h g
    exact tail n hp
      (congrArg BitVec.toNat (g .x20 (by decide)))
      (congrArg BitVec.toNat (g .x9 (by decide)))
  · exact holds_pair (x := .x26) (y := .x9) h26 h9

theorem run_padB {s : MachineState} {T C t : Nat} (pc : At 5274 s)
    (ht : t ≤ 255) (hT : 2 ≤ T)
    (tail : ∀ n, At 5281 n →
        regs n .x26 = 255 →
        regs n .x9 = regs s .x9 →
        Safe n T (C + cnt n t)) :
    Safe s (T + 7) (C + cnt s t) := by
  apply span padB_valid (by decide) pc _ ht hT (C := C)
  · intro n hp h g
    exact tail n hp (get_fixed h .x26 255 rfl)
      (congrArg BitVec.toNat (g .x9 (by decide)))
  · exact holds_nil s

theorem run_capB {s : MachineState} {T C t : Nat} (pc : At 5283 s)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (h26 : 1 ≤ regs s .x26 ∧ regs s .x26 ≤ 255)
    (ht : t ≤ 255) (hT : 2 ≤ T)
    (tail : ∀ n, At 5291 n →
        regs n .x9 = regs s .x9 →
        regs n .x26 = regs s .x26 →
        Safe n T (C + cnt n t)) :
    Safe s (T + 8) (C + cnt s t + 1) := by
  apply span capB_valid (by decide) pc _ ht hT (C := C)
  · intro n hp h g
    exact tail n hp
      (congrArg BitVec.toNat (g .x9 (by decide)))
      (congrArg BitVec.toNat (g .x26 (by decide)))
  · exact holds_pair (x := .x9) (y := .x26) h9 h26

theorem run_rootB {s : MachineState} (pc : At 5293 s) : Safe s 21 0 := by
  have z := span rootB_valid (by decide) pc (holds_nil s) (t := 0) (by decide)
    (T := 2) (C := 0) le_rfl fun n hp h _ =>
      (stop hp rfl (get_fixed h .x5 1 rfl)).mono (by decide) (Nat.zero_le _)
  rw [cnt_zero] at z
  exact z

end C19B
