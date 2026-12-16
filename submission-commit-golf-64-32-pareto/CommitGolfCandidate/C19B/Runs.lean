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
    Safe s (T + 21) (C + cnt s t + 9) := by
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

theorem run_recordB {s : MachineState} {T C t : Nat} (pc : At 4398 s)
    (h14 : 17179869184 ≤ regs s .x14 ∧ regs s .x14 ≤ 34359738368)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 255) (hT : 2 ≤ T)
    (tail : ∀ n, At 5212 n →
        regs n .x14 = regs s .x14 →
        regs n .x9 = regs s .x9 →
        regs n .x16 = regs s .x16 →
        Safe n T (C + cnt n t)) :
    Safe s (T + 814) (C + cnt s t + 90) := by
  apply span recordB_valid (by decide) pc _ ht hT (C := C)
  · intro n hp h g
    exact tail n hp
      (congrArg BitVec.toNat (g .x14 (by decide)))
      (congrArg BitVec.toNat (g .x9 (by decide)))
      (congrArg BitVec.toNat (g .x16 (by decide)))
  · exact holds_pair (x := .x14) (y := .x9) h14 h9

theorem run_advanceB {s : MachineState} {T C t : Nat} (pc : At 5213 s)
    (ht : t ≤ 255) (hT : 2 ≤ T)
    (tail : ∀ n, At 5214 n →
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

theorem run_frontB {s : MachineState} {T C t : Nat} (pc : At 5219 s)
    (h26 : 0 ≤ regs s .x26 ∧ regs s .x26 ≤ 65535)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (ht : t ≤ 255) (hT : 2 ≤ T)
    (tail : ∀ n, At 5268 n →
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

theorem run_padB {s : MachineState} {T C t : Nat} (pc : At 5270 s)
    (ht : t ≤ 255) (hT : 2 ≤ T)
    (tail : ∀ n, At 5277 n →
        regs n .x26 = 255 →
        regs n .x9 = regs s .x9 →
        Safe n T (C + cnt n t)) :
    Safe s (T + 7) (C + cnt s t) := by
  apply span padB_valid (by decide) pc _ ht hT (C := C)
  · intro n hp h g
    exact tail n hp (get_fixed h .x26 255 rfl)
      (congrArg BitVec.toNat (g .x9 (by decide)))
  · exact holds_nil s

theorem run_capB {s : MachineState} {T C t : Nat} (pc : At 5279 s)
    (h9 : 16384 ≤ regs s .x9 ∧ regs s .x9 ≤ 16384)
    (h26 : 1 ≤ regs s .x26 ∧ regs s .x26 ≤ 255)
    (ht : t ≤ 255) (hT : 2 ≤ T)
    (tail : ∀ n, At 5287 n →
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

theorem run_rootB {s : MachineState} (pc : At 5289 s) : Safe s 21 0 := by
  have z := span rootB_valid (by decide) pc (holds_nil s) (t := 0) (by decide)
    (T := 2) (C := 0) le_rfl fun n hp h _ =>
      (stop hp rfl (get_fixed h .x5 1 rfl)).mono (by decide) (Nat.zero_le _)
  rw [cnt_zero] at z
  exact z

end C19B
