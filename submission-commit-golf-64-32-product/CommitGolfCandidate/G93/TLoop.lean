import CommitGolfCandidate.G93.TBlock

/-! # P93 permutation cap: the T blocks `T_0 … T_20` in sequence. -/
namespace G93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open GradedParent.P93 (capWindow)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- Invariant before T block `j`, relative to the stage entry `s`. -/
structure TInv (s t : MachineState) (j : Nat) (L : List PublicRow) : Prop where
  pc : At (5316 + 65 * j) t
  x14 : t.getReg .x14 = bv (addr (128 + 6 * j))
  regs : ∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 → t.getReg r = s.getReg r
  mem : ∀ c, c % 8 = 0 → c + 8 ≤ W64 → 456 ≤ c → (c + 8 ≤ addr 32 ∨ addr (32 + j) ≤ c) →
    t.getMem (bv c) = s.getMem (bv c)
  done : ∀ i, i < j → flag s (32 + i) ≠ 0 → ∃ y, PublicRow.permutation (capWindow 1 (tcs s i)) y ∈ L ∧
    value t (32 + i) = C18.capTop y

theorem flag_of_mem {s t : MachineState} {k : Nat} (hk : k < 1024)
    (m : ∀ c, c % 8 = 0 → c + 8 ≤ W64 → 456 ≤ c → c + 8 ≤ addr 32 → t.getMem (bv c) = s.getMem (bv c)) :
    flag t k = flag s k := by
  unfold flag C19B.mb
  exact byte_move (by omega) (m _ (by omega) (by omega) (by omega) (by unfold addr; omega))

theorem tcs_of_mem {s t : MachineState} {j : Nat} (hj : j ≤ 21)
    (m : ∀ c, c % 8 = 0 → c + 8 ≤ W64 → addr 128 ≤ c → c < addr 1024 → t.getMem (bv c) = s.getMem (bv c)) :
    tcs t j = tcs s j := by
  unfold tcs
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  unfold value
  congr 1
  apply nw_congr
  intro i hi
  exact m _ (by unfold addr; omega) (by unfold addr; omega) (by unfold addr; omega) (by unfold addr; omega)

theorem tinv_start (s : MachineState) (pc : At 5316 s) (r14 : s.getReg .x14 = bv (addr 128)) : TInv s s 0 [] :=
  ⟨by simpa using pc, by simpa using r14, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun i hi => absurd hi (by omega)⟩

theorem tinv_step (o : Oracle) {s t : MachineState} {j : Nat} {L : List PublicRow} (hj : j ≤ 20)
    (h : TInv s t j L) (r9 : s.getReg .x9 = bv 16384)
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200) (r13 : s.getReg .x13 = 1) :
    ∃ t' L', Reach o t t' L' ∧ TInv s t' (j + 1) (L ++ L') := by
  have kept : ∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x12 → r ≠ .x14 → t.getReg r = s.getReg r := h.regs
  obtain ⟨t', L', R, A, x14, G, M, D⟩ := tblock_run o hj h.pc h.x14
    (by rw [kept _ (by decide) (by decide) (by decide) (by decide)]; exact r9)
    (by rw [kept _ (by decide) (by decide) (by decide) (by decide)]; exact r5)
    (by rw [kept _ (by decide) (by decide) (by decide) (by decide)]; exact r11)
    (by rw [kept _ (by decide) (by decide) (by decide) (by decide)]; exact r13)
  have tcs_eq : tcs t j = tcs s j :=
    tcs_of_mem (by omega) (fun c al hc lo hi => h.mem c al hc (by unfold addr at lo; omega) (Or.inr (by unfold addr at lo ⊢; omega)))
  have flag_eq : flag t (32 + j) = flag s (32 + j) :=
    flag_of_mem (by omega) (fun c al hc lo hi => h.mem c al hc lo (Or.inl hi))
  refine ⟨t', L', R, ⟨A, x14, fun r h1 h10 h12 h14 => by rw [G r h1 h10 h12 h14, kept r h1 h10 h12 h14], ?_, ?_⟩⟩
  · intro c al hc lo far
    rw [M c al hc lo (by unfold addr at far ⊢; omega)]
    exact h.mem c al hc lo (by unfold addr at far ⊢; omega)
  · intro i hi nz
    by_cases e : i = j
    · subst e
      rw [← flag_eq] at nz
      obtain ⟨y, hy, hv⟩ := D nz
      exact ⟨y, by rw [← tcs_eq]; exact List.mem_append_right _ hy, hv⟩
    · obtain ⟨y, hy, hv⟩ := h.done i (by omega) nz
      refine ⟨y, List.mem_append_left _ hy, ?_⟩
      rw [← hv]
      unfold value
      congr 1
      apply nw_congr
      intro k hk
      exact M _ (by unfold addr; omega) (by unfold addr; omega) (by unfold addr; omega)
        (by unfold addr; omega)

theorem t_loop (o : Oracle) {s : MachineState} (pc : At 5316 s) (r14 : s.getReg .x14 = bv (addr 128))
    (r9 : s.getReg .x9 = bv 16384) (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200)
    (r13 : s.getReg .x13 = 1) :
    ∀ j, j ≤ 21 → ∃ t L, Reach o s t L ∧ TInv s t j L := by
  intro j
  induction j with
  | zero => intro _; exact ⟨s, [], .refl _, tinv_start s pc r14⟩
  | succ j ih =>
    intro hj
    obtain ⟨t, L, R, h⟩ := ih (by omega)
    obtain ⟨t', L', R', h'⟩ := tinv_step o (by omega) h r9 r5 r11 r13
    exact ⟨t', L ++ L', R.trans R', h'⟩

end G93
