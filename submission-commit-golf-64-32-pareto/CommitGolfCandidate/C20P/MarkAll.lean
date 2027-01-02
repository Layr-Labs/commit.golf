import CommitGolfCandidate.C20P.MarkLoop

/-! # C20-P. Entry 0..12, all mark iterations, and 32..37 up to the DFS entry 7122. -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def initCode : List Instr :=
  [.ADDI .x8 .x11 0, .LUI .x9 4, .ADDI .x18 .x13 0, .ADDI .x1 .x13 0, .ADDI .x2 .x16 0, .ADDI .x3 .x0 1]

theorem mark_begin (o : Oracle) (x : CheckInput) (pos : 0 < x.positions.card) :
    ∃ t, Reach o (checkStart x) t [] ∧ MarkInv x 0 t := by
  let s := checkStart x
  have pc : At 0 s := rfl
  have lim := card_bound x.positions
  have nz : s.getReg .x16 ≠ s.getReg .x0 := by
    change bv x.positions.card ≠ bv 0
    rw [Ne, bv_inj (by omega) (by decide)]; omega
  let u := s.setPC (s.pc + signExtend13 28)
  have r : Reach o s u [] := by
    have h := one_step (o := o) (i := .BNE .x16 .x0 28) pc i0 (by simp) rfl
    simp only [execInstrBr, bne_iff_ne, ite_eq_left nz] at h; exact h
  have pc' : At 7 u := C19B.pc_branch pc (signExtend13 28) rfl rfl
  have ok : linearOK u initCode := by sym [initCode]
  obtain ⟨run, a⟩ := straight (o := o) pc' c7 ok
  refine ⟨_, r.trans run, by rw [if_neg (by omega : 0 ≠ x.positions.card)]; exact a,
    rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, Up.refl' _, ?_, fun _ _ => rfl⟩
  · change bv x.positions.card + 0#64 = bv (x.positions.card - 0)
    rw [BitVec.add_zero, Nat.sub_zero]
  · intro n hn
    left
    exact start_byte_zero x (1024 + n) (by omega)
  · intro k _ hk; omega
  · intro n hn
    have z : grp x 0 = [] := by simp [grp]
    rw [z, mk_nil]
    exact start_byte_zero x (1024 + n) (by omega)

theorem mark_run (o : Oracle) (x : CheckInput) (pos : 0 < x.positions.card)
    (j : Nat) (le : j ≤ x.positions.card) :
    ∃ t, Reach o (checkStart x) t [] ∧ MarkInv x j t := by
  induction j with
  | zero => exact mark_begin o x pos
  | succ j ih =>
    obtain ⟨s, r, h⟩ := ih (by omega)
    obtain ⟨t, a, b⟩ := mark_step (o := o) h (by omega)
    exact ⟨t, r.trans a, b⟩

def startCode : List Instr :=
  [.LUI .x20 2, .ADDI .x21 .x20 0, .ADDI .x26 .x0 0, .ADDI .x27 .x0 0, .ADDI .x6 .x0 0]

theorem start_regs (s : MachineState) :
    (seq s startCode).getReg .x21 = bv 8192 ∧ (seq s startCode).getReg .x20 = bv 8192 ∧
    (seq s startCode).getReg .x26 = bv 0 ∧ (seq s startCode).getReg .x6 = bv 0 ∧
    (seq s startCode).getReg .x27 = bv 0 ∧
    (∀ q, q ≠ .x20 → q ≠ .x21 → q ≠ .x26 → q ≠ .x27 → q ≠ .x6 → (seq s startCode).getReg q = s.getReg q) ∧
    (seq s startCode).mem = s.mem := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · sym [startCode, getReg_x0']; rfl
  · sym [startCode, getReg_x0']; rfl
  · sym [startCode, getReg_x0']
  · sym [startCode, getReg_x0']
  · sym [startCode, getReg_x0']
  · intro q a b c d e
    have := Ne.symm a; have := Ne.symm b; have := Ne.symm c; have := Ne.symm d; have := Ne.symm e
    sym [startCode]
  · sym [startCode]; simp only [mem_setPC, mem_setReg]

/-- The DFS entry state. -/
structure Entry (x : CheckInput) (M : MachineState) : Prop where
  pc : At 7122 M
  x21 : M.getReg .x21 = bv 8192
  x20 : M.getReg .x20 = bv 8192
  x26 : M.getReg .x26 = bv 0
  x6 : M.getReg .x6 = bv 0
  x27 : M.getReg .x27 = bv 0
  x8 : M.getReg .x8 = bv 4294971392
  x9 : M.getReg .x9 = bv 16384
  x14 : M.getReg .x14 = bv 17314086912
  x15 : M.getReg .x15 = bv 34359738368
  x16 : M.getReg .x16 = bv x.positions.card
  x17 : M.getReg .x17 = bv x.proof.length
  x18 : M.getReg .x18 = bv 17179869184
  bits : ∀ n, n < 1024 → Bit (flagOf M n)
  occ : ∀ k (hk : k < (ordered x.positions).length), Occ M ((ordered x.positions)[k]).val.val
  up : Up (checkStart x) M
  exact : ∀ n, n < 1024 → flagOf M n = if mk (grp x x.positions.card) n then 1 else 0
  low : ∀ y, y < 1024 → M.getByte (bv y) = (checkStart x).getByte (bv y)

theorem jal_eq2 (s : MachineState) (k : BitVec 21) :
    execInstrBr s (.JAL .x0 k) = s.setPC (s.pc + signExtend21 k) := rfl

theorem mark_entry (o : Oracle) (x : CheckInput) (pos : 0 < x.positions.card) :
    ∃ M, Reach o (checkStart x) M [] ∧ Entry x M := by
  obtain ⟨s, r, h⟩ := mark_run o x pos x.positions.card le_rfl
  have a : At 32 s := by simpa using h.pc
  have ok : linearOK s startCode := by sym [startCode]
  obtain ⟨r', a'⟩ := straight (o := o) a c32 ok
  obtain ⟨y21, y20, y26, y6, y27, yk, ym⟩ := start_regs s
  set v := seq s startCode with hv
  have rj : Reach o v (v.setPC (v.pc + signExtend21 28340)) [] := by
    rw [← jal_eq2 v 28340]
    exact one_step (o := o) (show At 37 v from a') i37 (fun h => by cases h)
      (by simp [ordinaryStep, memoryArgumentsValid, memAccess])
  have aj : At 7122 (v.setPC (v.pc + signExtend21 28340)) :=
    at_jump (p := 37) (k := 7085) a' (by omega) _ (by decide +kernel)
  have mm : (v.setPC (v.pc + signExtend21 28340)).mem = s.mem := (mem_setPC _ _).trans ym
  have G : Grow s (v.setPC (v.pc + signExtend21 28340)) := Grow.ofMem mm
  have kp : ∀ q, q ≠ .x20 → q ≠ .x21 → q ≠ .x26 → q ≠ .x27 → q ≠ .x6 →
      (v.setPC (v.pc + signExtend21 28340)).getReg q = s.getReg q :=
    fun q a b c d e => by rw [MachineState.getReg_setPC]; exact yk q a b c d e
  refine ⟨_, r.trans (r'.trans rj), aj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, G.bits h.bits, ?_,
    h.up.trans G.up, fun n hn => ?_, fun y hy => ?_⟩
  · rw [MachineState.getReg_setPC]; exact y21
  · rw [MachineState.getReg_setPC]; exact y20
  · rw [MachineState.getReg_setPC]; exact y26
  · rw [MachineState.getReg_setPC]; exact y6
  · rw [MachineState.getReg_setPC]; exact y27
  · rw [kp _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.x8
  · rw [kp _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.x9
  · rw [kp _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.x14
  · rw [kp _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.x15
  · rw [kp _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.x16
  · rw [kp _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.x17
  · rw [kp _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.x18
  · intro k hk
    have lt : k < x.positions.card := by simpa [ordered] using hk
    exact (h.occ k hk lt).grow G ((ordered x.positions)[k]).val.isLt
  · have fe : flagOf (v.setPC (v.pc + signExtend21 28340)) n = flagOf s n := by
      unfold flagOf; exact byte_congr mm _
    rw [fe]; exact h.exact n hn
  · rcases G y (by omega) with e | e
    · rw [e]; exact h.low y hy
    · omega

end C20P
