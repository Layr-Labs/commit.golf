import CommitGolfCandidate.G93.LBlock

/-! # P93 permutation cap: memory frames and the U blocks `U_0 … U_3`. -/
namespace G93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open GradedParent.P93 (capWindow capChild)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- Memory outside `[a, b)` (above 456) is unchanged from `s` to `t`. -/
def Frame (s t : MachineState) (a b : Nat) : Prop :=
  ∀ c, c % 8 = 0 → c + 8 ≤ W64 → 456 ≤ c → (c + 8 ≤ a ∨ b ≤ c) → t.getMem (bv c) = s.getMem (bv c)

theorem Frame.nwk {s t : MachineState} {a b X : Nat} (m : Frame s t a b) (xa : X % 8 = 0) (lo : 456 ≤ X)
    (hX : X + 32 ≤ W64) (h : X + 32 ≤ a ∨ b ≤ X) : nw t X 4 = nw s X 4 :=
  nw_congr fun j hj => m _ (by omega) (by omega) (by omega) (by omega)

theorem Frame.valk {s t : MachineState} {a b k : Nat} (m : Frame s t a b) (hk : k < 1024)
    (h : addr k + 32 ≤ a ∨ b ≤ addr k) : value t k = value s k := by
  unfold value; rw [m.nwk (by unfold addr; omega) (by unfold addr; omega) (by unfold addr; omega) h]

theorem Frame.flagk {s t : MachineState} {a b k : Nat} (m : Frame s t a b) (ha : 16384 ≤ a) (hk : k < 1024) :
    flag t k = flag s k := by
  unfold flag C19B.mb
  exact byte_move (by omega) (m _ (by omega) (by omega) (by omega) (Or.inl (by omega)))

theorem Frame.lcsk {s t : MachineState} {a b N0 nc : Nat} (m : Frame s t a b) (hk : N0 + nc ≤ 1024)
    (h : addr (N0 + nc) ≤ a ∨ b ≤ addr N0) : lcs t N0 nc = lcs s N0 nc := by
  unfold lcs; apply List.map_congr_left; intro k hk'; rw [List.mem_range] at hk'
  exact m.valk (by omega) (by unfold addr at h ⊢; omega)

structure UInv (s t : MachineState) (k : Nat) (L : List PublicRow) : Prop where
  pc : At (6730 + 60 * k) t
  regs : ∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r
  mem : Frame s t (addr 16) (addr (16 + k))
  done : ∀ i, i < k → flag s (16 + i) ≠ 0 → ∃ y, PublicRow.permutation (capWindow 2 (lcs s (32 + 5 * i) 5)) y ∈ L ∧
    value t (16 + i) = C18.capTop y

theorem uinv_step (o : Oracle) {s t : MachineState} {k : Nat} {L : List PublicRow} (hk : k < 4)
    (h : UInv s t k L) (r9 : s.getReg .x9 = bv 16384)
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200) (r13 : s.getReg .x13 = 1) :
    ∃ t' L', Reach o t t' L' ∧ UInv s t' (k + 1) (L ++ L') := by
  have code : covers (6730 + 60 * k + 2) (lBody .x9 (32 * (32 + 5 * k)) 5 (2 ^ (2 - 1)) (16 + k)) = true := by
    rw [show 6730 + 60 * k + 2 = 6732 + 60 * k by ring]; exact u_code k hk
  have tr : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → t.getReg q = s.getReg q := h.regs
  obtain ⟨t', L', R, at', gt, mt, ht⟩ := lblock_run o (A := 16384) (F := 16 + k) (off0 := 32 * (32 + 5 * k)) (nc := 5) (level := 2) (D := 16 + k) (N0 := 32 + 5 * k) (by decide) (by decide) h.pc (by omega) (by omega)
    (u_head k hk) code (by decide) ((tr _ (by decide) (by decide) (by decide)).trans r9)
    (by unfold addr; ring) (by decide) (by omega) (by decide) (by omega) (by unfold addr; omega) (by omega) (by omega)
    ((tr _ (by decide) (by decide) (by decide)).trans r9) ((tr _ (by decide) (by decide) (by decide)).trans r5)
    ((tr _ (by decide) (by decide) (by decide)).trans r11) ((tr _ (by decide) (by decide) (by decide)).trans r13)
  refine ⟨t', L', R, ⟨by rw [show 6730 + 60 * (k + 1) = 6730 + 60 * k + (4 * 5 + 40) by ring]; exact at', ?_, ?_, ?_⟩⟩
  · intro q h1 h10 h12; rw [gt q h1 h10 h12, tr q h1 h10 h12]
  · intro c al hc lo far
    rw [mt c al hc lo (by unfold addr at far ⊢; omega), h.mem c al hc lo (by unfold addr at far ⊢; omega)]
  · intro i hi fl
    have bm : Frame t t' (addr (16 + k)) (addr (16 + k) + 32) := mt
    by_cases ik : i < k
    · obtain ⟨y, hy, hv⟩ := h.done i ik fl
      exact ⟨y, List.mem_append_left _ hy, by rw [bm.valk (by omega) (Or.inl (by unfold addr; omega))]; exact hv⟩
    · have ie : i = k := by omega
      subst ie
      have fl' : flag t (16 + i) ≠ 0 := by rw [h.mem.flagk (by unfold addr; omega) (by omega)]; exact fl
      obtain ⟨y, hy, hv⟩ := ht fl'
      rw [h.mem.lcsk (by omega) (Or.inr (by unfold addr; omega))] at hy
      exact ⟨y, List.mem_append_right _ hy, hv⟩

theorem u_loop (o : Oracle) {s : MachineState} (pc : At 6730 s) (r9 : s.getReg .x9 = bv 16384)
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200) (r13 : s.getReg .x13 = 1) :
    ∀ k, k ≤ 4 → ∃ t L, Reach o s t L ∧ UInv s t k L := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨s, [], .refl _, ⟨by simpa using pc, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun i hi => absurd hi (by omega)⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨t, L, R, h⟩ := ih (by omega)
    obtain ⟨t', L', R', h'⟩ := uinv_step o (by omega) h r9 r5 r11 r13
    exact ⟨t', L ++ L', R.trans R', h'⟩

end G93
