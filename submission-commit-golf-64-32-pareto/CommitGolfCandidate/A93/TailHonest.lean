import CommitGolfCandidate.A93.PermHonest
import CommitGolfCandidate.A93.CapLoopH

/-! # ACC: honest acceptance of the P93 check tail (pc 15305 → binary cap → permutation cap → root compare).

`tail_honest`: if at the loop-A entry every needed slot holds the honest word `f k` and `f` is
consistent with the graded parents of the marked slots and with the cap nodes, the run succeeds. -/
namespace A93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open GradedParent.P93 (capWindow capChild capNode tChildren uChildren)
open G93
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- Slot `k ∈ [128, 1024)` is read by the cap: its T parent (height 17) or its binary parent is marked. -/
def Need (s : MachineState) (k : Nat) : Prop :=
  (128 ≤ k ∧ k < 256 ∧ flag s (32 + (k - 128) / 6) ≠ 0) ∨ (256 ≤ k ∧ k < 1024 ∧ flag s (k / 2) ≠ 0)

theorem ch_need {o : Oracle} {s t : MachineState} (h : CH o s t 127) (f : Nat → BitVec 256)
    (hsup : ∀ k, 128 ≤ k → k < 1024 → Need s k → (flag s k = 0 ∨ 512 ≤ k) → W s k = (f k).toNat)
    (hpar : ∀ k, 128 ≤ k → k < 512 → flag s k ≠ 0 →
      (f k).toNat = par o k (f (2 * k)).toNat (f (2 * k + 1)).toNat) :
    ∀ m k, m = 1024 - k → 128 ≤ k → k < 1024 → (Need s k ∨ (k < 512 ∧ flag s k ≠ 0)) → W t k = (f k).toNat := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k e lo hi nd
    by_cases big : 512 ≤ k
    · rw [h.keep k hi (Or.inr big)]
      rcases nd with nd | ⟨l, _⟩
      · exact hsup k lo hi nd (Or.inr big)
      · omega
    · by_cases z : flag s k = 0
      · rw [h.vals k (by omega) (by omega), if_pos z]
        rcases nd with nd | ⟨_, nz⟩
        · exact hsup k lo hi nd (Or.inl z)
        · exact absurd z nz
      · rw [h.vals k (by omega) (by omega), if_neg z, hpar k lo (by omega) z]
        have nd2 : ∀ c, c = 2 * k ∨ c = 2 * k + 1 → Need s c := by
          intro c hc
          right
          refine ⟨by omega, by omega, ?_⟩
          rw [show c / 2 = k by omega]; exact z
        rw [ih (1024 - 2 * k) (by omega) (2 * k) rfl (by omega) (by omega) (.inl (nd2 _ (.inl rfl))),
          ih (1024 - (2 * k + 1)) (by omega) (2 * k + 1) rfl (by omega) (by omega) (.inl (nd2 _ (.inr rfl)))]

theorem value_toNat_eq {s : MachineState} {k : Nat} {v : BitVec 256} (h : W s k = v.toNat) : value s k = v := by
  unfold value; rw [show nw s (addr k) 4 = v.toNat from h]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

/-- **Honest acceptance of the check tail.** -/
theorem tail_honest (o : Oracle) {s : MachineState} (pc : At 15305 s) (g : CapRegs s 511)
    (small : Small s) (pad : PadOK s) (f : Nat → BitVec 256)
    (hsup : ∀ k, 128 ≤ k → k < 1024 → Need s k → (flag s k = 0 ∨ 512 ≤ k) → W s k = (f k).toNat)
    (hpar : ∀ k, 128 ≤ k → k < 512 → flag s k ≠ 0 →
      (f k).toNat = par o k (f (2 * k)).toNat (f (2 * k + 1)).toNat)
    (hTv : ∀ j, j < 22 → flag s (32 + j) = 0 → flag s (16 + j / 5) ≠ 0 → value s (32 + j) = tN o f j)
    (hUv : ∀ k, k < 5 → flag s (16 + k) = 0 → value s (16 + k) = uN o f k)
    (cm : nw s 4294971392 4 = (rN o f).toNat) : Succeeds o s := by
  obtain ⟨t, L, R, A, gt, h⟩ := cap_binary_h o pc g small pad
  have need := ch_need h f hsup hpar
  have fl : ∀ j, j < 512 → flag t j = flag s j := h.flags
  have vlow : ∀ k, k ≤ 127 → value t k = value s k := by
    intro k hk; unfold value; rw [show nw t (addr k) 4 = nw s (addr k) 4 from h.keep k (by omega) (Or.inl hk)]
  refine wp_reach R (perm_honest o A gt f ?_ ?_ ?_ (by rw [h.root]; exact cm))
  · intro j hj nz c hc
    have hc' := hc
    unfold tChildren at hc'
    simp only [List.mem_filter, List.mem_range', decide_eq_true_eq] at hc'
    apply value_toNat_eq
    apply need _ (128 + c) rfl (by omega) (by omega)
    left; left
    refine ⟨by omega, by omega, ?_⟩
    rw [show (128 + c - 128) / 6 = j by omega, ← fl _ (by omega)]; exact nz
  · intro j hj z fu
    rw [vlow _ (by omega)]
    exact hTv j hj (by rw [← fl _ (by omega)]; exact z) (by rw [← fl _ (by omega)]; exact fu)
  · intro k hk z
    rw [vlow _ (by omega)]
    exact hUv k hk (by rw [← fl _ (by omega)]; exact z)

end A93
