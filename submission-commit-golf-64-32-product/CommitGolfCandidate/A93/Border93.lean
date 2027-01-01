import CommitGolfCandidate.A93.BorderLoop

/-! # ACC: honest acceptance from the frontier reader entry (pc 5223) to the end of the P93 check.

`border93`: frontier queue `ns` at `a`, decoder at exactly the frontier fields `frontFields f ns`,
plus honest facts about the slots that the frontier does not supply ⇒ the checker succeeds.
(P93 analogue of R1 `C20E.border_loop` + `after_border`.) -/
namespace A93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C20C
open C20B (fastBits slowBits proofBase slowBase)
open GradedParent GradedParent.C8 GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open G93 (flag value Succeeds)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem border93 (o : Oracle) (f : Nat → Digest) (ns : List Nat) {s : MachineState} {a A Q : Nat}
    (pc : At 5223 s)
    (r20 : s.getReg .x20 = bv a) (r21 : s.getReg .x21 = bv (a + 2 * ns.length)) (al : a % 2 = 0)
    (hb : a + 2 * ns.length ≤ 10240)
    (r5 : s.getReg .x5 = 0) (r8 : s.getReg .x8 = bv 4294971392) (r9 : s.getReg .x9 = bv 16384)
    (r15 : s.getReg .x15 = bv A) (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (q : C20B.Queue s a ns) (hn : ∀ n ∈ ns, n < 1024)
    (dec : C20E.Decoder s A Q (frontFields f ns))
    (sm : ∀ n ∈ ns, 128 ≤ n → w2Bound (f n).toNat (remBits n))
    (small : ∀ k, 128 ≤ k → k < 1024 → k ∉ ns → w2Bound (nw s (16384 + 32 * k) 4) 46)
    (pad : PadOK s)
    (hsup : ∀ k, 128 ≤ k → k < 1024 → k ∉ ns → Need s k → (flag s k = 0 ∨ 512 ≤ k) → W s k = (f k).toNat)
    (hpar : ∀ k, 128 ≤ k → k < 512 → flag s k ≠ 0 →
      (f k).toNat = par o k (f (2 * k)).toNat (f (2 * k + 1)).toNat)
    (hTv : ∀ j, j < 22 → flag s (32 + j) = 0 → flag s (16 + j / 5) ≠ 0 → 32 + j ∈ ns ∧ f (32 + j) = tN o f j)
    (hUv : ∀ k, k < 5 → flag s (16 + k) = 0 → 16 + k ∈ ns ∧ f (16 + k) = uN o f k)
    (cm : nw s 4294971392 4 = (rN o f).toNat) : Succeeds o s := by
  obtain ⟨t, A', Q', R, At', t20, G, t15, t22, t23, D, V, M⟩ :=
    border_loopH o f (fs := []) ns s a A Q pc r20 r21 al hb r9 r15 r22 r23 q hn (by simpa using dec) sm
  -- frame facts
  have far : ∀ c, c % 8 = 0 → c + 8 ≤ W64 → c + 8 ≤ 16384 → t.getMem (bv c) = s.getMem (bv c) :=
    fun c al' hc lo => M c al' hc (fun n _ => .inl (by omega))
  have farHi : ∀ c, c % 8 = 0 → c + 8 ≤ W64 → 16384 + 32 * 1024 ≤ c → t.getMem (bv c) = s.getMem (bv c) :=
    fun c al' hc lo => M c al' hc (fun n hn' => .inr (by have := hn n hn'; omega))
  have fl : ∀ k, k < 1024 → flag t k = flag s k := by
    intro k hk; unfold flag C19B.mb
    exact G93.byte_move (by omega) (far _ (by omega) (by omega) (by omega))
  have slot : ∀ k, k < 1024 → k ∉ ns → W t k = W s k := by
    intro k hk nk
    show nw t (16384 + 32 * k) 4 = nw s (16384 + 32 * k) 4
    exact nw_congr fun j hj => M _ (by omega) (by omega) (fun n hn' => by
      have : n ≠ k := fun e => nk (e ▸ hn'); have := hn n hn'; omega)
  have slotIn : ∀ k, k ∈ ns → W t k = (f k).toNat := fun k hk => V k hk
  have valIn : ∀ k, k ∈ ns → value t k = f k := fun k hk => value_toNat_eq (slotIn k hk)
  have nd : ∀ k, Need t k ↔ Need s k := by
    intro k; unfold Need
    constructor
    · rintro (⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩)
      · exact .inl ⟨a1, a2, by rwa [fl _ (by omega)] at a3⟩
      · exact .inr ⟨a1, a2, by rwa [fl _ (by omega)] at a3⟩
    · rintro (⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩)
      · exact .inl ⟨a1, a2, by rwa [fl _ (by omega)]⟩
      · exact .inr ⟨a1, a2, by rwa [fl _ (by omega)]⟩
  have keep (r : Reg) (h : FKept r) : t.getReg r = s.getReg r := G r h
  have lim : 8 * (Q' / 64) + 8 ≤ 68719476736 := by
    have := D.lim; simp [slowBits] at this; omega
  refine wp_reach R (after_border93 o (Q := Q') At' ((keep _ (by unfold FKept FPKept; decide)).trans r5)
    ((keep _ (by unfold FKept FPKept; decide)).trans r8) ((keep _ (by unfold FKept FPKept; decide)).trans r9)
    t22 t23 lim D.padding (by rw [t20, keep _ (by unfold FKept FPKept; decide), r21]) ?_ ?_ f ?_ ?_ ?_ ?_ ?_)
  · intro k lo hk
    by_cases ik : k ∈ ns
    · show w2Bound (nw t (16384 + 32 * k) 4) 46
      rw [show nw t (16384 + 32 * k) 4 = (f k).toNat from slotIn k ik]
      exact w2Bound_mono (sm k ik lo) (by unfold remBits; split <;> (try split) <;> omega)
    · show w2Bound (nw t (16384 + 32 * k) 4) 46
      rw [show nw t (16384 + 32 * k) 4 = nw s (16384 + 32 * k) 4 from slot k hk ik]
      exact small k lo hk ik
  · exact ⟨(far _ (by decide) (by decide) (by decide)).trans pad.1,
      (far _ (by decide) (by decide) (by decide)).trans pad.2.1,
      by rw [far _ (by decide) (by decide) (by decide)]; exact pad.2.2.1,
      (far _ (by decide) (by decide) (by decide)).trans pad.2.2.2⟩
  · intro k lo hk n z
    by_cases ik : k ∈ ns
    · exact slotIn k ik
    · rw [slot k hk ik]
      exact hsup k lo hk ik ((nd k).mp n) (by rw [← fl k hk]; exact z)
  · intro k lo hk z
    exact hpar k lo hk (by rw [← fl k (by omega)]; exact z)
  · intro j hj z fu
    obtain ⟨m, e⟩ := hTv j hj (by rw [← fl _ (by omega)]; exact z) (by rw [← fl _ (by omega)]; exact fu)
    rw [valIn _ m, e]
  · intro k hk z
    obtain ⟨m, e⟩ := hUv k hk (by rw [← fl _ (by omega)]; exact z)
    rw [valIn _ m, e]
  · rw [show nw t 4294971392 4 = nw s 4294971392 4 from
      nw_congr fun j hj => farHi _ (by omega) (by omega) (by omega)]
    exact cm

end A93
