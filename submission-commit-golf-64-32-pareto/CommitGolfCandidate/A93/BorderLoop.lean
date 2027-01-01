import CommitGolfCandidate.A93.FrontLoop
import CommitGolfCandidate.C20B.Queue

/-! # ACC: the honest P93 frontier reader loop (pc 5223, queue at `a`, entries `ns`).

Every listed node `n` gets the decoded value `f n` in its cap slot; the decoder ends after the
frontier fields; memory outside the listed slots is unchanged. -/
namespace A93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C20C
open C20B (fastBits slowBits proofBase slowBase)
open GradedParent GradedParent.C8 GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem queue_frame93 {s t : MachineState} {a : Nat} {ns : List Nat}
    (h : C20B.Queue s a ns) (hi : a+2*ns.length ≤ 16384) (al : a%2=0)
    (mem : ∀ x, a ≤ x → x < 16384 → t.getByte (bv x) = s.getByte (bv x)) :
    C20B.Queue t a ns := by
  induction ns generalizing a with
  | nil => trivial
  | cons n ns ih =>
    rw [C20B.Queue] at h ⊢
    rw [List.length_cons] at hi
    refine ⟨?_, ih h.2 (by omega) (by omega) (fun x lo hx => mem x (by omega) hx)⟩
    rw [← h.1, getHalfword_bytes _ al (by omega), getHalfword_bytes _ al (by omega),
      mem _ le_rfl (by omega), mem _ (by omega) (by omega)]

/-- Field list of the frontier with values `f`. -/
def frontFields (f : Nat → Digest) (ns : List Nat) : Fields := ns.map fun n => (fw n, f n)

theorem border_loopH (o : Oracle) (f : Nat → Digest) {fs : Fields} :
    ∀ (ns : List Nat) (s : MachineState) (a A Q : Nat), At 5223 s →
      s.getReg .x20 = bv a → s.getReg .x21 = bv (a + 2 * ns.length) → a % 2 = 0 → a + 2 * ns.length ≤ 10240 →
      s.getReg .x9 = bv 16384 → s.getReg .x15 = bv A →
      s.getReg .x22 = bv (8 * (Q / 64)) → s.getReg .x23 = bv (Q % 64) →
      C20B.Queue s a ns → (∀ n ∈ ns, n < 1024) →
      C20E.Decoder s A Q (frontFields f ns ++ fs) →
      (∀ n ∈ ns, 128 ≤ n → w2Bound (f n).toNat (remBits n)) →
      ∃ t A' Q', Reach o s t [] ∧ At 5223 t ∧ t.getReg .x20 = bv (a + 2 * ns.length) ∧
        (∀ q, FKept q → t.getReg q = s.getReg q) ∧ t.getReg .x15 = bv A' ∧
        t.getReg .x22 = bv (8 * (Q' / 64)) ∧ t.getReg .x23 = bv (Q' % 64) ∧
        C20E.Decoder t A' Q' fs ∧
        (∀ n ∈ ns, nw t (16384 + 32 * n) 4 = (f n).toNat) ∧
        (∀ c, c % 8 = 0 → c + 8 ≤ W64 → (∀ n ∈ ns, c + 8 ≤ 16384 + 32 * n ∨ 16384 + 32 * n + 32 ≤ c) →
          t.getMem (bv c) = s.getMem (bv c)) := by
  intro ns
  induction ns with
  | nil =>
    intro s a A Q pc r20 _ _ _ _ r15 r22 r23 _ _ dec _
    exact ⟨s, A, Q, .refl _, pc, by simpa using r20, fun _ _ => rfl, r15, r22, r23,
      by simpa [frontFields] using dec, fun n hn => absurd hn (by simp), fun _ _ _ _ => rfl⟩
  | cons n ns ih =>
    intro s a A Q pc r20 r21 al hb r9 r15 r22 r23 q hn dec sm
    have qh := q.1
    simp only [frontFields, List.map_cons, List.cons_append] at dec
    obtain ⟨u, R1, A1, u20, u15, u22, u23, G1, V1, M1, D1⟩ := front_stepH o (b := a + 2 * (n :: ns).length)
      pc r20 r21 (by simp) (by omega) al r9 r15 r22 r23 qh (hn n (by simp)) dec
      (sm n (by simp))
    have kq : ∀ x, a + 2 ≤ x → x < 16384 → u.getByte (bv x) = s.getByte (bv x) := by
      intro x _ hx
      exact G93.byte_move (by omega) (M1 _ (by omega) (by omega) (.inl (by omega)))
    have qu : C20B.Queue u (a + 2) ns :=
      queue_frame93 q.2 (by simp at hb; omega) (by omega) (fun x lo hx => kq x lo hx)
    obtain ⟨t, A', Q', R2, A2, t20, G2, t15, t22, t23, D2, V2, M2⟩ := ih u (a + 2) (A + frontBytes n)
      (Q + remBits n) A1 u20
      (by rw [G1 _ (by unfold FKept FPKept; decide)]; rw [r21]; simp; congr 1; omega)
      (by omega) (by simp at hb; omega) (by rw [G1 _ (by unfold FKept FPKept; decide)]; exact r9) u15 u22 u23 qu
      (fun m hm => hn m (by simp [hm])) D1 (fun m hm => sm m (by simp [hm]))
    refine ⟨t, A', Q', R1.trans R2, A2, by rw [t20]; simp; congr 1; omega,
      fun q hq => (G2 q hq).trans (G1 q hq), t15, t22, t23, D2, ?_, ?_⟩
    · intro m hm
      rcases List.mem_cons.mp hm with e | hm'
      · subst e
        by_cases inl : m ∈ ns
        · exact V2 m inl
        · rw [nw_congr (fun j hj => M2 _ (by omega) (by omega) (fun k hk => by
            have : k ≠ m := fun e => inl (e ▸ hk)
            have := hn k (by simp [hk]); have := hn m (by simp)
            omega))]
          exact V1
      · exact V2 m hm'
    · intro c al hc out
      rw [M2 c al hc (fun k hk => out k (by simp [hk])), M1 c al hc (out n (by simp))]

end A93
