import CommitGolfCandidate.C9ORec

/-! # C9 (H4): what one frontier node writes

`frOut_content`: from the frontier-loop invariant `FI i` and a section-B stream state, the `i`-th
cap-frontier node `n` writes its first three words to section A and appends the low
`nodeWidth n` bits of its fourth word to the stream. -/

namespace CommitGolfCandidate.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim MEq arun AValid IDXw ww_same ww_ne arun_append arun_get_of_not_mem sim_setPC
  wwin_out wwin_in)
open CommitGolfCandidate.C9O (catC catC_lt catC_append)

set_option autoImplicit false

set_option maxRecDepth 65536 in
/-- The frontier node's straight part `fB`. -/
theorem fB_facts (a : AS) {n i A s : Nat} (hn : n < 512)
    (x6 : a.get .x6 = BitVec.ofNat 64 (8 * (64 + i))) (hm : a.m (64 + i) = BitVec.ofNat 64 n)
    (x8 : a.get .x8 = BitVec.ofNat 64 (8 * TDw)) (x21 : a.get .x21 = BitVec.ofNat 64 (8 * A))
    (x24 : a.get .x24 = BitVec.ofNat 64 (s % 64))
    (hA1 : TDw + 2 ^ 27 ≤ A) (hA2 : 8 * A + 2048 ≤ 2 ^ 36) (hi : 64 + i < 4096) :
    (arun a fB).m A = a.m (TDw + 4 * n) ∧ (arun a fB).m (A + 1) = a.m (TDw + 4 * n + 1) ∧
    (arun a fB).m (A + 2) = a.m (TDw + 4 * n + 2) ∧
    (∀ X, (X < A ∨ A + 3 ≤ X) → (arun a fB).m X = a.m X) ∧
    (arun a fB).get .x29 = a.m (TDw + 4 * n + 3) ∧
    (arun a fB).get .x23 = a.get .x23 ||| (a.m (TDw + 4 * n + 3) <<< (s % 64)) ∧
    (arun a fB).get .x24 = BitVec.ofNat 64 (s % 64 + C4.nodeWidth 39 46 n) ∧
    (arun a fB).get .x31 = BitVec.ofNat 64 (C4.nodeWidth 39 46 n) ∧
    (arun a fB).get .x21 = BitVec.ofNat 64 (8 * (A + 3)) ∧
    (∀ g, g ∉ [Reg.x7, .x21, .x23, .x24, .x28, .x29, .x30, .x31] → (arun a fB).get g = a.get g) := by
  have hTD : TDw = 536871428 := rfl
  have kk : n * 32 + 8 * TDw = 8 * (TDw + 4 * n) := by ring
  have e1 : A + 1 = (8 * A + 8) / 8 := by omega
  have e2 : A + 2 = (8 * A + 16) / 8 := by omega
  have hea6 : (C7.ea a .x6 0#12).toNat / 8 = 64 + i := by
    rw [ea_ofNat x6 (by norm_num) (by omega)]; omega
  have kw := width_bv n hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [fB]
    c7sym [x6, x8, x21, x24, hm, kk, C7.sx12_small, Nat.mod_mod]
  · rw [e1]; simp only [fB]
    c7sym [x6, x8, x21, x24, hm, kk, C7.sx12_small, Nat.mod_mod]
  · rw [e2]; simp only [fB]
    c7sym [x6, x8, x21, x24, hm, kk, C7.sx12_small, Nat.mod_mod]
  · intro X hX
    simp only [fB]
    c7sym [x6, x8, x21, x24, hm, kk, C7.sx12_small, Nat.mod_mod]
  · simp only [fB]
    c7sym [x6, x8, x21, x24, hm, kk, C7.sx12_small, Nat.mod_mod]
  · simp only [fB]
    c7sym [x6, x8, x21, x24, hm, kk, C7.sx12_small, Nat.mod_mod]
  · simp (disch := decide) only [fB, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
      AS.get_st8, AS.m_set, AS.m_st8]
    rw [hea6, hm, kw, x24, BitVec.ofNat_add_ofNat]
  · simp (disch := decide) only [fB, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
      AS.get_st8, AS.m_set, AS.m_st8]
    rw [hea6, hm, kw]
  · simp (disch := decide) only [fB, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
      AS.get_st8]
    rw [x21, add_ofNat12 _ _ (by norm_num)]
    exact congrArg _ (by ring)
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    exact get_of_not_mem (by simp [fB, C7.Dsts, C7.dst]; tauto)

set_option maxRecDepth 65536 in
/-- The word store `fS` when the stream fills. -/
theorem fS_facts (A : AS) {w B s : Nat} (hw : w < 64) (h64 : 64 ≤ s % 64 + w)
    (x22 : A.get .x22 = BitVec.ofNat 64 (B + 8 * (s / 64))) (x24 : A.get .x24 = BitVec.ofNat 64 (s % 64 + w))
    (x31 : A.get .x31 = BitVec.ofNat 64 w) (hB8 : B % 8 = 0) (hBs : B + 8 * (s / 64) + 8 ≤ 2 ^ 36) :
    (arun A fS).m = writeWord A.m (B / 8 + s / 64) (A.get .x23) ∧
    (arun A fS).get .x22 = BitVec.ofNat 64 (B + 8 * ((s + w) / 64)) ∧
    (arun A fS).get .x24 = BitVec.ofNat 64 ((s + w) % 64) ∧
    (arun A fS).get .x23 = BitVec.ofNat 64 ((A.get .x29).toNat / 2 ^ (64 - s % 64)) ∧
    (∀ g, g ∉ [Reg.x22, .x23, .x24, .x28] → (arun A fS).get g = A.get g) := by
  have hs1 : 1 ≤ s % 64 := by omega
  have kb : (B + 8 * (s / 64)) / 8 = B / 8 + s / 64 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [fS, C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set, AS.m_st8]
    rw [ea_ofNat x22 (by norm_num) (by omega), Nat.add_zero, kb]
  · simp (disch := decide) only [fS, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
      AS.get_st8]
    rw [x22, add_ofNat12 (B + 8 * (s / 64)) 8 (by norm_num)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · simp (disch := decide) only [fS, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
      AS.get_st8, AS.get_x0]
    rw [x24, add_m64 (s % 64 + w) h64 (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · simp (disch := decide) only [fS, C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self, AS.get_set_ne,
      AS.get_st8, AS.get_x0]
    rw [x24, add_m64 (s % 64 + w) h64 (by omega), x31, C7.sub_ofNat _ _ (by omega) (by omega),
      C7.ofNat_toNat_lt _ (by omega), show (w - (s % 64 + w - 64)) % 64 = 64 - s % 64 by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (BitVec.isLt _))]
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    exact get_of_not_mem (by simp [fS, C7.Dsts, C7.dst]; tauto)

/-- Registers one frontier node may change. -/
def fRegs : List Reg := [.x6, .x7, .x21, .x22, .x23, .x24, .x28, .x29, .x30, .x31]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1600000 in
/-- **One frontier node, exactly.** -/
theorem frOut_content (a : AS) {n i A B s V : Nat} (hn : n < 512)
    (x6 : a.get .x6 = BitVec.ofNat 64 (8 * (64 + i))) (hm : a.m (64 + i) = BitVec.ofNat 64 n)
    (x8 : a.get .x8 = BitVec.ofNat 64 (8 * TDw)) (x21 : a.get .x21 = BitVec.ofNat 64 (8 * A))
    (sc : SC B s V a) (hA1 : TDw + 2 ^ 27 ≤ A) (hA2 : 8 * A + 2048 ≤ 2 ^ 36) (hi : 64 + i < 4096)
    (hAB : 8 * A + 24 ≤ B) (hB8 : B % 8 = 0)
    (hBs : B + 8 * (s / 64) + 8 ≤ 2 ^ 36)
    (canon : (a.m (TDw + 4 * n + 3)).toNat < 2 ^ C4.nodeWidth 39 46 n) :
    (∀ k, k < 3 → (frOut a).m (A + k) = a.m (TDw + 4 * n + k)) ∧
    SC B (s + C4.nodeWidth 39 46 n) (V + 2 ^ s * (a.m (TDw + 4 * n + 3)).toNat) (frOut a) ∧
    (∀ X, X < B / 8 + s / 64 → (X < A ∨ A + 3 ≤ X) → (frOut a).m X = a.m X) ∧
    (frOut a).get .x6 = BitVec.ofNat 64 (8 * (64 + (i + 1))) ∧
    (frOut a).get .x21 = BitVec.ofNat 64 (8 * (A + 3)) ∧
    (∀ g, g ∉ fRegs → (frOut a).get g = a.get g) := by
  obtain ⟨⟨x22, x24, x25⟩, x23, vlt, smem⟩ := sc
  have hw := nodeWidth_le n
  have hw39 : 39 ≤ C4.nodeWidth 39 46 n := by unfold C4.nodeWidth; split <;> omg
  obtain ⟨c0, c1, c2, cf, c29, c23, c24, c31, c21, cO⟩ := fB_facts a hn x6 hm x8 x21 x24 hA1 hA2 hi
  rw [x23] at c23
  generalize a.m (TDw + 4 * n + 3) = v at canon c29 c23 ⊢
  generalize C4.nodeWidth 39 46 n = w at canon c24 c31 hw hw39 ⊢
  have hR := part_lt vlt
  have hk : s % 64 < 64 := Nat.mod_lt _ (by norm_num)
  rw [or_shift _ _ v hR hk] at c23
  have a1x22 : (arun a fB).get .x22 = BitVec.ofNat 64 (B + 8 * (s / 64)) := (cO .x22 (by decide)).trans x22
  have a1x25 : (arun a fB).get .x25 = BitVec.ofNat 64 64 := (cO .x25 (by decide)).trans x25
  have a1x6 : (arun a fB).get .x6 = BitVec.ofNat 64 (8 * (64 + i)) := (cO .x6 (by decide)).trans x6
  have hcond : ((arun a fB).get .x24).toNat = s % 64 + w := by rw [c24, C7.ofNat_toNat_lt _ (by omg)]
  have rec3 : ∀ k, k < 3 → (arun a fB).m (A + k) = a.m (TDw + 4 * n + k) := by
    intro k hk3
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omg) with h | h | h <;> subst h
    · simpa only [Nat.add_zero] using c0
    · exact c1
    · exact c2
  -- the pointer increment after the middle part
  have tail : ∀ M : AS, M.get .x6 = BitVec.ofNat 64 (8 * (64 + i)) →
      (arun M [.ADDI .x6 .x6 8#12]).m = M.m ∧
      (arun M [.ADDI .x6 .x6 8#12]).get .x6 = BitVec.ofNat 64 (8 * (64 + (i + 1))) ∧
      (∀ g, g ≠ .x6 → (arun M [.ADDI .x6 .x6 8#12]).get g = M.get g) := by
    intro M h6
    refine ⟨by simp [C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set], ?_, fun g hg => ?_⟩
    · simp (disch := decide) only [C7.arun_cons, C7.arun_nil, C7.astep, AS.get_set_self]
      rw [h6, add_ofNat12 _ _ (by norm_num)]
      exact congrArg _ (by ring)
    · simp (disch := decide) only [C7.arun_cons, C7.arun_nil, C7.astep]
      exact AS.get_set_ne _ _ hg
  have eF : frOut a = arun (frMid a) [.ADDI .x6 .x6 8#12] := rfl
  by_cases hf : s % 64 + w < 64
  · have eM : frMid a = arun a fB := by rw [frMid, ite_eq_left (by rw [hcond]; exact hf)]
    rw [eM] at eF
    obtain ⟨tm, t6, tO⟩ := tail (arun a fB) a1x6
    rw [eF, tm]
    refine ⟨rec3, SC.transport (a := arun a fB) ⟨⟨?_, ?_, a1x25⟩, ?_, stream_lt vlt canon, ?_⟩
        (fun g hg => tO g (by simp at hg; rcases hg with h | h | h | h <;> subst h <;> decide))
        (fun t _ => by rw [tm]),
      fun X _ hX => cf X hX, t6, by rw [tO _ (by decide)]; exact c21, fun g hg => ?_⟩
    · rw [a1x22]; exact congrArg _ (by omg)
    · rw [c24]; exact congrArg _ (by omg)
    · rw [c23, show (s + w) / 64 = s / 64 by omg, part_add]
    · intro t ht
      rw [cf _ (Or.inr (by omg)), smem t (by omg), low_word V s _ t (by omg)]
    · have hg' := hg
      simp only [fRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hg'
      rw [tO g hg'.1, cO g (by clear * - hg'; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto)]
  · have h64 : 64 ≤ s % 64 + w := Nat.le_of_not_lt hf
    have eM : frMid a = arun (arun a fB) fS := by rw [frMid, ite_eq_right (by rw [hcond]; exact hf)]
    rw [eM] at eF
    obtain ⟨dm, d22, d24, d23, dO⟩ := fS_facts (arun a fB) (by omg) h64 a1x22 c24 c31 hB8 hBs
    have a2x6 : (arun (arun a fB) fS).get .x6 = BitVec.ofNat 64 (8 * (64 + i)) := (dO .x6 (by decide)).trans a1x6
    obtain ⟨tm, t6, tO⟩ := tail (arun (arun a fB) fS) a2x6
    rw [eF, tm]
    have hBJ : A + 3 ≤ B / 8 := by omg
    refine ⟨?_, SC.transport (a := arun (arun a fB) fS) ⟨⟨d22, d24, ?_⟩, ?_, stream_lt vlt canon, ?_⟩
        (fun g hg => tO g (by simp at hg; rcases hg with h | h | h | h <;> subst h <;> decide))
        (fun t _ => by rw [tm]), ?_, t6, ?_, fun g hg => ?_⟩
    · intro k hk3
      rw [dm, ww_ne _ _ (by omg), rec3 k hk3]
    · exact (dO .x25 (by decide)).trans a1x25
    · rw [d23, c29, show 64 * ((s + w) / 64) = 64 * (s / 64) + 64 by omg, pow_add, ← Nat.div_div_eq_div_mul,
        part_add, high_part hR (by omg)]
    · intro t ht
      rw [dm]
      by_cases ht' : t < s / 64
      · rw [ww_ne _ _ (by omg), cf _ (Or.inr (by omg)), smem t ht', low_word V s _ t (by omg)]
      · have e : t = s / 64 := by omg
        subst e
        rw [ww_same, c23, part_add]
    · intro X hX hX'
      rw [dm, ww_ne _ _ (by omg), cf X hX']
    · rw [tO _ (by decide), dO _ (by decide)]; exact c21
    · have hg' := hg
      simp only [fRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hg'
      rw [tO g hg'.1, dO g (by clear * - hg'; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto),
        cO g (by clear * - hg'; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto)]

end CommitGolfCandidate.C8
