import CommitGolfCandidate.A93.FrontH
import CommitGolfCandidate.C20E.Decode

/-! # ACC: one honest P93 frontier entry (pc 5223 → 5223), decoder-driven.

From a decoder positioned at the field `(capW93 n, v)` (R1's `C20E.Decoder`, which builds unchanged in the
P93 tree), the frontier reader stores `v` into cap slot `n` and advances the decoder. -/
namespace A93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C20C
open C20B (fastBits slowBits proofBase slowBase)
open GradedParent GradedParent.C8 GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 2048

theorem dec_room {s : MachineState} {A Q : Nat} {fs : Fields} (h : C20E.Decoder s A Q fs)
    (present : 128 ≤ (fastBits fs).length) :
    32768 ≤ A ∧ A+32 ≤ 68719476736 ∧ 32768*8 ≤ Q ∧ 8*(Q/64)+16 ≤ 68719476736 := by
  have a := h.sep
  have b := h.lim
  have c := h.low
  unfold proofBase at c
  omega

theorem dec_field_room {s : MachineState} {A Q w : Nat} {v : Digest} {fs : Fields}
    (h : C20E.Decoder s A Q ((w,v)::fs)) (le : 128 ≤ w) :
    32768 ≤ A ∧ A+32 ≤ 68719476736 ∧ 32768*8 ≤ Q ∧ 8*(Q/64)+16 ≤ 68719476736 := by
  apply dec_room h
  rw [C20B.fast_length]
  simp only [widths,List.map_cons,List.sum_cons]
  omega

/-- P93 frontier field width of node `n` (`capW93 = cw 230 238 256`). -/
def fw (n : Nat) : Nat := if 256 ≤ n then 230 else if 128 ≤ n then 238 else 256

theorem fw_part {n : Nat} (h : 128 ≤ n) : fw n = 192 + remBits n := by
  unfold fw remBits
  rw [if_neg (show ¬ n < 128 by omega)]
  by_cases h2 : 256 ≤ n
  · rw [if_pos h2, if_neg (by omega)]
  · rw [if_neg h2, if_pos h, if_pos (by omega)]

theorem fw_full {n : Nat} (h : n < 128) : fw n = 256 := by
  unfold fw; rw [if_neg (by omega), if_neg (by omega)]

theorem nw4_of_words {s t : MachineState} {D A : Nat} (h : ∀ m, m < 4 → t.getMem (bv (D + 8 * m)) = s.getMem (bv (A + 8 * m))) :
    nw t D 4 = nw s A 4 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h0 h1 h2 h3
  simp only [nw, show D + 8 + 8 = D + 16 by ring, show D + 16 + 8 = D + 24 by ring,
    show A + 8 + 8 = A + 16 by ring, show A + 16 + 8 = A + 24 by ring]
  rw [h0, h1, show 8 * 2 = 16 by rfl, show 8 * 3 = 24 by rfl] at *
  rw [h2, h3]

theorem front_stepH (o : Oracle) {s : MachineState} {a b A Q n : Nat} {v : Digest} {fs : Fields}
    (pc : At 5223 s)
    (r20 : s.getReg .x20 = bv a) (r21 : s.getReg .x21 = bv b) (lt : a < b) (hb : b ≤ 10240) (al2 : a % 2 = 0)
    (r9 : s.getReg .x9 = bv 16384) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8 * (Q / 64))) (r23 : s.getReg .x23 = bv (Q % 64))
    (hn : (s.getHalfword (bv a)).toNat = n) (hn5 : n < 1024)
    (dec : C20E.Decoder s A Q ((fw n, v) :: fs)) (small : 128 ≤ n → w2Bound v.toNat (remBits n)) :
    ∃ t, Reach o s t [] ∧ At 5223 t ∧ t.getReg .x20 = bv (a + 2) ∧
      t.getReg .x15 = bv (A + frontBytes n) ∧
      t.getReg .x22 = bv (8 * ((Q + remBits n) / 64)) ∧ t.getReg .x23 = bv ((Q + remBits n) % 64) ∧
      (∀ q, FKept q → t.getReg q = s.getReg q) ∧ nw t (16384 + 32 * n) 4 = v.toNat ∧
      (∀ c, c % 8 = 0 → c + 8 ≤ W64 → (c + 8 ≤ 16384 + 32 * n ∨ 16384 + 32 * n + 32 ≤ c) →
        t.getMem (bv c) = s.getMem (bv c)) ∧
      C20E.Decoder t (A + frontBytes n) (Q + remBits n) fs := by
  obtain ⟨la32, hA, lq32, hQ⟩ := dec_field_room dec (by unfold fw; split <;> (try split) <;> omega)
  have lA : 49152 ≤ A := by have := dec.low; unfold proofBase at this; omega
  have aA : A % 8 = 0 := dec.align
  have lQ : 49152 * 8 ≤ Q := by have := dec.low; have := dec.sep; unfold proofBase at *; omega
  obtain ⟨u, R1, A1, y27, y26, G1, M1⟩ := queue_run o pc r20 r21 lt (by omega) (by omega) al2 r9 hn hn5
  have u20 : u.getReg .x20 = bv a := by rw [G1 _ (by decide) (by decide) (by decide)]; exact r20
  have u15 : u.getReg .x15 = bv A := by rw [G1 _ (by decide) (by decide) (by decide)]; exact r15
  have u22 : u.getReg .x22 = bv (8 * (Q / 64)) := by rw [G1 _ (by decide) (by decide) (by decide)]; exact r22
  have u23 : u.getReg .x23 = bv (Q % 64) := by rw [G1 _ (by decide) (by decide) (by decide)]; exact r23
  have dtail := dec.tail
  by_cases full : n < 128
  · rw [if_pos (by omega)] at A1
    obtain ⟨v1, R2, A2, G2, M2⟩ := low_run o A1 y26 (by omega)
    rw [if_pos full] at A2
    obtain ⟨t, R3, A3, t20, t15, G3, M3, W3⟩ := front_fullH o A2
      (by rw [G2 _ (by decide)]; exact u20) (by rw [G2 _ (by decide)]; exact y27)
      (by rw [G2 _ (by decide)]; exact u15) hn5 aA lA hA
    have rb : remBits n = 0 := by unfold remBits; rw [if_pos full]
    have fb : frontBytes n = 32 := by unfold frontBytes; rw [if_pos full]
    rw [fw_full full] at dec dtail
    have frame : ∀ c, c % 8 = 0 → c + 8 ≤ W64 → (c + 8 ≤ 16384 + 32 * n ∨ 16384 + 32 * n + 32 ≤ c) →
        t.getMem (bv c) = s.getMem (bv c) := by
      intro c al hc out; rw [M3 c al hc out, M2, M1]
    refine ⟨t, R1.trans (R2.trans R3), A3, t20, by rw [fb]; exact t15, ?_, ?_, ?_, ?_, frame, ?_⟩
    · rw [rb, Nat.add_zero, G3 _ (by decide) (by decide) (by decide), G2 _ (by decide)]; exact u22
    · rw [rb, Nat.add_zero, G3 _ (by decide) (by decide) (by decide), G2 _ (by decide)]; exact u23
    · rintro q ⟨⟨h1, _, _, _, h15, _, _⟩, h20, h26, h27⟩
      rw [G3 q h1 h15 h20, G2 q h1, G1 q h1 h26 h27]
    · rw [nw4_of_words W3]
      have e : nw v1 A 4 = nw s A 4 := nw_congr fun j _ => by rw [M2, M1]
      rw [e]; exact dec.full
    · rw [fb, rb, Nat.add_zero]
      simp only [show 256 / 64 = 4 by rfl, show 256 % 64 = 0 by rfl, Nat.add_zero] at dtail
      exact dtail.move fun z za zh low => frame z za zh (.inr (by unfold proofBase at low; omega))
  · have fb : frontBytes n = 24 := by unfold frontBytes; rw [if_neg full]
    have start : ∃ v1, Reach o u v1 [] ∧ At (if n < 256 then 5254 else 5229) v1 ∧
        (∀ q, q ≠ .x1 → v1.getReg q = u.getReg q) ∧ (∀ c, v1.getMem c = u.getMem c) := by
      by_cases mid : n < 256
      · rw [if_pos mid] at A1
        obtain ⟨v1, R2, A2, G2, M2⟩ := low_run o A1 y26 mid
        rw [if_neg full] at A2
        exact ⟨v1, R2, by rw [if_pos mid]; exact A2, G2, M2⟩
      · rw [if_neg mid] at A1
        exact ⟨u, .refl _, by rw [if_neg mid]; exact A1, fun _ _ => rfl, fun _ => rfl⟩
    obtain ⟨v1, R2, A2, G2, M2⟩ := start
    obtain ⟨t, R3, A3, t20, t15, t22, t23, G3, _, M3, w0, w1, w3, w2⟩ := front_partH o (by omega) A2
      (by rw [G2 _ (by decide)]; exact u20) (by rw [G2 _ (by decide)]; exact y27)
      (by rw [G2 _ (by decide)]; exact u15) (by rw [G2 _ (by decide)]; exact u22)
      (by rw [G2 _ (by decide)]; exact u23) hn5 aA lA hA lQ hQ
    have vm : ∀ c, v1.getMem c = s.getMem c := fun c => by rw [M2, M1]
    rw [fw_part (by omega)] at dec dtail
    have hr : remBits n < 64 := by unfold remBits; split <;> (try split) <;> omega
    have frame : ∀ c, c % 8 = 0 → c + 8 ≤ W64 → (c + 8 ≤ 16384 + 32 * n ∨ 16384 + 32 * n + 32 ≤ c) →
        t.getMem (bv c) = s.getMem (bv c) := by
      intro c al hc out; rw [M3 c al hc out, vm]
    refine ⟨t, R1.trans (R2.trans R3), A3, t20, by rw [fb]; exact t15, t22, t23, ?_, ?_, frame, ?_⟩
    · rintro q hq
      have k := hq
      obtain ⟨⟨h1, _⟩, _, h26, h27⟩ := k
      rw [G3 q hq, G2 q h1, G1 q h1 h26 h27]
    · rw [← dec.sibling hr (small (by omega)), sibP]
      simp only [nw, show 16384 + 32 * n + 8 + 8 = 16384 + 32 * n + 16 by ring,
        show 16384 + 32 * n + 16 + 8 = 16384 + 32 * n + 24 by ring]
      rw [w0, w1, w3, w2, vm, vm, vm, vm, vm]
      ring
    · rw [fb]
      simp only [show (192 + remBits n) / 64 = 3 by omega, show (192 + remBits n) % 64 = remBits n by omega] at dtail
      exact dtail.move fun z za zh low => frame z za zh (.inr (by unfold proofBase at low; omega))

end A93
