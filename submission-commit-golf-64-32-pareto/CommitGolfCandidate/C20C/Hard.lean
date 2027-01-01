import CommitGolfCandidate.C20C.Tail
set_option linter.deprecated false

/-! # C20-C. The level-1 tail and the hardened tail (tagged first key, continuation chain) -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp GradedParent
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option maxHeartbeats 8000000

/-- Keys of a continuation chain: `ck 0 = k0`, then the previous reply under the pad value `P`. -/
def ck (f : BitVec 512 → BitVec 256) (P : Nat) (k0 : BitVec 512) : Nat → BitVec 512
  | 0 => k0
  | j + 1 => BitVec.ofNat 512 ((f (ck f P k0 j)).toNat + 2 ^ 256 * P)

def ckRows (f : BitVec 512 → BitVec 256) (P : Nat) (k0 : BitVec 512) (n : Nat) : List PublicRow :=
  (List.range n).map fun j => .compression (ck f P k0 j) (f (ck f P k0 j))

theorem chain_run {o : Oracle} {P : Nat} {k0 : BitVec 512} (hP : P < 2 ^ 256) (n : Nat) :
    ∀ (s : MachineState) (p j : Nat), At p s → covers p (List.replicate n .ECALL) = true →
      s.getReg .x5 = 0 → s.getReg .x11 = 64 → s.getReg .x13 = 0 → s.getReg .x10 = bv 128 →
      s.getReg .x12 = bv 128 → nw s 160 4 = P →
      nw s 128 4 = (o.compression (ck o.compression P k0 j)).toNat →
      ∃ t, Reach o s t ((List.range n).map fun i =>
          .compression (ck o.compression P k0 (j + 1 + i))
            (o.compression (ck o.compression P k0 (j + 1 + i)))) ∧ At (p + n) t ∧
        nw t 128 4 = (o.compression (ck o.compression P k0 (j + n))).toNat ∧
        (∀ q, t.getReg q = s.getReg q) ∧
        (∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ 128 ∨ 160 ≤ a) → t.getMem (bv a) = s.getMem (bv a)) := by
  induction n with
  | zero =>
    intro s p j pc _ _ _ _ _ _ _ cur
    exact ⟨s, .refl s, pc, cur, fun _ => rfl, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    intro s p j pc code r5 r11 r13 r10 r12 pad cur
    rw [List.replicate_succ] at code
    obtain ⟨op, rest⟩ := covers_at code
    have one : covers p [.ECALL] = true := by simp [covers, op]
    obtain ⟨s1, R1, A1, G1, N1, M1⟩ := compress_run (o := o) pc one r5 r13 r11 r10 r12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have key : cin s 128 = ck o.compression P k0 (j + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [cin_nw s 128 (by norm_num) (by norm_num), nw_split, cur, pad]
      simp only [ck, BitVec.toNat_ofNat]
      have y : @BitVec.toNat 256 (o.compression (ck o.compression P k0 j)) < 2 ^ 256 :=
        (o.compression (ck o.compression P k0 j)).isLt
      have LT : @BitVec.toNat 256 (o.compression (ck o.compression P k0 j)) + 2 ^ 256 * P < 2 ^ 512 := by
        calc _ < 2 ^ 256 + 2 ^ 256 * P := by omega
          _ = 2 ^ 256 * (P + 1) := by ring
          _ ≤ 2 ^ 256 * 2 ^ 256 := Nat.mul_le_mul_left _ (by omega)
          _ = 2 ^ 512 := by rw [← Nat.pow_add]
      exact (Nat.mod_eq_of_lt LT).symm
    rw [key] at R1 N1
    have pad1 : nw s1 160 4 = P := by
      rw [← pad]
      apply nw_congr
      intro i hi
      exact M1 _ (by omega) (by omega) (by omega)
    obtain ⟨t, R2, A2, N2, G2, M2⟩ := ih s1 (p + 1) (j + 1) A1 rest
      (by rw [G1]; exact r5) (by rw [G1]; exact r11) (by rw [G1]; exact r13)
      (by rw [G1]; exact r10) (by rw [G1]; exact r12) pad1 N1
    refine ⟨t, ?_, by rw [show p + (n + 1) = p + 1 + n by omega]; exact A2, ?_, ?_, ?_⟩
    · have R := R1.trans R2
      have E : ((List.range (n + 1)).map fun i =>
          PublicRow.compression (ck o.compression P k0 (j + 1 + i))
            (o.compression (ck o.compression P k0 (j + 1 + i)))) =
          [PublicRow.compression (ck o.compression P k0 (j + 1))
            (o.compression (ck o.compression P k0 (j + 1)))] ++
          ((List.range n).map fun i =>
            PublicRow.compression (ck o.compression P k0 (j + 1 + 1 + i))
              (o.compression (ck o.compression P k0 (j + 1 + 1 + i)))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.singleton_append, Nat.add_zero]
        congr 1
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply, show j + 1 + (i + 1) = j + 1 + 1 + i by omega]
      rw [E]; exact R
    · rw [N2, show j + 1 + n = j + (n + 1) by omega]
    · intro q; rw [G2, G1]
    · intro a al ha out
      rw [M2 a al ha out, M1 a al ha (by omega)]

theorem getMem_setHalfword6 (s : MachineState) {x b : Nat} (h : BitVec 16) (hx : x % 8 = 6)
    (hxb : x + 2 ≤ W64) (alb : b % 8 = 0) (hb : b + 8 ≤ W64) :
    (s.setHalfword (bv x) h).getMem (bv b) =
      if b = x - 6 then replaceHalfword (s.getMem (bv (x - 6))) 3 h else s.getMem (bv b) := by
  have := getMem_setHalfword_top s (A := x - 6) h (by omega) (by omega) alb hb
  rw [show x - 6 + 6 = x by omega] at this
  exact this

theorem trunc16 (t : Nat) (ht : t < 65536) : ((bv t).truncate 16).toNat = t := by
  simp only [BitVec.truncate, BitVec.toNat_setWidth, bv_toNat (show t < W64 by omega)]
  omega

/-- The level-1 tail: `x26 ← 128`, clear `[160,192)`, compress `[0,64)` into `[128,160)`. -/
def tail1 : List Instr :=
  [.ADDI .x26 .x0 128, .SD .x0 .x0 160, .SD .x0 .x0 168, .SD .x0 .x0 176, .SD .x0 .x0 184,
   .ADDI .x10 .x0 0, .ADDI .x12 .x0 128, .ECALL]

theorem tail1_run {o : Oracle} {s : MachineState} {p : Nat} (pc : At p s)
    (code : covers p tail1 = true)
    (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 64) (r13 : s.getReg .x13 = 0) :
    ∃ t, Reach o s t [.compression (cin s 0) (o.compression (cin s 0))] ∧ At (p + 8) t ∧
      nw t 128 4 = (o.compression (cin s 0)).toNat ∧
      t.getReg .x26 = bv 128 ∧ t.getReg .x10 = 0 ∧ t.getReg .x12 = bv 128 ∧
      t.getMem (bv 160) = 0 ∧ t.getMem (bv 168) = 0 ∧ t.getMem (bv 176) = 0 ∧
      t.getMem (bv 184) = 0 ∧
      (∀ q, q ≠ .x10 → q ≠ .x12 → q ≠ .x26 → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ 128 ∨ 192 ≤ a) → t.getMem (bv a) = s.getMem (bv a)) := by
  unfold tail1 at code
  obtain ⟨c1, c2⟩ := (covers_append (l := [.ADDI .x26 .x0 128, .SD .x0 .x0 160, .SD .x0 .x0 168,
    .SD .x0 .x0 176, .SD .x0 .x0 184, .ADDI .x10 .x0 0, .ADDI .x12 .x0 128]) (r := [.ECALL]) _).mp code
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at c2
  have ok : linearOK s [.ADDI .x26 .x0 128, .SD .x0 .x0 160, .SD .x0 .x0 168,
      .SD .x0 .x0 176, .SD .x0 .x0 184, .ADDI .x10 .x0 0, .ADDI .x12 .x0 128] := by
    sym [getReg_x0']
  obtain ⟨R1, A1⟩ := straight (o := o) pc c1 ok
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = seq s [.ADDI .x26 .x0 128, .SD .x0 .x0 160, .SD .x0 .x0 168,
      .SD .x0 .x0 176, .SD .x0 .x0 184, .ADDI .x10 .x0 0, .ADDI .x12 .x0 128] := ⟨_, rfl⟩
  rw [← hs1] at R1 A1
  have F : s1.getReg .x26 = bv 128 ∧ s1.getReg .x10 = bv 0 ∧ s1.getReg .x12 = bv 128 ∧
      s1.getMem (bv 160) = 0 ∧ s1.getMem (bv 168) = 0 ∧ s1.getMem (bv 176) = 0 ∧
      s1.getMem (bv 184) = 0 := by
    rw [hs1]; sym [getReg_x0']
  obtain ⟨x26v, x10v, x12v, z0, z1, z2, z3⟩ := F
  have g1 : ∀ q, q ≠ .x10 → q ≠ .x12 → q ≠ .x26 → s1.getReg q = s.getReg q := by
    intro q h10 h12 h26
    have h10' := Ne.symm h10
    have h12' := Ne.symm h12
    have h26' := Ne.symm h26
    rw [hs1]; sym [h10, h12, h26, h10', h12', h26']
  have m1 : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ 160 ∨ 192 ≤ a) → s1.getMem (bv a) = s.getMem (bv a) := by
    intro a al ha out
    rw [hs1]; sym [getReg_x0']
  obtain ⟨s2, R2, A2, G2, N2, M2⟩ := compress_run (o := o) A1 c2
    (by rw [g1 _ (by decide) (by decide) (by decide)]; exact r5)
    (by rw [g1 _ (by decide) (by decide) (by decide)]; exact r13)
    (by rw [g1 _ (by decide) (by decide) (by decide)]; exact r11) x10v x12v (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have key : cin s1 0 = cin s 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [cin_nw s1 0 (by norm_num) (by norm_num), cin_nw s 0 (by norm_num) (by norm_num)]
    apply nw_congr
    intro i hi
    exact m1 _ (by omega) (by omega) (by omega)
  rw [key] at R2 N2
  refine ⟨s2, R1.trans R2, A2, N2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [G2]; exact x26v
  · rw [G2]; exact x10v
  · rw [G2]; exact x12v
  · rw [M2 _ (by norm_num) (by norm_num) (by norm_num)]; exact z0
  · rw [M2 _ (by norm_num) (by norm_num) (by norm_num)]; exact z1
  · rw [M2 _ (by norm_num) (by norm_num) (by norm_num)]; exact z2
  · rw [M2 _ (by norm_num) (by norm_num) (by norm_num)]; exact z3
  · intro q h10 h12 h26; rw [G2]; exact g1 q h10 h12 h26
  · intro a al ha out
    rw [M2 a al ha (by omega), m1 a al ha (by omega)]

end C20C
