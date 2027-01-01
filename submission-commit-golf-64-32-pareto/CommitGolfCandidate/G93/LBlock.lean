import CommitGolfCandidate.G93.Root
import CommitGolfCandidate.C18.CapHonest

/-! # P93 permutation cap: flag-guarded window blocks and canonical children. -/
namespace G93
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open GradedParent.P93 (capWindow capChild)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem canonical_of_w2 {v : BitVec 256} (h : v.toNat / 2 ^ 128 % 2 ^ 64 < 2 ^ 46) :
    GradedParent.C2.T.Rows.Canonical v := by
  apply GradedParent.C2.T.Rows.canonical_of_lt
  unfold GradedParent.C2.T.swapW23
  rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq]
  have i1 := (v.extractLsb' 192 64 ++ v.extractLsb' 0 128).isLt
  have e : v.toNat >>> 128 % 2 ^ 64 = v.toNat / 2 ^ 128 % 2 ^ 64 := by rw [Nat.shiftRight_eq_div_pow]
  rw [e]
  apply Nat.or_lt_two_pow
  · calc v.toNat / 2 ^ 128 % 2 ^ 64 * 2 ^ 192 < 2 ^ 46 * 2 ^ 192 := by
          apply Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = 2 ^ 238 := by norm_num
  · exact lt_of_lt_of_le i1 (by norm_num)

theorem canonical_of_small {s : MachineState} {k : Nat} (sm : Small s) (lo : 128 ≤ k) (hk : k < 1024) :
    GradedParent.C2.T.Rows.Canonical (value s k) := by
  apply canonical_of_w2
  have b := sm k lo hk
  unfold value
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.1]
  exact b.2

theorem lblock_run (o : Oracle) {s : MachineState} {p F : Nat} {ra : Reg} {A off0 nc level D N0 : Nat}
    (hnc : nc ≤ 5) (hl : 1 ≤ level ∧ level ≤ 3) (pc : At p s) (hF : F < 1024) (hq : p + (4 * nc + 40) < 15367)
    (head : covers p [.LBU .x1 .x0 (BitVec.ofNat 12 (1024 + F)), .BEQ .x1 .x0 (BitVec.ofNat 13 (4 * (4 * nc + 39)))] = true)
    (code : covers (p + 2) (lBody ra off0 nc (2 ^ (level - 1)) D) = true)
    (n1 : ra ≠ .x1) (rA : s.getReg ra = bv A) (hsrc : A + off0 = addr N0) (alA : A % 8 = 0) (al0 : off0 % 8 = 0)
    (mA : A + 2048 ≤ 68719476736) (ho : off0 + 160 ≤ 2048) (lo : 456 ≤ addr N0) (hN : N0 + 5 ≤ 1024)
    (hD : D < 60) (r9 : s.getReg .x9 = bv 16384) (r5 : s.getReg .x5 = 0) (r11 : s.getReg .x11 = 200)
    (r13 : s.getReg .x13 = 1) :
    ∃ t L, Reach o s t L ∧ At (p + (4 * nc + 40)) t ∧
      (∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x12 → t.getReg r = s.getReg r) ∧
      (∀ c, c % 8 = 0 → c + 8 ≤ W64 → 456 ≤ c → (c + 8 ≤ addr D ∨ addr D + 32 ≤ c) →
        t.getMem (bv c) = s.getMem (bv c)) ∧
      (flag s F ≠ 0 → ∃ y, PublicRow.permutation (capWindow level (lcs s N0 nc)) y ∈ L ∧
        value t D = C18.capTop y) := by
  have hd : covers p ([Instr.LBU .x1 .x0 (BitVec.ofNat 12 (1024 + F))] ++
      [Instr.BEQ .x1 .x0 (BitVec.ofNat 13 (4 * (4 * nc + 39)))]) = true := head
  obtain ⟨c1, c2⟩ := (covers_append _ _ _).mp hd
  have op2 : instr (p + 1) = some (.BEQ .x1 .x0 (BitVec.ofNat 13 (4 * (4 * nc + 39)))) := (covers_at c2).1
  let l := [Instr.LBU .x1 .x0 (BitVec.ofNat 12 (1024 + F))]
  have e1 := se12 (1024 + F) (by omega)
  have s0 : s.getReg .x0 = bv 0 := rfl
  obtain ⟨r1, a1⟩ := straight (o := o) pc c1 (by sym [l, e1, s0])
  obtain ⟨u, hu⟩ : ∃ u, u = seq s l := ⟨_, rfl⟩
  rw [← hu] at r1 a1
  have ux1 : u.getReg .x1 = (flag s F).zeroExtend 64 := by
    rw [hu]; unfold flag C19B.mb; sym [l, e1, s0]; rw [Nat.zero_add]
  have ug : ∀ q, q ≠ .x1 → u.getReg q = s.getReg q := by
    intro q h; have h' := Ne.symm h; rw [hu]; sym [l, h, h']
  have um : ∀ c, u.getMem c = s.getMem c := fun c => by rw [hu]; rfl
  obtain ⟨v, rv, av, gv, mv, _⟩ := beq_to (o := o) (4 * nc + 39) (show At (p + 1) u from a1) op2
    (by omega) (by omega) (by omega)
  by_cases z : flag s F = 0
  · rw [ite_eq_left (show u.getReg .x1 = u.getReg .x0 by rw [ux1, z]; rfl)] at av
    refine ⟨v, [], r1.trans rv, by rw [show p + (4 * nc + 40) = p + 1 + (4 * nc + 39) by ring]; exact av,
      ?_, ?_, fun nz => absurd z nz⟩
    · intro q h1 _ _; rw [gv, ug q h1]
    · intro c _ _ _ _; rw [mv, um]
  · rw [ite_eq_right (show u.getReg .x1 ≠ u.getReg .x0 by rw [ux1]; exact zext_ne z)] at av
    have vs : ∀ q, q ≠ .x1 → v.getReg q = s.getReg q := fun q h => by rw [gv, ug q h]
    obtain ⟨t, L, rt, at', gt, mt, ht⟩ := lbody_run o hnc hl (show At (p + 2) v from av) code n1
      ((vs _ n1).trans rA) hsrc alA al0 mA ho lo hN hD ((vs _ (by decide)).trans r9)
      ((vs _ (by decide)).trans r5) ((vs _ (by decide)).trans r11) ((vs _ (by decide)).trans r13)
    have lcs_eq : lcs v N0 nc = lcs s N0 nc := by
      unfold lcs value; congr 1; funext k
      rw [nw_of_mem (show v.mem = s.mem from funext fun c => (mv c).trans (um c))]
    refine ⟨t, [] ++ L, r1.trans (rv.trans rt), by rw [show p + (4 * nc + 40) = p + 2 + (4 * nc + 38) by ring]; exact at',
      ?_, ?_, ?_⟩
    · intro q h1 h10 h12; rw [gt q h1 h10 h12, vs q h1]
    · intro c al hc lo' far; rw [mt c al hc lo' far, mv, um]
    · intro _
      obtain ⟨y, hy, hv⟩ := ht
      exact ⟨y, by rw [← lcs_eq]; simpa using hy, hv⟩

theorem t21_head : covers 6681 [.LBU .x1 .x0 (BitVec.ofNat 12 (1024 + 53)),
    .BEQ .x1 .x0 (BitVec.ofNat 13 (4 * (4 * 2 + 39)))] = true := by decide +kernel
theorem u_head (k : Nat) (hk : k < 4) : covers (6730 + 60 * k) [.LBU .x1 .x0 (BitVec.ofNat 12 (1024 + (16 + k))),
    .BEQ .x1 .x0 (BitVec.ofNat 13 (4 * (4 * 5 + 39)))] = true := by interval_cases k <;> decide +kernel
theorem u4_head : covers 6970 [.LBU .x1 .x0 (BitVec.ofNat 12 (1024 + 20)),
    .BEQ .x1 .x0 (BitVec.ofNat 13 (4 * (4 * 2 + 39)))] = true := by decide +kernel
theorem t21_tail : covers 6729 [.ADDI .x14 .x14 192] = true := by decide +kernel

end G93
