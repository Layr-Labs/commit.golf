import CommitGolfCandidate.C20C.PrologueRun
import CommitGolfCandidate.C20C.Grade
import CommitGolfCandidate.Graft.LeafRows
set_option linter.deprecated false

/-! # C20-C. The graft prologue's rows and digest are the two-permutation leaf (`S3Leaf`)

The salt word of the second window is `ptr + 2^64 S` with `ptr = 4152 + 256 i` (the commit-side
position tag) and `S` the 16 proof salt bytes. -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
open CommitGolfCandidate (s3First s3Second s3LeafDigest)
open CommitGolfCandidate.Graft (LeafTrace)
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 4000000

theorem extract_toNat {n : Nat} (x : BitVec n) (i m : Nat) :
    (x.extractLsb' i m).toNat = x.toNat / 2 ^ i % 2 ^ m := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- The value words in memory, read as a number. -/
theorem nw_entry (s : MachineState) (v E : Nat)
    (Ev : ∀ k, k < 32 → (s.getMem (bv (v + 8 * k))).toNat = E / 2 ^ (64 * k) % 2 ^ 64) :
    ∀ n j, j + n ≤ 32 → nw s (v + 8 * j) n = E / 2 ^ (64 * j) % 2 ^ (64 * n) := by
  intro n
  induction n with
  | zero => intro j _; simp [nw, Nat.mod_one]
  | succ n ih =>
    intro j hj
    rw [nw_succ, Ev j (by omega), show v + 8 * j + 8 = v + 8 * (j + 1) by ring, ih (j + 1) (by omega),
      show 64 * (n + 1) = 64 + 64 * n by ring, Nat.pow_add, Nat.mod_mul, Nat.div_div_eq_div_mul,
      ← Nat.pow_add, show 64 * j + 64 = 64 * (j + 1) by ring]

/-- The 256-bit salt of the second window: position tag and the 16 salt bytes. -/
def graftSalt (i : Index) (S : Nat) : BitVec 256 := BitVec.ofNat 256 (4152 + 256 * i.val + 2 ^ 64 * S)

theorem second_toNat (I S R E : Nat) (hI : I < 2 ^ 24) (hS : S < 2 ^ 128) (hR : R < 2 ^ 1600)
    (hE : E < 2 ^ 2048) :
    g2N I S R (E / 2 ^ 1344 % 2 ^ 704) =
      ((4152 + 256 * I + 2 ^ 64 * S) % 2 ^ 256 % 2 ^ 192 + R / 2 ^ 896 * 2 ^ 192 + E / 2 ^ 1344 * 2 ^ 896)
        % 2 ^ 1600 := by
  have ha : R / 2 ^ 896 < 2 ^ 704 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]; exact hR
  have hb : E / 2 ^ 1344 < 2 ^ 704 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]; exact hE
  unfold g2N
  have hx : 4152 + 256 * I + 2 ^ 64 * S < 2 ^ 192 := by omega
  rw [Nat.mod_eq_of_lt (lt_trans hx (by norm_num)), Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hb]
  generalize R / 2 ^ 896 = a at ha ⊢
  generalize E / 2 ^ 1344 = b at hb ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  ring

/-- The graft prologue's rows and memory are one two-permutation leaf evaluation. -/
theorem graft_leaf_of_prologue {o : Oracle} {s t : MachineState} {v : Nat} {L : List PublicRow}
    {P1 P2 : Block} (i : Index) (e : Entry) (S : Nat) (hS : S < 2 ^ 128)
    (Ev : ∀ k, k < 32 → (s.getMem (bv (v + 8 * k))).toNat = e.toNat / 2 ^ (64 * k) % 2 ^ 64)
    (m1 : PublicRow.permutation P1 (o.permutation P1) ∈ L)
    (m2 : PublicRow.permutation P2 (o.permutation P2) ∈ L)
    (PIN1 : P1.toNat = nw s v 25)
    (PIN2 : P2.toNat = g2N i.val S (o.permutation P1).toNat (nw s (v + 168) 11))
    (DIG : nw t 4096 4 = (o.permutation P2).toNat % 2 ^ 256) :
    LeafTrace L (graftSalt i S) e (s3LeafDigest o.permutation (graftSalt i S) e) ∧
      nw t 4096 4 = (s3LeafDigest o.permutation (graftSalt i S) e).toNat := by
  have NE := nw_entry s v e.toNat Ev
  have e1 : P1 = s3First e := by
    apply BitVec.eq_of_toNat_eq
    rw [PIN1, show v = v + 8 * 0 by ring, NE 25 0 (by norm_num)]
    unfold s3First
    rw [BitVec.toNat_ofNat]
    simp [PERMUTATION_WIDTH]
  subst e1
  have e2 : P2 = s3Second (graftSalt i S) (o.permutation (s3First e)) e := by
    apply BitVec.eq_of_toNat_eq
    rw [PIN2, show v + 168 = v + 8 * 21 by ring, NE 11 21 (by norm_num)]
    unfold s3Second graftSalt
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [PERMUTATION_WIDTH, Nat.reduceMul]
    exact second_toNat _ _ _ _ i.isLt hS (o.permutation (s3First e)).isLt e.isLt
  subst e2
  refine ⟨⟨_, _, m1, m2, rfl⟩, ?_⟩
  unfold s3LeafDigest
  rw [DIG, BitVec.toNat_ofNat]

end C20C
