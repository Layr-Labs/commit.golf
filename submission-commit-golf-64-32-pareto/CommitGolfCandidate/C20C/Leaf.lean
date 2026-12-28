import CommitGolfCandidate.C20C.PrologueRun
import CommitGolfCandidate.C20C.Grade
set_option linter.deprecated false

/-! # C20-C. The prologue's rows and digest are the trusted leaf `Trace` and `digest` -/
namespace C20C
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 4000000

theorem extract_toNat {n : Nat} (x : BitVec n) (i m : Nat) :
    (x.extractLsb' i m).toNat = x.toNat / 2 ^ i % 2 ^ m := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem pdw_toNat (w : GradedTwoPermutation.Words 4) (Y : Nat)
    (h : ∀ k : Fin 4, (w k).toNat = Y / 2 ^ (64 * k.val) % 2 ^ 64) :
    (packDigestWords w).toNat = Y % 2 ^ 256 := by
  unfold packDigestWords
  rw [app_toNat, app_toNat, app_toNat, h ⟨0, by decide⟩, h ⟨1, by decide⟩, h ⟨2, by decide⟩,
    h ⟨3, by decide⟩]
  simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.reduceMul]
  omega

theorem pw8_toNat (w : GradedTwoPermutation.Words 8) (Y : Nat)
    (h : ∀ k : Fin 8, (w k).toNat = Y / 2 ^ (64 * k.val) % 2 ^ 64) :
    (packWords8 w).toNat = Y % 2 ^ 512 := by
  unfold packWords8
  rw [app_toNat, pdw_toNat _ Y (fun k => h ⟨k.val, by omega⟩),
    pdw_toNat _ (Y / 2 ^ 256) (fun k => by
      rw [h ⟨k.val + 4, by omega⟩, Nat.div_div_eq_div_mul, ← Nat.pow_add]
      congr 3
      show 64 * (k.val + 4) = 256 + 64 * k.val
      omega)]
  rw [show (2 : Nat) ^ 512 = 2 ^ 256 * 2 ^ 256 by norm_num, Nat.mod_mul]

theorem entryWords_toNat (e : Entry) (k : Fin 32) :
    (entryWords e k).toNat = e.toNat / 2 ^ (64 * k.val) % 2 ^ 64 := by
  unfold entryWords; rw [extract_toNat]

theorem shifted_words (E j : Nat) (k : Nat) :
    E / 2 ^ (64 * (j + k)) % 2 ^ 64 = E / 2 ^ (64 * j) / 2 ^ (64 * k) % 2 ^ 64 := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add]

theorem qin_toNat (e : Entry) : (c3pQInput (entryWords e)).toNat = e.toNat % 2 ^ 512 := by
  unfold c3pQInput
  apply pw8_toNat
  intro k
  unfold c3pQWords
  exact entryWords_toNat e _

theorem rin_toNat (e : Entry) : (c3pRInput (entryWords e)).toNat = e.toNat / 2 ^ 1536 % 2 ^ 512 := by
  unfold c3pRInput
  apply pw8_toNat
  intro k
  unfold c3pRWords
  rw [entryWords_toNat, show (1536 : Nat) = 64 * 24 from rfl, ← shifted_words]

theorem middle_toNat (e : Entry) :
    (C18.middle (entryWords e)).toNat = e.toNat / 2 ^ 512 % 2 ^ 1024 := by
  unfold C18.middle
  rw [app_toNat, pw8_toNat _ (e.toNat / 2 ^ 512) (fun k => by
      unfold C18.midA
      rw [entryWords_toNat, show 512 = 64 * 8 by rfl, ← shifted_words]),
    pw8_toNat _ (e.toNat / 2 ^ 1024) (fun k => by
      unfold C18.midB
      rw [entryWords_toNat, show 1024 = 64 * 16 by rfl, ← shifted_words]),
    show e.toNat / 2 ^ 1024 = e.toNat / 2 ^ 512 / 2 ^ 512 by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add],
    show (2 : Nat) ^ 1024 = 2 ^ 512 * 2 ^ 512 by norm_num, Nat.mod_mul]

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

theorem input_toNat (c : Compression) (i : Index) (e : Entry) (salt : BitVec 120) :
    (C18.input c i (entryWords e) salt).toNat =
      pinN (c3pQ c (entryWords e)).toNat (e.toNat / 2 ^ 512 % 2 ^ 1024) (c3pR c (entryWords e)).toNat
        (salt.toNat + 2 ^ 120 * (e.toNat / 2 ^ 1912 % 2 ^ 8))
        (i.val / 4096) ((i.val / 2 * 416 + i.val % 2 * 216) % 2 ^ 16) := by
  have hi : i.val < 2 ^ 24 := i.isLt
  have hb239 : (C18.msgByte239 (entryWords e)).toNat = e.toNat / 2 ^ 1912 % 2 ^ 8 := by
    unfold C18.msgByte239
    rw [extract_toNat, entryWords_toNat]
    change (e.toNat / 2 ^ (64 * 29) % 2 ^ 64) / 2 ^ 56 % 2 ^ 8 = _
    rw [show (2 : Nat) ^ 64 = 2 ^ 8 * 2 ^ 56 by norm_num, Nat.mod_mul_left_div_self,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, show 64 * 29 + 56 = 1912 by decide, Nat.mod_mod]
  unfold C18.input C18.retained C18.tile C18.offset C18.hi GradedParent.low240
  erw [app_toNat]
  rw [app_toNat, app_toNat, app_toNat, app_toNat, app_toNat, middle_toNat, extract_toNat,
    extract_toNat, extract_toNat, hb239, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i.val / 4096 < 2 ^ 16 by omega)]
  unfold pinN
  have q := (c3pQ c (entryWords e)).isLt
  simp only [pow_zero, Nat.div_one]
  rw [show 416 * (i.val / 2) + 216 * (i.val % 2) = i.val / 2 * 416 + i.val % 2 * 216 by ring,
    show (c3pQ c (entryWords e)).toNat % 2 ^ 240 / 2 ^ 64 % 2 ^ 176 =
      (c3pQ c (entryWords e)).toNat / 2 ^ 64 % 2 ^ 176 by omega]
  ring

theorem mask_toNat' (u : BitVec 256) : (C18.mask u).toNat = u.toNat % 2 ^ 64 := by
  unfold C18.mask C18.feed C18.lo GradedParent.low240
  rw [app_toNat, extract_toNat, extract_toNat, show (0 : BitVec 192).toNat = 0 from rfl]
  simp only [pow_zero, Nat.div_one, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd]
  omega

theorem window_toNat (i : Index) (P : Block) :
    (c3pDigestWindow i P).toNat = P.toNat / 2 ^ (64 * ((1 - i.val % 2) * 21)) % 2 ^ 256 := by
  unfold c3pDigestWindow c3pEven
  by_cases h : i.val % 2 = 0
  · rw [if_pos h, h]; unfold c3pEvenDigest; rw [extract_toNat]
  · rw [if_neg h, show i.val % 2 = 1 by omega]; unfold outputDigest; rw [extract_toNat]

theorem digest_toNat (i : Index) (P : Block) (u : BitVec 256) :
    (C18.rot i (C18.window i P ^^^ C18.mask u)).toNat = digN (i.val % 2) P.toNat (u.toNat % 2 ^ 64) := by
  have hM : u.toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have PL := P.isLt
  unfold C18.rot C18.window c3pDigestWindow
  by_cases h : c3pEven i
  · have h' : i.val % 2 = 0 := h
    simp only [h, ↓reduceIte, h']
    unfold C18.rotr c3pEvenDigest digN
    rw [app_toNat, extract_toNat, extract_toNat, BitVec.toNat_xor, extract_toNat, mask_toNat',
      xor_low _ _ hM]
    simp only [↓reduceIte, Nat.reduceMul, pow_zero, Nat.div_one]
    have X := Nat.xor_lt_two_pow (Nat.mod_lt (P.toNat / 2 ^ 1344 % 2 ^ 256) (show 2 ^ 64 > 0 by norm_num)) hM
    have e1 : P.toNat / 2 ^ 1344 % 2 ^ 256 / 2 ^ 64 % 2 ^ 192 = P.toNat / 2 ^ 1408 % 2 ^ 192 := by
      rw [show (2:Nat) ^ 256 = 2 ^ 64 * 2 ^ 192 by norm_num, Nat.mod_mul_right_div_self,
        Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mod_mod]
    have e2 : P.toNat / 2 ^ 1344 % 2 ^ 256 % 2 ^ 64 = P.toNat / 2 ^ 1344 % 2 ^ 64 :=
      Nat.mod_mod_of_dvd _ (by norm_num)
    rw [e2] at X ⊢
    omega
  · have h' : i.val % 2 = 1 := by unfold c3pEven at h; omega
    simp only [h, ↓reduceIte, h']
    unfold C18.rotl outputDigest digN
    rw [BitVec.toNat_xor, app_toNat, mask_toNat']
    simp only [extract_toNat]
    simp only [one_ne_zero, ↓reduceIte, Nat.reduceMul, pow_zero, Nat.div_one]
    set R := P.toNat % 2 ^ 256 / 2 ^ 192 % 2 ^ 64 + 2 ^ 64 * (P.toNat % 2 ^ 256 % 2 ^ 192) with hR
    rw [xor_low R _ hM]
    have e1 : P.toNat % 2 ^ 256 / 2 ^ 192 % 2 ^ 64 = P.toNat / 2 ^ 192 % 2 ^ 64 := by
      rw [show (2:Nat) ^ 256 = 2 ^ 192 * 2 ^ 64 by norm_num, Nat.mod_mul_right_div_self, Nat.mod_mod]
    have e2 : P.toNat % 2 ^ 256 % 2 ^ 192 = P.toNat % 2 ^ 192 := Nat.mod_mod_of_dvd _ (by norm_num)
    have r1 : R % 2 ^ 64 = P.toNat / 2 ^ 192 % 2 ^ 64 := by rw [hR, e1]; omega
    have r2 : R / 2 ^ 64 = P.toNat % 2 ^ 192 := by rw [hR, e1, e2]; omega
    rw [r1, r2]
/-- The prologue rows and memory are the trusted leaf trace and digest. -/
theorem leaf_of_prologue {o : Oracle} {s t : MachineState} {v D : Nat} {L : List PublicRow}
    {Pin : Block} (i : Index) (e : Entry) (S : Nat) (hS : S < 2 ^ 120)
    (Ev : ∀ k, k < 32 → (s.getMem (bv (v + 8 * k))).toNat = e.toNat / 2 ^ (64 * k) % 2 ^ 64)
    (alv : v % 8 = 0) (hv : v + 256 ≤ W64)
    (mq : PublicRow.compression (cin s v) (o.compression (cin s v)) ∈ L)
    (mr : PublicRow.compression (cin s (v + 192)) (o.compression (cin s (v + 192))) ∈ L)
    (mp : PublicRow.permutation Pin (o.permutation Pin) ∈ L)
    (PIN : Pin.toNat = pinN (o.compression (cin s v)).toNat (nw s (v + 64) 16)
        (o.compression (cin s (v + 192))).toNat (S + 2 ^ 120 * ((s.getMem (bv (v + 232))).toNat / 2 ^ 56))
        (i.val / 4096) ((i.val / 2 * 416 + i.val % 2 * 216) % 2 ^ 16))
    (DIG : nw t D 4 = digN (i.val % 2) (o.permutation Pin).toNat ((o.compression (cin s v)).toNat % 2 ^ 64)) :
    C18.Trace L o.compression o.permutation i (BitVec.ofNat 120 S) (entryWords e) ∧
      nw t D 4 = (C18.digest o.compression o.permutation i (entryWords e) (BitVec.ofNat 120 S)).toNat := by
  have NE := nw_entry s v e.toNat Ev
  have cq : cin s v = c3pQInput (entryWords e) := by
    apply BitVec.eq_of_toNat_eq
    rw [cin_nw s v alv (by omega), qin_toNat, show v = v + 8 * 0 by ring, NE 8 0 (by norm_num)]
    simp
  have cr : cin s (v + 192) = c3pRInput (entryWords e) := by
    apply BitVec.eq_of_toNat_eq
    rw [cin_nw s _ (by omega) (by omega), rin_toNat, show v + 192 = v + 8 * 24 by ring,
      NE 8 24 (by norm_num)]
  have hb239 : (s.getMem (bv (v + 232))).toNat / 2 ^ 56 = e.toNat / 2 ^ 1912 % 2 ^ 8 := by
    rw [show v + 232 = v + 8 * 29 by ring, Ev 29 (by decide)]
    rw [show (2 : Nat) ^ 64 = 2 ^ 8 * 2 ^ 56 by norm_num, Nat.mod_mul_left_div_self,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have mid : nw s (v + 64) 16 = e.toNat / 2 ^ 512 % 2 ^ 1024 := by
    rw [show v + 64 = v + 8 * 8 by ring, NE 16 8 (by norm_num)]
  have tq : PublicRow.compression (c3pQInput (entryWords e)) (c3pQ o.compression (entryWords e)) ∈ L := by
    unfold c3pQ; rw [← cq]; exact mq
  have tr : PublicRow.compression (c3pRInput (entryWords e)) (c3pR o.compression (entryWords e)) ∈ L := by
    unfold c3pR; rw [← cr]; exact mr
  have pin : Pin = C18.input o.compression i (entryWords e) (BitVec.ofNat 120 S) := by
    apply BitVec.eq_of_toNat_eq
    rw [PIN, input_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS, mid, hb239]
    unfold c3pQ c3pR
    rw [cq, cr]
    all_goals rfl
  subst pin
  refine ⟨⟨tq, tr, mp⟩, ?_⟩
  unfold C18.digest
  rw [digest_toNat, DIG]
  unfold c3pQ
  rw [cq]
  rfl

end C20C
