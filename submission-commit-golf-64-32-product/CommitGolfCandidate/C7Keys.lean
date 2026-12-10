import CommitGolfCandidate.C7Words

/-! # C7: the checker's key buffers and the specification's keys

The checker keeps the current compression input in the 64-byte buffer `KB` (words 320–327) and
the tagged-chain input in `S` (words 328–335). These lemmas read the specification's keys off the
machine words: `pathPair` from `KB` with the child in the half selected by the node parity,
`first h l r` after the first tag is written into the top halfword, and `cont h y` from `S` with
the continuation tag in the top halfword of the zero pad. Leaf digests are read off the reply
words of the permutation call. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false

/-- The 256-bit value held by the four words at `st`. -/
def W4 (m : Memory) (st : Nat) : BitVec 256 := packDigestWords (window m st)

theorem W4_toNat (m : Memory) (st : Nat) : (W4 m st).toNat =
    (m st).toNat + 2 ^ 64 * (m (st + 1)).toNat + 2 ^ 128 * (m (st + 2)).toNat + 2 ^ 192 * (m (st + 3)).toNat := by
  unfold W4
  rw [pdw_toNat]
  rfl

theorem W4_congr {m m' : Memory} {st : Nat} (h : ∀ i, i < 4 → m' (st + i) = m (st + i)) : W4 m' st = W4 m st := by
  unfold W4
  congr 1
  funext i
  exact h i.val i.isLt

theorem W4_of {m : Memory} {st : Nat} {y : BitVec 256} (h : ∀ i : Fin 4, m (st + i.val) = digestWords y i) :
    W4 m st = y :=
  state_eq_of_words h

theorem W4_word {m : Memory} {st : Nat} {y : BitVec 256} (h : W4 m st = y) (i : Fin 4) :
    m (st + i.val) = digestWords y i := by
  rw [← h]
  unfold W4
  rw [digest_words_pack]
  rfl

theorem W4_lt {m : Memory} {st r : Nat} (h : (m (st + 3)).toNat < 2 ^ r) : (W4 m st).toNat < 2 ^ (192 + r) :=
  pdw_lt _ h

theorem pack8 (m : Memory) (st : Nat) : packWords8 (window m st) = W4 m (st + 4) ++ W4 m st := by
  unfold packWords8 W4
  congr 2
  funext i
  show m (st + (i.val + 4)) = m (st + 4 + i.val)
  rw [Nat.add_assoc, Nat.add_comm 4]

/-- `KB` holds the child in half `q` and the sibling in the other half. -/
def KB (m : Memory) (q : Nat) (c s : BitVec 256) : Prop := W4 m (320 + 4 * q) = c ∧ W4 m (324 - 4 * q) = s

theorem pack_kb {m : Memory} {q node : Nat} {c s : BitVec 256} (hk : KB m q c s) (hq : node % 2 = q) :
    packWords8 (window m 320) = pathPair node c s := by
  rw [pack8]
  obtain ⟨h1, h2⟩ := hk
  unfold pathPair
  rcases Nat.mod_two_eq_zero_or_one node with h | h
  · rw [ite_eq_left h]
    rw [h] at hq
    subst hq
    exact congrArg₂ (· ++ ·) h2 h1
  · rw [ite_eq_right (by omega)]
    rw [h] at hq
    subst hq
    exact congrArg₂ (· ++ ·) h1 h2

/-- A value below `2^240` has a zero top halfword. -/
theorem top_tag_zero (x : BitVec 256) (hx : x.toNat < 2 ^ 240) : x.extractLsb' 240 16 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]
  rfl

theorem u_pathPair (node : Nat) (c s : BitVec 256) (hc : c.toNat < 2 ^ 240) (hs : s.toNat < 2 ^ 240) :
    U (pathPair node c s) := by
  unfold U tag rightHalf pathPair
  split
  · rw [BitVec.extractLsb'_append_eq_left]
    exact top_tag_zero _ hs
  · rw [BitVec.extractLsb'_append_eq_left]
    exact top_tag_zero _ hc

theorem c238_toNat (x : BitVec 256) (hx : x.toNat < 2 ^ 238) : (c238 x).toNat = x.toNat := by
  unfold c238
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_eq_of_lt hx]

/-- **The first key of a hardened chain**: tag `T` written into the top halfword of `KB`. -/
theorem pack_first (m : Memory) (T : BitVec 16) {lo hi : BitVec 256} (hlo : W4 m 320 = lo)
    (hhi : W4 m 324 = hi) (hl : lo.toNat < 2 ^ 238) (hh : hi.toNat < 2 ^ 238) :
    packWords8 (window (writeWord m 327 (replaceHalfword (m 327) 3 T)) 320) =
      (T ++ ((0 : BitVec 2) ++ c238 hi)) ++ ((0 : BitVec 18) ++ c238 lo) := by
  rw [pack8]
  have e1 : W4 (writeWord m 327 (replaceHalfword (m 327) 3 T)) 320 = lo := by
    rw [← hlo]
    apply W4_congr
    intro i hi
    exact ww_ne _ _ (by omega)
  rw [e1]
  apply BitVec.eq_of_toNat_eq
  have w4 := W4_toNat m 324
  rw [hhi] at w4
  have e2 := W4_toNat (writeWord m 327 (replaceHalfword (m 327) 3 T)) (320 + 4)
  simp (disch := omega) only [Nat.reduceAdd, ww_ne, ww_same, rhw3_toNat] at e2 w4
  have h46 : (m 327).toNat < 2 ^ 48 := by
    have : 2 ^ 192 * (m 327).toNat < 2 ^ 238 := by omega
    have e : (2 : Nat) ^ 238 = 2 ^ 192 * 2 ^ 46 := by norm_num
    rw [e] at this
    have := Nat.lt_of_mul_lt_mul_left this
    exact lt_trans this (by norm_num)
  rw [Nat.mod_eq_of_lt h46] at e2
  have z2 : (0 : BitVec 2).toNat = 0 := rfl
  have z18 : (0 : BitVec 18).toNat = 0 := rfl
  simp only [append_toNat, z2, z18, Nat.mul_zero, Nat.zero_add]
  rw [e2, c238_toNat _ hh, c238_toNat _ hl, w4]
  ring

/-- **The hardened first key** in `pathPair` orientation, from `KB` with canonical halves. -/
theorem pack_hardKey {m : Memory} {q node : Nat} {c s : BitVec 256} (hh : H) (hk : KB m q c s) (hq : node % 2 = q)
    (hc : c.toNat < 2 ^ 238) (hs : s.toNat < 2 ^ 238) :
    packWords8 (window (writeWord m 327 (replaceHalfword (m 327) 3 (firstTag hh))) 320) =
      hardKey hh node (c238 c) (c238 s) := by
  obtain ⟨h1, h2⟩ := hk
  unfold hardKey first
  rcases Nat.mod_two_eq_zero_or_one node with h | h
  · rw [h] at hq
    subst hq
    rw [ite_eq_left h]
    exact pack_first m _ h1 h2 hc hs
  · rw [h] at hq
    subst hq
    rw [ite_eq_right (by omega)]
    exact pack_first m _ h2 h1 hs hc

/-! ### The chain buffer -/

/-- The zero pad of `S` before a hardened level: words 332–334 zero, low 48 bits of 335 zero. -/
def Pad (m : Memory) : Prop := m 332 = 0#64 ∧ m 333 = 0#64 ∧ m 334 = 0#64 ∧ (m 335).toNat % 2 ^ 48 = 0

/-- The continuation pad of height `h` in the high half of `S`. -/
def ChainPad (m : Memory) (h : H) : Prop :=
  m 332 = 0#64 ∧ m 333 = 0#64 ∧ m 334 = 0#64 ∧ (m 335).toNat = 2 ^ 48 * (contTag h).toNat

theorem chainPad_of {m : Memory} (hp : Pad m) (h : H) :
    ChainPad (writeWord m 335 (replaceHalfword (m 335) 3 (contTag h))) h := by
  obtain ⟨a, b, c, d⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ww_ne _ _ (by omega)]; exact a
  · rw [ww_ne _ _ (by omega)]; exact b
  · rw [ww_ne _ _ (by omega)]; exact c
  · rw [ww_same, rhw3_toNat, d, Nat.zero_add]

theorem chainPad_congr {m m' : Memory} {h : H} (hp : ChainPad m h) (e : ∀ X, 332 ≤ X → X < 336 → m' X = m X) :
    ChainPad m' h := by
  obtain ⟨a, b, c, d⟩ := hp
  exact ⟨(e _ (by omega) (by omega)).trans a, (e _ (by omega) (by omega)).trans b,
    (e _ (by omega) (by omega)).trans c, by rw [e _ (by omega) (by omega)]; exact d⟩

theorem pad_congr {m m' : Memory} (hp : Pad m) (e : ∀ X, 332 ≤ X → X < 335 → m' X = m X)
    (e5 : (m' 335).toNat % 2 ^ 48 = 0) : Pad m' := by
  obtain ⟨a, b, c, -⟩ := hp
  exact ⟨(e _ (by omega) (by omega)).trans a, (e _ (by omega) (by omega)).trans b,
    (e _ (by omega) (by omega)).trans c, e5⟩

theorem W4_pad {m : Memory} {h : H} (hp : ChainPad m h) : W4 m 332 = pad h := by
  apply BitVec.eq_of_toNat_eq
  obtain ⟨a, b, c, d⟩ := hp
  have e := W4_toNat m 332
  simp only [Nat.reduceAdd] at e
  rw [e, a, b, c, d]
  unfold pad
  rw [append_toNat]
  have z : (0 : BitVec 240).toNat = 0 := rfl
  have z64 : (0#64 : Word).toNat = 0 := rfl
  rw [z, z64]
  ring

/-- **The continuation key**: `S` holds `cont h y`. -/
theorem pack_cont {m : Memory} {h : H} {y : BitVec 256} (hp : ChainPad m h) (hy : W4 m 328 = y) :
    packWords8 (window m 328) = cont h y := by
  rw [pack8, hy, show (328 + 4 : Nat) = 332 from rfl, W4_pad hp]
  rfl

/-! ### Leaf digests from the permutation reply -/

theorem reply_window (y : BitVec 1600) (o : Nat) (ho : o + 4 ≤ 25) (i : Fin 4) :
    replyWords y ⟨o + i.val, by omega⟩ = digestWords (y.extractLsb' (64 * o) 256) i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [replyWords, digestWords, BitVec.getLsbD_extractLsb']
  rw [show 64 * (o + i.val) + j = 64 * o + (64 * i.val + j) by ring]
  have : 64 * i.val + j < 256 := by omega
  simp only [hj, this, decide_true, Bool.true_and]

theorem reply_even (y : Block) (i : Fin 4) :
    replyWords y ⟨21 + i.val, by omega⟩ = digestWords (c3pEvenDigest y) i :=
  reply_window y 21 (by norm_num) i

theorem reply_odd (y : Block) (i : Fin 4) :
    replyWords y ⟨0 + i.val, by omega⟩ = digestWords (outputDigest y) i :=
  reply_window y 0 (by norm_num) i

end CommitGolfCandidate.C7
