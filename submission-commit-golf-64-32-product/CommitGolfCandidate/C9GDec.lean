import CommitGolfCandidate.C9GCheck

/-! # C9 Phase C: what the honest split-codec proof puts in memory

`C8.c4Proof` writes section A (the 64-bit-aligned low words of every field) and section B (the
remaining bits of every field), each least significant bit first. Here: the number a bit list
denotes, the bytes and memory words of a bit list, and the generic offsets of a field inside the
two sections. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open CommitGolfCandidate.C7 CommitGolfCandidate.ShortTree CommitGolfCandidate.C2.T CommitGolfCandidate.C2.T.Rows

set_option autoImplicit false

/-! ### The number of a bit list (least significant bit first) -/

def bval : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bval bs

theorem bval_lt : ∀ bs : List Bool, bval bs < 2 ^ bs.length
  | [] => by simp [bval]
  | b :: bs => by
    have := bval_lt bs
    simp only [bval, List.length_cons, pow_succ]
    split <;> omega

theorem bval_append : ∀ xs ys : List Bool, bval (xs ++ ys) = bval xs + 2 ^ xs.length * bval ys
  | [], ys => by simp [bval]
  | x :: xs, ys => by
    simp only [List.cons_append, bval, bval_append xs ys, List.length_cons, pow_succ]
    ring

theorem bval_div2 (b : Bool) (bs : List Bool) : bval (b :: bs) / 2 = bval bs := by
  simp only [bval]; split <;> omega

theorem bval_mod2 (b : Bool) (bs : List Bool) : bval (b :: bs) % 2 = if b then 1 else 0 := by
  simp only [bval]; split <;> omega

theorem testBit_bval : ∀ (bs : List Bool) (i : Nat), bval bs / 2 ^ i % 2 = if bs.getD i false then 1 else 0
  | [], i => by simp [bval]
  | b :: bs, 0 => by simp [bval_mod2]
  | b :: bs, i + 1 => by
    rw [pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, bval_div2, testBit_bval bs i]
    rfl

theorem pow_split (x a w : Nat) (h : a ≤ w) : x % 2 ^ w = x % 2 ^ a + 2 ^ a * (x / 2 ^ a % 2 ^ (w - a)) := by
  rw [show (2 : Nat) ^ w = 2 ^ a * 2 ^ (w - a) by rw [← pow_add]; congr 1; omega, Nat.mod_mul]

theorem fieldBits_length (w : Nat) (v : Digest) : (C8.fieldBits w v).length = w := by
  simp [C8.fieldBits]

theorem fieldBits_succ (w : Nat) (v : Digest) : C8.fieldBits (w + 1) v = C8.fieldBits w v ++ [v.getLsbD w] := by
  unfold C8.fieldBits
  rw [List.range_succ, List.map_append]
  rfl

theorem bval_fieldBits (v : Digest) : ∀ w, bval (C8.fieldBits w v) = v.toNat % 2 ^ w
  | 0 => by simp [C8.fieldBits, bval, Nat.mod_one]
  | w + 1 => by
    rw [fieldBits_succ, bval_append, bval_fieldBits v w, fieldBits_length,
      pow_split v.toNat w (w + 1) (by omega), Nat.add_sub_cancel_left, pow_one]
    congr 2
    simp only [bval, Nat.mul_zero, Nat.add_zero, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (v.toNat / 2 ^ w) with h | h <;> simp [h]

theorem fieldBits_take (w a : Nat) (v : Digest) (h : a ≤ w) :
    (C8.fieldBits w v).take a = C8.fieldBits a v := by
  unfold C8.fieldBits
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem bval_wordPart (w : Nat) (v : Digest) : bval (C8.wordPart w v) = v.toNat % 2 ^ (64 * (w / 64)) := by
  unfold C8.wordPart
  rw [fieldBits_take _ _ _ (by omega), bval_fieldBits]

theorem wordPart_length (w : Nat) (v : Digest) : (C8.wordPart w v).length = 64 * (w / 64) := by
  unfold C8.wordPart
  rw [fieldBits_take _ _ _ (by omega), fieldBits_length]

theorem restPart_length (w : Nat) (v : Digest) : (C8.restPart w v).length = w - 64 * (w / 64) := by
  unfold C8.restPart
  rw [List.length_drop, fieldBits_length]

theorem bval_restPart (w : Nat) (v : Digest) :
    bval (C8.restPart w v) = v.toNat / 2 ^ (64 * (w / 64)) % 2 ^ (w - 64 * (w / 64)) := by
  have e := bval_append (C8.wordPart w v) (C8.restPart w v)
  rw [show C8.wordPart w v ++ C8.restPart w v = C8.fieldBits w v from List.take_append_drop _ _,
    bval_fieldBits, bval_wordPart, wordPart_length, pow_split v.toNat (64 * (w / 64)) w (by omega)] at e
  have hp : 0 < 2 ^ (64 * (w / 64)) := by positivity
  exact (Nat.eq_of_mul_eq_mul_left hp (by omega)).symm

/-! ### Bytes of a bit list -/

theorem bval_drop (bs : List Bool) (k : Nat) : bval (bs.drop k) = bval bs / 2 ^ k := by
  rcases Nat.lt_or_ge bs.length k with h | h
  · rw [List.drop_of_length_le (by omega), Nat.div_eq_of_lt (lt_of_lt_of_le (bval_lt bs)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rfl
  · have e := bval_append (bs.take k) (bs.drop k)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left h] at e
    have := bval_lt (bs.take k)
    rw [List.length_take, Nat.min_eq_left h] at this
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, Nat.zero_add]

theorem fold_byte (bs : List Bool) : ∀ n,
    (List.range n).foldl (fun acc i => if bs.getD i false then acc + 2 ^ i else acc) 0 = bval bs % 2 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, fold_byte bs n, List.foldl_cons, List.foldl_nil,
      pow_split (bval bs) n (n + 1) (by omega), Nat.add_sub_cancel_left, pow_one, testBit_bval]
    split <;> simp

theorem byteOfBits_eq (bs : List Bool) : C8.byteOfBits bs = BitVec.ofNat 8 (bval bs % 2 ^ 8) := by
  unfold C8.byteOfBits
  rw [fold_byte]

/-- **Every byte of `bitsToBytes`**, inside or beyond its length. -/
theorem bitsToBytes_byte (bs : List Bool) (j : Nat) :
    (C8.bitsToBytes bs)[j]?.getD 0 = BitVec.ofNat 8 (bval bs / 2 ^ (8 * j) % 2 ^ 8) := by
  unfold C8.bitsToBytes
  rcases Nat.lt_or_ge j ((bs.length + 7) / 8) with h | h
  · rw [List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some, byteOfBits_eq, bval_drop]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none,
      Nat.div_eq_of_lt (lt_of_lt_of_le (bval_lt bs) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rfl

theorem bitsToBytes_length (bs : List Bool) : (C8.bitsToBytes bs).length = (bs.length + 7) / 8 := by
  simp [C8.bitsToBytes]

/-- Eight little-endian bytes of a number make its word. -/
theorem word_of_bytes (V w : Nat) :
    (∑ j ∈ Finset.range 8, (BitVec.ofNat 8 (V / 2 ^ (8 * (8 * w + j)) % 2 ^ 8)).toNat * 2 ^ (8 * j)) =
      V / 2 ^ (64 * w) % 2 ^ 64 := by
  have e : ∀ j ∈ Finset.range 8, (BitVec.ofNat 8 (V / 2 ^ (8 * (8 * w + j)) % 2 ^ 8)).toNat * 2 ^ (8 * j) =
      V / 2 ^ (64 * w) / 2 ^ (8 * j) % 2 ^ 8 * 2 ^ (8 * j) := by
    intro j _
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num), Nat.div_div_eq_div_mul, ← pow_add]
    congr 4
    ring
  rw [Finset.sum_congr rfl e, sum_bytes]

/-! ### Fields inside the two sections -/

/-- The low part of `x + 2^m y` above `a`, below `a + b ≤ m`. -/
theorem div_mod_low (x y m a b : Nat) (h : a + b ≤ m) : (x + 2 ^ m * y) / 2 ^ a % 2 ^ b = x / 2 ^ a % 2 ^ b := by
  have e : 2 ^ m * y = 2 ^ a * (2 ^ b * (2 ^ (m - a - b) * y)) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem div_high (x y m : Nat) (h : x < 2 ^ m) (k : Nat) : (x + 2 ^ m * y) / 2 ^ (m + k) = y / 2 ^ k := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, Nat.zero_add]

/-- The low bits of `x mod 2^m` below `m` are those of `x`. -/
theorem mod_div_low (x m a b : Nat) (h : a + b ≤ m) : x % 2 ^ m / 2 ^ a % 2 ^ b = x / 2 ^ a % 2 ^ b := by
  conv_rhs => rw [← Nat.mod_add_div x (2 ^ m)]
  rw [div_mod_low _ _ _ _ _ h]

def aw (f : Nat × Digest) : Nat := 64 * (f.1 / 64)
def bw (f : Nat × Digest) : Nat := f.1 - 64 * (f.1 / 64)

def aBits (fs : List (Nat × Digest)) : List Bool := fs.flatMap fun f => C8.wordPart f.1 f.2
def bBits (fs : List (Nat × Digest)) : List Bool := fs.flatMap fun f => C8.restPart f.1 f.2

theorem aBits_cons (f : Nat × Digest) (fs : List (Nat × Digest)) : aBits (f :: fs) = C8.wordPart f.1 f.2 ++ aBits fs :=
  List.flatMap_cons
theorem bBits_cons (f : Nat × Digest) (fs : List (Nat × Digest)) : bBits (f :: fs) = C8.restPart f.1 f.2 ++ bBits fs :=
  List.flatMap_cons

theorem aBits_length : ∀ fs : List (Nat × Digest), (aBits fs).length = (fs.map aw).sum
  | [] => rfl
  | f :: fs => by rw [aBits_cons, List.length_append, wordPart_length, aBits_length fs]; rfl

theorem bBits_length : ∀ fs : List (Nat × Digest), (bBits fs).length = (fs.map bw).sum
  | [] => rfl
  | f :: fs => by rw [bBits_cons, List.length_append, restPart_length, bBits_length fs]; rfl

/-- **A section-A word of field `i`.** -/
theorem field_a : ∀ (fs : List (Nat × Digest)) (i : Nat) (f : Nat × Digest), fs[i]? = some f →
    ∀ k, k < f.1 / 64 → bval (aBits fs) / 2 ^ (((fs.take i).map aw).sum + 64 * k) % 2 ^ 64 =
      f.2.toNat / 2 ^ (64 * k) % 2 ^ 64
  | [], _, _, h, _, _ => by simp at h
  | g :: fs, 0, f, h, k, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [aBits_cons, bval_append, wordPart_length, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
      div_mod_low _ _ _ _ _ (by omega), bval_wordPart, mod_div_low _ _ _ _ (by omega)]
  | g :: fs, i + 1, f, h, k, hk => by
    simp only [List.getElem?_cons_succ] at h
    rw [aBits_cons, bval_append, wordPart_length, List.take_succ_cons, List.map_cons, List.sum_cons,
      Nat.add_assoc, show aw g = 64 * (g.1 / 64) from rfl, div_high _ _ _ (by rw [← wordPart_length g.1 g.2]; exact bval_lt _)]
    exact field_a fs i f h k hk

/-- **The section-B bits of field `i`.** -/
theorem field_b : ∀ (fs : List (Nat × Digest)) (i : Nat) (f : Nat × Digest), fs[i]? = some f →
    bval (bBits fs) / 2 ^ ((fs.take i).map bw).sum % 2 ^ (bw f) =
      f.2.toNat / 2 ^ (64 * (f.1 / 64)) % 2 ^ (bw f)
  | [], _, _, h => by simp at h
  | g :: fs, 0, f, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [bBits_cons, bval_append, restPart_length, List.take_zero, List.map_nil, List.sum_nil, pow_zero,
      Nat.div_one, show bw g = g.1 - 64 * (g.1 / 64) from rfl, Nat.add_mul_mod_self_left, bval_restPart,
      Nat.mod_mod]
  | g :: fs, i + 1, f, h => by
    simp only [List.getElem?_cons_succ] at h
    rw [bBits_cons, bval_append, restPart_length, List.take_succ_cons, List.map_cons, List.sum_cons,
      show bw g = g.1 - 64 * (g.1 / 64) from rfl, div_high _ _ _ (by rw [← restPart_length g.1 g.2]; exact bval_lt _)]
    exact field_b fs i f h

end CommitGolfCandidate.C9
