import CommitGolfCandidate.C8Spec

/-! # C9 (H4): bit strings of numbers, and the split codec's bytes from memory words

`bitsOf n v` is the low `n` bits of `v`, least significant first. A chunk list `(width, value)` has
the bit string `bitsOf (catC l).1 (catC l).2`; the codec's two sections are such chunk lists, and a
region of memory whose word `t` is `⌊V / 2^(64 t)⌋` (mod `2^64`) reads back as `bitsToBytes
(bitsOf n V)`. Everything here is plain arithmetic; the machine enters only through `getByte`. -/

namespace CommitGolfCandidate.C9O
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 CommitGolfCandidate.C8 TwoPermutationPrototype.RV64

set_option autoImplicit false

/-! ### Bit strings -/

/-- The low `n` bits of `v`, least significant first. -/
def bitsOf : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, v => decide (v % 2 = 1) :: bitsOf n (v / 2)

theorem bitsOf_length : ∀ (n v : Nat), (bitsOf n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp only [bitsOf, List.length_cons, bitsOf_length n (v / 2)]

theorem bitsOf_getElem? : ∀ (n v i : Nat), (bitsOf n v)[i]? = if i < n then some (v.testBit i) else none
  | 0, _, i => by simp [bitsOf]
  | n + 1, v, 0 => by simp [bitsOf, Nat.testBit_zero]
  | n + 1, v, i + 1 => by
    simp only [bitsOf, List.getElem?_cons_succ, bitsOf_getElem? n (v / 2) i, Nat.testBit_succ]
    by_cases h : i < n
    · simp [h]
    · simp [h, show ¬ i + 1 < n + 1 by omega]

theorem bitsOf_getD (n v i : Nat) : (bitsOf n v).getD i false = (v % 2 ^ n).testBit i := by
  rw [List.getD_eq_getElem?_getD, bitsOf_getElem?, Nat.testBit_mod_two_pow]
  by_cases h : i < n <;> simp [h]

theorem bitsOf_add : ∀ (a b v u : Nat), v < 2 ^ a → bitsOf (a + b) (v + 2 ^ a * u) = bitsOf a v ++ bitsOf b u
  | 0, b, v, u, h => by
    have : v = 0 := by simpa using h
    subst this
    simp [bitsOf]
  | a + 1, b, v, u, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ a * u := ⟨_, rfl⟩
    have e2 : 2 ^ (a + 1) * u = 2 * X := by rw [hX, pow_succ]; ring
    have h2 : v / 2 < 2 ^ a := by rw [pow_succ] at h; omega
    simp only [bitsOf, List.cons_append]
    rw [e2, show (v + 2 * X) % 2 = v % 2 by omega, show (v + 2 * X) / 2 = v / 2 + X by omega, hX,
      bitsOf_add a b (v / 2) u h2]

theorem bitsOf_mod (n v : Nat) : bitsOf n (v % 2 ^ n) = bitsOf n v := by
  have h := bitsOf_add n 0 (v % 2 ^ n) (v / 2 ^ n) (Nat.mod_lt _ (by positivity))
  rw [Nat.mod_add_div, Nat.add_zero] at h
  rw [h]
  simp [bitsOf]

theorem bitsOf_split (k m v : Nat) : bitsOf (k + m) v = bitsOf k v ++ bitsOf m (v / 2 ^ k) := by
  have h := bitsOf_add k m (v % 2 ^ k) (v / 2 ^ k) (Nat.mod_lt _ (by positivity))
  rw [Nat.mod_add_div, bitsOf_mod] at h
  exact h

/-! ### Codec fields as bit strings -/

theorem fieldBits_eq (w : Nat) (value : Digest) : fieldBits w value = bitsOf w value.toNat := by
  apply List.ext_getElem?
  intro i
  rw [bitsOf_getElem?]
  unfold fieldBits
  rw [List.getElem?_map]
  by_cases h : i < w
  · rw [List.getElem?_range h, ite_eq_left h]
    rfl
  · rw [List.getElem?_eq_none (by simpa using h), ite_eq_right h]
    rfl

theorem fieldBits_split (w : Nat) (value : Digest) :
    fieldBits w value = bitsOf (64 * (w / 64)) value.toNat ++ bitsOf (w % 64) (value.toNat / 2 ^ (64 * (w / 64))) := by
  rw [fieldBits_eq, ← bitsOf_split]
  congr 1
  omega

theorem wordPart_eq (w : Nat) (value : Digest) : wordPart w value = bitsOf (64 * (w / 64)) value.toNat := by
  unfold wordPart
  rw [fieldBits_split]
  exact List.take_left' (bitsOf_length _ _)

theorem restPart_eq (w : Nat) (value : Digest) :
    restPart w value = bitsOf (w % 64) (value.toNat / 2 ^ (64 * (w / 64))) := by
  unfold restPart
  rw [fieldBits_split]
  exact List.drop_left' (bitsOf_length _ _)

/-! ### Chunk lists -/

/-- Total width and value of a chunk list `(width, value)`, first chunk least significant. -/
def catC : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | c :: t => (c.1 + (catC t).1, c.2 % 2 ^ c.1 + 2 ^ c.1 * (catC t).2)

theorem catC_lt : ∀ (l : List (Nat × Nat)), (catC l).2 < 2 ^ (catC l).1
  | [] => by simp [catC]
  | c :: t => by
    have ih := catC_lt t
    have hm := Nat.mod_lt c.2 (show 0 < 2 ^ c.1 by positivity)
    show c.2 % 2 ^ c.1 + 2 ^ c.1 * (catC t).2 < 2 ^ (c.1 + (catC t).1)
    rw [pow_add]
    obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ c.1 := ⟨_, rfl⟩
    rw [← hA] at hm ⊢
    nlinarith

theorem flatMap_bitsOf : ∀ (l : List (Nat × Nat)), l.flatMap (fun c => bitsOf c.1 c.2) = bitsOf (catC l).1 (catC l).2
  | [] => by simp [catC, bitsOf]
  | c :: t => by
    rw [List.flatMap_cons, flatMap_bitsOf t]
    show _ = bitsOf (c.1 + (catC t).1) (c.2 % 2 ^ c.1 + 2 ^ c.1 * (catC t).2)
    rw [bitsOf_add _ _ _ _ (Nat.mod_lt _ (by positivity)), bitsOf_mod]

theorem catC_append : ∀ (l m : List (Nat × Nat)),
    catC (l ++ m) = ((catC l).1 + (catC m).1, (catC l).2 + 2 ^ (catC l).1 * (catC m).2)
  | [], m => by simp [catC]
  | c :: t, m => by
    show (c.1 + (catC (t ++ m)).1, c.2 % 2 ^ c.1 + 2 ^ c.1 * (catC (t ++ m)).2) =
      ((c.1 + (catC t).1) + (catC m).1, (c.2 % 2 ^ c.1 + 2 ^ c.1 * (catC t).2) + 2 ^ (c.1 + (catC t).1) * (catC m).2)
    rw [catC_append t m, pow_add]
    ext
    · simp only; omega
    · simp only; ring

theorem catC_single (n v : Nat) : catC [(n, v)] = (n, v % 2 ^ n) := by
  simp [catC]

theorem catC_snoc (l : List (Nat × Nat)) (n v : Nat) :
    catC (l ++ [(n, v)]) = ((catC l).1 + n, (catC l).2 + 2 ^ (catC l).1 * (v % 2 ^ n)) := by
  rw [catC_append, catC_single]

/-! ### Words of a value -/

/-- The 64-bit words `0 … k-1` of a value, as chunks. -/
def wordChunks (k : Nat) (v : Nat) : List (Nat × Nat) := (List.range k).map fun i => (64, v / 2 ^ (64 * i) % 2 ^ 64)

theorem catC_wordChunks (v : Nat) : ∀ k, catC (wordChunks k v) = (64 * k, v % 2 ^ (64 * k))
  | 0 => by simp [wordChunks, catC, Nat.mod_one]
  | k + 1 => by
    unfold wordChunks
    rw [List.range_succ, List.map_append, List.map_singleton, catC_snoc]
    have ih := catC_wordChunks v k
    unfold wordChunks at ih
    rw [ih]
    ext
    · simp only; ring
    · simp only
      rw [Nat.mod_mod, show 64 * (k + 1) = 64 * k + 64 by ring, pow_add, Nat.mod_mul]

theorem bitsOf_words (k v : Nat) : bitsOf (64 * k) v = (wordChunks k v).flatMap fun c => bitsOf c.1 c.2 := by
  rw [flatMap_bitsOf, catC_wordChunks, bitsOf_mod]

/-! ### Bytes -/

theorem fold_testBit (y : Nat) : ∀ k, (List.range k).foldl (fun acc i => if y.testBit i then acc + 2 ^ i else acc) 0 =
    y % 2 ^ k
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, fold_testBit y k]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [show 2 ^ (k + 1) = 2 ^ k * 2 by ring, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
    have h2 := Nat.mod_lt (y / 2 ^ k) (show 0 < 2 by norm_num)
    by_cases hb : y / 2 ^ k % 2 = 1
    · simp [hb]
    · have h0 : y / 2 ^ k % 2 = 0 := by omega
      simp [h0]

theorem byteOfBits_bitsOf (n v m : Nat) :
    byteOfBits ((bitsOf n v).drop m) = BitVec.ofNat 8 ((v % 2 ^ n) / 2 ^ m % 256) := by
  unfold byteOfBits
  have hf : (fun acc i => if ((bitsOf n v).drop m).getD i false = true then acc + 2 ^ i else acc) =
      (fun acc i => if ((v % 2 ^ n) / 2 ^ m).testBit i then acc + 2 ^ i else acc) := by
    funext acc i
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, bitsOf_getD,
      Nat.testBit_div_two_pow, Nat.add_comm i m]
  rw [hf, fold_testBit]
  rfl

theorem bitsToBytes_bitsOf (n v : Nat) :
    bitsToBytes (bitsOf n v) = (List.range ((n + 7) / 8)).map fun j => BitVec.ofNat 8 ((v % 2 ^ n) / 2 ^ (8 * j) % 256) := by
  unfold bitsToBytes
  rw [bitsOf_length]
  congr 1
  funext j
  exact byteOfBits_bitsOf n v (8 * j)

theorem extractByte_ofNat (X b : Nat) (hb : b < 8) :
    extractByte (BitVec.ofNat 64 X) b = BitVec.ofNat 8 (X / 2 ^ (8 * b) % 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat]
  rw [Nat.shiftRight_eq_div_pow, show b * 8 = 8 * b by ring]
  have e : (2 : Nat) ^ 64 = 2 ^ (8 * b) * 2 ^ (64 - 8 * b) := by rw [← pow_add]; congr 1; omega
  have d : 256 ∣ 2 ^ (64 - 8 * b) := by
    rw [show (256 : Nat) = 2 ^ 8 by norm_num]
    exact Nat.pow_dvd_pow 2 (by omega)
  rw [e, Nat.mod_mul_right_div_self, show (2 : Nat) ^ 8 = 256 by norm_num,
    Nat.mod_mod_of_dvd _ d, Nat.mod_mod]

/-- **A memory region read back as bytes.** If word `t` of the region holds `⌊V / 2^(64t)⌋`, its
`j`-th byte is byte `j` of `V`. -/
theorem getByte_region (st : MachineState) (W V n : Nat)
    (mem : ∀ t, 64 * t < n → memoryView st (W + t) = BitVec.ofNat 64 (V / 2 ^ (64 * t)))
    (j : Nat) (hj : 8 * j < n) :
    st.getByte (BitVec.ofNat 64 (8 * W + j)) = BitVec.ofNat 8 (V / 2 ^ (8 * j) % 256) := by
  have e : 8 * W + j = 8 * (W + j / 8) + j % 8 := by omega
  rw [e, CommitGolfCandidate.aligned_byte st (W + j / 8) (j % 8) (by omega)]
  rw [show 8 * (W + j / 8) + 8 * (j % 8 / 8) = 8 * (W + j / 8) by
    rw [Nat.div_eq_of_lt (Nat.mod_lt j (by norm_num))]; ring]
  have hm := mem (j / 8) (by omega)
  change memoryView st (W + j / 8) = _ at hm
  rw [show st.getMem (BitVec.ofNat 64 (8 * (W + j / 8))) = memoryView st (W + j / 8) from rfl, hm,
    Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 8), extractByte_ofNat _ _ (Nat.mod_lt _ (by norm_num)),
    Nat.div_div_eq_div_mul, ← pow_add, show 64 * (j / 8) + 8 * (j % 8) = 8 * j by omega]

/-- **Two regions, read back.** Section A (`nA` bits, word-aligned, value `VA`) at word `W`,
section B (`nB` bits, value `VB`) right after it: the official byte read of `nA/8 + ⌈nB/8⌉` bytes
is the codec's `bitsToBytes A ++ bitsToBytes B`. -/
theorem read_regions (st : MachineState) (W nA VA nB VB : Nat) (hA : nA % 64 = 0)
    (vA : VA < 2 ^ nA) (vB : VB < 2 ^ nB)
    (memA : ∀ t, 64 * t < nA → memoryView st (W + t) = BitVec.ofNat 64 (VA / 2 ^ (64 * t)))
    (memB : ∀ t, 64 * t < nB → memoryView st (W + nA / 64 + t) = BitVec.ofNat 64 (VB / 2 ^ (64 * t))) :
    (List.range (nA / 8 + (nB + 7) / 8)).map (fun j => st.getByte (BitVec.ofNat 64 (8 * W + j))) =
      bitsToBytes (bitsOf nA VA) ++ bitsToBytes (bitsOf nB VB) := by
  rw [List.range_add, List.map_append, List.map_map, bitsToBytes_bitsOf, bitsToBytes_bitsOf,
    Nat.mod_eq_of_lt vA, Nat.mod_eq_of_lt vB, show (nA + 7) / 8 = nA / 8 by omega]
  congr 1
  · refine List.map_congr_left fun j hj => ?_
    exact getByte_region st W VA nA memA j (by have := List.mem_range.mp hj; omega)
  · refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    show st.getByte (BitVec.ofNat 64 (8 * W + (nA / 8 + j))) = _
    rw [show 8 * W + (nA / 8 + j) = 8 * (W + nA / 64) + j by omega]
    exact getByte_region st (W + nA / 64) VB nB memB j (by omega)

end CommitGolfCandidate.C9O
