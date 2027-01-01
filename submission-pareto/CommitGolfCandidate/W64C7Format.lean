import CommitGolfCandidate.QuartetConcrete
import CommitGolfCandidate.GradedReference.C7Tag.GPaths

/-! # Pure bitstream specification for `W64-C7+d14+d8`

Single source of truth shared by:
- `W64C7Hiding` (`c7Builder : QuartetBuilder` -> `Scheme.Hiding HIDING_ERROR`),
- `W64C7Commit` (`c7HeapFrom` matches `UpperHard.c7Heap`),
- `W64C7Opening` (`opening` emits exactly `(c7Builder ...).2`, `≤ 71,472` bytes at `K=128`),
- `W64C7Check` (`check` parses `(c7Builder ...).2` uniquely with strict length & zero pad bits).
-/
namespace CommitGolfCandidate.W64C7.Format
open CommitGolf TwoPermutationPrototype TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.Sampling.Quartet
open GradedParent.C2.T

set_option Elab.async false
set_option autoImplicit false

/-- Bit widths of the `bandB` tails for `l = 6..13` (siblings at heights `d = 16,15,14,13,12,11,10,9`). -/
def tailW : List Nat := [46, 46, 43, 43, 41, 39, 38, 38]

theorem tailW_sum : tailW.sum = 334 := by decide

/-- Low `w` bits of `x` in little-endian bit order. -/
def bitsOfNat (w : Nat) (x : Nat) : List Bool :=
  (List.range w).map fun i => Nat.testBit x i

theorem bitsOfNat_length (w x : Nat) : (bitsOfNat w x).length = w := by
  simp [bitsOfNat]

/-- Pack a list of bits LSB-first into bytes, zero-padding the final byte. -/
def packBitsLE : List Bool → List Byte
  | [] => []
  | b :: rest =>
    let all := b :: rest
    let chunk := all.take 8
    let byte := (List.range chunk.length).foldl
      (fun acc i => if chunk.getD i false then acc ||| (1 <<< i) else acc) 0
    BitVec.ofNat 8 byte :: packBitsLE (all.drop 8)
termination_by bs => bs.length
decreasing_by simp

theorem packBitsLE_length (bs : List Bool) :
    (packBitsLE bs).length = (bs.length + 7) / 8 := by
  cases bs with
  | nil => simp [packBitsLE]
  | cons b rest =>
    unfold packBitsLE; dsimp only
    have ih := packBitsLE_length ((b :: rest).drop 8)
    simp only [List.length_cons, List.length_drop] at ih ⊢; omega
termination_by bs.length
decreasing_by simp

theorem bitsOfNat_inj (w a b : Nat) (ha : a < 2^w) (hb : b < 2^w)
    (heq : bitsOfNat w a = bitsOfNat w b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · have h := congrArg (fun l => l.getD i false) heq
    have hlen : i < (bitsOfNat w a).length := by simp [bitsOfNat_length, hi]
    have hlen' : i < (bitsOfNat w b).length := by simp [bitsOfNat_length, hi]
    rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen'] at h
    simpa [bitsOfNat] using h
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- Unpack bytes LSB-first into raw bits (8 per byte). -/
def unpackBytesLE (bytes : List Byte) : List Bool :=
  bytes.flatMap fun b => bitsOfNat 8 b.toNat

theorem unpackBytesLE_length (bytes : List Byte) :
    (unpackBytesLE bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => simp [unpackBytesLE]
  | cons b rest ih =>
    simp [unpackBytesLE, bitsOfNat_length, ih]; omega

private theorem foldl_or_testBit (chunk : List Bool) (i : Nat) (hi : i < 8) :
    Nat.testBit ((List.range chunk.length).foldl
      (fun acc k => if chunk.getD k false then acc ||| (1 <<< k) else acc) 0) i =
      chunk.getD i false := by
  suffices aux : ∀ n (hn : n ≤ chunk.length) (acc : Nat),
      Nat.testBit ((List.range n).foldl
        (fun a k => if chunk.getD k false then a ||| (1 <<< k) else a) acc) i =
      if i < n then (acc.testBit i || chunk.getD i false) else acc.testBit i by
    have h := aux chunk.length (le_refl _) 0
    simp only [Nat.zero_testBit, Bool.false_or] at h
    rw [h]
    by_cases hlt : i < chunk.length
    · rw [if_pos hlt]
    · rw [if_neg hlt]; exact (List.getD_eq_default _ _ (by omega)).symm
  intro n hn acc
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases hcb : chunk.getD n false <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · rw [ih (by omega)]
      by_cases hlt : i < n
      · simp [hlt, show i < n + 1 by omega]
      · by_cases heq : i = n
        · subst heq; simp only [lt_irrefl, ite_false, show i < i + 1 by omega, ite_true, hcb, Bool.or_false]
        · simp [hlt, show ¬ i < n + 1 by omega]
    · rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih (by omega)]
      by_cases hlt : i < n
      · simp [hlt, show i < n + 1 by omega, show ¬ n ≤ i by omega]
      · by_cases heq : i = n
        · subst heq; simp only [lt_irrefl, ite_false, show i < i + 1 by omega, ite_true, hcb, Bool.or_true, le_refl, decide_true, Bool.true_and, Nat.sub_self, Nat.testBit_one_zero]
        · have hbit : (decide (n ≤ i) && (1 : Nat).testBit (i - n)) = false := by
            by_cases hle : n ≤ i
            · rw [decide_eq_true hle, Bool.true_and]
              exact Nat.testBit_lt_two_pow (by
                have := Nat.one_lt_pow (show i - n ≠ 0 by omega) (by norm_num : 1 < 2); omega)
            · simp [hle]
          simp [hlt, show ¬ i < n + 1 by omega, hbit]

theorem unpackBytesLE_packBitsLE (bs : List Bool) :
    unpackBytesLE (packBitsLE bs) = bs ++ List.replicate ((8 - bs.length % 8) % 8) false := by
  cases bs with
  | nil => simp [packBitsLE, unpackBytesLE]
  | cons b rest =>
    have ih := unpackBytesLE_packBitsLE ((b :: rest).drop 8)
    unfold packBitsLE; dsimp only; rw [unpackBytesLE, List.flatMap_cons]
    change bitsOfNat 8 (BitVec.ofNat 8 _).toNat ++ unpackBytesLE (packBitsLE ((b :: rest).drop 8)) = _
    rw [ih]
    have hhead : bitsOfNat 8 (BitVec.ofNat 8 ((List.range ((b :: rest).take 8).length).foldl
        (fun acc i => if ((b :: rest).take 8).getD i false then acc ||| (1 <<< i) else acc) 0)).toNat =
        (b :: rest).take 8 ++ List.replicate (8 - ((b :: rest).take 8).length) false := by
      apply List.ext_getElem
      · simp only [bitsOfNat_length, List.length_append, List.length_replicate, List.length_take]
        omega
      · intro i h1 h2
        rw [bitsOfNat_length] at h1
        simp only [bitsOfNat, List.getElem_map, List.getElem_range, BitVec.toNat_ofNat]
        rw [Nat.testBit_mod_two_pow, decide_eq_true h1, Bool.true_and,
          foldl_or_testBit ((b :: rest).take 8) i h1]
        by_cases hlt : i < ((b :: rest).take 8).length
        · rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_left hlt]
        · rw [List.getD_eq_default _ _ (by omega), List.getElem_append_right (by omega),
            List.getElem_replicate]
    rw [hhead]
    by_cases h8 : (b :: rest).length ≤ 8
    · have hdrop : (b :: rest).drop 8 = [] := List.drop_eq_nil_of_le h8
      have htake : (b :: rest).take 8 = b :: rest := List.take_of_length_le h8
      rw [hdrop, htake]
      simp only [List.length_nil, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, List.replicate_zero, List.append_nil, List.nil_append]
      simp only [List.length_cons] at h8 ⊢
      have hmod : 8 - (rest.length + 1) = (8 - (rest.length + 1) % 8) % 8 := by omega
      rw [hmod]
    · have htake_len : ((b :: rest).take 8).length = 8 := by rw [List.length_take]; simp only [List.length_cons] at h8 ⊢; omega
      rw [htake_len, Nat.sub_self, List.replicate_zero, List.append_nil, ← List.append_assoc,
        List.take_append_drop]
      have hlen : (b :: rest).length = rest.length + 1 := rfl
      simp only [List.length_drop, List.length_cons] at h8 ⊢
      have hmod : (8 - (rest.length + 1 - 8) % 8) % 8 = (8 - (rest.length + 1) % 8) % 8 := by omega
      rw [hmod]
termination_by bs.length
decreasing_by simp

/-- Strict uniqueness: two bitstrings of the same length with identical `packBitsLE` are equal. -/
theorem packBitsLE_inj_same_len {a b : List Bool} (hlen : a.length = b.length)
    (hpack : packBitsLE a = packBitsLE b) : a = b := by
  have h := congrArg unpackBytesLE hpack
  rw [unpackBytesLE_packBitsLE, unpackBytesLE_packBitsLE, hlen] at h
  exact List.append_cancel_right h

/-- The `C7Tag` upper heap computed from a `W64` base heap (`d ≥ 15` unchanged). -/
noncomputable def c7HeapFrom (compress : Compression) (base : Nat → BitVec 256) (j : Nat) : BitVec 256 :=
  if h15 : 2^15 ≤ j then base j
  else if h8 : 2^8 ≤ j then
    let d := Nat.log2 j
    let hh : H := ⟨d - 8, by
      have hge : 8 ≤ d := by
        by_contra hc
        have : j < 2^(d + 1) := Nat.lt_log2_self
        have : 2^(d + 1) ≤ 2^8 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hlt : d ≤ 14 := by
        have hself : 2^d ≤ j := Nat.log2_self_le (by omega : j ≠ 0)
        by_contra hc
        have : 2^15 ≤ 2^d := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      omega⟩
    let r := Rows.hardKey hh 0 (Rows.c238 (c7HeapFrom compress base (2 * j)))
      (Rows.c238 (c7HeapFrom compress base (2 * j + 1)))
    Rows.hardStore hh (compress (GradedParent.C2.T.keyAt compress hh r (k hh - 1)))
  else if h1 : 1 ≤ j then
    pad238 (compress (c7HeapFrom compress base (2 * j + 1) ++ c7HeapFrom compress base (2 * j)))
  else 0
termination_by 2^15 - j
decreasing_by
  all_goals omega

def bytesOf192 (w : BitVec 192) : List Byte :=
  (List.range 24).map fun i => BitVec.ofNat 8 (w.toNat >>> (8 * i))

def pack48s : List (BitVec 48) → List Byte
  | [a, b, c, d] => bytesOf192 (d ++ c ++ b ++ a)
  | _ => []

/-- The `488`-byte fixed record prefix for one opened position:
salt (16) + 3 sibling leaves (96) + `l=0,1` (64) + `bandA` `l=2..5` bodies (96) + packed 48b tails (24)
+ `bandB` `l=6..13` low 24-byte bodies (192) = `488` bytes! -/
def c7RecPrefix (leaves : DigestTape) (heap : Nat → BitVec 256) (index : Index) (salt : BitVec 128) : Proof :=
  saltBytes salt ++
    ([1, 2, 3] : List Nat).flatMap (fun j => digestBytes (leafAt leaves (index.val ^^^ j))) ++
    (List.range 2).flatMap (fun level =>
      digestBytes (heap ((((4194304 + (index.val / 4 ^^^ 1)) / 2^level)) ^^^ 1))) ++
    (List.range 4).flatMap (fun off =>
      bytesOf192 ((heap ((((4194304 + (index.val / 4 ^^^ 1)) / 2^(2 + off))) ^^^ 1)).extractLsb' 0 192)) ++
    pack48s ((List.range 4).map (fun off =>
      ((heap ((((4194304 + (index.val / 4 ^^^ 1)) / 2^(2 + off))) ^^^ 1)).extractLsb' 192 48))) ++
    (List.range 8).flatMap (fun j =>
      bytesOf192 ((heap ((((4194304 + index.val / 4) / 2^(6 + j))) ^^^ 1)).extractLsb' 0 192))

/-- Bits of `bandB` tails for one opened position (`334` bits exact). -/
def bandBTailsBits (heap : Nat → BitVec 256) (index : Index) : List Bool :=
  (List.range 8).flatMap fun j =>
    let node := ((4194304 + index.val / 4) / 2^(6 + j)) ^^^ 1
    let w := tailW.getD j 0
    bitsOfNat w ((heap node).toNat >>> 192)

theorem bandBTailsBits_length (heap : Nat → BitVec 256) (index : Index) :
    (bandBTailsBits heap index).length = 334 := by
  simp [bandBTailsBits, bitsOfNat_length, tailW, List.range_succ]

/-- Mark table over nodes `2..511` induced by the opened `d=8` groups (`pos.val / 65536 ∈ 0..255`). -/
def markOf (ordered : List Index) (node : Nat) : Bool :=
  ordered.any fun i =>
    let g := 256 + i.val / 65536
    let h := Nat.log2 node
    if h ≤ 8 then g >>> (8 - h) == node else false

/-- Sibling nodes emitted in Pass 1 (`d=8`, `256..511`, `229` bits each). -/
def capD8Nodes (ordered : List Index) : List Nat :=
  (List.range 256).map (· + 256) |>.filter fun n => !markOf ordered n && markOf ordered (n ^^^ 1)

/-- Sibling nodes emitted in Pass 2 (`d≤7`, `2..255`, `238` bits each). -/
def capHiNodes (ordered : List Index) : List Nat :=
  (List.range 254).map (· + 2) |>.filter fun n => !markOf ordered n && markOf ordered (n ^^^ 1)

/-- Full unified bitstream: `334b * K` + `229b * n8` + `238b * n7`. -/
def c7StreamBits (heap : Nat → BitVec 256) (ordered : List Index) : List Bool :=
  ordered.flatMap (bandBTailsBits heap) ++
    (capD8Nodes ordered).flatMap (fun n => bitsOfNat 229 (heap n).toNat) ++
    (capHiNodes ordered).flatMap (fun n => bitsOfNat 238 (heap n).toNat)

/-- `c7` `QuartetBuilder` matching `W64-C7+d14+d8` verbatim! -/
noncomputable def c7BuilderFrom (quads : Nat → BitVec 256) (compress : Compression) (positions : Positions)
    (salts : OpenedSalts positions) (leaves : DigestTape) : Commitment × Proof :=
  let heap := c7HeapFrom compress (upperHeapFrom quads compress)
  let ordered := positions.attach.sort (fun i j => i.val ≤ j.val)
  let records := ordered.flatMap (fun i => c7RecPrefix leaves heap i.val (salts i))
  let stream := if ordered.isEmpty then [] else packBitsLE (c7StreamBits heap (ordered.map Subtype.val))
  (heap 1, records ++ stream)

noncomputable def c7Builder : QuartetBuilder :=
  fun lookup compress positions salts leaves =>
    c7BuilderFrom (fun g => lookup g (quartetPayload leaves g)) compress positions salts leaves

theorem c7Builder_eq_from (lookup : Nat → BitVec 1024 → BitVec 256) (compress : Compression) (positions : Positions)
    (salts : OpenedSalts positions) (leaves : DigestTape) :
    c7Builder lookup compress positions salts leaves =
      c7BuilderFrom (fun g => lookup g (quartetPayload leaves g)) compress positions salts leaves := rfl

theorem c7Builder_from_congr (quads quads' : Nat → BitVec 256) (same : ∀ g < 4194304, quads g = quads' g)
    (compress : Compression) (positions : Positions) (salts : OpenedSalts positions) (leaves : DigestTape) :
    c7BuilderFrom quads compress positions salts leaves =
      c7BuilderFrom quads' compress positions salts leaves := by
  have hup : upperHeapFrom quads compress = upperHeapFrom quads' compress := by
    funext n
    exact upper_heap_from_congr quads quads' same compress n
  unfold c7BuilderFrom
  rw [hup]

end CommitGolfCandidate.W64C7.Format
