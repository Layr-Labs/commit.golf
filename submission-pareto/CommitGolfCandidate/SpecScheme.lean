import CommitGolfCandidate.OctopusSpec
import CommitGolfCandidate.HardenedBinding
import CommitGolfCandidate.PermSampling
import CommitGolfCandidate.DirectHiding120

/-! Complete pure mathematical reference scheme (`treeNode`, `cap4Node`, `specOpen`,
`specCheckEval`, `specCheckQ`), bridging `OctopusSpec`, `HardenedBinding`, `PermSampling`,
and `DirectHiding120` for our hybrid Design Beta-Clean architecture:
- 2-call overwrite-mode 1600-bit permutation sponge leaf hash (`leafEHash`, salt-free)
- 3-class hardened binary compression tree (`h = 0`: `k=9, M=21`; `h = 1..11`: `k=5, M=67`;
  `h = 12..16`: `k=6, M=47`)
- 4-ary 1600-bit permutation cap (`l = 0..3`, heights `16 -> 18 -> 20 -> 22 -> 24`, full 32B)
- 3-radix proof codec (`21^9 -> 5B`, `67^15 -> 11B+3s3b`, `47^10 -> 7B`, `65,207 B` at `BATCH = 128`)
- Decoupled binding proof (`≤ q / 2^120`) combining `HardenedBinding` + `PermSampling` via union bound! -/

namespace CommitGolfCandidate
open CommitGolf OracleComp OracleSpec

/-! ### Full Canonical Hybrid Tree (`treeNode` for `h = 0..16`, `cap4Node` for `l = 0..4`) -/

/-- Binary Merkle subtree evaluation for `0 ≤ h ≤ CAP_START = 16`, `u < 2^(DEPTH - h)`. -/
def treeNode (compress : Compression) (leafFn : Nat → Digest) : Nat → Nat → Digest
  | 0, u => leafFn u
  | h + 1, u =>
      parentDigest compress (h + 1)
        (treeNode compress leafFn h (2 * u))
        (treeNode compress leafFn h (2 * u + 1))

/-- 4-ary permutation cap evaluation for `0 ≤ l ≤ 4` (heights `16, 18, 20, 22, 24`,
node counts `256, 64, 16, 4, 1`). -/
def cap4Node (perm : Perm) (base : Nat → Digest) : Nat → Nat → Digest
  | 0, u => base u
  | l + 1, u =>
      cap4Digest perm l
        (cap4Node perm base l (4 * u))
        (cap4Node perm base l (4 * u + 1))
        (cap4Node perm base l (4 * u + 2))
        (cap4Node perm base l (4 * u + 3))

/-- Canonical leaf digest function for a message and salt vector. -/
def honestLeafFn (compress : Compression) (perm : Perm) (message : Message)
    (salts : Index → Salt) (u : Nat) : Digest :=
  if h : u < LENGTH then leafDigest compress perm (salts ⟨u, h⟩) ⟨u, h⟩ (message ⟨u, h⟩) else 0

theorem honestLeafFn_clean248 (compress : Compression) (perm : Perm) (message : Message)
    (salts : Index → Salt) (u : Nat) :
    (honestLeafFn compress perm message salts u).extractLsb' 248 8 = 0#8 := by
  unfold honestLeafFn
  split_ifs
  · exact leafDigest_clean248 _ _ _ _ _
  · rfl

theorem treeNode_clean248 (compress : Compression) (leafFn : Nat → Digest)
    (hleaf : ∀ u, (leafFn u).extractLsb' 248 8 = 0#8) (h : Nat) (u : Nat) :
    (treeNode compress leafFn h u).extractLsb' 248 8 = 0#8 := by
  cases h with
  | zero => exact hleaf u
  | succ h' => exact parentDigest_clean248 compress (h' + 1) _ _

/-- Heap slot index: at height `h ∈ 0..16 ∪ {18, 20, 22, 24}`, node `u < 2^(DEPTH - h)` sits
at heap slot `2^(DEPTH - h) + u`. -/
def heapSlot (h u : Nat) : Nat := 2 ^ (DEPTH - h) + u

/-! ### Serialized 3-Radix Proof Encoding & Decoding (`specEncodeProof`, `specDecodeProof`) -/

def digestToBytes (n : Nat) (d : Digest) : List Byte :=
  (List.range n).map fun b => d.extractLsb' (8 * b) 8

def natToBytesLE (n : Nat) (v : Nat) : List Byte :=
  (List.range n).map fun b => BitVec.ofNat 8 (v / 2 ^ (8 * b))

def bytesToNatLE : List Byte → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * bytesToNatLE rest

theorem bytesToNatLE_natToBytesLE (n v : Nat) (hv : v < 2 ^ (8 * n)) :
    bytesToNatLE (natToBytesLE n v) = v := by
  induction n generalizing v with
  | zero =>
    simp only [Nat.mul_zero, pow_zero] at hv
    simp [natToBytesLE, bytesToNatLE]; omega
  | succ n ih =>
    unfold natToBytesLE
    rw [List.range_succ_eq_map, List.map_cons, bytesToNatLE]
    have hrest : (List.map (fun b => BitVec.ofNat 8 (v / 2 ^ (8 * b)))
        (List.map Nat.succ (List.range n))) = natToBytesLE n (v / 256) := by
      unfold natToBytesLE
      rw [List.map_map]
      apply List.map_congr_left
      intro b _
      simp only [Function.comp_def, Nat.mul_succ, pow_add, ← Nat.div_div_eq_div_mul]
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ (8 * b)), ← Nat.div_div_eq_div_mul]
      rfl
    rw [hrest]
    have hlt : v / 256 < 2 ^ (8 * n) := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_succ, pow_add] at hv
      have : 2 ^ 8 = 256 := by decide
      linarith
    rw [ih (v / 256) hlt]
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, BitVec.toNat_ofNat]
    omega

/-- Split a list into consecutive chunks of size at most `sz` (`sz > 0`). -/
def chunksOf {α : Type} (sz : Nat) (hsz : 0 < sz) : List α → List (List α)
  | [] => []
  | x :: rest =>
      have : ((x :: rest).drop sz).length < (x :: rest).length := by
        simp; omega
      (x :: rest).take sz :: chunksOf sz hsz ((x :: rest).drop sz)
termination_by xs => xs.length

theorem chunksOf_flatten {α : Type} (sz : Nat) (hsz : 0 < sz) (xs : List α) :
    (chunksOf sz hsz xs).flatten = xs := by
  induction xs using (chunksOf.induct sz hsz) with
  | case1 => simp [chunksOf]
  | case2 x xs' _ ih =>
    rw [chunksOf, List.flatten_cons, ih]
    exact List.take_append_drop sz (x :: xs')

theorem chunksOf_length {α : Type} (sz : Nat) (hsz : 0 < sz) (xs : List α) :
    (chunksOf sz hsz xs).length = (xs.length + sz - 1) / sz := by
  induction xs using (chunksOf.induct sz hsz) with
  | case1 =>
    simp only [chunksOf, List.length_nil, Nat.zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  | case2 x xs' _ ih =>
    rw [chunksOf, List.length_cons, ih, List.length_drop, List.length_cons]
    by_cases h : xs'.length + 1 ≤ sz
    · have hd : xs'.length + 1 - sz = 0 := by omega
      rw [hd]
      have h1 : (0 + sz - 1) / sz = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : (xs'.length + 1 + sz - 1) / sz = 1 := by
        rw [show xs'.length + 1 + sz - 1 = xs'.length + sz by omega,
          Nat.add_div_right _ hsz, Nat.div_eq_of_lt (by omega)]
      omega
    · have hsub : xs'.length + 1 + sz - 1 = (xs'.length + 1 - sz + sz - 1) + sz := by omega
      rw [hsub, Nat.add_div_right _ hsz]

/-- Canonical lower sibling predicates for the three modulus classes (`M = 21, 67, 47`). -/
def IsCanonicalLow (M : Nat) (d : Digest) : Prop :=
  d.toNat < 2 ^ 234 ∧ (d.toNat / 2 ^ 227) < M

theorem reduce21_isCanonicalLow (d : Digest) : IsCanonicalLow 21 (reduce21 d) := by
  refine ⟨reduce21_toNat_lt d, ?_⟩
  unfold reduce21 reduceMod
  rw [embedReduceMod_toNat (by decide)]
  have h1 : (reduceModKey 21 (by decide) d).1.toNat < 2 ^ 227 := (reduceModKey 21 (by decide) d).1.isLt
  rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 227), Nat.div_eq_of_lt h1, Nat.zero_add]
  exact (reduceModKey 21 (by decide) d).2.isLt

theorem reduce17_isCanonicalLow (d : Digest) : IsCanonicalLow 67 (reduce17 d) := by
  refine ⟨reduce17_toNat_lt d, ?_⟩
  unfold reduce17 reduceMod
  rw [embedReduceMod_toNat (by decide)]
  have h1 : (reduceModKey 67 (by decide) d).1.toNat < 2 ^ 227 := (reduceModKey 67 (by decide) d).1.isLt
  rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 227), Nat.div_eq_of_lt h1, Nat.zero_add]
  exact (reduceModKey 67 (by decide) d).2.isLt

theorem reduce47_isCanonicalLow (d : Digest) : IsCanonicalLow 47 (reduce47 d) := by
  refine ⟨reduce47_toNat_lt d, ?_⟩
  unfold reduce47 reduceMod
  rw [embedReduceMod_toNat (by decide)]
  have h1 : (reduceModKey 47 (by decide) d).1.toNat < 2 ^ 227 := (reduceModKey 47 (by decide) d).1.isLt
  rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 227), Nat.div_eq_of_lt h1, Nat.zero_add]
  exact (reduceModKey 47 (by decide) d).2.isLt

/-- Collect `(lowSibs, capSibs)` digests along binary (`h = 0..15`) and 4-ary (`l = 0..3`)
Octopus paths:
- `lowSibs` = binary `h = 0..15` siblings ++ 4-ary `l = 0` (`h = 16`) siblings (length `mLow active0`)
- `capSibs` = 4-ary `l = 1..3` (`h = 18, 20, 22`) siblings (length `mHigh active0`). -/
def collectSiblings (binTree capTree : Nat → Nat → Digest) (active0 : List Nat) :
    List Digest × List Digest :=
  let low := ((List.range CAP_START).flatMap fun h =>
      (sibsAt active0 h).map fun u => binTree h u) ++
    (sibs4At active0 0).map fun u => capTree 0 u
  let cap := (List.range 3).flatMap fun d =>
      (sibs4At active0 (1 + d)).map fun u => capTree (1 + d) u
  (low, cap)

private theorem list_sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ rest ih => simp [Nat.succ_mul, Nat.add_comm]

private theorem list_sum_range (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

theorem collectSiblings_low_length (binTree capTree : Nat → Nat → Digest) (active0 : List Nat) :
    (collectSiblings binTree capTree active0).1.length = mLow active0 := by
  unfold collectSiblings mLow mLow0 mLow5 mLow6
  rw [List.length_append, List.length_flatMap, List.length_map]
  have hmap : ((List.range CAP_START).map fun h => ((sibsAt active0 h).map (binTree h)).length) =
      (List.range CAP_START).map (fun h => (sibsAt active0 h).length) :=
    List.map_congr_left fun _ _ => by simp
  rw [hmap, list_sum_range]
  have hsplit : ∑ h ∈ Finset.range CAP_START, (sibsAt active0 h).length =
      (sibsAt active0 0).length +
      (∑ h ∈ Finset.Ico 1 12, (sibsAt active0 h).length) +
      (∑ h ∈ Finset.Ico 12 CAP_START, (sibsAt active0 h).length) := by
    have h1 : Finset.range CAP_START = Finset.Ico 0 1 ∪ Finset.Ico 1 12 ∪ Finset.Ico 12 CAP_START := by
      unfold CAP_START; decide
    rw [h1, Finset.sum_union (by unfold CAP_START; decide), Finset.sum_union (by decide)]
    have h0 : Finset.Ico 0 1 = {0} := by decide
    rw [h0, Finset.sum_singleton]
  rw [hsplit]; omega

theorem collectSiblings_cap_length (binTree capTree : Nat → Nat → Digest) (active0 : List Nat) :
    (collectSiblings binTree capTree active0).2.length = mHigh active0 := by
  unfold collectSiblings mHigh
  rw [List.length_flatMap]
  have hmap : ((List.range 3).map fun d => ((sibs4At active0 (1 + d)).map (capTree (1 + d))).length) =
      (List.range 3).map (fun d => (sibs4At active0 (1 + d)).length) :=
    List.map_congr_left fun _ _ => by simp
  rw [hmap, list_sum_range]
  rw [show Finset.range 3 = {0, 1, 2} by decide, show Finset.Ico 1 4 = {1, 2, 3} by decide]
  simp [add_assoc]

/-! ### Chunk Helpers (`21^9 -> 5B`, `67^15 -> 11B + 3s3b`, `47^10 -> 7B`) -/

def chunk21 (ds : List Nat) : List Byte := natToBytesLE 5 (encodeBase21 ds)
def chunkLow (ds : List Nat) : List Byte := natToBytesLE 11 (encodeBase67 ds % 2 ^ 88)
def chunkHigh (ds : List Nat) : Nat := (encodeBase67 ds / 2 ^ 88) % 256
def chunk47 (ds : List Nat) : List Byte := natToBytesLE 7 (encodeBase47 ds)

theorem chunk21_length (ds : List Nat) : (chunk21 ds).length = 5 := by simp [chunk21, natToBytesLE]
theorem chunkLow_length (ds : List Nat) : (chunkLow ds).length = 11 := by simp [chunkLow, natToBytesLE]
theorem chunk47_length (ds : List Nat) : (chunk47 ds).length = 7 := by simp [chunk47, natToBytesLE]

def fullChunksOf (sz : Nat) (hsz : 0 < sz) (xs : List Nat) : List (List Nat) :=
  chunksOf sz hsz (xs.take (sz * (xs.length / sz)))

theorem fullChunksOf_length (sz : Nat) (hsz : 0 < sz) (xs : List Nat) :
    (fullChunksOf sz hsz xs).length = xs.length / sz := by
  unfold fullChunksOf
  rw [chunksOf_length, List.length_take, Nat.min_eq_left (Nat.mul_div_le _ _)]
  have hdiv : (sz * (xs.length / sz) + sz - 1) / sz = xs.length / sz := by
    have hmul : sz * (xs.length / sz) + sz - 1 = (sz - 1) + (xs.length / sz) * sz := by
      rw [Nat.mul_comm]; omega
    rw [hmul, Nat.add_mul_div_right _ _ hsz, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  exact hdiv

def fullChunks21 (xs : List Nat) : List (List Nat) := fullChunksOf 9 (by decide) xs
def fullChunks67 (xs : List Nat) : List (List Nat) := fullChunksOf 15 (by decide) xs
def fullChunks47 (xs : List Nat) : List (List Nat) := fullChunksOf 10 (by decide) xs

private theorem flatMap_const_len {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hf : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = k * l.length := by
  rw [List.length_flatMap]
  have h1 : (l.map fun a => (f a).length) = l.map fun _ => k := List.map_congr_left hf
  rw [h1, list_sum_map_const, Nat.mul_comm]

/-- Pure functional proof encoder matching `opening` byte-for-byte (Design Beta-Clean 3-radix). -/
def specEncodeProof (ml0 ml5 : Nat) (salts : List Salt) (lowSibs capSibs : List Digest) : Proof :=
  if salts.isEmpty then []
  else
    let saltBytes := salts.flatMap fun s => natToBytesLE 14 (s.toNat % 2 ^ 112)
    let salt5 := salts.map fun s => s.toNat / 2 ^ 112
    let low28Bytes := lowSibs.flatMap fun d => digestToBytes 28 d
    let low3 := lowSibs.map fun d => (d.toNat / 2 ^ 224) % 8
    let topDigits := lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128
    let top0 := topDigits.take ml0
    let top5 := (topDigits.drop ml0).take ml5
    let top6 := topDigits.drop (ml0 + ml5)
    let c21 := fullChunks21 top0
    let c21Bytes := c21.flatMap chunk21
    let t21Bytes : List Byte := (top0.drop (9 * (top0.length / 9))).map fun d => BitVec.ofNat 8 d
    let c67 := fullChunks67 top5
    let c67Bytes := c67.flatMap chunkLow
    let t67Bytes : List Byte := (top5.drop (15 * (top5.length / 15))).map fun d => BitVec.ofNat 8 d
    let c47 := fullChunks47 top6
    let c47Bytes := c47.flatMap chunk47
    let t47Bytes : List Byte := (top6.drop (10 * (top6.length / 10))).map fun d => BitVec.ofNat 8 d
    let bits5Bytes := pack5 salt5
    let bits3Bytes := pack3 (low3 ++ c67.map chunkHigh)
    let cap32Bytes := capSibs.flatMap fun d => digestToBytes 32 d
    saltBytes ++ low28Bytes ++ c21Bytes ++ t21Bytes ++ c67Bytes ++ t67Bytes ++
      c47Bytes ++ t47Bytes ++ bits5Bytes ++ bits3Bytes ++ cap32Bytes

theorem specEncodeProof_length (ml0 ml5 : Nat) (salts : List Salt) (lowSibs capSibs : List Digest)
    (hsplit : ml0 + ml5 ≤ lowSibs.length) :
    (specEncodeProof ml0 ml5 salts lowSibs capSibs).length =
      expectedProofLen salts.length ml0 ml5 (lowSibs.length - ml0 - ml5) capSibs.length := by
  unfold specEncodeProof expectedProofLen
  cases salts with
  | nil => simp
  | cons s rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, List.length_append]
    set topDigits := lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128
    have htd : topDigits.length = lowSibs.length := List.length_map _
    have ht0 : (topDigits.take ml0).length = ml0 := by rw [List.length_take, htd]; omega
    have ht5 : ((topDigits.drop ml0).take ml5).length = ml5 := by
      rw [List.length_take, List.length_drop, htd]; omega
    have ht6 : (topDigits.drop (ml0 + ml5)).length = lowSibs.length - ml0 - ml5 := by
      rw [List.length_drop, htd]; omega
    have hs : ((s :: rest).flatMap fun x => natToBytesLE 14 (x.toNat % 2 ^ 112)).length =
        14 * (rest.length + 1) := by
      simpa only [List.length_cons] using flatMap_const_len (s :: rest)
        (fun x => natToBytesLE 14 (x.toNat % 2 ^ 112)) 14 (fun _ _ => by simp [natToBytesLE])
    have hl28 : (lowSibs.flatMap fun d => digestToBytes 28 d).length = 28 * lowSibs.length :=
      flatMap_const_len lowSibs _ 28 (fun _ _ => by simp [digestToBytes])
    have hc21 : ((fullChunks21 (topDigits.take ml0)).flatMap chunk21).length = 5 * (ml0 / 9) := by
      rw [flatMap_const_len _ _ 5 (fun _ _ => chunk21_length _), fullChunks21, fullChunksOf_length, ht0]
    have htl21 : (((topDigits.take ml0).drop (9 * ((topDigits.take ml0).length / 9))).map
        fun d => BitVec.ofNat 8 d).length = ml0 % 9 := by
      rw [List.length_map, List.length_drop, ht0]; omega
    have hc67_len : (fullChunks67 ((topDigits.drop ml0).take ml5)).length = ml5 / 15 := by
      rw [fullChunks67, fullChunksOf_length, ht5]
    have hc67 : ((fullChunks67 ((topDigits.drop ml0).take ml5)).flatMap chunkLow).length =
        11 * (ml5 / 15) := by
      rw [flatMap_const_len _ _ 11 (fun _ _ => chunkLow_length _), hc67_len]
    have htl67 : ((((topDigits.drop ml0).take ml5).drop
        (15 * (((topDigits.drop ml0).take ml5).length / 15))).map
        fun d => BitVec.ofNat 8 d).length = ml5 % 15 := by
      rw [List.length_map, List.length_drop, ht5]; omega
    have hc47 : ((fullChunks47 (topDigits.drop (ml0 + ml5))).flatMap chunk47).length =
        7 * ((lowSibs.length - ml0 - ml5) / 10) := by
      rw [flatMap_const_len _ _ 7 (fun _ _ => chunk47_length _), fullChunks47, fullChunksOf_length, ht6]
    have htl47 : (((topDigits.drop (ml0 + ml5)).drop
        (10 * ((topDigits.drop (ml0 + ml5)).length / 10))).map
        fun d => BitVec.ofNat 8 d).length = (lowSibs.length - ml0 - ml5) % 10 := by
      rw [List.length_map, List.length_drop, ht6]; omega
    have hb5 : (pack5 ((s :: rest).map fun x => x.toNat / 2 ^ 112)).length =
        (5 * (rest.length + 1) + 7) / 8 := by
      rw [pack5_length, List.length_map, List.length_cons]
    have hb3 : (pack3 ((lowSibs.map fun d => (d.toNat / 2 ^ 224) % 8) ++
          (fullChunks67 ((topDigits.drop ml0).take ml5)).map chunkHigh)).length =
        (3 * (lowSibs.length + ml5 / 15) + 7) / 8 := by
      rw [pack3_length, List.length_append, List.length_map, List.length_map, hc67_len]
    have hc32 : (capSibs.flatMap fun d => digestToBytes 32 d).length = 32 * capSibs.length :=
      flatMap_const_len capSibs _ 32 (fun _ _ => by simp [digestToBytes])
    have hml_eq : ml0 + ml5 + (lowSibs.length - ml0 - ml5) = lowSibs.length := by omega
    rw [hs, hl28, hc21, htl21, hc67, htl67, hc47, htl47, hb5, hb3, hc32, hml_eq]
    omega

/-- One leftover digit byte: rejected when `≥ M`. -/
def decodeTailDigit (M : Nat) (b : Byte) : Option Nat :=
  if b.toNat < M then some b.toNat else none

/-- Pure functional proof decoder matching `check` Phase 2 byte-for-byte (3-radix format). -/
def specDecodeProof (k ml0 ml5 ml6 mh : Nat) (proof : Proof) :
    Option (List Salt × List Digest × List Digest) :=
  if k = 0 then
    if proof.isEmpty then some ([], [], []) else none
  else
    let ml := ml0 + ml5 + ml6
    let q0 := ml0 / 9; let r0 := ml0 % 9
    let q5 := ml5 / 15; let r5 := ml5 % 15
    let q6 := ml6 / 10; let r6 := ml6 % 10
    let expLen := expectedProofLen k ml0 ml5 ml6 mh
    if proof.length ≠ expLen then none
    else
      let saltRaw := proof.take (14 * k)
      let rest1 := proof.drop (14 * k)
      let low28Raw := rest1.take (28 * ml)
      let rest2 := rest1.drop (28 * ml)
      let c21Raw := rest2.take (5 * q0)
      let rest3 := rest2.drop (5 * q0)
      let t21Raw := rest3.take r0
      let rest4 := rest3.drop r0
      let c67Raw := rest4.take (11 * q5)
      let rest5 := rest4.drop (11 * q5)
      let t67Raw := rest5.take r5
      let rest6 := rest5.drop r5
      let c47Raw := rest6.take (7 * q6)
      let rest7 := rest6.drop (7 * q6)
      let t47Raw := rest7.take r6
      let rest8 := rest7.drop r6
      let bits5Raw := rest8.take ((5 * k + 7) / 8)
      let rest9 := rest8.drop ((5 * k + 7) / 8)
      let bits3Raw := rest9.take ((3 * (ml + q5) + 7) / 8)
      let cap32Raw := rest9.drop ((3 * (ml + q5) + 7) / 8)
      match unpack5 bits5Raw k with
      | none => none
      | some salt5 =>
        match unpack3 bits3Raw (ml + q5) with
        | none => none
        | some bits3 =>
          let low3 := bits3.take ml
          let top3 := bits3.drop ml
          let salts : List Salt := (List.range k).map fun j =>
            BitVec.ofNat 117 (bytesToNatLE ((saltRaw.drop (14 * j)).take 14) + salt5.getD j 0 * 2 ^ 112)
          let dec21 : Option (List (List Nat)) :=
            (List.range q0).mapM fun ch =>
              decodeBase21 9 (bytesToNatLE ((c21Raw.drop (5 * ch)).take 5))
          match dec21 with
          | none => none
          | some d21 =>
            match t21Raw.mapM (decodeTailDigit 21) with
            | none => none
            | some tl21 =>
              let dec67 : Option (List (List Nat)) :=
                (List.range q5).mapM fun ch =>
                  decodeBase67 15 (bytesToNatLE ((c67Raw.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88)
              match dec67 with
              | none => none
              | some d67 =>
                match t67Raw.mapM (decodeTailDigit 67) with
                | none => none
                | some tl67 =>
                  let dec47 : Option (List (List Nat)) :=
                    (List.range q6).mapM fun ch =>
                      decodeBase47 10 (bytesToNatLE ((c47Raw.drop (7 * ch)).take 7))
                  match dec47 with
                  | none => none
                  | some d47 =>
                    match t47Raw.mapM (decodeTailDigit 47) with
                    | none => none
                    | some tl47 =>
                      let tops := d21.flatten ++ tl21 ++ d67.flatten ++ tl67 ++ d47.flatten ++ tl47
                      let lowSibs : List Digest := (List.range ml).map fun t =>
                        let lo224 := bytesToNatLE ((low28Raw.drop (28 * t)).take 28)
                        let rem3 := low3.getD t 0
                        let dig := tops.getD t 0
                        BitVec.ofNat 256 (lo224 + rem3 * 2 ^ 224 + dig * 2 ^ 227)
                      let capSibs : List Digest := (List.range mh).map fun t =>
                        BitVec.ofNat 256 (bytesToNatLE ((cap32Raw.drop (32 * t)).take 32))
                      some (salts, lowSibs, capSibs)

/-! ### Bottom-Up Hybrid Octopus Merge (Binary `h = 0..15` + 4-Ary `l = 0..3`) -/

/-- One pure binary level merge of `(active, vals)` consuming siblings from `sibs` for `parentH ∈ 1..16`. -/
def specMergeStep (compress : Compression) (parentH : Nat) :
    List (Nat × Digest) → List Digest → List (Nat × Digest) × List Digest
  | [], sibs => ([], sibs)
  | [(u, v)], s :: rest =>
      ([(u / 2, parentDigest compress parentH (if u % 2 = 0 then v else s) (if u % 2 = 0 then s else v))], rest)
  | [(u, v)], [] =>
      ([(u / 2, parentDigest compress parentH (if u % 2 = 0 then v else 0) (if u % 2 = 0 then 0 else v))], [])
  | (u, vu) :: (v, vv) :: rest, sibs =>
      if u % 2 = 0 ∧ v = u + 1 then
        let (nxt, rem) := specMergeStep compress parentH rest sibs
        ((u / 2, parentDigest compress parentH vu vv) :: nxt, rem)
      else
        match sibs with
        | s :: srest =>
            let (nxt, rem) := specMergeStep compress parentH ((v, vv) :: rest) srest
            ((u / 2, parentDigest compress parentH (if u % 2 = 0 then vu else s) (if u % 2 = 0 then s else vu)) :: nxt, rem)
        | [] =>
            let (nxt, rem) := specMergeStep compress parentH ((v, vv) :: rest) []
            ((u / 2, parentDigest compress parentH (if u % 2 = 0 then vu else 0) (if u % 2 = 0 then 0 else vu)) :: nxt, rem)

/-- Binary merge loop from height `h` up to `CAP_START = 16`, returning `(cur16, remainingLowSibs)`. -/
def specMergeBinGo (compress : Compression) (h : Nat) (cur : List (Nat × Digest))
    (ls : List Digest) : List (Nat × Digest) × List Digest :=
  if h ≥ CAP_START then (cur, ls)
  else
    let (nxt, ls') := specMergeStep compress (h + 1) cur ls
    specMergeBinGo compress (h + 1) nxt ls'
termination_by CAP_START - h

/-- Consume one 4-ary child slot `c` from sorted `cur`, falling back to head of `sibs`. -/
def slot4ConsumeVal (c : Nat) (cur : List (Nat × Digest)) (sibs : List Digest) :
    Digest × List (Nat × Digest) × List Digest :=
  match cur with
  | (a, v) :: t =>
      if a = c then (v, t, sibs)
      else match sibs with
           | s :: sr => (s, (a, v) :: t, sr)
           | [] => (0, (a, v) :: t, [])
  | [] =>
      match sibs with
      | s :: sr => (s, [], sr)
      | [] => (0, [], [])

/-- Collect the 4 children `{4*g, 4*g+1, 4*g+2, 4*g+3}` for group `g`. -/
def group4SplitVal (g : Nat) (cur : List (Nat × Digest)) (sibs : List Digest) :
    (Digest × Digest × Digest × Digest) × List (Nat × Digest) × List Digest :=
  let b := 4 * g
  let (d0, r0, s0) := slot4ConsumeVal b cur sibs
  let (d1, r1, s1) := slot4ConsumeVal (b + 1) r0 s0
  let (d2, r2, s2) := slot4ConsumeVal (b + 2) r1 s1
  let (d3, r3, s3) := slot4ConsumeVal (b + 3) r2 s2
  ((d0, d1, d2, d3), r3, s3)

private theorem slot4ConsumeVal_fst_map (c : Nat) (cur : List (Nat × Digest)) (sibs : List Digest) :
    (slot4ConsumeVal c cur sibs).2.1.map Prod.fst = (slot4Consume c (cur.map Prod.fst)).2 := by
  cases cur with
  | nil => cases sibs <;> rfl
  | cons p t =>
    rcases p with ⟨a, v⟩
    simp only [slot4ConsumeVal, List.map_cons, slot4Consume]
    split_ifs <;> (try cases sibs) <;> rfl

theorem group4SplitVal_fst_map (g : Nat) (cur : List (Nat × Digest)) (sibs : List Digest) :
    (group4SplitVal g cur sibs).2.1.map Prod.fst = (group4Split g (cur.map Prod.fst)).2 := by
  unfold group4SplitVal group4Split
  simp only [slot4ConsumeVal_fst_map]

theorem group4SplitVal_lt (u : Nat) (vu : Digest) (rest : List (Nat × Digest)) (sibs : List Digest) :
    (group4SplitVal (u / 4) ((u, vu) :: rest) sibs).2.1.length < ((u, vu) :: rest).length := by
  have hmap := group4SplitVal_fst_map (u / 4) ((u, vu) :: rest) sibs
  have h1 := congrArg List.length hmap
  simp only [List.length_map, List.map_cons] at h1
  rw [h1]
  simpa using group4Split_lt u (rest.map Prod.fst)

theorem group4SplitVal_sublist (g : Nat) (cur : List (Nat × Digest)) (sibs : List Digest) :
    (group4SplitVal g cur sibs).2.1.Sublist cur := by
  have hslot : ∀ c (xs : List (Nat × Digest)) (sb : List Digest),
      (slot4ConsumeVal c xs sb).2.1.Sublist xs := fun c xs sb => by
    cases xs with
    | nil => cases sb <;> simp [slot4ConsumeVal]
    | cons p t =>
      rcases p with ⟨a, v⟩
      unfold slot4ConsumeVal; dsimp only
      split_ifs
      · exact List.sublist_cons_self _ _
      · cases sb <;> exact List.Sublist.refl _
  unfold group4SplitVal
  exact ((hslot _ _ _).trans (hslot _ _ _)).trans ((hslot _ _ _).trans (hslot _ _ _))

/-- One pure 4-ary cap level merge for `l ∈ 0..3`. -/
def specMerge4Step (perm : Perm) (l : Nat) :
    List (Nat × Digest) → List Digest → List (Nat × Digest) × List Digest
  | [], sibs => ([], sibs)
  | (u, vu) :: rest, sibs =>
      let g := u / 4
      let sp := group4SplitVal g ((u, vu) :: rest) sibs
      let p := cap4Digest perm l sp.1.1 sp.1.2.1 sp.1.2.2.1 sp.1.2.2.2
      let nxt := specMerge4Step perm l sp.2.1 sp.2.2
      ((g, p) :: nxt.1, nxt.2)
termination_by cur _ => cur.length
decreasing_by
  simpa using group4SplitVal_lt u vu rest sibs

/-- 4-ary cap merge loop for `l = 0..4` (`l = 0` consumes from `ls16`, `l = 1..3` from `cs`). -/
def specMergeCapGo (perm : Perm) (l : Nat) (cur : List (Nat × Digest))
    (ls16 cs : List Digest) : Digest :=
  if l ≥ 4 then
    match cur with
    | (_, rt) :: _ => rt
    | [] => 0
  else if l = 0 then
    let (nxt, _) := specMerge4Step perm 0 cur ls16
    specMergeCapGo perm 1 nxt [] cs
  else
    let (nxt, cs') := specMerge4Step perm l cur cs
    specMergeCapGo perm (l + 1) nxt ls16 cs'
termination_by 4 - l

/-- Full bottom-up hybrid Octopus merge returning the single reconstructed root digest. -/
def specMergeAll (compress : Compression) (perm : Perm) (leaves : List (Nat × Digest))
    (lowSibs capSibs : List Digest) : Digest :=
  let (cur16, ls16) := specMergeBinGo compress 0 leaves lowSibs
  specMergeCapGo perm 0 cur16 ls16 capSibs

/-! ### Binary & 4-Ary Tree Merge Invariants -/

private theorem nat_xor_one_even {u : Nat} (h : u % 2 = 0) : u ^^^ 1 = u + 1 := by
  have hu : u = 2 * (u / 2) := by omega
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    simp [Nat.mul_mod_right]
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false := by rw [Nat.testBit_succ]; simp
    have h2 : (2 * (u / 2) + 1).testBit (j + 1) = (u / 2).testBit j := by
      rw [Nat.testBit_succ, show (2 * (u / 2) + 1) / 2 = u / 2 by omega]
    have h3 : (2 * (u / 2)).testBit (j + 1) = (u / 2).testBit j := by
      rw [Nat.testBit_succ, show 2 * (u / 2) / 2 = u / 2 by omega]
    rw [Nat.testBit_xor, h1, h2, h3, Bool.xor_false]

private theorem nat_xor_one_odd {u : Nat} (h : u % 2 ≠ 0) : u ^^^ 1 = u - 1 := by
  have hu : u = 2 * (u / 2) + 1 := by omega
  have hsub : u - 1 = 2 * (u / 2) := by omega
  rw [hsub]
  have hev : (2 * (u / 2)) % 2 = 0 := by omega
  have hx := nat_xor_one_even hev
  rw [← hu] at hx
  calc u ^^^ 1 = (2 * (u / 2) ^^^ 1) ^^^ 1 := by rw [hx]
    _ = 2 * (u / 2) ^^^ (1 ^^^ 1) := Nat.xor_assoc _ _ _
    _ = 2 * (u / 2) := by simp

theorem specMergeStep_tree (compress : Compression) (leafFn : Nat → Digest)
    (h : Nat) (active : List Nat) (extraSibs : List Digest) :
    specMergeStep compress (h + 1)
      (active.map fun u => (u, treeNode compress leafFn h u))
      ((octopusStep active).2.map (treeNode compress leafFn h) ++ extraSibs) =
    ((octopusStep active).1.map fun u => (u, treeNode compress leafFn (h + 1) u), extraSibs) := by
  induction active using octopusStep.induct with
  | case1 => simp [octopusStep, specMergeStep]
  | case2 u =>
    simp only [octopusStep, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      specMergeStep, treeNode]
    by_cases hev : u % 2 = 0
    · have h0 : 2 * (u / 2) = u := by omega
      simp only [hev, ↓reduceIte]; rw [nat_xor_one_even hev, h0]
    · have h1 : 2 * (u / 2) + 1 = u := by omega
      have h0 : 2 * (u / 2) = u - 1 := by omega
      simp only [hev, ↓reduceIte]; rw [nat_xor_one_odd hev, h1, h0]
  | case3 u v rest hpair ih =>
    simp only [octopusStep, hpair, and_self, ↓reduceIte, List.map_cons, specMergeStep]
    rw [ih]
    have h0 : 2 * (u / 2) = u := by omega
    have hhead : parentDigest compress (h + 1) (treeNode compress leafFn h u) (treeNode compress leafFn h (u + 1)) =
        treeNode compress leafFn (h + 1) (u / 2) := by rw [treeNode, h0]
    rw [hhead]
  | case4 u v rest hnp ih =>
    simp only [octopusStep, hnp, ↓reduceIte, List.map_cons, List.cons_append, specMergeStep]
    have ih' : specMergeStep compress (h + 1)
        ((v, treeNode compress leafFn h v) :: rest.map fun x => (x, treeNode compress leafFn h x))
        ((octopusStep (v :: rest)).2.map (treeNode compress leafFn h) ++ extraSibs) =
      ((octopusStep (v :: rest)).1.map fun x => (x, treeNode compress leafFn (h + 1) x), extraSibs) := by
      simpa only [List.map_cons] using ih
    rw [ih']
    have hhead : parentDigest compress (h + 1)
        (if u % 2 = 0 then treeNode compress leafFn h u else treeNode compress leafFn h (u ^^^ 1))
        (if u % 2 = 0 then treeNode compress leafFn h (u ^^^ 1) else treeNode compress leafFn h u) =
        treeNode compress leafFn (h + 1) (u / 2) := by
      rw [treeNode]
      by_cases hev : u % 2 = 0
      · have h0 : 2 * (u / 2) = u := by omega
        simp only [hev, ↓reduceIte]; rw [nat_xor_one_even hev, h0]
      · have h1 : 2 * (u / 2) + 1 = u := by omega
        have h0 : 2 * (u / 2) = u - 1 := by omega
        simp only [hev, ↓reduceIte]; rw [nat_xor_one_odd hev, h1, h0]
    rw [hhead]

private theorem slot4ConsumeVal_tree (f : Nat → Digest) (c : Nat) (active : List Nat)
    (extraSibs : List Digest) :
    slot4ConsumeVal c (active.map fun u => (u, f u))
      ((slot4Consume c active).1.map f ++ extraSibs) =
    (f c, (slot4Consume c active).2.map fun u => (u, f u), extraSibs) := by
  cases active with
  | nil => simp [slot4Consume, slot4ConsumeVal]
  | cons a t =>
    simp only [slot4Consume, List.map_cons, slot4ConsumeVal]
    split_ifs with heq
    · subst heq; simp
    · simp

private theorem group4SplitVal_tree (f : Nat → Digest) (g : Nat) (active : List Nat)
    (extraSibs : List Digest) :
    group4SplitVal g (active.map fun u => (u, f u))
      ((group4Split g active).1.map f ++ extraSibs) =
    ((f (4 * g), f (4 * g + 1), f (4 * g + 2), f (4 * g + 3)),
     (group4Split g active).2.map fun u => (u, f u), extraSibs) := by
  unfold group4SplitVal group4Split
  dsimp only
  simp only [List.map_append, List.append_assoc]
  rw [slot4ConsumeVal_tree f (4 * g) active,
      slot4ConsumeVal_tree f (4 * g + 1),
      slot4ConsumeVal_tree f (4 * g + 2),
      slot4ConsumeVal_tree f (4 * g + 3)]

theorem specMerge4Step_tree (perm : Perm) (base : Nat → Digest) (l : Nat)
    (active : List Nat) (extraSibs : List Digest) :
    specMerge4Step perm l
      (active.map fun u => (u, cap4Node perm base l u))
      ((octopus4Step active).2.map (cap4Node perm base l) ++ extraSibs) =
    ((octopus4Step active).1.map fun u => (u, cap4Node perm base (l + 1) u), extraSibs) := by
  induction active using octopus4Step.induct with
  | case1 => simp [octopus4Step, specMerge4Step]
  | case2 u rest g sp ih =>
    dsimp only [g, sp] at ih
    rw [octopus4Step]
    simp only [List.map_cons, List.map_append, List.append_assoc]
    rw [specMerge4Step]
    have hsp := group4SplitVal_tree (cap4Node perm base l) (u / 4) (u :: rest)
      ((octopus4Step (group4Split (u / 4) (u :: rest)).2).2.map (cap4Node perm base l) ++ extraSibs)
    simp only [List.map_cons] at hsp
    rw [hsp]
    rw [ih]
    rfl

/-! ### Round-Trip Decoding & Honest Completeness -/

private theorem bytesToNatLE_digestToBytes (n : Nat) (d : Digest) (hd : d.toNat < 2 ^ (8 * n)) :
    bytesToNatLE (digestToBytes n d) = d.toNat := by
  have heq : digestToBytes n d = natToBytesLE n d.toNat := by
    unfold digestToBytes natToBytesLE
    apply List.map_congr_left
    intro b _
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  rw [heq]
  exact bytesToNatLE_natToBytesLE n d.toNat hd

private theorem flatMap_slice_take {α β : Type} (xs : List α) (f : α → List β) (sz : Nat)
    (hlen : ∀ a ∈ xs, (f a).length = sz) (j : Nat) (hj : j < xs.length) :
    ((xs.flatMap f).drop (sz * j)).take sz = f xs[j] := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a rest ih =>
    rw [List.flatMap_cons]
    have ha : (f a).length = sz := hlen a (by simp)
    cases j with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by omega), ← ha, List.take_length]
    | succ j' =>
      simp only [List.getElem_cons_succ]
      rw [show sz * (j' + 1) = (f a).length + sz * j' by rw [ha]; ring,
        ← List.drop_drop]
      simp only [List.drop_left]
      exact ih (fun x hx => hlen x (by simp [hx])) j' (by simp at hj; omega)

private theorem chunksOf_length_elem {α : Type} (sz : Nat) (hsz : 0 < sz) (xs : List α)
    (ch : Nat) (hch : ch < (chunksOf sz hsz xs).length) :
    (chunksOf sz hsz xs)[ch].length = min sz (xs.length - sz * ch) := by
  induction xs using (chunksOf.induct sz hsz) generalizing ch with
  | case1 => simp [chunksOf] at hch
  | case2 x xs' _ ih =>
    have hdef : chunksOf sz hsz (x :: xs') = (x :: xs').take sz :: chunksOf sz hsz ((x :: xs').drop sz) := by
      rw [chunksOf]
    revert hch
    rw [hdef]
    intro hch
    cases ch with
    | zero =>
      simp only [List.getElem_cons_zero, List.length_take, Nat.mul_zero, Nat.sub_zero, List.length_cons]
    | succ ch' =>
      simp only [List.getElem_cons_succ, List.length_cons] at hch ⊢
      rw [ih ch' (by omega), List.length_drop, List.length_cons, Nat.sub_sub]
      congr 1; congr 1; ring

private theorem fullChunksOf_elem_length (sz : Nat) (hsz : 0 < sz) (xs : List Nat)
    (ch : Nat) (hch : ch < (fullChunksOf sz hsz xs).length) :
    (fullChunksOf sz hsz xs)[ch].length = sz := by
  have hc : ch < xs.length / sz := by rw [fullChunksOf_length] at hch; exact hch
  have h := chunksOf_length_elem sz hsz (xs.take (sz * (xs.length / sz))) ch hch
  rw [List.length_take, Nat.min_eq_left (Nat.mul_div_le _ _)] at h
  have h1 : sz ≤ sz * (xs.length / sz) - sz * ch := by
    have : sz * (ch + 1) ≤ sz * (xs.length / sz) := Nat.mul_le_mul_left sz (by omega)
    rw [Nat.mul_succ] at this; omega
  rw [Nat.min_eq_left h1] at h
  exact h

private theorem fullChunksOf_flatten_append (sz : Nat) (hsz : 0 < sz) (xs : List Nat) :
    (fullChunksOf sz hsz xs).flatten ++ xs.drop (sz * (xs.length / sz)) = xs := by
  unfold fullChunksOf
  rw [chunksOf_flatten]
  exact List.take_append_drop _ _

private theorem mapM_decodeTailDigit (M : Nat) (hM : M ≤ 256) (ds : List Nat)
    (hds : ∀ d ∈ ds, d < M) :
    (ds.map fun d => (BitVec.ofNat 8 d : Byte)).mapM (decodeTailDigit M) = some ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    have hd : d < M := hds d (by simp)
    have hb : (BitVec.ofNat 8 d : Byte).toNat = d := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [List.map_cons, List.mapM_cons]
    have h1 : decodeTailDigit M (BitVec.ofNat 8 d) = some d := by
      unfold decodeTailDigit; rw [hb]; simp [hd]
    rw [h1, ih (fun x hx => hds x (by simp [hx]))]
    rfl

private theorem list_take_drop_split {α : Type} (xs : List α) (a b : Nat) (hab : a + b ≤ xs.length) :
    xs.take a ++ (xs.drop a).take b ++ xs.drop (a + b) = xs := by
  rw [List.append_assoc, show xs.drop (a + b) = (xs.drop a).drop b by rw [List.drop_drop, Nat.add_comm],
    List.take_append_drop, List.take_append_drop]

/-- Full round-trip correctness: decoding an honestly encoded 3-radix proof recovers exact
`(salts, lowSibs, capSibs)`. -/
theorem specDecodeProof_specEncodeProof (ml0 ml5 : Nat) (salts : List Salt)
    (lowSibs capSibs : List Digest)
    (hsplit : ml0 + ml5 ≤ lowSibs.length)
    (hzero : salts.length = 0 → lowSibs = [] ∧ capSibs = [])
    (hlow0 : ∀ t (ht : t < lowSibs.length), t < ml0 → IsCanonicalLow 21 lowSibs[t])
    (hlow5 : ∀ t (ht : t < lowSibs.length), ml0 ≤ t → t < ml0 + ml5 → IsCanonicalLow 67 lowSibs[t])
    (hlow6 : ∀ t (ht : t < lowSibs.length), ml0 + ml5 ≤ t → IsCanonicalLow 47 lowSibs[t]) :
    specDecodeProof salts.length ml0 ml5 (lowSibs.length - ml0 - ml5) capSibs.length
      (specEncodeProof ml0 ml5 salts lowSibs capSibs) = some (salts, lowSibs, capSibs) := by
  cases salts with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hzero rfl
    simp [specEncodeProof, specDecodeProof]
  | cons s0 srest =>
    set salts' := s0 :: srest
    set k := salts'.length
    set ml := lowSibs.length
    set ml6 := ml - ml0 - ml5
    set mh := capSibs.length
    set q0 := ml0 / 9; set r0 := ml0 % 9
    set q5 := ml5 / 15; set r5 := ml5 % 15
    set q6 := ml6 / 10; set r6 := ml6 % 10
    have hk_ne : k ≠ 0 := by simp [k, salts']
    have hml_sum : ml0 + ml5 + ml6 = ml := by omega
    have hlen_pf : (specEncodeProof ml0 ml5 salts' lowSibs capSibs).length =
        expectedProofLen k ml0 ml5 ml6 mh :=
      specEncodeProof_length ml0 ml5 salts' lowSibs capSibs hsplit
    set saltBytes := salts'.flatMap fun s => natToBytesLE 14 (s.toNat % 2 ^ 112)
    set salt5 := salts'.map fun s => s.toNat / 2 ^ 112
    set low28Bytes := lowSibs.flatMap fun d => digestToBytes 28 d
    set low3 := lowSibs.map fun d => (d.toNat / 2 ^ 224) % 8
    set topDigits := lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128
    set top0 := topDigits.take ml0
    set top5 := (topDigits.drop ml0).take ml5
    set top6 := topDigits.drop (ml0 + ml5)
    set c21 := fullChunks21 top0
    set c21Bytes := c21.flatMap chunk21
    set t21Digits := top0.drop (9 * (top0.length / 9))
    set t21Bytes : List Byte := t21Digits.map fun d => BitVec.ofNat 8 d
    set c67 := fullChunks67 top5
    set c67Bytes := c67.flatMap chunkLow
    set t67Digits := top5.drop (15 * (top5.length / 15))
    set t67Bytes : List Byte := t67Digits.map fun d => BitVec.ofNat 8 d
    set c47 := fullChunks47 top6
    set c47Bytes := c47.flatMap chunk47
    set t47Digits := top6.drop (10 * (top6.length / 10))
    set t47Bytes : List Byte := t47Digits.map fun d => BitVec.ofNat 8 d
    set top3 := c67.map chunkHigh
    set bits5Bytes := pack5 salt5
    set bits3Bytes := pack3 (low3 ++ top3)
    set cap32Bytes := capSibs.flatMap fun d => digestToBytes 32 d
    have htd_len : topDigits.length = ml := by simp [topDigits, ml]
    have ht0_len : top0.length = ml0 := by rw [List.length_take, htd_len]; omega
    have ht5_len : top5.length = ml5 := by rw [List.length_take, List.length_drop, htd_len]; omega
    have ht6_len : top6.length = ml6 := by rw [List.length_drop, htd_len]; omega
    have hs_len : saltBytes.length = 14 * k :=
      flatMap_const_len salts' _ 14 (fun _ _ => by simp [natToBytesLE])
    have hl28_len : low28Bytes.length = 28 * ml :=
      flatMap_const_len lowSibs _ 28 (fun _ _ => by simp [digestToBytes])
    have hc21_len : c21.length = q0 := by
      change (fullChunks21 top0).length = q0; rw [fullChunks21, fullChunksOf_length, ht0_len]
    have hc21B_len : c21Bytes.length = 5 * q0 := by
      rw [flatMap_const_len _ _ 5 (fun _ _ => chunk21_length _), hc21_len]
    have ht21B_len : t21Bytes.length = r0 := by
      simp only [t21Bytes, t21Digits, List.length_map, List.length_drop, ht0_len]; omega
    have hc67_len : c67.length = q5 := by
      change (fullChunks67 top5).length = q5; rw [fullChunks67, fullChunksOf_length, ht5_len]
    have hc67B_len : c67Bytes.length = 11 * q5 := by
      rw [flatMap_const_len _ _ 11 (fun _ _ => chunkLow_length _), hc67_len]
    have ht67B_len : t67Bytes.length = r5 := by
      simp only [t67Bytes, t67Digits, List.length_map, List.length_drop, ht5_len]; omega
    have hc47_len : c47.length = q6 := by
      change (fullChunks47 top6).length = q6; rw [fullChunks47, fullChunksOf_length, ht6_len]
    have hc47B_len : c47Bytes.length = 7 * q6 := by
      rw [flatMap_const_len _ _ 7 (fun _ _ => chunk47_length _), hc47_len]
    have ht47B_len : t47Bytes.length = r6 := by
      simp only [t47Bytes, t47Digits, List.length_map, List.length_drop, ht6_len]; omega
    have hb5_len : bits5Bytes.length = (5 * k + 7) / 8 := by
      simp only [bits5Bytes, pack5_length, salt5, List.length_map, k]
    have hb3_len : bits3Bytes.length = (3 * (ml + q5) + 7) / 8 := by
      simp only [bits3Bytes, pack3_length, List.length_append, low3, top3, List.length_map, hc67_len, ml]
    -- Digit bounds for each class
    have htop0_lt : ∀ d ∈ top0, d < 21 := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
      have hi0 : i < ml0 := ht0_len ▸ hi
      have him : i < ml := by omega
      have hget : top0[i] = (lowSibs[i].toNat / 2 ^ 227) % 128 := by
        simp [top0, topDigits]
      rw [hget]
      have hcan := (hlow0 i him hi0).2
      rw [Nat.mod_eq_of_lt (by omega : lowSibs[i].toNat / 2 ^ 227 < 128)]; exact hcan
    have htop5_lt : ∀ d ∈ top5, d < 67 := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
      have hi5 : i < ml5 := ht5_len ▸ hi
      have him : ml0 + i < ml := by omega
      have hget : top5[i] = (lowSibs[ml0 + i].toNat / 2 ^ 227) % 128 := by
        simp [top5, topDigits]
      rw [hget]
      have hcan := (hlow5 (ml0 + i) him (by omega) (by omega)).2
      rw [Nat.mod_eq_of_lt (by omega : lowSibs[ml0 + i].toNat / 2 ^ 227 < 128)]; exact hcan
    have htop6_lt : ∀ d ∈ top6, d < 47 := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
      have hi6 : i < ml6 := ht6_len ▸ hi
      have him : ml0 + ml5 + i < ml := by omega
      have hget : top6[i] = (lowSibs[ml0 + ml5 + i].toNat / 2 ^ 227) % 128 := by
        simp [top6, topDigits]
      rw [hget]
      have hcan := (hlow6 (ml0 + ml5 + i) him (by omega)).2
      rw [Nat.mod_eq_of_lt (by omega : lowSibs[ml0 + ml5 + i].toNat / 2 ^ 227 < 128)]; exact hcan
    have hc21_digs : ∀ ch ∈ c21, ch.length = 9 ∧ ∀ d ∈ ch, d < 21 := by
      intro ch hch
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hch
      refine ⟨fullChunksOf_elem_length 9 (by decide) top0 i hi, fun d hd => ?_⟩
      have hsub : d ∈ top0 := by
        rw [← fullChunksOf_flatten_append 9 (by decide) top0]
        exact List.mem_append_left _ (List.mem_flatten.mpr ⟨c21[i], List.getElem_mem hi, hd⟩)
      exact htop0_lt d hsub
    have hc67_digs : ∀ ch ∈ c67, ch.length = 15 ∧ ∀ d ∈ ch, d < 67 := by
      intro ch hch
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hch
      refine ⟨fullChunksOf_elem_length 15 (by decide) top5 i hi, fun d hd => ?_⟩
      have hsub : d ∈ top5 := by
        rw [← fullChunksOf_flatten_append 15 (by decide) top5]
        exact List.mem_append_left _ (List.mem_flatten.mpr ⟨c67[i], List.getElem_mem hi, hd⟩)
      exact htop5_lt d hsub
    have hc47_digs : ∀ ch ∈ c47, ch.length = 10 ∧ ∀ d ∈ ch, d < 47 := by
      intro ch hch
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hch
      refine ⟨fullChunksOf_elem_length 10 (by decide) top6 i hi, fun d hd => ?_⟩
      have hsub : d ∈ top6 := by
        rw [← fullChunksOf_flatten_append 10 (by decide) top6]
        exact List.mem_append_left _ (List.mem_flatten.mpr ⟨c47[i], List.getElem_mem hi, hd⟩)
      exact htop6_lt d hsub
    have hsalt5_lt : ∀ v ∈ salt5, v < 32 := by
      intro v hv
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hv
      exact Nat.div_lt_of_lt_mul (by simpa [show 2 ^ 112 * 32 = 2 ^ 117 by decide] using s.isLt)
    have hlow3_lt : ∀ v ∈ low3, v < 8 := by
      intro v hv
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hv
      exact Nat.mod_lt _ (by decide)
    have htop3_lt : ∀ v ∈ top3, v < 8 := by
      intro v hv
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hv
      obtain ⟨hl, hd⟩ := hc67_digs ch hch
      have hlt := encodeBase67_lt_pow91 ch hd (by omega)
      unfold chunkHigh
      have h1 : encodeBase67 ch / 2 ^ 88 < 8 := Nat.div_lt_of_lt_mul (by
        calc encodeBase67 ch < 2 ^ 91 := hlt
          _ = 2 ^ 88 * 8 := by norm_num)
      omega
    have hunp5 : unpack5 bits5Bytes k = some salt5 := by
      have htot : salt5.length = k := by simp [salt5, k]
      rw [← htot]; exact unpack5_pack5 salt5 hsalt5_lt
    have hunp3 : unpack3 bits3Bytes (ml + q5) = some (low3 ++ top3) := by
      have htot : (low3 ++ top3).length = ml + q5 := by simp [low3, top3, hc67_len, ml]
      rw [← htot]
      exact unpack3_pack3 (low3 ++ top3) (fun v hv => by
        rcases List.mem_append.mp hv with h1 | h2
        · exact hlow3_lt v h1
        · exact htop3_lt v h2)
    have hpf_eq : specEncodeProof ml0 ml5 salts' lowSibs capSibs =
        saltBytes ++ (low28Bytes ++ (c21Bytes ++ (t21Bytes ++ (c67Bytes ++ (t67Bytes ++
          (c47Bytes ++ (t47Bytes ++ (bits5Bytes ++ (bits3Bytes ++ cap32Bytes))))))))) := by
      simp [specEncodeProof, salts', saltBytes, salt5, low28Bytes, low3, topDigits, top0, top5, top6,
        c21, c21Bytes, t21Bytes, t21Digits, c67, c67Bytes, t67Bytes, t67Digits,
        c47, c47Bytes, t47Bytes, t47Digits, top3, bits5Bytes, bits3Bytes, cap32Bytes, List.append_assoc]
    -- Slice peeling
    have htake : ∀ {α : Type} {A : List α} {n : Nat}, A.length = n → ∀ (B : List α), (A ++ B).take n = A :=
      fun h B => by rw [← h, List.take_left]
    have hdrop : ∀ {α : Type} {A : List α} {n : Nat}, A.length = n → ∀ (B : List α), (A ++ B).drop n = B :=
      fun h B => by rw [← h, List.drop_left]
    unfold specDecodeProof
    simp only [hk_ne, ↓reduceIte, hlen_pf, ne_eq, not_true_eq_false]
    rw [hpf_eq]
    simp only [hml_sum, q0, r0, q5, r5, q6, r6,
      htake hs_len, hdrop hs_len, htake hl28_len, hdrop hl28_len,
      htake hc21B_len, hdrop hc21B_len, htake ht21B_len, hdrop ht21B_len,
      htake hc67B_len, hdrop hc67B_len, htake ht67B_len, hdrop ht67B_len,
      htake hc47B_len, hdrop hc47B_len, htake ht47B_len, hdrop ht47B_len,
      htake hb5_len, hdrop hb5_len, htake hb3_len, hdrop hb3_len,
      hunp5, hunp3]
    have hlow3_len : low3.length = ml := by simp [low3, ml]
    have htl3 : (low3 ++ top3).take ml = low3 := by rw [← hlow3_len, List.take_left]
    have hdt3 : (low3 ++ top3).drop ml = top3 := by rw [← hlow3_len, List.drop_left]
    simp only [htl3, hdt3]
    -- Decode base-21 chunks
    have hdec21 : (List.range q0).mapM (fun ch =>
        decodeBase21 9 (bytesToNatLE ((c21Bytes.drop (5 * ch)).take 5))) = some c21 := by
      have hm : ∀ (l : List Nat), (∀ ch ∈ l, ch < q0) →
          l.mapM (fun ch => decodeBase21 9 (bytesToNatLE ((c21Bytes.drop (5 * ch)).take 5))) =
          some (l.map fun ch => c21.getD ch []) := by
        intro l hl; induction l with
        | nil => rfl
        | cons ch rest ih =>
          have hch : ch < c21.length := hc21_len.symm ▸ hl ch (by simp)
          have hmem : c21[ch] ∈ c21 := List.getElem_mem hch
          obtain ⟨hl9, hd21⟩ := hc21_digs _ hmem
          have hsl := flatMap_slice_take c21 chunk21 5 (fun _ _ => chunk21_length _) ch hch
          have hacc : bytesToNatLE ((c21Bytes.drop (5 * ch)).take 5) = encodeBase21 c21[ch] := by
            rw [hsl]; unfold chunk21
            exact bytesToNatLE_natToBytesLE 5 _ (encodeBase21_lt_pow40 _ hd21 (by omega))
          have hd : decodeBase21 9 (bytesToNatLE ((c21Bytes.drop (5 * ch)).take 5)) = some c21[ch] := by
            rw [hacc, ← hl9]; exact decodeBase21_encodeBase21 _ hd21
          rw [List.mapM_cons, hd, ih (fun x hx => hl x (by simp [hx]))]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hch]
      rw [hm (List.range q0) (fun ch h => List.mem_range.mp h)]
      congr 1; apply List.ext_getElem (by simp [hc21_len])
      intro i _ hi2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    -- Decode base-67 chunks
    have hdec67 : (List.range q5).mapM (fun ch =>
        decodeBase67 15 (bytesToNatLE ((c67Bytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88)) =
        some c67 := by
      have hm : ∀ (l : List Nat), (∀ ch ∈ l, ch < q5) →
          l.mapM (fun ch => decodeBase67 15 (bytesToNatLE ((c67Bytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88)) =
          some (l.map fun ch => c67.getD ch []) := by
        intro l hl; induction l with
        | nil => rfl
        | cons ch rest ih =>
          have hch : ch < c67.length := hc67_len.symm ▸ hl ch (by simp)
          have hmem : c67[ch] ∈ c67 := List.getElem_mem hch
          obtain ⟨hl15, hd67⟩ := hc67_digs _ hmem
          have hX := encodeBase67_lt_pow91 _ hd67 (by omega)
          have hhi : top3.getD ch 0 = encodeBase67 c67[ch] / 2 ^ 88 := by
            have ht3 : ch < top3.length := by simp [top3, hch]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht3, Option.getD_some]
            simp only [top3, List.getElem_map, chunkHigh]
            have h1 : encodeBase67 c67[ch] / 2 ^ 88 < 8 := Nat.div_lt_of_lt_mul (by
              calc encodeBase67 c67[ch] < 2 ^ 91 := hX
                _ = 2 ^ 88 * 8 := by norm_num)
            exact Nat.mod_eq_of_lt (by omega)
          have hsl := flatMap_slice_take c67 chunkLow 11 (fun _ _ => chunkLow_length _) ch hch
          have hacc : bytesToNatLE ((c67Bytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88 =
              encodeBase67 c67[ch] := by
            rw [hsl, hhi]; simp only [chunkLow]
            rw [bytesToNatLE_natToBytesLE _ _ (Nat.mod_lt _ (by positivity)),
              Nat.mul_comm (encodeBase67 _ / _), Nat.add_comm]
            exact Nat.div_add_mod _ _
          have hd : decodeBase67 15 (bytesToNatLE ((c67Bytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88) =
              some c67[ch] := by rw [hacc, ← hl15]; exact decodeBase67_encodeBase67 _ hd67
          rw [List.mapM_cons, hd, ih (fun x hx => hl x (by simp [hx]))]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hch]
      rw [hm (List.range q5) (fun ch h => List.mem_range.mp h)]
      congr 1; apply List.ext_getElem (by simp [hc67_len])
      intro i _ hi2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    -- Decode base-47 chunks
    have hdec47 : (List.range q6).mapM (fun ch =>
        decodeBase47 10 (bytesToNatLE ((c47Bytes.drop (7 * ch)).take 7))) = some c47 := by
      have hm : ∀ (l : List Nat), (∀ ch ∈ l, ch < q6) →
          l.mapM (fun ch => decodeBase47 10 (bytesToNatLE ((c47Bytes.drop (7 * ch)).take 7))) =
          some (l.map fun ch => c47.getD ch []) := by
        intro l hl; induction l with
        | nil => rfl
        | cons ch rest ih =>
          have hch : ch < c47.length := hc47_len.symm ▸ hl ch (by simp)
          have hmem : c47[ch] ∈ c47 := List.getElem_mem hch
          obtain ⟨hl10, hd47⟩ := hc47_digs _ hmem
          have hsl := flatMap_slice_take c47 chunk47 7 (fun _ _ => chunk47_length _) ch hch
          have hacc : bytesToNatLE ((c47Bytes.drop (7 * ch)).take 7) = encodeBase47 c47[ch] := by
            rw [hsl]; unfold chunk47
            exact bytesToNatLE_natToBytesLE 7 _ (encodeBase47_lt_pow56 _ hd47 (by omega))
          have hd : decodeBase47 10 (bytesToNatLE ((c47Bytes.drop (7 * ch)).take 7)) = some c47[ch] := by
            rw [hacc, ← hl10]; exact decodeBase47_encodeBase47 _ hd47
          rw [List.mapM_cons, hd, ih (fun x hx => hl x (by simp [hx]))]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hch]
      rw [hm (List.range q6) (fun ch h => List.mem_range.mp h)]
      congr 1; apply List.ext_getElem (by simp [hc47_len])
      intro i _ hi2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    have ht21_dec : t21Bytes.mapM (decodeTailDigit 21) = some t21Digits :=
      mapM_decodeTailDigit 21 (by decide) t21Digits (fun d hd => htop0_lt d (List.mem_of_mem_drop hd))
    have ht67_dec : t67Bytes.mapM (decodeTailDigit 67) = some t67Digits :=
      mapM_decodeTailDigit 67 (by decide) t67Digits (fun d hd => htop5_lt d (List.mem_of_mem_drop hd))
    have ht47_dec : t47Bytes.mapM (decodeTailDigit 47) = some t47Digits :=
      mapM_decodeTailDigit 47 (by decide) t47Digits (fun d hd => htop6_lt d (List.mem_of_mem_drop hd))
    rw [hdec21]; dsimp only
    rw [ht21_dec]; dsimp only
    rw [hdec67]; dsimp only
    rw [ht67_dec]; dsimp only
    rw [hdec47]; dsimp only
    rw [ht47_dec]; dsimp only
    simp only [Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · -- Salts recovery
      apply List.ext_getElem (by simp [k])
      intro j _ hj2
      simp only [List.getElem_map, List.getElem_range]
      have hslice := flatMap_slice_take salts' (fun s => natToBytesLE 14 (s.toNat % 2 ^ 112)) 14
        (fun _ _ => by simp [natToBytesLE]) j hj2
      have hhi5 : salt5.getD j 0 = salts'[j].toNat / 2 ^ 112 := by
        simp [salt5, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
      rw [hslice, bytesToNatLE_natToBytesLE 14 _ (Nat.mod_lt _ (by positivity)), hhi5]
      have hrecon : salts'[j].toNat % 2 ^ 112 + salts'[j].toNat / 2 ^ 112 * 2 ^ 112 = salts'[j].toNat := by
        rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod _ _
      rw [hrecon]; exact BitVec.eq_of_toNat_eq (by simp)
    · -- Low siblings recovery
      have hflat : c21.flatten ++ t21Digits ++ c67.flatten ++ t67Digits ++ c47.flatten ++ t47Digits =
          topDigits := by
        have h0 := fullChunksOf_flatten_append 9 (by decide) top0
        have h5 := fullChunksOf_flatten_append 15 (by decide) top5
        have h6 := fullChunksOf_flatten_append 10 (by decide) top6
        have hcat : (c21.flatten ++ t21Digits) ++ (c67.flatten ++ t67Digits) ++ (c47.flatten ++ t47Digits) =
            top0 ++ top5 ++ top6 := by
          dsimp only [c21, fullChunks21, t21Digits, c67, fullChunks67, t67Digits, c47, fullChunks47, t47Digits]
          rw [h0, h5, h6]
        simpa only [List.append_assoc] using hcat.trans (list_take_drop_split topDigits ml0 ml5 (by omega))
      rw [hflat]
      apply List.ext_getElem (by simp [ml])
      intro t _ ht2
      simp only [List.getElem_map, List.getElem_range]
      have hslice := flatMap_slice_take lowSibs (fun d => digestToBytes 28 d) 28
        (fun _ _ => by simp [digestToBytes]) t ht2
      have hlo224 : bytesToNatLE ((low28Bytes.drop (28 * t)).take 28) = lowSibs[t].toNat % 2 ^ 224 := by
        rw [hslice]
        have heq : digestToBytes 28 lowSibs[t] = natToBytesLE 28 (lowSibs[t].toNat % 2 ^ 224) := by
          unfold digestToBytes natToBytesLE
          apply List.map_congr_left; intro b hb
          have hb28 : b < 28 := List.mem_range.mp hb
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ 224 = (2 ^ 8 * 2 ^ (224 - 8 * b - 8)) * 2 ^ (8 * b) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have hmod : (lowSibs[t].toNat % 2 ^ 224) / 2 ^ (8 * b) % 2 ^ 8 =
              lowSibs[t].toNat / 2 ^ (8 * b) % 2 ^ 8 := by
            rw [hpow, Nat.mod_mul_left_div_self]
            exact Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
          exact hmod.symm
        rw [heq]; exact bytesToNatLE_natToBytesLE 28 _ (Nat.mod_lt _ (by positivity))
      have hrem3 : low3.getD t 0 = (lowSibs[t].toNat / 2 ^ 224) % 8 := by
        simp [low3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2]
      have htop_lt_128 : lowSibs[t].toNat / 2 ^ 227 < 128 := by
        by_cases h1 : t < ml0
        · have := (hlow0 t ht2 h1).2; omega
        · by_cases h2 : t < ml0 + ml5
          · have := (hlow5 t ht2 (by omega) h2).2; omega
          · have := (hlow6 t ht2 (by omega)).2; omega
      have hdtop : topDigits.getD t 0 = lowSibs[t].toNat / 2 ^ 227 := by
        simp only [topDigits, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem ht2, Option.map_some, Option.getD_some]
        exact Nat.mod_eq_of_lt htop_lt_128
      rw [hlo224, hrem3, hdtop]
      have hrecon : lowSibs[t].toNat % 2 ^ 224 +
          (lowSibs[t].toNat / 2 ^ 224) % 8 * 2 ^ 224 +
          lowSibs[t].toNat / 2 ^ 227 * 2 ^ 227 = lowSibs[t].toNat := by
        have h1 := Nat.div_add_mod lowSibs[t].toNat (2 ^ 224)
        have h2 := Nat.div_add_mod (lowSibs[t].toNat / 2 ^ 224) 8
        have h3 : lowSibs[t].toNat / 2 ^ 224 / 8 = lowSibs[t].toNat / 2 ^ 227 := by
          rw [Nat.div_div_eq_div_mul]; rfl
        rw [h3] at h2
        have hpow : 2 ^ 227 = 8 * 2 ^ 224 := by norm_num
        omega
      rw [hrecon]; exact BitVec.eq_of_toNat_eq (by simp)
    · -- Cap siblings recovery (arbitrary full 32B digests!)
      apply List.ext_getElem (by simp [mh])
      intro t _ ht2
      simp only [List.getElem_map, List.getElem_range]
      have hslice := flatMap_slice_take capSibs (fun d => digestToBytes 32 d) 32
        (fun _ _ => by simp [digestToBytes]) t ht2
      rw [hslice, bytesToNatLE_digestToBytes 32 _ capSibs[t].isLt]
      exact BitVec.eq_of_toNat_eq (by simp)

/-! ### Pure Reference Scheme (`specRoot`, `specOpen`, `specCheckEval`) & Completeness -/

def specRoot (compress : Compression) (perm : Perm) (message : Message)
    (salts : Index → Salt) : Commitment :=
  cap4Node perm (treeNode compress (honestLeafFn compress perm message salts) CAP_START) 4 0

def specOpen (compress : Compression) (perm : Perm) (message : Message) (salts : Index → Salt)
    (positions : Positions) : Proof :=
  let sorted := positions.sort (· ≤ ·)
  let active0 := sorted.map Fin.val
  let saltList := sorted.map salts
  let binTree := treeNode compress (honestLeafFn compress perm message salts)
  let capTree := cap4Node perm (binTree CAP_START)
  let (lowSibs, capSibs) := collectSiblings binTree capTree active0
  specEncodeProof (mLow0 active0) (mLow5 active0) saltList lowSibs capSibs

def specCheckEval (compress : Compression) (perm : Perm) (root : Commitment) (positions : Positions)
    (values : Values positions) (proof : Proof) : Bool :=
  let k := positions.card
  let sorted := positions.attach.sort (fun i j => i.1 ≤ j.1)
  let active0 := sorted.map fun i => i.1.val
  if k = 0 then
    proof.isEmpty
  else
    match specDecodeProof k (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) proof with
    | none => false
    | some (salts, lowSibs, capSibs) =>
        let leaves := (List.range k).map fun j =>
          match sorted[j]? with
          | some i => (i.1.val, leafDigest compress perm (salts.getD j 0) i.1 (values i))
          | none => (0, 0)
        specMergeAll compress perm leaves lowSibs capSibs == root

private theorem sorted_attach_map_val (positions : Positions) :
    (positions.attach.sort (fun i j => i.1 ≤ j.1)).map (fun i => i.1) = positions.sort (· ≤ ·) := by
  have h1 : ((positions.attach.sort (fun i j => i.1 ≤ j.1)).map Subtype.val).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact Finset.pairwise_sort positions.attach (fun i j => i.1 ≤ j.1)
  have h2 : (positions.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort positions (· ≤ ·)
  have hperm : ((positions.attach.sort (fun i j => i.1 ≤ j.1)).map Subtype.val).Perm (positions.sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup ?_ (Finset.sort_nodup _ _)).mpr ?_
    · exact (Finset.sort_nodup _ _).map fun _ _ h => Subtype.ext h
    · intro x
      simp only [List.mem_map, Finset.mem_sort, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨a, ha, hEq⟩ => hEq ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) h1 h2

private theorem specMergeBinGo_tree (compress : Compression) (leafFn : Nat → Digest)
    (active0 : List Nat) (extra : List Digest) :
    ∀ (rem h : Nat), h + rem = CAP_START →
      specMergeBinGo compress h
        ((activeAt active0 h).map fun u => (u, treeNode compress leafFn h u))
        (((List.range (CAP_START - h)).flatMap fun d =>
          (sibsAt active0 (h + d)).map (treeNode compress leafFn (h + d))) ++ extra) =
      ((activeAt active0 CAP_START).map fun u => (u, treeNode compress leafFn CAP_START u), extra) := by
  intro rem
  induction rem with
  | zero =>
    intro h hh
    have hC : h = CAP_START := by omega
    subst hC
    unfold specMergeBinGo; simp
  | succ rem ih =>
    intro h hh
    unfold specMergeBinGo
    have hnot : ¬ h ≥ CAP_START := by omega
    simp only [hnot, ↓reduceIte]
    have hsplit : ((List.range (CAP_START - h)).flatMap fun d =>
          (sibsAt active0 (h + d)).map (treeNode compress leafFn (h + d))) ++ extra =
        (octopusStep (activeAt active0 h)).2.map (treeNode compress leafFn h) ++
        (((List.range (CAP_START - (h + 1))).flatMap fun d =>
          (sibsAt active0 (h + 1 + d)).map (treeNode compress leafFn (h + 1 + d))) ++ extra) := by
      rw [show CAP_START - h = (CAP_START - (h + 1)) + 1 by omega,
        List.range_succ_eq_map, List.flatMap_cons, Nat.add_zero, List.append_assoc]
      congr 1; congr 1
      rw [List.flatMap_map]
      apply List.flatMap_congr; intro d _
      simp only [show h + (d + 1) = h + 1 + d by omega]
    rw [hsplit, specMergeStep_tree]
    exact ih (h + 1) (by omega)

private theorem specMergeCapGo_tree (perm : Perm) (base : Nat → Digest) (active0 : List Nat)
    (hnonempty : active0 ≠ []) (hbound : ∀ u ∈ active0, u < 2 ^ DEPTH) :
    specMergeCapGo perm 0
      ((active4At active0 0).map fun u => (u, cap4Node perm base 0 u))
      ((sibs4At active0 0).map (cap4Node perm base 0))
      ((List.range 3).flatMap fun d => (sibs4At active0 (1 + d)).map (cap4Node perm base (1 + d))) =
    cap4Node perm base 4 0 := by
  have h0 : (sibs4At active0 0).map (cap4Node perm base 0) =
      (octopus4Step (active4At active0 0)).2.map (cap4Node perm base 0) ++ [] := by simp [sibs4At]
  unfold specMergeCapGo
  simp only [ge_iff_le, show ¬ (0 ≥ 4) by decide, ↓reduceIte, h0, specMerge4Step_tree]
  have hcs : ((List.range 3).flatMap fun d => (sibs4At active0 (1 + d)).map (cap4Node perm base (1 + d))) =
      (sibs4At active0 1).map (cap4Node perm base 1) ++
      ((sibs4At active0 2).map (cap4Node perm base 2) ++
       ((sibs4At active0 3).map (cap4Node perm base 3) ++ [])) := by
    rw [show List.range 3 = [0, 1, 2] by decide]; simp
  have hstep1 : specMerge4Step perm 1
      ((active4At active0 1).map fun u => (u, cap4Node perm base 1 u))
      ((sibs4At active0 1).map (cap4Node perm base 1) ++
       ((sibs4At active0 2).map (cap4Node perm base 2) ++
        ((sibs4At active0 3).map (cap4Node perm base 3) ++ []))) =
      ((active4At active0 2).map fun u => (u, cap4Node perm base 2 u),
       (sibs4At active0 2).map (cap4Node perm base 2) ++
       ((sibs4At active0 3).map (cap4Node perm base 3) ++ [])) :=
    specMerge4Step_tree perm base 1 (active4At active0 1) _
  have hstep2 : specMerge4Step perm 2
      ((active4At active0 2).map fun u => (u, cap4Node perm base 2 u))
      ((sibs4At active0 2).map (cap4Node perm base 2) ++
       ((sibs4At active0 3).map (cap4Node perm base 3) ++ [])) =
      ((active4At active0 3).map fun u => (u, cap4Node perm base 3 u),
       (sibs4At active0 3).map (cap4Node perm base 3) ++ []) :=
    specMerge4Step_tree perm base 2 (active4At active0 2) _
  have hstep3 : specMerge4Step perm 3
      ((active4At active0 3).map fun u => (u, cap4Node perm base 3 u))
      ((sibs4At active0 3).map (cap4Node perm base 3) ++ []) =
      ((active4At active0 4).map fun u => (u, cap4Node perm base 4 u), []) :=
    specMerge4Step_tree perm base 3 (active4At active0 3) []
  rw [hcs, show (0 + 1 : Nat) = 1 from rfl,
    show (octopus4Step (active4At active0 0)).1 = active4At active0 1 from rfl]
  unfold specMergeCapGo
  simp only [ge_iff_le, show ¬ (1 ≥ 4) by decide, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  rw [hstep1, show (1 + 1 : Nat) = 2 from rfl]
  unfold specMergeCapGo
  simp only [ge_iff_le, show ¬ (2 ≥ 4) by decide, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
  rw [hstep2, show (2 + 1 : Nat) = 3 from rfl]
  unfold specMergeCapGo
  simp only [ge_iff_le, show ¬ (3 ≥ 4) by decide, show (3 : Nat) ≠ 0 by decide, ↓reduceIte]
  rw [hstep3, show (3 + 1 : Nat) = 4 from rfl]
  unfold specMergeCapGo
  simp only [ge_iff_le, le_refl, ↓reduceIte]
  have hne4 : active4At active0 4 ≠ [] := active4At_nonempty hnonempty 4
  have hlt4 := active4At_lt hbound 4 (le_refl 4)
  cases hact : active4At active0 4 with
  | nil => exact (hne4 hact).elim
  | cons u rest =>
    have hu0 : u = 0 := by have := hlt4 u (by rw [hact]; simp); simp at this; exact this
    subst hu0; rfl

private theorem honest_lowSibs_canonical (compress : Compression) (perm : Perm)
    (message : Message) (salts : Index → Salt) (active0 : List Nat) :
    let binTree := treeNode compress (honestLeafFn compress perm message salts)
    let capTree := cap4Node perm (binTree CAP_START)
    let lowSibs := (collectSiblings binTree capTree active0).1
    (∀ t (ht : t < lowSibs.length), t < mLow0 active0 → IsCanonicalLow 21 (lowSibs[t]'ht)) ∧
    (∀ t (ht : t < lowSibs.length), mLow0 active0 ≤ t → t < mLow0 active0 + mLow5 active0 →
      IsCanonicalLow 67 (lowSibs[t]'ht)) ∧
    (∀ t (ht : t < lowSibs.length), mLow0 active0 + mLow5 active0 ≤ t →
      IsCanonicalLow 47 (lowSibs[t]'ht)) := by
  intro binTree capTree lowSibs
  let L0 := (sibsAt active0 0).map (binTree 0)
  let L5 := (List.range 11).flatMap fun d => (sibsAt active0 (1 + d)).map (binTree (1 + d))
  let L6 := ((List.range 4).flatMap fun d => (sibsAt active0 (12 + d)).map (binTree (12 + d))) ++
    ((sibs4At active0 0).map (capTree 0))
  have hlow_eq_cat : lowSibs = L0 ++ (L5 ++ L6) := by
    dsimp only [lowSibs, collectSiblings, L0, L5, L6]
    have hr : List.range CAP_START = [0] ++ (List.range 11).map (1 + ·) ++ (List.range 4).map (12 + ·) := by
      unfold CAP_START; decide
    rw [hr, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.flatMap_map, List.flatMap_map, List.append_assoc, List.append_assoc]
  have hL0_len : L0.length = mLow0 active0 := by simp [L0, mLow0]
  have hL5_len : L5.length = mLow5 active0 := by
    simp only [L5, mLow5, List.length_flatMap]
    have hm : ((List.range 11).map fun d => ((sibsAt active0 (1 + d)).map (binTree (1 + d))).length) =
        (List.range 11).map (fun d => (sibsAt active0 (1 + d)).length) :=
      List.map_congr_left fun _ _ => by simp
    rw [hm, list_sum_range]
    symm
    apply Finset.sum_nbij (fun h => h - 1)
    · intro h hh; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hh; omega)
    · intro a ha b hb hab; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; dsimp at hab; omega
    · intro d hd; have := Finset.mem_range.mp hd
      exact ⟨1 + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
    · intro h hh; have := Finset.mem_Ico.mp hh; rw [show 1 + (h - 1) = h by omega]
  have hget_eq : ∀ {α : Type} {xs ys : List α} (h : xs = ys) (t : Nat) (ht : t < xs.length),
      xs[t]'ht = ys[t]'(h ▸ ht) := fun h _ _ => by subst h; rfl
  have htree_succ : ∀ h u, binTree (h + 1) u =
      parentDigest compress (h + 1) (binTree h (2 * u)) (binTree h (2 * u + 1)) := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro t ht ht0
    have hmem : lowSibs[t]'ht ∈ L0 := by
      rw [hget_eq hlow_eq_cat t ht, List.getElem_append_left (by omega)]
      exact List.getElem_mem _
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hmem
    rw [← hu]; unfold binTree treeNode honestLeafFn
    split_ifs
    · unfold leafDigest harden8; exact reduce21_isCanonicalLow _
    · exact ⟨by simp, by simp⟩
  · intro t ht hge hlt
    have hmem : lowSibs[t]'ht ∈ L5 := by
      rw [hget_eq hlow_eq_cat t ht, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      exact List.getElem_mem _
    simp only [L5, List.mem_flatMap, List.mem_range, List.mem_map] at hmem
    obtain ⟨d, hd, u, _, hu⟩ := hmem
    rw [← hu, show 1 + d = d + 1 by omega, htree_succ]
    unfold parentDigest
    simp only [show d + 1 < 12 by omega, ↓reduceIte]
    unfold harden4; exact reduce17_isCanonicalLow _
  · intro t ht hge
    have hmem : lowSibs[t]'ht ∈ L6 := by
      rw [hget_eq hlow_eq_cat t ht, List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      exact List.getElem_mem _
    rcases List.mem_append.mp hmem with h1 | h2
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h1
      obtain ⟨d, hd, u, _, hu⟩ := h1
      rw [← hu, show 12 + d = (11 + d) + 1 by omega, htree_succ]
      unfold parentDigest
      simp only [show ¬ (11 + d + 1 < 12) by omega, ↓reduceIte]
      unfold harden5; exact reduce47_isCanonicalLow _
    · obtain ⟨u, _, hu⟩ := List.mem_map.mp h2
      rw [← hu]
      change IsCanonicalLow 47 (binTree (15 + 1) u)
      rw [htree_succ]
      unfold parentDigest
      simp only [show ¬ (15 + 1 < 12) by decide, ↓reduceIte]
      unfold harden5; exact reduce47_isCanonicalLow _

/-- Perfect completeness of the pure hybrid reference scheme on ALL messages, salts, and positions! -/
theorem spec_completeness (compress : Compression) (perm : Perm) (message : Message)
    (salts : Index → Salt) (positions : Positions) :
    specCheckEval compress perm (specRoot compress perm message salts) positions
      (message.restrict positions) (specOpen compress perm message salts positions) = true := by
  unfold specCheckEval specOpen specRoot
  dsimp only
  set sorted := positions.sort (· ≤ ·)
  set sortedA := positions.attach.sort (fun i j => i.1 ≤ j.1)
  have hmapA : sortedA.map Subtype.val = sorted := sorted_attach_map_val positions
  have hact_eq : (sortedA.map fun i => i.1.val) = sorted.map Fin.val := by
    rw [← hmapA, List.map_map]; rfl
  rw [hact_eq]
  set active0 := sorted.map Fin.val
  set binTree := treeNode compress (honestLeafFn compress perm message salts)
  set capTree := cap4Node perm (binTree CAP_START)
  set lowSibs := (collectSiblings binTree capTree active0).1
  set capSibs := (collectSiblings binTree capTree active0).2
  by_cases hk0 : positions.card = 0
  · have hpos_empty : positions = ∅ := Finset.card_eq_zero.mp hk0
    have hsorted_nil : sorted = [] := by simp [sorted, hpos_empty]
    simp [hk0, hsorted_nil, specEncodeProof]
  · simp only [hk0, ↓reduceIte]
    have hlen_salts : (sorted.map salts).length = positions.card := by
      simp [sorted, Finset.length_sort]
    have hlen_low : lowSibs.length = mLow active0 := collectSiblings_low_length binTree capTree active0
    have hlen_cap : capSibs.length = mHigh active0 := collectSiblings_cap_length binTree capTree active0
    have hsplit : mLow0 active0 + mLow5 active0 ≤ lowSibs.length := by
      rw [hlen_low]; unfold mLow; omega
    have hml6_eq : lowSibs.length - mLow0 active0 - mLow5 active0 = mLow6 active0 := by
      rw [hlen_low]; unfold mLow; omega
    obtain ⟨hlow0, hlow5, hlow6⟩ := honest_lowSibs_canonical compress perm message salts active0
    have hdec : specDecodeProof positions.card (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0)
        (specEncodeProof (mLow0 active0) (mLow5 active0) (sorted.map salts) lowSibs capSibs) =
        some (sorted.map salts, lowSibs, capSibs) := by
      rw [← hlen_salts, ← hml6_eq, ← hlen_cap]
      exact specDecodeProof_specEncodeProof (mLow0 active0) (mLow5 active0) _ _ _ hsplit
        (fun h => by rw [hlen_salts] at h; exact (hk0 h).elim) hlow0 hlow5 hlow6
    rw [hdec]
    simp only [beq_iff_eq]
    have hleaves : ((List.range positions.card).map fun j =>
        match sortedA[j]? with
        | some i => (i.1.val, leafDigest compress perm ((sorted.map salts).getD j 0) i.1 (message.restrict positions i))
        | none => (0, 0)) =
        active0.map fun u => (u, binTree 0 u) := by
      have hlenA : sortedA.length = positions.card := by simp [sortedA, Finset.length_sort]
      have hlenS : sorted.length = positions.card := by simp [sorted, Finset.length_sort]
      apply List.ext_getElem (by simp [active0, hlenS])
      intro j hj1 _
      have hjk : j < positions.card := by simpa using hj1
      have hjA : j < sortedA.length := hlenA.symm ▸ hjk
      have hjS : j < sorted.length := hlenS.symm ▸ hjk
      simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hjA]
      have hi_eq : sortedA[j].1 = sorted[j] := by
        have := congrArg (fun l : List Index => l[j]?) hmapA
        simp only [List.getElem?_map, List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjS,
          Option.map_some, Option.some.injEq] at this
        exact this
      have hsalt_eq : (sorted.map salts).getD j 0 = salts sorted[j] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjS]
      simp only [active0, List.getElem_map, binTree, treeNode, honestLeafFn, Message.restrict,
        hi_eq, hsalt_eq, Fin.isLt, ↓reduceDIte]
    rw [hleaves]
    have hne : active0 ≠ [] := by
      intro hnil
      have : active0.length = 0 := by simp [hnil]
      simp [active0, sorted, Finset.length_sort] at this
      exact hk0 (Finset.card_eq_zero.mpr this)
    have hbd : ∀ u ∈ active0, u < 2 ^ DEPTH := by
      intro u hu
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      simpa [DEPTH, LENGTH] using i.isLt
    unfold specMergeAll
    have hbin := specMergeBinGo_tree compress (honestLeafFn compress perm message salts) active0
      ((sibs4At active0 0).map (capTree 0)) CAP_START 0 (by omega)
    simp only [Nat.sub_zero, Nat.zero_add, activeAt] at hbin
    change (match specMergeBinGo compress 0
        (active0.map fun u => (u, treeNode compress (honestLeafFn compress perm message salts) 0 u))
        (((List.range CAP_START).flatMap fun h =>
          (sibsAt active0 h).map (treeNode compress (honestLeafFn compress perm message salts) h)) ++
          (sibs4At active0 0).map (capTree 0)) with
      | (cur16, ls16) => specMergeCapGo perm 0 cur16 ls16 capSibs) = _
    rw [hbin]
    dsimp only
    exact specMergeCapGo_tree perm (binTree CAP_START) active0 hne hbd

/-! ### Paid Oracle Replay (`compQ`, `permQ`, `specCheckTraceQ`, `specCheckQ`) -/

/-- Monomorphic paid compression query in `OracleComp World`. -/
def compQ (x : BitVec 512) : OracleComp World Digest :=
  liftM (World.query (.inr (.inl x)))

/-- Monomorphic paid forward permutation query in `OracleComp World`. -/
def permQ (x : PermState) : OracleComp World PermState :=
  liftM (World.query (.inr (.inr (.inl x))))

def leafEHashQ (entry : Entry) : OracleComp World Digest := do
  let s1 ← permQ (leafPermIn0 entry)
  let s2 ← permQ (leafPermIn1 s1 entry)
  pure (out256 s2)

def harden4Q (y0 : Digest) (tagBase : Nat) : OracleComp World Digest := do
  let y1 ← compQ (hardenInput y0 (BitVec.ofNat 8 tagBase))
  let y2 ← compQ (hardenInput y1 (BitVec.ofNat 8 (tagBase + 1)))
  let y3 ← compQ (hardenInput y2 (BitVec.ofNat 8 (tagBase + 2)))
  let y4 ← compQ (hardenInput y3 (BitVec.ofNat 8 (tagBase + 3)))
  pure (reduce17 y4)

def harden5Q (y0 : Digest) (tagBase : Nat) : OracleComp World Digest := do
  let y1 ← compQ (hardenInput y0 (BitVec.ofNat 8 tagBase))
  let y2 ← compQ (hardenInput y1 (BitVec.ofNat 8 (tagBase + 1)))
  let y3 ← compQ (hardenInput y2 (BitVec.ofNat 8 (tagBase + 2)))
  let y4 ← compQ (hardenInput y3 (BitVec.ofNat 8 (tagBase + 3)))
  let y5 ← compQ (hardenInput y4 (BitVec.ofNat 8 (tagBase + 4)))
  pure (reduce47 y5)

def harden8Q (y0 : Digest) (tagBase : Nat) : OracleComp World Digest := do
  let y1 ← compQ (hardenInput y0 (BitVec.ofNat 8 tagBase))
  let y2 ← compQ (hardenInput y1 (BitVec.ofNat 8 (tagBase + 1)))
  let y3 ← compQ (hardenInput y2 (BitVec.ofNat 8 (tagBase + 2)))
  let y4 ← compQ (hardenInput y3 (BitVec.ofNat 8 (tagBase + 3)))
  let y5 ← compQ (hardenInput y4 (BitVec.ofNat 8 (tagBase + 4)))
  let y6 ← compQ (hardenInput y5 (BitVec.ofNat 8 (tagBase + 5)))
  let y7 ← compQ (hardenInput y6 (BitVec.ofNat 8 (tagBase + 6)))
  let y8 ← compQ (hardenInput y7 (BitVec.ofNat 8 (tagBase + 7)))
  pure (reduce21 y8)

def leafDigestWithEH (salt : Salt) (idx : Index) (entry : Entry) :
    OracleComp World (Digest × Digest) := do
  let eh ← leafEHashQ entry
  let y0 ← compQ (leafCall0Input eh salt idx)
  let d ← harden8Q y0 0x20
  pure (eh, d)

def leafDigestQ (salt : Salt) (idx : Index) (entry : Entry) : OracleComp World Digest := do
  let (_, d) ← leafDigestWithEH salt idx entry
  pure d

def parentDigestQ (parentH : Nat) (L R : Digest) : OracleComp World Digest := do
  let y0 ← compQ (packPair31 L R (BitVec.ofNat 8 (0x10 + (parentH - 1))))
  if parentH < 12 then
    harden4Q y0 (0x20 + 8 * parentH)
  else
    harden5Q y0 (0x20 + 8 * parentH)

def cap4DigestQ (l : Nat) (c0 c1 c2 c3 : Digest) : OracleComp World Digest := do
  let s ← permQ (cap4Input l c0 c1 c2 c3)
  pure (out256 s)

def specMergeStepQ (parentH : Nat) :
    List (Nat × Digest) → List Digest → OracleComp World (List (Nat × Digest) × List Digest)
  | [], sibs => pure ([], sibs)
  | [(u, v)], s :: rest => do
      let p ← parentDigestQ parentH (if u % 2 = 0 then v else s) (if u % 2 = 0 then s else v)
      pure ([(u / 2, p)], rest)
  | [(u, v)], [] => do
      let p ← parentDigestQ parentH (if u % 2 = 0 then v else 0) (if u % 2 = 0 then 0 else v)
      pure ([(u / 2, p)], [])
  | (u, vu) :: (v, vv) :: rest, sibs =>
      if u % 2 = 0 ∧ v = u + 1 then do
        let p ← parentDigestQ parentH vu vv
        let (nxt, rem) ← specMergeStepQ parentH rest sibs
        pure ((u / 2, p) :: nxt, rem)
      else
        match sibs with
        | s :: srest => do
            let p ← parentDigestQ parentH (if u % 2 = 0 then vu else s) (if u % 2 = 0 then s else vu)
            let (nxt, rem) ← specMergeStepQ parentH ((v, vv) :: rest) srest
            pure ((u / 2, p) :: nxt, rem)
        | [] => do
            let p ← parentDigestQ parentH (if u % 2 = 0 then vu else 0) (if u % 2 = 0 then 0 else vu)
            let (nxt, rem) ← specMergeStepQ parentH ((v, vv) :: rest) []
            pure ((u / 2, p) :: nxt, rem)

def specMergeBinQGo (h : Nat) (cur : List (Nat × Digest)) (ls : List Digest) :
    OracleComp World (List (Nat × Digest) × List Digest) :=
  if h ≥ CAP_START then pure (cur, ls)
  else do
    let (nxt, ls') ← specMergeStepQ (h + 1) cur ls
    specMergeBinQGo (h + 1) nxt ls'
termination_by CAP_START - h

def specMerge4StepQ (l : Nat) :
    List (Nat × Digest) → List Digest → OracleComp World (List (Nat × Digest) × List Digest)
  | [], sibs => pure ([], sibs)
  | (u, vu) :: rest, sibs => do
      let g := u / 4
      let sp := group4SplitVal g ((u, vu) :: rest) sibs
      let p ← cap4DigestQ l sp.1.1 sp.1.2.1 sp.1.2.2.1 sp.1.2.2.2
      let (nxt, finSibs) ← specMerge4StepQ l sp.2.1 sp.2.2
      pure ((g, p) :: nxt, finSibs)
termination_by cur _ => cur.length
decreasing_by
  simpa using group4SplitVal_lt u vu rest sibs

def specMergeCapQGo (l : Nat) (cur : List (Nat × Digest)) (ls16 cs : List Digest) :
    OracleComp World Digest :=
  if l ≥ 4 then
    match cur with
    | (_, rt) :: _ => pure rt
    | [] => pure 0
  else if l = 0 then do
    let (nxt, _) ← specMerge4StepQ 0 cur ls16
    specMergeCapQGo 1 nxt [] cs
  else do
    let (nxt, cs') ← specMerge4StepQ l cur cs
    specMergeCapQGo (l + 1) nxt ls16 cs'
termination_by 4 - l

/-- Paid verifier returning `some (ehPairs, cur16)` on acceptance, exposing intermediate
`(eHash, top16)` pairs to decouple compression binding (`HardenedBinding`) from
permutation binding (`PermSampling`). -/
def specCheckTraceQ (root : Commitment) (positions : Positions) (values : Values positions)
    (proof : Proof) : OracleComp World (Option (List (Nat × Digest) × List (Nat × Digest))) :=
  let k := positions.card
  let sorted := positions.attach.sort (fun i j => i.1 ≤ j.1)
  let active0 := sorted.map fun i => i.1.val
  if k = 0 then
    pure (if proof.isEmpty then some ([], []) else none)
  else
    match specDecodeProof k (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) proof with
    | none => pure none
    | some (salts, lowSibs, capSibs) => do
        let leafTriples ← (List.range k).mapM fun j =>
          match sorted[j]? with
          | some i => do
              let (eh, d) ← leafDigestWithEH (salts.getD j 0) i.1 (values i)
              pure (i.1.val, eh, d)
          | none => pure (0, 0, 0)
        let ehs := leafTriples.map fun t => (t.1, t.2.1)
        let leaves := leafTriples.map fun t => (t.1, t.2.2)
        let (cur16, ls16) ← specMergeBinQGo 0 leaves lowSibs
        let rt ← specMergeCapQGo 0 cur16 ls16 capSibs
        pure (if rt == root then some (ehs, cur16) else none)

def specCheckQ (root : Commitment) (positions : Positions) (values : Values positions)
    (proof : Proof) : OracleComp World Bool :=
  Option.isSome <$> specCheckTraceQ root positions values proof

/-! ### Exact Paid Query Bound (`≤ 100 * positions.card`) -/

theorem compQ_query_bound (x : BitVec 512) : PublicQueryBound (compQ x) 1 := by
  change Oracle.callCost (.inr (.inl x)) ≤ 1 ∧ ∀ _, True
  exact ⟨le_refl 1, fun _ => trivial⟩

theorem permQ_query_bound (x : PermState) : PublicQueryBound (permQ x) 1 := by
  change Oracle.callCost (.inr (.inr (.inl x))) ≤ 1 ∧ ∀ _, True
  exact ⟨le_refl 1, fun _ => trivial⟩

theorem leafEHashQ_query_bound (entry : Entry) : PublicQueryBound (leafEHashQ entry) 2 := by
  unfold leafEHashQ
  exact (public_query_bound_bind (permQ_query_bound _) fun _ =>
    public_query_bound_bind (permQ_query_bound _) fun _ =>
      (show PublicQueryBound (pure _) 0 from trivial)).mono (by omega)

theorem harden4Q_query_bound (y0 : Digest) (tb : Nat) : PublicQueryBound (harden4Q y0 tb) 4 := by
  unfold harden4Q
  exact (public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
      (show PublicQueryBound (pure _) 0 from trivial)).mono (by omega)

theorem harden5Q_query_bound (y0 : Digest) (tb : Nat) : PublicQueryBound (harden5Q y0 tb) 5 := by
  unfold harden5Q
  exact (public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
      (show PublicQueryBound (pure _) 0 from trivial)).mono (by omega)

theorem harden8Q_query_bound (y0 : Digest) (tb : Nat) : PublicQueryBound (harden8Q y0 tb) 8 := by
  unfold harden8Q
  exact (public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
      (show PublicQueryBound (pure _) 0 from trivial)).mono (by omega)

theorem leafDigestWithEH_query_bound (salt : Salt) (idx : Index) (entry : Entry) :
    PublicQueryBound (leafDigestWithEH salt idx entry) 11 := by
  unfold leafDigestWithEH
  exact (public_query_bound_bind (leafEHashQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (harden8Q_query_bound _ _) fun _ =>
      (show PublicQueryBound (pure _) 0 from trivial)).mono (by omega)

theorem leafDigestQ_query_bound (salt : Salt) (idx : Index) (entry : Entry) :
    PublicQueryBound (leafDigestQ salt idx entry) 11 := by
  unfold leafDigestQ
  exact (public_query_bound_bind (leafDigestWithEH_query_bound _ _ _) fun _ =>
    (show PublicQueryBound (pure _) 0 from trivial)).mono (by omega)

theorem parentDigestQ_query_bound (parentH : Nat) (L R : Digest) :
    PublicQueryBound (parentDigestQ parentH L R) (if parentH < 12 then 5 else 6) := by
  unfold parentDigestQ
  by_cases h : parentH < 12
  · simp only [h, ↓reduceIte]
    exact (public_query_bound_bind (compQ_query_bound _) fun _ => harden4Q_query_bound _ _).mono (by omega)
  · simp only [h, ↓reduceIte]
    exact (public_query_bound_bind (compQ_query_bound _) fun _ => harden5Q_query_bound _ _).mono (by omega)

theorem cap4DigestQ_query_bound (l : Nat) (c0 c1 c2 c3 : Digest) :
    PublicQueryBound (cap4DigestQ l c0 c1 c2 c3) 1 := by
  unfold cap4DigestQ
  exact (public_query_bound_bind (permQ_query_bound _) fun _ =>
    (show PublicQueryBound (pure _) 0 from trivial)).mono (by omega)

theorem specMergeStepQ_query_bound (parentH : Nat) (cur : List (Nat × Digest)) (sibs : List Digest) :
    PublicQueryBound (specMergeStepQ parentH cur sibs)
      (cur.length * (if parentH < 12 then 5 else 6)) := by
  set c := if parentH < 12 then 5 else 6
  induction cur, sibs using specMergeStepQ.induct with
  | case1 sibs => simp [specMergeStepQ]; trivial
  | case2 u v s rest =>
    simp only [specMergeStepQ, List.length_singleton, one_mul]
    exact (public_query_bound_bind (parentDigestQ_query_bound parentH _ _) fun _ =>
      (show PublicQueryBound (pure _) 0 from trivial)).mono (by omega)
  | case3 u v =>
    simp only [specMergeStepQ, List.length_singleton, one_mul]
    exact (public_query_bound_bind (parentDigestQ_query_bound parentH _ _) fun _ =>
      (show PublicQueryBound (pure _) 0 from trivial)).mono (by omega)
  | case4 u vu v vv rest sibs hpair ih =>
    simp only [specMergeStepQ, hpair, and_self, ↓reduceIte, List.length_cons]
    refine (public_query_bound_bind (parentDigestQ_query_bound parentH vu vv) fun _ =>
      public_query_bound_bind ih fun _ => (show PublicQueryBound (pure _) 0 from trivial)).mono ?_
    change c + (rest.length * c + 0) ≤ (rest.length + 1 + 1) * c
    rw [Nat.add_zero, show (rest.length + 1 + 1) * c = rest.length * c + c + c by ring]; omega
  | case5 u vu v vv rest hnp s srest ih =>
    simp only [specMergeStepQ, hnp, ↓reduceIte, List.length_cons]
    refine (public_query_bound_bind (parentDigestQ_query_bound parentH _ _) fun _ =>
      public_query_bound_bind ih fun _ => (show PublicQueryBound (pure _) 0 from trivial)).mono ?_
    change c + ((rest.length + 1) * c + 0) ≤ (rest.length + 1 + 1) * c
    rw [Nat.add_zero, show (rest.length + 1 + 1) * c = (rest.length + 1) * c + c by ring]; omega
  | case6 u vu v vv rest hnp ih =>
    simp only [specMergeStepQ, hnp, ↓reduceIte, List.length_cons]
    refine (public_query_bound_bind (parentDigestQ_query_bound parentH _ _) fun _ =>
      public_query_bound_bind ih fun _ => (show PublicQueryBound (pure _) 0 from trivial)).mono ?_
    change c + ((rest.length + 1) * c + 0) ≤ (rest.length + 1 + 1) * c
    rw [Nat.add_zero, show (rest.length + 1 + 1) * c = (rest.length + 1) * c + c by ring]; omega

private theorem specMergeStepQ_support_len (parentH : Nat) (cur : List (Nat × Digest))
    (sibs : List Digest) (res : List (Nat × Digest) × List Digest)
    (hmem : res ∈ support (specMergeStepQ parentH cur sibs)) :
    res.1.length ≤ cur.length := by
  induction cur, sibs using specMergeStepQ.induct generalizing res with
  | case1 sibs =>
    simp only [specMergeStepQ, support_pure, Set.mem_singleton_iff] at hmem; subst res; simp
  | case2 u v s rest =>
    simp only [specMergeStepQ, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, _, rfl⟩ := hmem; simp
  | case3 u v =>
    simp only [specMergeStepQ, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, _, rfl⟩ := hmem; simp
  | case4 u vu v vv rest sibs hpair ih =>
    simp only [specMergeStepQ, hpair, and_self, ↓reduceIte, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, _, ⟨nxt, rem⟩, hsub, rfl⟩ := hmem
    have := ih (nxt, rem) hsub; simp at this ⊢; omega
  | case5 u vu v vv rest hnp s srest ih =>
    simp only [specMergeStepQ, hnp, ↓reduceIte, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, _, ⟨nxt, rem⟩, hsub, rfl⟩ := hmem
    have := ih (nxt, rem) hsub; simp at this ⊢; omega
  | case6 u vu v vv rest hnp ih =>
    simp only [specMergeStepQ, hnp, ↓reduceIte, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, _, ⟨nxt, rem⟩, hsub, rfl⟩ := hmem
    have := ih (nxt, rem) hsub; simp at this ⊢; omega

theorem specMerge4StepQ_query_bound (l : Nat) (cur : List (Nat × Digest)) (sibs : List Digest) :
    PublicQueryBound (specMerge4StepQ l cur sibs) cur.length := by
  induction cur, sibs using specMerge4StepQ.induct with
  | case1 sibs => simp [specMerge4StepQ]; trivial
  | case2 u vu rest sibs g sp ih =>
    dsimp only [g, sp] at ih
    rw [specMerge4StepQ]
    have hlt := group4SplitVal_lt u vu rest sibs
    refine (public_query_bound_bind (cap4DigestQ_query_bound l _ _ _ _) fun _ =>
      public_query_bound_bind ih fun _ => (show PublicQueryBound (pure _) 0 from trivial)).mono ?_
    simp only [List.length_cons, Nat.add_zero] at hlt ⊢; omega

private theorem specMerge4StepQ_support_len (l : Nat) (cur : List (Nat × Digest))
    (sibs : List Digest) (res : List (Nat × Digest) × List Digest)
    (hmem : res ∈ support (specMerge4StepQ l cur sibs)) :
    res.1.length ≤ cur.length := by
  induction cur, sibs using specMerge4StepQ.induct generalizing res with
  | case1 sibs =>
    rw [specMerge4StepQ] at hmem
    simp only [support_pure, Set.mem_singleton_iff] at hmem; subst res; simp
  | case2 u vu rest sibs g sp ih =>
    dsimp only [g, sp] at ih
    rw [specMerge4StepQ] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, _, ⟨nxt, fin⟩, hsub, rfl⟩ := hmem
    have h1 := ih (nxt, fin) hsub
    have hlt := group4SplitVal_lt u vu rest sibs
    simp only [List.length_cons] at h1 hlt ⊢; omega

private theorem mapM_query_bound {α β : Type} (l : List α) (f : α → OracleComp World β) (cost : Nat)
    (hf : ∀ a ∈ l, PublicQueryBound (f a) cost) :
    PublicQueryBound (l.mapM f) (l.length * cost) := by
  induction l with
  | nil => simp [List.mapM]; trivial
  | cons a rest ih =>
    rw [List.mapM_cons]
    refine (public_query_bound_bind (hf a (by simp)) fun _ =>
      public_query_bound_bind (ih fun x hx => hf x (by simp [hx])) fun _ =>
        (show PublicQueryBound (pure _) 0 from trivial)).mono ?_
    simp only [List.length_cons, Nat.add_zero]
    rw [Nat.add_mul, one_mul, Nat.add_comm]

private theorem mapM_support_len {α β : Type} (l : List α) (f : α → OracleComp World β)
    (res : List β) (hmem : res ∈ support (l.mapM f)) :
    res.length = l.length := by
  induction l generalizing res with
  | nil =>
    simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at hmem; subst res; rfl
  | cons a rest ih =>
    rw [List.mapM_cons] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, _, bs, hbs, rfl⟩ := hmem; simp [ih bs hbs]

private theorem specMergeBinQGo_support_len (rem h : Nat) (hh : h + rem = CAP_START)
    (cur : List (Nat × Digest)) (ls : List Digest)
    (res : List (Nat × Digest) × List Digest)
    (hmem : res ∈ support (specMergeBinQGo h cur ls)) :
    res.1.length ≤ cur.length := by
  induction rem generalizing h cur ls res with
  | zero =>
    have hC : h = CAP_START := by omega
    subst hC
    unfold specMergeBinQGo at hmem; simp only [ge_iff_le, le_refl, ↓reduceIte, support_pure,
      Set.mem_singleton_iff] at hmem; subst res; exact le_rfl
  | succ rem ih =>
    unfold specMergeBinQGo at hmem
    have hnot : ¬ h ≥ CAP_START := by omega
    simp only [hnot, ↓reduceIte, mem_support_bind_iff] at hmem
    obtain ⟨⟨nxt, ls'⟩, hstep, htail⟩ := hmem
    exact (ih (h + 1) (by omega) nxt ls' res htail).trans (specMergeStepQ_support_len _ _ _ _ hstep)

theorem specCheckTraceQ_query_bound (root : Commitment) (positions : Positions)
    (values : Values positions) (proof : Proof) :
    PublicQueryBound (specCheckTraceQ root positions values proof) (100 * positions.card) := by
  unfold specCheckTraceQ
  set k := positions.card
  set sorted := positions.attach.sort (fun i j => i.1 ≤ j.1)
  set active0 := sorted.map fun i => i.1.val
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte]; trivial
  · simp only [hk0, ↓reduceIte]
    cases hdec : specDecodeProof k (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) proof with
    | none => trivial
    | some decoded =>
      rcases decoded with ⟨salts, lowSibs, capSibs⟩
      have hleaves_qb : PublicQueryBound
          ((List.range k).mapM fun j =>
            match sorted[j]? with
            | some i => do let (eh, d) ← leafDigestWithEH (salts.getD j 0) i.1 (values i); pure (i.1.val, eh, d)
            | none => pure (0, 0, 0)) (k * 11) := by
        simpa only [List.length_range] using mapM_query_bound (List.range k) _ 11 fun j _ => by
          cases sorted[j]? with
          | none => exact (show PublicQueryBound (pure ((0 : Nat), (0 : Digest), (0 : Digest))) 0 from trivial).mono (Nat.zero_le 11)
          | some i => exact (public_query_bound_bind (leafDigestWithEH_query_bound _ _ _) fun _ =>
              (show PublicQueryBound (pure _) 0 from trivial)).mono (by omega)
      have hbin_qb : ∀ (rem h : Nat) (cur : List (Nat × Digest)) (ls : List Digest),
          h + rem = CAP_START → cur.length ≤ k →
          PublicQueryBound (specMergeBinQGo h cur ls)
            (k * (5 * (11 - min h 11) + 6 * (CAP_START - max h 11))) := by
        intro rem
        induction rem with
        | zero =>
          intro h cur ls hh _
          have hC : h = CAP_START := by omega
          subst hC
          unfold specMergeBinQGo; simp only [ge_iff_le, le_refl, ↓reduceIte]
          exact (show PublicQueryBound (pure _) 0 from trivial).mono (Nat.zero_le _)
        | succ rem ih =>
          intro h cur ls hh hlen
          unfold specMergeBinQGo
          have hnot : ¬ h ≥ CAP_START := by omega
          simp only [hnot, ↓reduceIte]
          have hstep : PublicQueryBound (specMergeStepQ (h + 1) cur ls)
              (k * (if h + 1 < 12 then 5 else 6)) :=
            (specMergeStepQ_query_bound (h + 1) cur ls).mono (Nat.mul_le_mul_right _ hlen)
          refine (public_query_bound_bind_of_support hstep fun res hmem =>
            ih (h + 1) res.1 res.2 (by omega) ((specMergeStepQ_support_len _ _ _ _ hmem).trans hlen)).mono ?_
          rw [← Nat.mul_add]
          apply Nat.mul_le_mul_left
          unfold CAP_START at *; split_ifs <;> omega
      have hcap_qb : ∀ (rem l : Nat) (cur : List (Nat × Digest)) (ls16 cs : List Digest),
          l + rem = 4 → cur.length ≤ k →
          PublicQueryBound (specMergeCapQGo l cur ls16 cs) (k * rem) := by
        intro rem
        induction rem with
        | zero =>
          intro l cur ls16 cs hl _
          have h4 : l = 4 := by omega
          subst h4
          unfold specMergeCapQGo; simp only [ge_iff_le, le_refl, ↓reduceIte]
          cases cur <;> exact (show PublicQueryBound (pure _) 0 from trivial).mono (Nat.zero_le _)
        | succ rem ih =>
          intro l cur ls16 cs hl hlen
          unfold specMergeCapQGo
          have hnot : ¬ l ≥ 4 := by omega
          simp only [hnot, ↓reduceIte]
          by_cases hl0 : l = 0
          · subst hl0; simp only [↓reduceIte]
            have hstep := (specMerge4StepQ_query_bound 0 cur ls16).mono hlen
            refine (public_query_bound_bind_of_support hstep fun res hmem =>
              ih 1 res.1 [] cs (by omega) ((specMerge4StepQ_support_len _ _ _ _ hmem).trans hlen)).mono ?_
            rw [Nat.mul_succ]; omega
          · simp only [hl0, ↓reduceIte]
            have hstep := (specMerge4StepQ_query_bound l cur cs).mono hlen
            refine (public_query_bound_bind_of_support hstep fun res hmem =>
              ih (l + 1) res.1 ls16 res.2 (by omega) ((specMerge4StepQ_support_len _ _ _ _ hmem).trans hlen)).mono ?_
            rw [Nat.mul_succ]; omega
      have hcoef : 5 * (11 - min 0 11) + 6 * (CAP_START - max 0 11) = 85 := by decide
      have hbin0 := fun cur ls hlen => hcoef ▸ hbin_qb CAP_START 0 cur ls (by omega) hlen
      refine (public_query_bound_bind_of_support (second := k * 85 + (k * 4 + 0)) hleaves_qb fun triples hmem => ?_).mono (by omega)
      have hlen_l : (triples.map fun t => (t.1, t.2.2)).length ≤ k := by
        rw [List.length_map, mapM_support_len (List.range k) _ triples hmem, List.length_range]
      refine public_query_bound_bind_of_support (second := k * 4 + 0)
        (hbin0 (triples.map fun t => (t.1, t.2.2)) lowSibs hlen_l)
        fun res16 hmem16 => ?_
      have hlen16 : res16.1.length ≤ k :=
        (specMergeBinQGo_support_len CAP_START 0 (by omega) _ _ res16 hmem16).trans hlen_l
      exact public_query_bound_bind (hcap_qb 4 0 res16.1 res16.2 capSibs (by omega) hlen16)
        fun _ => (show PublicQueryBound (pure _) 0 from trivial)

theorem specCheckQ_query_bound (root : Commitment) (positions : Positions)
    (values : Values positions) (proof : Proof) :
    PublicQueryBound (specCheckQ root positions values proof) (100 * positions.card) := by
  unfold specCheckQ
  rw [map_eq_bind_pure_comp]
  exact (public_query_bound_bind (specCheckTraceQ_query_bound root positions values proof)
    fun _ => (show PublicQueryBound (pure _) 0 from trivial)).mono (by omega)

/-! ### Fixed-Oracle Equivalence (`specCheckTraceQ` / `specCheckQ` Refine `specCheckEval`) -/

private theorem fixed_oracle_run_bind' (oracle : Oracle) {α β : Type}
    (comp : OracleComp World α) (next : α → OracleComp World β) :
    fixedOracleRun oracle (comp >>= next) =
      (fixedOracleRun oracle comp >>= fun v => fixedOracleRun oracle (next v)) := by
  simp only [fixedOracleRun, oracle_run_bind, map_bind, map_pure, bind_map_left]
  simp only [map_eq_bind_pure_comp]
  apply bind_congr; intro x; cases x
  apply bind_congr; intro y; cases y
  rfl

theorem fixed_compQ (oracle : Oracle) (x : BitVec 512) :
    fixedOracleRun oracle (compQ x) = pure (oracle.compression x : Digest) := by
  unfold compQ
  have h := fixed_oracle_run_public oracle (.inl x) pure
  simp only [bind_pure, fixed_oracle_run_pure] at h; exact h

theorem fixed_compQ_bind (oracle : Oracle) (x : BitVec 512) {β : Type}
    (next : Digest → OracleComp World β) :
    fixedOracleRun oracle (compQ x >>= next) =
      fixedOracleRun oracle (next (oracle.compression x)) := by
  rw [fixed_oracle_run_bind', fixed_compQ]; exact pure_bind _ _

theorem fixed_permQ (oracle : Oracle) (x : PermState) :
    fixedOracleRun oracle (permQ x) = pure (oracle.permutation x : PermState) := by
  unfold permQ
  have h := fixed_oracle_run_public oracle (.inr (.inl x)) pure
  simp only [bind_pure, fixed_oracle_run_pure] at h; exact h

theorem fixed_permQ_bind (oracle : Oracle) (x : PermState) {β : Type}
    (next : PermState → OracleComp World β) :
    fixedOracleRun oracle (permQ x >>= next) =
      fixedOracleRun oracle (next (oracle.permutation x)) := by
  rw [fixed_oracle_run_bind', fixed_permQ]; exact pure_bind _ _

private theorem prob_pure_bind {α β : Type} (x : α) (f : α → ProbComp β) :
    (pure x >>= f) = f x := pure_bind x f

theorem fixed_leafEHashQ (oracle : Oracle) (entry : Entry) :
    fixedOracleRun oracle (leafEHashQ entry) = pure (leafEHash oracle.permutation entry) := by
  unfold leafEHashQ leafEHash
  simp only [fixed_permQ_bind, fixed_oracle_run_pure]

theorem fixed_harden4Q (oracle : Oracle) (y0 : Digest) (tb : Nat) :
    fixedOracleRun oracle (harden4Q y0 tb) = pure (harden4 oracle.compression y0 tb) := by
  unfold harden4Q harden4 harden4Raw
  simp only [fixed_compQ_bind, fixed_oracle_run_pure]

theorem fixed_harden5Q (oracle : Oracle) (y0 : Digest) (tb : Nat) :
    fixedOracleRun oracle (harden5Q y0 tb) = pure (harden5 oracle.compression y0 tb) := by
  unfold harden5Q harden5 harden5Raw harden4Raw
  simp only [fixed_compQ_bind, fixed_oracle_run_pure]

theorem fixed_harden8Q (oracle : Oracle) (y0 : Digest) (tb : Nat) :
    fixedOracleRun oracle (harden8Q y0 tb) = pure (harden8 oracle.compression y0 tb) := by
  unfold harden8Q harden8 harden8Raw harden4Raw
  simp only [fixed_compQ_bind, fixed_oracle_run_pure]

theorem fixed_leafDigestWithEH (oracle : Oracle) (salt : Salt) (idx : Index) (entry : Entry) :
    fixedOracleRun oracle (leafDigestWithEH salt idx entry) =
      pure (leafEHash oracle.permutation entry, leafDigest oracle.compression oracle.permutation salt idx entry) := by
  unfold leafDigestWithEH leafDigest
  rw [fixed_oracle_run_bind', fixed_leafEHashQ, prob_pure_bind, fixed_compQ_bind]
  let y0 : Digest := oracle.compression (leafCall0Input (leafEHash oracle.permutation entry) salt idx)
  change fixedOracleRun oracle (do let d ← harden8Q y0 32; pure (leafEHash oracle.permutation entry, d)) =
    pure (leafEHash oracle.permutation entry, harden8 oracle.compression y0 32)
  rw [fixed_oracle_run_bind', fixed_harden8Q, prob_pure_bind, fixed_oracle_run_pure]

theorem fixed_leafDigestQ (oracle : Oracle) (salt : Salt) (idx : Index) (entry : Entry) :
    fixedOracleRun oracle (leafDigestQ salt idx entry) =
      pure (leafDigest oracle.compression oracle.permutation salt idx entry) := by
  unfold leafDigestQ
  rw [fixed_oracle_run_bind', fixed_leafDigestWithEH, prob_pure_bind, fixed_oracle_run_pure]

theorem fixed_parentDigestQ (oracle : Oracle) (parentH : Nat) (L R : Digest) :
    fixedOracleRun oracle (parentDigestQ parentH L R) =
      pure (parentDigest oracle.compression parentH L R) := by
  unfold parentDigestQ parentDigest
  rw [fixed_compQ_bind]
  split_ifs
  · exact fixed_harden4Q oracle _ _
  · exact fixed_harden5Q oracle _ _

theorem fixed_cap4DigestQ (oracle : Oracle) (l : Nat) (c0 c1 c2 c3 : Digest) :
    fixedOracleRun oracle (cap4DigestQ l c0 c1 c2 c3) =
      pure (cap4Digest oracle.permutation l c0 c1 c2 c3) := by
  unfold cap4DigestQ cap4Digest
  simp only [fixed_permQ_bind, fixed_oracle_run_pure]

private theorem fixed_specMergeStepQ (oracle : Oracle) (parentH : Nat)
    (cur : List (Nat × Digest)) (sibs : List Digest) :
    fixedOracleRun oracle (specMergeStepQ parentH cur sibs) =
      pure (specMergeStep oracle.compression parentH cur sibs) := by
  induction cur, sibs using specMergeStepQ.induct with
  | case1 sibs => simp [specMergeStepQ, specMergeStep, fixed_oracle_run_pure]
  | case2 u v s rest =>
    simp only [specMergeStepQ, specMergeStep, fixed_oracle_run_bind', fixed_parentDigestQ,
      prob_pure_bind, fixed_oracle_run_pure]
  | case3 u v =>
    simp only [specMergeStepQ, specMergeStep, fixed_oracle_run_bind', fixed_parentDigestQ,
      prob_pure_bind, fixed_oracle_run_pure]
  | case4 u vu v vv rest sibs hpair ih =>
    simp only [specMergeStepQ, specMergeStep, hpair, and_self, ↓reduceIte,
      fixed_oracle_run_bind', fixed_parentDigestQ, ih, prob_pure_bind, fixed_oracle_run_pure]
  | case5 u vu v vv rest hnp s srest ih =>
    simp only [specMergeStepQ, specMergeStep, hnp, ↓reduceIte,
      fixed_oracle_run_bind', fixed_parentDigestQ, ih, prob_pure_bind, fixed_oracle_run_pure]
  | case6 u vu v vv rest hnp ih =>
    simp only [specMergeStepQ, specMergeStep, hnp, ↓reduceIte,
      fixed_oracle_run_bind', fixed_parentDigestQ, ih, prob_pure_bind, fixed_oracle_run_pure]

private theorem fixed_specMergeBinQGo (oracle : Oracle) (rem h : Nat)
    (cur : List (Nat × Digest)) (ls : List Digest) (hh : h + rem = CAP_START) :
    fixedOracleRun oracle (specMergeBinQGo h cur ls) =
      pure (specMergeBinGo oracle.compression h cur ls) := by
  induction rem generalizing h cur ls with
  | zero =>
    have hC : h = CAP_START := by omega
    subst hC
    unfold specMergeBinQGo specMergeBinGo
    simp only [ge_iff_le, le_refl, ↓reduceIte, fixed_oracle_run_pure]
  | succ rem ih =>
    unfold specMergeBinQGo specMergeBinGo
    have hnot : ¬ h ≥ CAP_START := by omega
    simp only [hnot, ↓reduceIte, fixed_oracle_run_bind', fixed_specMergeStepQ, prob_pure_bind]
    exact ih (h + 1) _ _ (by omega)

private theorem fixed_specMerge4StepQ (oracle : Oracle) (l : Nat)
    (cur : List (Nat × Digest)) (sibs : List Digest) :
    fixedOracleRun oracle (specMerge4StepQ l cur sibs) =
      pure (specMerge4Step oracle.permutation l cur sibs) := by
  induction cur, sibs using specMerge4StepQ.induct with
  | case1 sibs => rw [specMerge4StepQ, specMerge4Step]; exact fixed_oracle_run_pure oracle _
  | case2 u vu rest sibs g sp ih =>
    dsimp only [g, sp] at ih
    rw [specMerge4StepQ, specMerge4Step]
    simp only [fixed_oracle_run_bind', fixed_cap4DigestQ, ih, prob_pure_bind, fixed_oracle_run_pure]

private theorem fixed_specMergeCapQGo (oracle : Oracle) (rem l : Nat)
    (cur : List (Nat × Digest)) (ls16 cs : List Digest) (hl : l + rem = 4) :
    fixedOracleRun oracle (specMergeCapQGo l cur ls16 cs) =
      pure (specMergeCapGo oracle.permutation l cur ls16 cs) := by
  induction rem generalizing l cur ls16 cs with
  | zero =>
    have h4 : l = 4 := by omega
    subst h4
    unfold specMergeCapQGo specMergeCapGo
    simp only [ge_iff_le, le_refl, ↓reduceIte]
    cases cur <;> exact fixed_oracle_run_pure oracle _
  | succ rem ih =>
    unfold specMergeCapQGo specMergeCapGo
    have hnot : ¬ l ≥ 4 := by omega
    simp only [hnot, ↓reduceIte]
    by_cases hl0 : l = 0
    · subst hl0
      simp only [↓reduceIte, fixed_oracle_run_bind', fixed_specMerge4StepQ, prob_pure_bind]
      exact ih 1 _ [] cs (by omega)
    · simp only [hl0, ↓reduceIte, fixed_oracle_run_bind', fixed_specMerge4StepQ, prob_pure_bind]
      exact ih (l + 1) _ ls16 _ (by omega)

theorem fixed_mapM {α β : Type} (oracle : Oracle) (l : List α)
    (f : α → OracleComp World β) (g : α → β)
    (hfg : ∀ a ∈ l, fixedOracleRun oracle (f a) = pure (g a)) :
    fixedOracleRun oracle (l.mapM f) = pure (l.map g) := by
  induction l with
  | nil => rw [List.mapM_nil, List.map_nil, fixed_oracle_run_pure]
  | cons a rest ih =>
    rw [List.mapM_cons, List.map_cons]
    simp only [fixed_oracle_run_bind', hfg a (by simp), prob_pure_bind,
      ih (fun x hx => hfg x (by simp [hx])), fixed_oracle_run_pure]

theorem specCheckTraceQ_fixed_isSome (oracle : Oracle) (root : Commitment) (positions : Positions)
    (values : Values positions) (proof : Proof) :
    Option.isSome <$> fixedOracleRun oracle (specCheckTraceQ root positions values proof) =
      pure (specCheckEval oracle.compression oracle.permutation root positions values proof) := by
  unfold specCheckTraceQ specCheckEval
  dsimp only
  set k := positions.card
  set sorted := positions.attach.sort (fun i j => i.1 ≤ j.1)
  set active0 := sorted.map fun i => i.1.val
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, fixed_oracle_run_pure, map_pure]
    cases proof.isEmpty <;> rfl
  · simp only [hk0, ↓reduceIte]
    cases hdec : specDecodeProof k (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) proof with
    | none => simp [fixed_oracle_run_pure]
    | some decoded =>
      rcases decoded with ⟨salts, lowSibs, capSibs⟩
      dsimp only
      rw [fixed_oracle_run_bind']
      rw [fixed_mapM oracle (List.range k) _
        (fun j => match sorted[j]? with
          | some i => (i.1.val, leafEHash oracle.permutation (values i),
                       leafDigest oracle.compression oracle.permutation (salts.getD j 0) i.1 (values i))
          | none => (0, 0, 0))
        (fun j _ => by
          cases sorted[j]? with
          | none => exact fixed_oracle_run_pure oracle _
          | some i => simp only [fixed_oracle_run_bind', fixed_leafDigestWithEH, prob_pure_bind, fixed_oracle_run_pure]),
        prob_pure_bind, fixed_oracle_run_bind',
        fixed_specMergeBinQGo oracle CAP_START 0 _ lowSibs (by omega), prob_pure_bind,
        fixed_oracle_run_bind', fixed_specMergeCapQGo oracle 4 0 _ _ capSibs (by omega),
        prob_pure_bind, fixed_oracle_run_pure, map_pure]
      have hleaves_eq : ((List.range k).map (fun j => match sorted[j]? with
          | some i => (i.1.val, leafEHash oracle.permutation (values i),
                       leafDigest oracle.compression oracle.permutation (salts.getD j 0) i.1 (values i))
          | none => (0, 0, 0))).map (fun t => (t.1, t.2.2)) =
          (List.range k).map (fun j => match sorted[j]? with
            | some i => (i.1.val, leafDigest oracle.compression oracle.permutation (salts.getD j 0) i.1 (values i))
            | none => (0, 0)) := by
        rw [List.map_map]; apply List.map_congr_left; intro j _
        dsimp only [Function.comp_def]; cases sorted[j]? <;> rfl
      rw [hleaves_eq]
      unfold specMergeAll; dsimp only
      cases (specMergeCapGo oracle.permutation 0
          (specMergeBinGo oracle.compression 0 _ lowSibs).1
          (specMergeBinGo oracle.compression 0 _ lowSibs).2 capSibs == root) <;> rfl

theorem specCheckQ_fixed_eq (oracle : Oracle) (root : Commitment) (positions : Positions)
    (values : Values positions) (proof : Proof) :
    fixedOracleRun oracle (specCheckQ root positions values proof) =
      pure (specCheckEval oracle.compression oracle.permutation root positions values proof) := by
  unfold specCheckQ
  rw [map_eq_bind_pure_comp, fixed_oracle_run_bind']
  have h1 : (fixedOracleRun oracle (specCheckTraceQ root positions values proof) >>=
      fun v => fixedOracleRun oracle ((pure ∘ Option.isSome) v)) =
      Option.isSome <$> fixedOracleRun oracle (specCheckTraceQ root positions values proof) := by
    simp only [Function.comp_def, fixed_oracle_run_pure, map_eq_bind_pure_comp]
  rw [h1]
  exact specCheckTraceQ_fixed_isSome oracle root positions values proof

/-! ### Clean-248 Invariant on Decoded Lower Siblings -/

private theorem bytesToNatLE_lt_pow (bs : List Byte) :
    bytesToNatLE bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [bytesToNatLE]
  | cons b rest ih =>
    simp only [bytesToNatLE, List.length_cons, Nat.mul_succ, pow_add]
    have hb : b.toNat < 256 := b.isLt
    have hpow : 2 ^ 8 = 256 := by decide
    nlinarith

private theorem unpack3Loop_vals_lt (n : Nat) (bs : List Byte) (buf bits : Nat) (vs : List Nat)
    (h : unpack3Loop n bs buf bits = some vs) :
    ∀ v ∈ vs, v < 8 := by
  induction n generalizing bs buf bits vs with
  | zero =>
    simp only [unpack3Loop] at h; split_ifs at h; cases h; simp
  | succ n ih =>
    simp only [unpack3Loop] at h
    split_ifs at h with hlt
    · cases bs with
      | nil => cases h
      | cons b rest =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨tail, htail, rfl⟩ := h
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact Nat.mod_lt _ (by decide)
        · exact ih rest _ _ tail htail v hmem
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨tail, htail, rfl⟩ := h
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hmem
      · exact Nat.mod_lt _ (by decide)
      · exact ih bs _ _ tail htail v hmem

private theorem mapM_option_mem {α β : Type} (l : List α) (f : α → Option β) (out : List β)
    (h : l.mapM f = some out) :
    ∀ b ∈ out, ∃ a ∈ l, f a = some b := by
  induction l generalizing out with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst out; simp
  | cons a rest ih =>
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      simp only [hfa] at h
      cases hrest : rest.mapM f with
      | none => simp [hrest] at h
      | some bs =>
        simp only [hrest, Option.pure_def] at h
        cases h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨a, by simp, hfa⟩
        · obtain ⟨a', ha', hfa'⟩ := ih bs hrest x hmem
          exact ⟨a', by simp [ha'], hfa'⟩

private theorem ofNat_clean248 {n : Nat} (hn : n < 2 ^ 248) :
    (BitVec.ofNat 256 n).extractLsb' 248 8 = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hlt256 : n < 2 ^ 256 := lt_trans hn (by norm_num)
  rw [Nat.mod_eq_of_lt hlt256, Nat.div_eq_of_lt hn]

theorem specDecodeProof_clean248 {k ml0 ml5 ml6 mh : Nat} {proof : Proof}
    {salts : List Salt} {lowSibs capSibs : List Digest}
    (hdec : specDecodeProof k ml0 ml5 ml6 mh proof = some (salts, lowSibs, capSibs)) :
    ∀ d ∈ lowSibs, d.extractLsb' 248 8 = 0#8 := by
  unfold specDecodeProof at hdec
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte] at hdec; split_ifs at hdec; cases hdec; simp
  · simp only [hk0, ↓reduceIte] at hdec
    by_cases hlen : proof.length ≠ expectedProofLen k ml0 ml5 ml6 mh
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlen)] at hdec; cases hdec
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlen)] at hdec
      cases hunp5 : unpack5 _ k with
      | none => rw [hunp5] at hdec; cases hdec
      | some salt5 =>
        rw [hunp5] at hdec; dsimp only at hdec
        cases hunp3 : unpack3 _ (ml0 + ml5 + ml6 + ml5 / 15) with
        | none => rw [hunp3] at hdec; cases hdec
        | some bits3 =>
          rw [hunp3] at hdec; dsimp only at hdec
          cases hd21 : (List.range (ml0 / 9)).mapM (m := Option) _ with
          | none => rw [hd21] at hdec; cases hdec
          | some d21 =>
            rw [hd21] at hdec; dsimp only at hdec
            cases htl21 : List.mapM (m := Option) (decodeTailDigit 21) _ with
            | none => rw [htl21] at hdec; cases hdec
            | some tl21 =>
              rw [htl21] at hdec; dsimp only at hdec
              cases hd67 : (List.range (ml5 / 15)).mapM (m := Option) _ with
              | none => rw [hd67] at hdec; cases hdec
              | some d67 =>
                rw [hd67] at hdec; dsimp only at hdec
                cases htl67 : List.mapM (m := Option) (decodeTailDigit 67) _ with
                | none => rw [htl67] at hdec; cases hdec
                | some tl67 =>
                  rw [htl67] at hdec; dsimp only at hdec
                  cases hd47 : (List.range (ml6 / 10)).mapM (m := Option) _ with
                  | none => rw [hd47] at hdec; cases hdec
                  | some d47 =>
                    rw [hd47] at hdec; dsimp only at hdec
                    cases htl47 : List.mapM (m := Option) (decodeTailDigit 47) _ with
                    | none => rw [htl47] at hdec; cases hdec
                    | some tl47 =>
                      rw [htl47] at hdec; dsimp only at hdec
                      injection hdec with htup
                      injection htup with _ hrest_eq
                      injection hrest_eq with hlow_eq _
                      subst hlow_eq
                      have hbits3_lt : ∀ v ∈ bits3, v < 8 := unpack3Loop_vals_lt _ _ _ _ bits3 hunp3
                      have htops_lt : ∀ d ∈ d21.flatten ++ tl21 ++ d67.flatten ++ tl67 ++ d47.flatten ++ tl47, d < 67 := by
                        intro d hd
                        simp only [List.mem_append] at hd
                        rcases hd with (((((h1 | h2) | h3) | h4) | h5) | h6)
                        · obtain ⟨ds, hds, hm⟩ := List.mem_flatten.mp h1
                          obtain ⟨_, _, hc⟩ := mapM_option_mem _ _ d21 hd21 ds hds
                          have := (decodeBase21_digits_lt hc).2 d hm; omega
                        · obtain ⟨_, _, hb⟩ := mapM_option_mem _ _ tl21 htl21 d h2
                          unfold decodeTailDigit at hb; split_ifs at hb with hlt; cases hb; omega
                        · obtain ⟨ds, hds, hm⟩ := List.mem_flatten.mp h3
                          obtain ⟨_, _, hc⟩ := mapM_option_mem _ _ d67 hd67 ds hds
                          exact (decodeBase67_digits_lt hc).2 d hm
                        · obtain ⟨_, _, hb⟩ := mapM_option_mem _ _ tl67 htl67 d h4
                          unfold decodeTailDigit at hb; split_ifs at hb with hlt; cases hb; exact hlt
                        · obtain ⟨ds, hds, hm⟩ := List.mem_flatten.mp h5
                          obtain ⟨_, _, hc⟩ := mapM_option_mem _ _ d47 hd47 ds hds
                          have := (decodeBase47_digits_lt hc).2 d hm; omega
                        · obtain ⟨_, _, hb⟩ := mapM_option_mem _ _ tl47 htl47 d h6
                          unfold decodeTailDigit at hb; split_ifs at hb with hlt; cases hb; omega
                      intro dig hdig
                      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hdig
                      apply ofNat_clean248
                      have hlo : bytesToNatLE (((proof.drop (14 * k)).take (28 * (ml0 + ml5 + ml6)) |>.drop (28 * t)).take 28) < 2 ^ 224 := by
                        have hlt := bytesToNatLE_lt_pow (((proof.drop (14 * k)).take (28 * (ml0 + ml5 + ml6)) |>.drop (28 * t)).take 28)
                        have hlen28 := List.length_take_le 28 (((proof.drop (14 * k)).take (28 * (ml0 + ml5 + ml6))).drop (28 * t))
                        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
                      have hrem : (bits3.take (ml0 + ml5 + ml6)).getD t 0 < 8 := by
                        rw [List.getD_eq_getElem?_getD]
                        cases hg : (bits3.take (ml0 + ml5 + ml6))[t]? with
                        | none => decide
                        | some v => exact hbits3_lt v (List.mem_of_mem_take (List.mem_of_getElem? hg))
                      have hdg : (d21.flatten ++ tl21 ++ d67.flatten ++ tl67 ++ d47.flatten ++ tl47).getD t 0 < 67 := by
                        rw [List.getD_eq_getElem?_getD]
                        cases hg : (d21.flatten ++ tl21 ++ d67.flatten ++ tl67 ++ d47.flatten ++ tl47)[t]? with
                        | none => decide
                        | some v => exact htops_lt v (List.mem_of_getElem? hg)
                      have hpow : 2 ^ 224 + 7 * 2 ^ 224 + 66 * 2 ^ 227 < 2 ^ 248 := by norm_num
                      nlinarith

/-! ### Part A: Compression-Cache Coverage & Uniqueness (`HasVerifiedCompPath`) -/

def Harden8Covered (cache : CompressionCache) (x0 : BitVec 512) (y0 d : Digest) : Prop :=
  (tagByte x0).toNat = 0x00 ∧
  cacheGet cache x0 = some y0 ∧
  ∃ y1 y2 y3 y4 y5 y6 y7 y8 : Digest,
    cacheGet cache (hardenInput y0 (BitVec.ofNat 8 0x20)) = some y1 ∧
    cacheGet cache (hardenInput y1 (BitVec.ofNat 8 0x21)) = some y2 ∧
    cacheGet cache (hardenInput y2 (BitVec.ofNat 8 0x22)) = some y3 ∧
    cacheGet cache (hardenInput y3 (BitVec.ofNat 8 0x23)) = some y4 ∧
    cacheGet cache (hardenInput y4 (BitVec.ofNat 8 0x24)) = some y5 ∧
    cacheGet cache (hardenInput y5 (BitVec.ofNat 8 0x25)) = some y6 ∧
    cacheGet cache (hardenInput y6 (BitVec.ofNat 8 0x26)) = some y7 ∧
    cacheGet cache (hardenInput y7 (BitVec.ofNat 8 0x27)) = some y8 ∧
    d = reduce21 y8

def Harden4Covered (cache : CompressionCache) (h : Nat) (x0 : BitVec 512) (y0 d : Digest) : Prop :=
  1 ≤ h ∧ h < 12 ∧
  (tagByte x0).toNat = 0x10 + (h - 1) ∧
  cacheGet cache x0 = some y0 ∧
  ∃ y1 y2 y3 y4 : Digest,
    cacheGet cache (hardenInput y0 (BitVec.ofNat 8 (0x20 + 8 * h))) = some y1 ∧
    cacheGet cache (hardenInput y1 (BitVec.ofNat 8 (0x20 + 8 * h + 1))) = some y2 ∧
    cacheGet cache (hardenInput y2 (BitVec.ofNat 8 (0x20 + 8 * h + 2))) = some y3 ∧
    cacheGet cache (hardenInput y3 (BitVec.ofNat 8 (0x20 + 8 * h + 3))) = some y4 ∧
    d = reduce17 y4

def Harden5Covered (cache : CompressionCache) (h : Nat) (x0 : BitVec 512) (y0 d : Digest) : Prop :=
  12 ≤ h ∧ h < 17 ∧
  (tagByte x0).toNat = 0x10 + (h - 1) ∧
  cacheGet cache x0 = some y0 ∧
  ∃ y1 y2 y3 y4 y5 : Digest,
    cacheGet cache (hardenInput y0 (BitVec.ofNat 8 (0x20 + 8 * h))) = some y1 ∧
    cacheGet cache (hardenInput y1 (BitVec.ofNat 8 (0x20 + 8 * h + 1))) = some y2 ∧
    cacheGet cache (hardenInput y2 (BitVec.ofNat 8 (0x20 + 8 * h + 2))) = some y3 ∧
    cacheGet cache (hardenInput y3 (BitVec.ofNat 8 (0x20 + 8 * h + 3))) = some y4 ∧
    cacheGet cache (hardenInput y4 (BitVec.ofNat 8 (0x20 + 8 * h + 4))) = some y5 ∧
    d = reduce47 y5

def LeafCompCovered (cache : CompressionCache) (salt : Salt) (idx : Index) (eh d : Digest) : Prop :=
  ∃ y0 : Digest, Harden8Covered cache (leafCall0Input eh salt idx) y0 d

def ParentCovered (cache : CompressionCache) (parentH : Nat) (L R d : Digest) : Prop :=
  if parentH < 12 then
    ∃ y0 : Digest, Harden4Covered cache parentH (packPair31 L R (BitVec.ofNat 8 (0x10 + (parentH - 1)))) y0 d
  else
    ∃ y0 : Digest, Harden5Covered cache parentH (packPair31 L R (BitVec.ofNat 8 (0x10 + (parentH - 1)))) y0 d

private theorem cache_inj_of_not_bad {cache : CompressionCache} (hgood : ¬ CacheBad cache)
    {x₁ x₂ : BitVec 512} {y : Digest}
    (h1 : cacheGet cache x₁ = some y) (h2 : cacheGet cache x₂ = some y) : x₁ = x₂ := by
  by_contra hne
  exact hgood (Or.inl ⟨x₁, x₂, y, y, hne, h1, h2, HEq.rfl⟩)

theorem harden8Covered_inj {cache : CompressionCache} (hgood : ¬ CacheBad cache)
    {x0a x0b : BitVec 512} {y0a y0b d : Digest}
    (ha : Harden8Covered cache x0a y0a d) (hb : Harden8Covered cache x0b y0b d) :
    x0a = x0b := by
  obtain ⟨ht0a, c0a, y1a, y2a, y3a, y4a, y5a, y6a, y7a, y8a, c1a, c2a, c3a, c4a, c5a, c6a, c7a, c8a, hda⟩ := ha
  obtain ⟨ht0b, c0b, y1b, y2b, y3b, y4b, y5b, y6b, y7b, y8b, c1b, c2b, c3b, c4b, c5b, c6b, c7b, c8b, hdb⟩ := hb
  have hkey : reduce21Key y8a = reduce21Key y8b := (reduce21_eq_iff y8a y8b).mp (hda.symm.trans hdb)
  have hva : IsValidH0 cache (hardenInput y7a (BitVec.ofNat 8 0x27)) :=
    ⟨by simp [c8a], x0a, y0a, y1a, y2a, y3a, y4a, y5a, y6a, y7a, ht0a, c0a, c1a, c2a, c3a, c4a, c5a, c6a, c7a, rfl⟩
  have hvb : IsValidH0 cache (hardenInput y7b (BitVec.ofNat 8 0x27)) :=
    ⟨by simp [c8b], x0b, y0b, y1b, y2b, y3b, y4b, y5b, y6b, y7b, ht0b, c0b, c1b, c2b, c3b, c4b, c5b, c6b, c7b, rfl⟩
  have hx8 : hardenInput y7a (BitVec.ofNat 8 0x27) = hardenInput y7b (BitVec.ofNat 8 0x27) := by
    by_contra hne; exact hgood (Or.inr (Or.inl ⟨_, _, y8a, y8b, hva, hvb, hne, c8a, c8b, hkey⟩))
  have hy7 : y7a = y7b := (hardenInput_inj hx8).1
  have hy6 : y6a = y6b := (hardenInput_inj (cache_inj_of_not_bad hgood c7a (hy7 ▸ c7b))).1
  have hy5 : y5a = y5b := (hardenInput_inj (cache_inj_of_not_bad hgood c6a (hy6 ▸ c6b))).1
  have hy4 : y4a = y4b := (hardenInput_inj (cache_inj_of_not_bad hgood c5a (hy5 ▸ c5b))).1
  have hy3 : y3a = y3b := (hardenInput_inj (cache_inj_of_not_bad hgood c4a (hy4 ▸ c4b))).1
  have hy2 : y2a = y2b := (hardenInput_inj (cache_inj_of_not_bad hgood c3a (hy3 ▸ c3b))).1
  have hy1 : y1a = y1b := (hardenInput_inj (cache_inj_of_not_bad hgood c2a (hy2 ▸ c2b))).1
  have hy0 : y0a = y0b := (hardenInput_inj (cache_inj_of_not_bad hgood c1a (hy1 ▸ c1b))).1
  exact cache_inj_of_not_bad hgood c0a (hy0 ▸ c0b)

theorem harden4Covered_inj {cache : CompressionCache} (hgood : ¬ CacheBad cache)
    {h : Nat} {x0a x0b : BitVec 512} {y0a y0b d : Digest}
    (ha : Harden4Covered cache h x0a y0a d) (hb : Harden4Covered cache h x0b y0b d) :
    x0a = x0b := by
  obtain ⟨h1, h2, ht0a, c0a, y1a, y2a, y3a, y4a, c1a, c2a, c3a, c4a, hda⟩ := ha
  obtain ⟨_, _, ht0b, c0b, y1b, y2b, y3b, y4b, c1b, c2b, c3b, c4b, hdb⟩ := hb
  have hkey : reduce17Key y4a = reduce17Key y4b := (reduce17_eq_iff y4a y4b).mp (hda.symm.trans hdb)
  have hva : IsValidH5 cache (hardenInput y3a (BitVec.ofNat 8 (0x20 + 8 * h + 3))) :=
    ⟨by simp [c4a], h, h1, h2, x0a, y0a, y1a, y2a, y3a, ht0a, c0a, c1a, c2a, c3a, rfl⟩
  have hvb : IsValidH5 cache (hardenInput y3b (BitVec.ofNat 8 (0x20 + 8 * h + 3))) :=
    ⟨by simp [c4b], h, h1, h2, x0b, y0b, y1b, y2b, y3b, ht0b, c0b, c1b, c2b, c3b, rfl⟩
  have hx4 : hardenInput y3a (BitVec.ofNat 8 (0x20 + 8 * h + 3)) =
      hardenInput y3b (BitVec.ofNat 8 (0x20 + 8 * h + 3)) := by
    by_contra hne; exact hgood (Or.inr (Or.inr (Or.inl ⟨_, _, y4a, y4b, hva, hvb, hne, c4a, c4b, hkey⟩)))
  have hy3 : y3a = y3b := (hardenInput_inj hx4).1
  have hy2 : y2a = y2b := (hardenInput_inj (cache_inj_of_not_bad hgood c3a (hy3 ▸ c3b))).1
  have hy1 : y1a = y1b := (hardenInput_inj (cache_inj_of_not_bad hgood c2a (hy2 ▸ c2b))).1
  have hy0 : y0a = y0b := (hardenInput_inj (cache_inj_of_not_bad hgood c1a (hy1 ▸ c1b))).1
  exact cache_inj_of_not_bad hgood c0a (hy0 ▸ c0b)

theorem harden5Covered_inj {cache : CompressionCache} (hgood : ¬ CacheBad cache)
    {h : Nat} {x0a x0b : BitVec 512} {y0a y0b d : Digest}
    (ha : Harden5Covered cache h x0a y0a d) (hb : Harden5Covered cache h x0b y0b d) :
    x0a = x0b := by
  obtain ⟨h1, h2, ht0a, c0a, y1a, y2a, y3a, y4a, y5a, c1a, c2a, c3a, c4a, c5a, hda⟩ := ha
  obtain ⟨_, _, ht0b, c0b, y1b, y2b, y3b, y4b, y5b, c1b, c2b, c3b, c4b, c5b, hdb⟩ := hb
  have hkey : reduce47Key y5a = reduce47Key y5b := (reduce47_eq_iff y5a y5b).mp (hda.symm.trans hdb)
  have hva : IsValidH6 cache (hardenInput y4a (BitVec.ofNat 8 (0x20 + 8 * h + 4))) :=
    ⟨by simp [c5a], h, h1, h2, x0a, y0a, y1a, y2a, y3a, y4a, ht0a, c0a, c1a, c2a, c3a, c4a, rfl⟩
  have hvb : IsValidH6 cache (hardenInput y4b (BitVec.ofNat 8 (0x20 + 8 * h + 4))) :=
    ⟨by simp [c5b], h, h1, h2, x0b, y0b, y1b, y2b, y3b, y4b, ht0b, c0b, c1b, c2b, c3b, c4b, rfl⟩
  have hx5 : hardenInput y4a (BitVec.ofNat 8 (0x20 + 8 * h + 4)) =
      hardenInput y4b (BitVec.ofNat 8 (0x20 + 8 * h + 4)) := by
    by_contra hne; exact hgood (Or.inr (Or.inr (Or.inr ⟨_, _, y5a, y5b, hva, hvb, hne, c5a, c5b, hkey⟩)))
  have hy4 : y4a = y4b := (hardenInput_inj hx5).1
  have hy3 : y3a = y3b := (hardenInput_inj (cache_inj_of_not_bad hgood c4a (hy4 ▸ c4b))).1
  have hy2 : y2a = y2b := (hardenInput_inj (cache_inj_of_not_bad hgood c3a (hy3 ▸ c3b))).1
  have hy1 : y1a = y1b := (hardenInput_inj (cache_inj_of_not_bad hgood c2a (hy2 ▸ c2b))).1
  have hy0 : y0a = y0b := (hardenInput_inj (cache_inj_of_not_bad hgood c1a (hy1 ▸ c1b))).1
  exact cache_inj_of_not_bad hgood c0a (hy0 ▸ c0b)

theorem parentCovered_inj {cache : CompressionCache} (hgood : ¬ CacheBad cache)
    {parentH : Nat} {L₀ R₀ L₁ R₁ d : Digest}
    (hL0 : L₀.extractLsb' 248 8 = 0#8) (hR0 : R₀.extractLsb' 248 8 = 0#8)
    (hL1 : L₁.extractLsb' 248 8 = 0#8) (hR1 : R₁.extractLsb' 248 8 = 0#8)
    (h0 : ParentCovered cache parentH L₀ R₀ d) (h1 : ParentCovered cache parentH L₁ R₁ d) :
    L₀ = L₁ ∧ R₀ = R₁ := by
  unfold ParentCovered at h0 h1
  split_ifs at h0 h1
  · obtain ⟨y0a, ha⟩ := h0; obtain ⟨y0b, hb⟩ := h1
    have hpack := harden4Covered_inj hgood ha hb
    exact ⟨(packPair31_inj hL0 hR0 hL1 hR1 hpack).1, (packPair31_inj hL0 hR0 hL1 hR1 hpack).2.1⟩
  · obtain ⟨y0a, ha⟩ := h0; obtain ⟨y0b, hb⟩ := h1
    have hpack := harden5Covered_inj hgood ha hb
    exact ⟨(packPair31_inj hL0 hR0 hL1 hR1 hpack).1, (packPair31_inj hL0 hR0 hL1 hR1 hpack).2.1⟩

theorem leafCompCovered_inj {cache : CompressionCache} (hgood : ¬ CacheBad cache)
    {s₀ s₁ : Salt} {idx : Index} {eh₀ eh₁ dig : Digest}
    (h0 : LeafCompCovered cache s₀ idx eh₀ dig) (h1 : LeafCompCovered cache s₁ idx eh₁ dig) :
    eh₀ = eh₁ := by
  obtain ⟨y0a, ha⟩ := h0; obtain ⟨y0b, hb⟩ := h1
  exact (leafCall0Input_inj (harden8Covered_inj hgood ha hb)).1

def CacheExtends (c₁ c₂ : CompressionCache) : Prop :=
  ∀ x y, cacheGet c₁ x = some y → cacheGet c₂ x = some y

theorem cacheExtends_refl (c : CompressionCache) : CacheExtends c c := fun _ _ h => h
theorem cacheExtends_trans {c₁ c₂ c₃ : CompressionCache}
    (h12 : CacheExtends c₁ c₂) (h23 : CacheExtends c₂ c₃) : CacheExtends c₁ c₃ :=
  fun x y h => h23 x y (h12 x y h)

theorem compressionRun_cacheExtends (perm : Perm) {α : Type}
    (comp : OracleComp World α) (c₁ : CompressionCache)
    (res : α × CompressionCache) (hmem : res ∈ support (compressionRun perm comp c₁)) :
    CacheExtends c₁ res.2 := by
  induction comp using OracleComp.inductionOn generalizing c₁ with
  | pure v =>
    rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst res; exact cacheExtends_refl c₁
  | query_bind query next ih =>
    rcases query with coins | pub
    · rw [compression_run_private, mem_support_bind_iff] at hmem
      obtain ⟨a, _, htail⟩ := hmem; exact ih a c₁ htail
    · rcases pub with input | (input | input)
      · rw [compression_run_compress] at hmem
        cases hcached : c₁ input with
        | some ans => rw [hcached] at hmem; exact ih ans c₁ hmem
        | none =>
          rw [hcached, mem_support_bind_iff] at hmem
          obtain ⟨ans, _, htail⟩ := hmem
          have hstep : CacheExtends c₁ (c₁.cacheQuery input ans) := by
            intro x y hxy
            have hne : x ≠ input := by
              intro hEq; subst hEq; change c₁ x = some y at hxy; rw [hcached] at hxy; cases hxy
            change (c₁.cacheQuery input ans) x = some y
            rw [QueryCache.cacheQuery_of_ne c₁ ans hne]; exact hxy
          exact cacheExtends_trans hstep (ih ans (c₁.cacheQuery input ans) htail)
      · rw [compression_run_permute] at hmem; exact ih _ c₁ hmem
      · rw [compression_run_inverse] at hmem; exact ih _ c₁ hmem

theorem harden8Covered_mono {c₁ c₂ : CompressionCache} (hext : CacheExtends c₁ c₂)
    {x0 : BitVec 512} {y0 d : Digest} (hc : Harden8Covered c₁ x0 y0 d) :
    Harden8Covered c₂ x0 y0 d := by
  obtain ⟨ht, c0, y1, y2, y3, y4, y5, y6, y7, y8, c1, c2, c3, c4, c5, c6, c7, c8, hd⟩ := hc
  exact ⟨ht, hext _ _ c0, y1, y2, y3, y4, y5, y6, y7, y8,
    hext _ _ c1, hext _ _ c2, hext _ _ c3, hext _ _ c4,
    hext _ _ c5, hext _ _ c6, hext _ _ c7, hext _ _ c8, hd⟩

theorem harden4Covered_mono {c₁ c₂ : CompressionCache} (hext : CacheExtends c₁ c₂)
    {h : Nat} {x0 : BitVec 512} {y0 d : Digest} (hc : Harden4Covered c₁ h x0 y0 d) :
    Harden4Covered c₂ h x0 y0 d := by
  obtain ⟨h1, h2, ht, c0, y1, y2, y3, y4, c1, c2, c3, c4, hd⟩ := hc
  exact ⟨h1, h2, ht, hext _ _ c0, y1, y2, y3, y4,
    hext _ _ c1, hext _ _ c2, hext _ _ c3, hext _ _ c4, hd⟩

theorem harden5Covered_mono {c₁ c₂ : CompressionCache} (hext : CacheExtends c₁ c₂)
    {h : Nat} {x0 : BitVec 512} {y0 d : Digest} (hc : Harden5Covered c₁ h x0 y0 d) :
    Harden5Covered c₂ h x0 y0 d := by
  obtain ⟨h1, h2, ht, c0, y1, y2, y3, y4, y5, c1, c2, c3, c4, c5, hd⟩ := hc
  exact ⟨h1, h2, ht, hext _ _ c0, y1, y2, y3, y4, y5,
    hext _ _ c1, hext _ _ c2, hext _ _ c3, hext _ _ c4, hext _ _ c5, hd⟩

theorem leafCompCovered_mono {c₁ c₂ : CompressionCache} (hext : CacheExtends c₁ c₂)
    {s : Salt} {idx : Index} {eh d : Digest} (hc : LeafCompCovered c₁ s idx eh d) :
    LeafCompCovered c₂ s idx eh d := by
  obtain ⟨y0, h8⟩ := hc; exact ⟨y0, harden8Covered_mono hext h8⟩

theorem parentCovered_mono {c₁ c₂ : CompressionCache} (hext : CacheExtends c₁ c₂)
    {parentH : Nat} {L R d : Digest} (hc : ParentCovered c₁ parentH L R d) :
    ParentCovered c₂ parentH L R d := by
  unfold ParentCovered at hc ⊢
  split_ifs at hc ⊢
  · obtain ⟨y0, hh4⟩ := hc; exact ⟨y0, harden4Covered_mono hext hh4⟩
  · obtain ⟨y0, hh5⟩ := hc; exact ⟨y0, harden5Covered_mono hext hh5⟩

/-- A cache-backed binary authentication path from leaf `(i, eh)` up to height-16 digest `top16`. -/
def HasVerifiedCompPath (cache : CompressionCache) (top16 : Digest) (i : Index) (eh : Digest) : Prop :=
  ∃ (s : Salt) (node sib : Nat → Digest),
    LeafCompCovered cache s i eh (node 0) ∧
    node CAP_START = top16 ∧
    (∀ h < CAP_START, (node h).extractLsb' 248 8 = 0#8 ∧ (sib h).extractLsb' 248 8 = 0#8 ∧
      ParentCovered cache (h + 1)
        (if (i.val / 2 ^ h) % 2 = 0 then node h else sib h)
        (if (i.val / 2 ^ h) % 2 = 0 then sib h else node h)
        (node (h + 1)))

theorem hasVerifiedCompPath_mono {c₁ c₂ : CompressionCache} (hext : CacheExtends c₁ c₂)
    {top16 : Digest} {i : Index} {eh : Digest} (hp : HasVerifiedCompPath c₁ top16 i eh) :
    HasVerifiedCompPath c₂ top16 i eh := by
  obtain ⟨s, node, sib, hleaf, htop, hsteps⟩ := hp
  exact ⟨s, node, sib, leafCompCovered_mono hext hleaf, htop, fun h hh =>
    let ⟨h1, h2, h3⟩ := hsteps h hh
    ⟨h1, h2, parentCovered_mono hext h3⟩⟩

theorem hasVerifiedCompPath_unique {cache : CompressionCache} (hgood : ¬ CacheBad cache)
    {top16 : Digest} {i : Index} {eh₀ eh₁ : Digest}
    (hp0 : HasVerifiedCompPath cache top16 i eh₀)
    (hp1 : HasVerifiedCompPath cache top16 i eh₁) :
    eh₀ = eh₁ := by
  obtain ⟨s0, node0, sib0, hleaf0, htop0, hsteps0⟩ := hp0
  obtain ⟨s1, node1, sib1, hleaf1, htop1, hsteps1⟩ := hp1
  have hwalk : ∀ rem h, h + rem = CAP_START → node0 h = node1 h := by
    intro rem
    induction rem with
    | zero =>
      intro h hh
      have hC : h = CAP_START := by omega
      subst hC; exact htop0.trans htop1.symm
    | succ rem ih =>
      intro h hh
      have hlt : h < CAP_START := by omega
      have hpar := ih (h + 1) (by omega)
      obtain ⟨hn0, hs0, hp0'⟩ := hsteps0 h hlt
      obtain ⟨hn1, hs1, hp1'⟩ := hsteps1 h hlt
      rw [hpar] at hp0'
      by_cases hev : (i.val / 2 ^ h) % 2 = 0
      · simp only [hev, ↓reduceIte] at hp0' hp1'
        exact (parentCovered_inj hgood hn0 hs0 hn1 hs1 hp0' hp1').1
      · simp only [hev, ↓reduceIte] at hp0' hp1'
        exact (parentCovered_inj hgood hs0 hn0 hs1 hn1 hp0' hp1').2
  have h0 : node0 0 = node1 0 := hwalk CAP_START 0 (by omega)
  rw [h0] at hleaf0
  exact leafCompCovered_inj hgood hleaf0 hleaf1

private theorem compression_run_bind' (perm : Perm) {α β : Type}
    (first : OracleComp World α) (next : α → OracleComp World β) (cache : CompressionCache) :
    compressionRun perm (first >>= next) cache =
      (compressionRun perm first cache >>= fun r => compressionRun perm (next r.1) r.2) := by
  simp [compressionRun, simulateQ_bind, StateT.run_bind]

private theorem compQ_cache (perm : Perm) (x : BitVec 512) (c₁ : CompressionCache)
    (res : Digest × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (compQ x) c₁)) :
    cacheGet res.2 x = some res.1 := by
  have hrun := compression_run_compress perm x (fun d : Digest => pure d) c₁
  have h1 : compQ x = ((liftM (World.query (.inr (.inl x))) : OracleComp World _) >>= fun d : Digest => pure d) :=
    (bind_pure _).symm
  rw [h1, hrun] at hmem
  cases hc : c₁ x with
  | some ans =>
    rw [hc] at hmem; dsimp only at hmem
    change res ∈ support (compressionRun perm (pure (ans : Digest)) c₁) at hmem
    rw [compression_run_pure, support_pure] at hmem
    have hEq : res = (ans, c₁) := hmem; subst hEq; exact hc
  | none =>
    rw [hc] at hmem; dsimp only at hmem
    rw [mem_support_bind_iff] at hmem
    obtain ⟨ans, _, htail⟩ := hmem
    change res ∈ support (compressionRun perm (pure (ans : Digest)) (c₁.cacheQuery x ans)) at htail
    rw [compression_run_pure, support_pure] at htail
    have hEq : res = (ans, c₁.cacheQuery x ans) := htail; subst hEq
    exact QueryCache.cacheQuery_self c₁ x ans

private theorem harden8Q_covered (perm : Perm) (x0 : BitVec 512) (ht0 : (tagByte x0).toNat = 0x00)
    (y0 : Digest) (c₁ : CompressionCache) (hc0 : cacheGet c₁ x0 = some y0)
    (res : Digest × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (harden8Q y0 0x20) c₁)) :
    Harden8Covered res.2 x0 y0 res.1 ∧ res.1.extractLsb' 248 8 = 0#8 := by
  unfold harden8Q at hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y1, c2⟩, h1, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y2, c3⟩, h2, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y3, c4⟩, h3, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y4, c5⟩, h4, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y5, c6⟩, h5, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y6, c7⟩, h6, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y7, c8⟩, h7, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y8, c9⟩, h8, hmem⟩ := hmem
  rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
  subst res
  have e1 := compressionRun_cacheExtends perm _ c₁ _ h1
  have e2 := compressionRun_cacheExtends perm _ c2 _ h2
  have e3 := compressionRun_cacheExtends perm _ c3 _ h3
  have e4 := compressionRun_cacheExtends perm _ c4 _ h4
  have e5 := compressionRun_cacheExtends perm _ c5 _ h5
  have e6 := compressionRun_cacheExtends perm _ c6 _ h6
  have e7 := compressionRun_cacheExtends perm _ c7 _ h7
  have e8 := compressionRun_cacheExtends perm _ c8 _ h8
  have e78 := cacheExtends_trans e7 e8
  have e68 := cacheExtends_trans e6 e78
  have e58 := cacheExtends_trans e5 e68
  have e48 := cacheExtends_trans e4 e58
  have e38 := cacheExtends_trans e3 e48
  have e28 := cacheExtends_trans e2 e38
  have e18 := cacheExtends_trans e1 e28
  refine ⟨⟨ht0, e18 _ _ hc0, y1, y2, y3, y4, y5, y6, y7, y8,
    e28 _ _ (compQ_cache perm _ c₁ _ h1),
    e38 _ _ (compQ_cache perm _ c2 _ h2),
    e48 _ _ (compQ_cache perm _ c3 _ h3),
    e58 _ _ (compQ_cache perm _ c4 _ h4),
    e68 _ _ (compQ_cache perm _ c5 _ h5),
    e78 _ _ (compQ_cache perm _ c6 _ h6),
    e8 _ _ (compQ_cache perm _ c7 _ h7),
    compQ_cache perm _ c8 _ h8, rfl⟩, reduce21_clean248 y8⟩

private theorem harden4Q_covered (perm : Perm) (h : Nat) (h1 : 1 ≤ h) (h2 : h < 12)
    (x0 : BitVec 512) (ht0 : (tagByte x0).toNat = 0x10 + (h - 1)) (y0 : Digest)
    (c₁ : CompressionCache) (hc0 : cacheGet c₁ x0 = some y0)
    (res : Digest × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (harden4Q y0 (0x20 + 8 * h)) c₁)) :
    Harden4Covered res.2 h x0 y0 res.1 ∧ res.1.extractLsb' 248 8 = 0#8 := by
  unfold harden4Q at hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y1, ca⟩, ha, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y2, cb⟩, hb, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y3, cc⟩, hc, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y4, cd⟩, hd, hmem⟩ := hmem
  rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
  subst res
  have e1 := compressionRun_cacheExtends perm _ c₁ _ ha
  have e2 := compressionRun_cacheExtends perm _ ca _ hb
  have e3 := compressionRun_cacheExtends perm _ cb _ hc
  have e4 := compressionRun_cacheExtends perm _ cc _ hd
  have e34 := cacheExtends_trans e3 e4
  have e24 := cacheExtends_trans e2 e34
  have e14 := cacheExtends_trans e1 e24
  refine ⟨⟨h1, h2, ht0, e14 _ _ hc0, y1, y2, y3, y4,
    e24 _ _ (compQ_cache perm _ c₁ _ ha),
    e34 _ _ (compQ_cache perm _ ca _ hb),
    e4 _ _ (compQ_cache perm _ cb _ hc),
    compQ_cache perm _ cc _ hd, rfl⟩, reduce17_clean248 y4⟩

private theorem harden5Q_covered (perm : Perm) (h : Nat) (h1 : 12 ≤ h) (h2 : h < 17)
    (x0 : BitVec 512) (ht0 : (tagByte x0).toNat = 0x10 + (h - 1)) (y0 : Digest)
    (c₁ : CompressionCache) (hc0 : cacheGet c₁ x0 = some y0)
    (res : Digest × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (harden5Q y0 (0x20 + 8 * h)) c₁)) :
    Harden5Covered res.2 h x0 y0 res.1 ∧ res.1.extractLsb' 248 8 = 0#8 := by
  unfold harden5Q at hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y1, ca⟩, ha, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y2, cb⟩, hb, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y3, cc⟩, hc, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y4, cd⟩, hd, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y5, ce⟩, he, hmem⟩ := hmem
  rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
  subst res
  have e1 := compressionRun_cacheExtends perm _ c₁ _ ha
  have e2 := compressionRun_cacheExtends perm _ ca _ hb
  have e3 := compressionRun_cacheExtends perm _ cb _ hc
  have e4 := compressionRun_cacheExtends perm _ cc _ hd
  have e5 := compressionRun_cacheExtends perm _ cd _ he
  have e45 := cacheExtends_trans e4 e5
  have e35 := cacheExtends_trans e3 e45
  have e25 := cacheExtends_trans e2 e35
  have e15 := cacheExtends_trans e1 e25
  refine ⟨⟨h1, h2, ht0, e15 _ _ hc0, y1, y2, y3, y4, y5,
    e25 _ _ (compQ_cache perm _ c₁ _ ha),
    e35 _ _ (compQ_cache perm _ ca _ hb),
    e45 _ _ (compQ_cache perm _ cb _ hc),
    e5 _ _ (compQ_cache perm _ cc _ hd),
    compQ_cache perm _ cd _ he, rfl⟩, reduce47_clean248 y5⟩

private theorem leafDigestWithEH_compCovered (perm : Perm) (salt : Salt) (idx : Index) (entry : Entry)
    (c₁ : CompressionCache) (res : (Digest × Digest) × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (leafDigestWithEH salt idx entry) c₁)) :
    LeafCompCovered res.2 salt idx res.1.1 res.1.2 ∧ res.1.2.extractLsb' 248 8 = 0#8 := by
  unfold leafDigestWithEH at hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨eh, c0⟩, _, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y0, c2⟩, h0, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨d, c3⟩, hd, hmem⟩ := hmem
  rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
  subst res
  have ht0 : (tagByte (leafCall0Input eh salt idx)).toNat = 0x00 := by
    rw [tagByte_leafCall0Input]; rfl
  have ⟨hh8, hcl⟩ := harden8Q_covered perm _ ht0 y0 c2 (compQ_cache perm _ c0 _ h0) (d, c3) hd
  exact ⟨⟨y0, hh8⟩, hcl⟩

private theorem parentDigestQ_covered (perm : Perm) (parentH : Nat) (h1 : 1 ≤ parentH) (h2 : parentH ≤ CAP_START)
    (L R : Digest) (c₁ : CompressionCache) (res : Digest × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (parentDigestQ parentH L R) c₁)) :
    ParentCovered res.2 parentH L R res.1 ∧ res.1.extractLsb' 248 8 = 0#8 := by
  unfold parentDigestQ at hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem
  obtain ⟨⟨y0, c0⟩, h0, hmem⟩ := hmem
  have ht0 : (tagByte (packPair31 L R (BitVec.ofNat 8 (0x10 + (parentH - 1))))).toNat = 0x10 + (parentH - 1) := by
    rw [tagByte_packPair31, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold CAP_START at h2; omega)]
  unfold ParentCovered
  split_ifs at hmem ⊢ with hlt
  · have ⟨hh4, hcl⟩ := harden4Q_covered perm parentH h1 hlt _ ht0 y0 c0 (compQ_cache perm _ c₁ _ h0) res hmem
    exact ⟨⟨y0, hh4⟩, hcl⟩
  · have ⟨hh5, hcl⟩ := harden5Q_covered perm parentH (by omega) (by unfold CAP_START at h2; omega)
      _ ht0 y0 c0 (compQ_cache perm _ c₁ _ h0) res hmem
    exact ⟨⟨y0, hh5⟩, hcl⟩

private theorem specMergeStepQ_fst_mem (perm : Perm) (parentH : Nat)
    (cur : List (Nat × Digest)) (sibs : List Digest) (c₁ : CompressionCache)
    (res : (List (Nat × Digest) × List Digest) × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (specMergeStepQ parentH cur sibs) c₁)) :
    ∀ w ∈ res.1.1.map Prod.fst, ∃ x ∈ cur.map Prod.fst, w = x / 2 := by
  induction cur, sibs using specMergeStepQ.induct generalizing c₁ res with
  | case1 sibs =>
    simp only [specMergeStepQ, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst res; simp
  | case2 u v s rest =>
    simp only [specMergeStepQ, compression_run_bind', mem_support_bind_iff,
      compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, _, rfl⟩ := hmem; intro w hw; simp at hw; exact ⟨u, by simp, hw⟩
  | case3 u v =>
    simp only [specMergeStepQ, compression_run_bind', mem_support_bind_iff,
      compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, _, rfl⟩ := hmem; intro w hw; simp at hw; exact ⟨u, by simp, hw⟩
  | case4 u vu v vv rest sibs hpair ih =>
    simp only [specMergeStepQ, hpair, and_self, ↓reduceIte, compression_run_bind',
      mem_support_bind_iff, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, _, ⟨⟨nxt, rem⟩, c3⟩, hnxt, rfl⟩ := hmem
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwm
    · exact ⟨u, by simp, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := ih c2 ((nxt, rem), c3) hnxt w hwm; exact ⟨x, by simp [hx], rfl⟩
  | case5 u vu v vv rest hnp s srest ih =>
    simp only [specMergeStepQ, hnp, ↓reduceIte, compression_run_bind',
      mem_support_bind_iff, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, _, ⟨⟨nxt, rem⟩, c3⟩, hnxt, rfl⟩ := hmem
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwm
    · exact ⟨u, by simp, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := ih c2 ((nxt, rem), c3) hnxt w hwm
      exact ⟨x, List.mem_cons_of_mem u hx, rfl⟩
  | case6 u vu v vv rest hnp ih =>
    simp only [specMergeStepQ, hnp, ↓reduceIte, compression_run_bind',
      mem_support_bind_iff, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, _, ⟨⟨nxt, rem⟩, c3⟩, hnxt, rfl⟩ := hmem
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwm
    · exact ⟨u, by simp, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := ih c2 ((nxt, rem), c3) hnxt w hwm
      exact ⟨x, List.mem_cons_of_mem u hx, rfl⟩

private theorem specMergeStepQ_invariants (perm : Perm) (parentH : Nat)
    (h1 : 1 ≤ parentH) (h2 : parentH ≤ CAP_START)
    (cur : List (Nat × Digest)) (sibs : List Digest) (c₁ : CompressionCache)
    (hsort : (cur.map Prod.fst).Pairwise (· < ·))
    (hcur_cl : ∀ p ∈ cur, p.2.extractLsb' 248 8 = 0#8)
    (hsibs_cl : ∀ s ∈ sibs, s.extractLsb' 248 8 = 0#8)
    (res : (List (Nat × Digest) × List Digest) × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (specMergeStepQ parentH cur sibs) c₁)) :
    ((res.1.1.map Prod.fst).Pairwise (· < ·)) ∧
    (∀ p ∈ res.1.1, p.2.extractLsb' 248 8 = 0#8) ∧
    (∀ s ∈ res.1.2, s.extractLsb' 248 8 = 0#8) ∧
    (∀ p ∈ cur, ∃ pVal sVal : Digest,
      (p.1 / 2, pVal) ∈ res.1.1 ∧
      sVal.extractLsb' 248 8 = 0#8 ∧
      ParentCovered res.2 parentH
        (if p.1 % 2 = 0 then p.2 else sVal)
        (if p.1 % 2 = 0 then sVal else p.2) pVal) := by
  induction cur, sibs using specMergeStepQ.induct generalizing c₁ res with
  | case1 sibs =>
    simp only [specMergeStepQ, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst res; exact ⟨by simp, by simp, hsibs_cl, by simp⟩
  | case2 u v s rest =>
    simp only [specMergeStepQ, compression_run_bind', mem_support_bind_iff,
      compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, hp, rfl⟩ := hmem
    have ⟨hcov, hcl⟩ := parentDigestQ_covered perm parentH h1 h2 _ _ c₁ (p, c2) hp
    refine ⟨by simp, fun q hq => by simp at hq; rcases hq with rfl; exact hcl,
      fun x hx => hsibs_cl x (by simp [hx]), fun q hq => ?_⟩
    simp only [List.mem_singleton] at hq; subst q
    exact ⟨p, s, by simp, hsibs_cl s (by simp), hcov⟩
  | case3 u v =>
    simp only [specMergeStepQ, compression_run_bind', mem_support_bind_iff,
      compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, hp, rfl⟩ := hmem
    have ⟨hcov, hcl⟩ := parentDigestQ_covered perm parentH h1 h2 _ _ c₁ (p, c2) hp
    refine ⟨by simp, fun q hq => by simp at hq; rcases hq with rfl; exact hcl,
      by simp, fun q hq => ?_⟩
    simp only [List.mem_singleton] at hq; subst q
    exact ⟨p, 0, by simp, rfl, hcov⟩
  | case4 u vu v vv rest sibs hpair ih =>
    simp only [specMergeStepQ, hpair, and_self, ↓reduceIte, compression_run_bind',
      mem_support_bind_iff, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, hp, ⟨⟨nxt, rem⟩, c3⟩, hnxt, rfl⟩ := hmem
    have ⟨hcov_p, hcl_p⟩ := parentDigestQ_covered perm parentH h1 h2 vu vv c₁ (p, c2) hp
    have hext := compressionRun_cacheExtends perm _ c2 ((nxt, rem), c3) hnxt
    have hsort1 := List.pairwise_cons.mp hsort
    have hsort2 := List.pairwise_cons.mp hsort1.2
    have ⟨hs_n, hcl_n, hrem_cl, hstep_n⟩ := ih c2 hsort2.2
      (fun q hq => hcur_cl q (by simp [hq])) hsibs_cl ((nxt, rem), c3) hnxt
    have hhead_lt : ∀ w ∈ nxt.map Prod.fst, u / 2 < w := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := specMergeStepQ_fst_mem perm parentH rest sibs c2 ((nxt, rem), c3) hnxt w hw
      have hvx : v < x := hsort2.1 x hx; omega
    refine ⟨List.pairwise_cons.mpr ⟨hhead_lt, hs_n⟩,
      fun q hq => by rcases List.mem_cons.mp hq with rfl | hm; exact hcl_p; exact hcl_n q hm,
      hrem_cl, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · refine ⟨p, vv, by simp, hcur_cl (v, vv) (by simp), ?_⟩
      simp only [hpair.1, ↓reduceIte]; exact parentCovered_mono hext hcov_p
    · rcases List.mem_cons.mp hq' with rfl | hq''
      · have hv_odd : v % 2 ≠ 0 := by omega
        have hv_div : v / 2 = u / 2 := by omega
        refine ⟨p, vu, by simp [hv_div], hcur_cl (u, vu) (by simp), ?_⟩
        simp only [hv_odd, ↓reduceIte]; exact parentCovered_mono hext hcov_p
      · obtain ⟨pVal, sVal, hmem_n, hs_cl, hcov_n⟩ := hstep_n q hq''
        exact ⟨pVal, sVal, List.mem_cons_of_mem _ hmem_n, hs_cl, hcov_n⟩
  | case5 u vu v vv rest hnp s srest ih =>
    simp only [specMergeStepQ, hnp, ↓reduceIte, compression_run_bind',
      mem_support_bind_iff, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, hp, ⟨⟨nxt, rem⟩, c3⟩, hnxt, rfl⟩ := hmem
    have ⟨hcov_p, hcl_p⟩ := parentDigestQ_covered perm parentH h1 h2 _ _ c₁ (p, c2) hp
    have hext := compressionRun_cacheExtends perm _ c2 ((nxt, rem), c3) hnxt
    have hsort1 := List.pairwise_cons.mp hsort
    have hsort2 := List.pairwise_cons.mp hsort1.2
    have ⟨hs_n, hcl_n, hrem_cl, hstep_n⟩ := ih c2 hsort1.2
      (fun q hq => hcur_cl q (by simp [hq])) (fun x hx => hsibs_cl x (by simp [hx])) ((nxt, rem), c3) hnxt
    have hhead_lt : ∀ w ∈ nxt.map Prod.fst, u / 2 < w := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := specMergeStepQ_fst_mem perm parentH ((v, vv) :: rest) srest c2 ((nxt, rem), c3) hnxt w hw
      have huv : u < v := hsort1.1 v (by simp)
      rcases List.mem_cons.mp hx with rfl | hxr
      · omega
      · have hvx : v < x := hsort2.1 x hxr; omega
    refine ⟨List.pairwise_cons.mpr ⟨hhead_lt, hs_n⟩,
      fun q hq => by rcases List.mem_cons.mp hq with rfl | hm; exact hcl_p; exact hcl_n q hm,
      hrem_cl, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨p, s, by simp, hsibs_cl s (by simp), parentCovered_mono hext hcov_p⟩
    · obtain ⟨pVal, sVal, hmem_n, hs_cl, hcov_n⟩ := hstep_n q hq'
      exact ⟨pVal, sVal, List.mem_cons_of_mem _ hmem_n, hs_cl, hcov_n⟩
  | case6 u vu v vv rest hnp ih =>
    simp only [specMergeStepQ, hnp, ↓reduceIte, compression_run_bind',
      mem_support_bind_iff, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, hp, ⟨⟨nxt, rem⟩, c3⟩, hnxt, rfl⟩ := hmem
    have ⟨hcov_p, hcl_p⟩ := parentDigestQ_covered perm parentH h1 h2 _ _ c₁ (p, c2) hp
    have hext := compressionRun_cacheExtends perm _ c2 ((nxt, rem), c3) hnxt
    have hsort1 := List.pairwise_cons.mp hsort
    have hsort2 := List.pairwise_cons.mp hsort1.2
    have ⟨hs_n, hcl_n, hrem_cl, hstep_n⟩ := ih c2 hsort1.2
      (fun q hq => hcur_cl q (by simp [hq])) hsibs_cl ((nxt, rem), c3) hnxt
    have hhead_lt : ∀ w ∈ nxt.map Prod.fst, u / 2 < w := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := specMergeStepQ_fst_mem perm parentH ((v, vv) :: rest) [] c2 ((nxt, rem), c3) hnxt w hw
      have huv : u < v := hsort1.1 v (by simp)
      rcases List.mem_cons.mp hx with rfl | hxr
      · omega
      · have hvx : v < x := hsort2.1 x hxr; omega
    refine ⟨List.pairwise_cons.mpr ⟨hhead_lt, hs_n⟩,
      fun q hq => by rcases List.mem_cons.mp hq with rfl | hm; exact hcl_p; exact hcl_n q hm,
      hrem_cl, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨p, 0, by simp, rfl, parentCovered_mono hext hcov_p⟩
    · obtain ⟨pVal, sVal, hmem_n, hs_cl, hcov_n⟩ := hstep_n q hq'
      exact ⟨pVal, sVal, List.mem_cons_of_mem _ hmem_n, hs_cl, hcov_n⟩

private theorem specMergeBinQGo_compPath (perm : Perm) (rem h : Nat) (hh : h + rem = CAP_START)
    (cur : List (Nat × Digest)) (ls : List Digest) (c₁ : CompressionCache)
    (hsort : (cur.map Prod.fst).Pairwise (· < ·))
    (hcur_cl : ∀ p ∈ cur, p.2.extractLsb' 248 8 = 0#8)
    (hls_cl : ∀ s ∈ ls, s.extractLsb' 248 8 = 0#8)
    (res : (List (Nat × Digest) × List Digest) × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (specMergeBinQGo h cur ls) c₁)) :
    (res.1.1.map Prod.fst).Pairwise (· < ·) ∧
    (∀ p ∈ cur, ∃ top16 : Digest, ∃ node sib : Nat → Digest,
      (p.1 / 2 ^ rem, top16) ∈ res.1.1 ∧
      node h = p.2 ∧
      node CAP_START = top16 ∧
      (∀ t, h ≤ t → t < CAP_START →
        (node t).extractLsb' 248 8 = 0#8 ∧
        (sib t).extractLsb' 248 8 = 0#8 ∧
        ParentCovered res.2 (t + 1)
          (if (p.1 / 2 ^ (t - h)) % 2 = 0 then node t else sib t)
          (if (p.1 / 2 ^ (t - h)) % 2 = 0 then sib t else node t)
          (node (t + 1)))) := by
  induction rem generalizing h cur ls c₁ res with
  | zero =>
    have hC : h = CAP_START := by omega
    subst hC
    unfold specMergeBinQGo at hmem
    simp only [ge_iff_le, le_refl, ↓reduceIte, compression_run_pure, support_pure,
      Set.mem_singleton_iff] at hmem
    subst res
    refine ⟨hsort, fun p hp => ⟨p.2, fun _ => p.2, fun _ => 0, by simpa using hp, rfl, rfl,
      fun t ht1 ht2 => by omega⟩⟩
  | succ rem ih =>
    unfold specMergeBinQGo at hmem
    have hnot : ¬ h ≥ CAP_START := by omega
    simp only [hnot, ↓reduceIte, compression_run_bind', mem_support_bind_iff] at hmem
    obtain ⟨stepRes, hstep, hnext⟩ := hmem
    have ⟨hs_n, hcl_n, hrem_cl, hstep_n⟩ :=
      specMergeStepQ_invariants perm (h + 1) (by omega) (by omega) cur ls c₁ hsort hcur_cl hls_cl stepRes hstep
    have hext := compressionRun_cacheExtends perm _ stepRes.2 res hnext
    obtain ⟨hs_fin, hpaths⟩ := ih (h + 1) (by omega) stepRes.1.1 stepRes.1.2 stepRes.2 hs_n hcl_n hrem_cl res hnext
    refine ⟨hs_fin, fun p hp => ?_⟩
    obtain ⟨pVal, sVal, hmem_n, hs_cl, hcov_p⟩ := hstep_n p hp
    obtain ⟨top16, node', sib', hmem16, hn0, htop, hsteps'⟩ := hpaths (p.1 / 2, pVal) hmem_n
    refine ⟨top16, fun t => if t = h then p.2 else node' t, fun t => if t = h then sVal else sib' t,
      ?_, by simp, by simp [show CAP_START ≠ h by omega, htop], ?_⟩
    · rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hmem16
    · intro t ht1 ht2
      by_cases hth : t = h
      · subst t
        have hne1 : h + 1 ≠ h := by omega
        simp only [↓reduceIte, hne1, Nat.sub_self, pow_zero, Nat.div_one, hn0]
        exact ⟨hcur_cl p hp, hs_cl, parentCovered_mono hext hcov_p⟩
      · have hgt : h + 1 ≤ t := by omega
        have hne1 : t + 1 ≠ h := by omega
        simp only [hth, hne1, ↓reduceIte]
        have hdiv : p.1 / 2 ^ (t - h) = (p.1 / 2) / 2 ^ (t - (h + 1)) := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ', show (t - (h + 1)) + 1 = t - h by omega]
        rw [hdiv]; exact hsteps' t hgt ht2

private theorem mapM_triples_compCovered (perm : Perm) (positions : Positions) (values : Values positions)
    (sorted : List positions) (salts : List Salt) (idxs : List Nat) (c₁ : CompressionCache)
    (res : List (Nat × Digest × Digest) × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (idxs.mapM fun j =>
        match sorted[j]? with
        | some i => do let (eh, d) ← leafDigestWithEH (salts.getD j 0) i.1 (values i); pure (i.1.val, eh, d)
        | none => pure (0, 0, 0)) c₁)) :
    (res.1.map Prod.fst = idxs.map fun j => match sorted[j]? with | some i => i.1.val | none => 0) ∧
    (∀ t ∈ res.1, t.2.2.extractLsb' 248 8 = 0#8) ∧
    (∀ j ∈ idxs, ∀ i : positions, sorted[j]? = some i →
      ∃ eh d : Digest, (i.1.val, eh, d) ∈ res.1 ∧ LeafCompCovered res.2 (salts.getD j 0) i.1 eh d) := by
  induction idxs generalizing c₁ res with
  | nil =>
    simp only [List.mapM_nil, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst res; simp
  | cons j rest ih =>
    rw [List.mapM_cons, compression_run_bind', mem_support_bind_iff] at hmem
    obtain ⟨⟨hd, c2⟩, hhd, htail⟩ := hmem
    rw [compression_run_bind', mem_support_bind_iff] at htail
    obtain ⟨⟨tl, c3⟩, htl, hpure⟩ := htail
    rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hpure
    subst res
    have hext := compressionRun_cacheExtends perm _ c2 (tl, c3) htl
    obtain ⟨hfst_tl, hcl_tl, hcov_tl⟩ := ih c2 (tl, c3) htl
    cases hsj : sorted[j]? with
    | none =>
      simp only [hsj, compression_run_pure, support_pure, Set.mem_singleton_iff] at hhd
      cases hhd
      refine ⟨by simp [hsj, hfst_tl], ?_, ?_⟩
      · intro t ht; rcases List.mem_cons.mp ht with rfl | hm
        · change (0 : Digest).extractLsb' 248 8 = 0#8; decide
        · exact hcl_tl t hm
      · intro j' hj' i hsi; rcases List.mem_cons.mp hj' with rfl | hjm
        · rw [hsj] at hsi; cases hsi
        · obtain ⟨eh, d, hm, hlc⟩ := hcov_tl j' hjm i hsi
          exact ⟨eh, d, List.mem_cons_of_mem _ hm, hlc⟩
    | some i0 =>
      simp only [hsj, compression_run_bind', mem_support_bind_iff,
        compression_run_pure, support_pure, Set.mem_singleton_iff] at hhd
      obtain ⟨⟨⟨eh0, d0⟩, c2'⟩, hd0, hpair⟩ := hhd
      cases hpair
      have ⟨hlc0, hcl0⟩ := leafDigestWithEH_compCovered perm (salts.getD j 0) i0.1 (values i0) c₁ ((eh0, d0), c2') hd0
      refine ⟨by simp [hsj, hfst_tl], ?_, ?_⟩
      · intro t ht; rcases List.mem_cons.mp ht with rfl | hm
        · exact hcl0
        · exact hcl_tl t hm
      · intro j' hj' i hsi; rcases List.mem_cons.mp hj' with rfl | hjm
        · rw [hsj, Option.some.injEq] at hsi; subst i
          exact ⟨eh0, d0, by simp, leafCompCovered_mono hext hlc0⟩
        · obtain ⟨eh, d, hm, hlc⟩ := hcov_tl j' hjm i hsi
          exact ⟨eh, d, List.mem_cons_of_mem _ hm, hlc⟩

private theorem list_lookup_of_pairwise {β : Type} {xs : List (Nat × β)}
    (hs : (xs.map Prod.fst).Pairwise (· < ·)) {k : Nat} {v : β} (hm : (k, v) ∈ xs) :
    xs.lookup k = some v := by
  induction xs with
  | nil => simp at hm
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    have hp := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hm with hEq | hmr
    · cases hEq; simp [List.lookup]
    · have hlt : a < k := hp.1 k (List.mem_map_of_mem hmr)
      have hne : (k == a) = false := beq_false_of_ne (by omega)
      simp only [List.lookup, hne]
      exact ih hp.2 hmr

private theorem sorted_active0_pairwise (positions : Positions) :
    ((positions.attach.sort (fun a b => a.1 ≤ b.1)).map fun a => a.1.val).Pairwise (· < ·) := by
  set sorted := positions.attach.sort (fun a b => a.1 ≤ b.1)
  have hnodup : sorted.Nodup := Finset.sort_nodup _ _
  have hle : sorted.Pairwise (fun a b : positions => a.1 ≤ b.1) := Finset.pairwise_sort _ _
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  rw [List.pairwise_iff_getElem] at hle
  intro p q hp hq hpq
  have hne : sorted[p] ≠ sorted[q] := by
    intro heq
    have hinj : (⟨p, hp⟩ : Fin sorted.length) = ⟨q, hq⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) heq
    have hpq' : p = q := congrArg Fin.val hinj; omega
  exact lt_of_le_of_ne (hle p q hp hq hpq) (fun hv => hne (Subtype.ext (Fin.ext hv)))

theorem specCheckTraceQ_compPath (perm : Perm) (root : Commitment) (positions : Positions)
    (values : Values positions) (proof : Proof) (c₁ : CompressionCache)
    (ehs h16s : List (Nat × Digest)) (cFinal : CompressionCache)
    (hmem : (some (ehs, h16s), cFinal) ∈ support (compressionRun perm (specCheckTraceQ root positions values proof) c₁)) :
    ∀ (i : Index) (hi : i ∈ positions),
      ∃ eh top16 : Digest,
        ehs.lookup i.val = some eh ∧
        h16s.lookup (i.val / 2 ^ CAP_START) = some top16 ∧
        HasVerifiedCompPath cFinal top16 i eh := by
  intro i hi
  unfold specCheckTraceQ at hmem
  set k := positions.card
  set sorted := positions.attach.sort (fun a b => a.1 ≤ b.1)
  set active0 := sorted.map fun a => a.1.val
  have hk_pos : k ≠ 0 := by
    intro hk0; have hemp := Finset.card_eq_zero.mp hk0; subst hemp; exact Finset.notMem_empty i hi
  simp only [hk_pos, ↓reduceIte] at hmem
  cases hdec : specDecodeProof k (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) proof with
  | none =>
    rw [hdec, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem; cases hmem
  | some decoded =>
    rcases decoded with ⟨salts, lowSibs, capSibs⟩
    rw [hdec] at hmem
    simp only [compression_run_bind', mem_support_bind_iff,
      compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨triples, c2⟩, htr, ⟨⟨cur16, ls16⟩, c3⟩, hbin, ⟨rt, c4⟩, hcap, hfin⟩ := hmem
    by_cases hrt : (rt == root) = true
    · simp only [hrt, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at hfin
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hfin
      have hext23 := compressionRun_cacheExtends perm _ c2 _ hbin
      have hext34 := compressionRun_cacheExtends perm _ c3 _ hcap
      have hext24 := cacheExtends_trans hext23 hext34
      obtain ⟨hfst, hcl_tr, hcov_tr⟩ :=
        mapM_triples_compCovered perm positions values sorted salts (List.range k) c₁ (triples, c2) htr
      have hlen_s : sorted.length = k := by simp [sorted, k, Finset.length_sort]
      have hfst_eq : triples.map Prod.fst = active0 := by
        rw [hfst]; apply List.ext_getElem (by simp [active0, hlen_s])
        intro j hj1 _; have hjk : j < k := by simpa using hj1
        simp [active0, List.getElem?_eq_getElem (hlen_s.symm ▸ hjk)]
      have hsort_act : active0.Pairwise (· < ·) := sorted_active0_pairwise positions
      have hsort_ehs : ((triples.map fun t => (t.1, t.2.1)).map Prod.fst).Pairwise (· < ·) := by
        rw [List.map_map]; change (triples.map Prod.fst).Pairwise (· < ·); rw [hfst_eq]; exact hsort_act
      have hsort_leaves : ((triples.map fun t => (t.1, t.2.2)).map Prod.fst).Pairwise (· < ·) := by
        rw [List.map_map]; change (triples.map Prod.fst).Pairwise (· < ·); rw [hfst_eq]; exact hsort_act
      have hcl_leaves : ∀ p ∈ triples.map fun t => (t.1, t.2.2), p.2.extractLsb' 248 8 = 0#8 := by
        intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp; exact hcl_tr t ht
      have hls_cl := specDecodeProof_clean248 hdec
      obtain ⟨hsort16, hpaths⟩ := specMergeBinQGo_compPath perm CAP_START 0 (by omega)
        (triples.map fun t => (t.1, t.2.2)) lowSibs c2 hsort_leaves hcl_leaves hls_cl
        ((h16s, ls16), c3) hbin
      have hmem_s : (⟨i, hi⟩ : positions) ∈ sorted := by simp [sorted, Finset.mem_sort]
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem_s
      have hsj : sorted[j]? = some ⟨i, hi⟩ := by rw [List.getElem?_eq_getElem hj_lt, hj_eq]
      obtain ⟨eh, d, htr_mem, hlc⟩ := hcov_tr j (List.mem_range.mpr (hlen_s ▸ hj_lt)) ⟨i, hi⟩ hsj
      have hleaf_mem : (i.val, d) ∈ triples.map fun t => (t.1, t.2.2) :=
        List.mem_map.mpr ⟨(i.val, eh, d), htr_mem, rfl⟩
      have heh_mem : (i.val, eh) ∈ triples.map fun t => (t.1, t.2.1) :=
        List.mem_map.mpr ⟨(i.val, eh, d), htr_mem, rfl⟩
      obtain ⟨top16, node, sib, h16_mem, hn0, htop, hsteps⟩ := hpaths (i.val, d) hleaf_mem
      refine ⟨eh, top16, list_lookup_of_pairwise hsort_ehs heh_mem,
        list_lookup_of_pairwise hsort16 h16_mem,
        salts.getD j 0, node, sib, ?_, htop, fun h hh => ?_⟩
      · rw [hn0]; exact leafCompCovered_mono hext24 hlc
      · obtain ⟨h1, h2, h3⟩ := hsteps h (Nat.zero_le h) hh
        exact ⟨h1, h2, parentCovered_mono hext34 (by simpa only [Nat.sub_zero] using h3)⟩
    · simp only [hrt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hfin; cases hfin.1

/-! ### Part B: Permutation-Log Coverage & Uniqueness (`HasVerifiedPermPath`) -/

def LeafPermCovered (log : PermLog) (entry : Entry) (eh : Digest) : Prop :=
  ∃ s1 s2 : PermState, ∃ b1 b2 : Bool,
    (leafPermIn0 entry, s1, b1) ∈ log.entries ∧
    (leafPermIn1 s1 entry, s2, b2) ∈ log.entries ∧
    eh = out256 s2

def Cap4Covered (log : PermLog) (l : Nat) (c0 c1 c2 c3 d : Digest) : Prop :=
  ∃ y : PermState, ∃ b : Bool,
    (cap4Input l c0 c1 c2 c3, y, b) ∈ log.entries ∧
    d = out256 y

def pick4 (r : Nat) (c0 c1 c2 c3 : Digest) : Digest :=
  if r = 0 then c0 else if r = 1 then c1 else if r = 2 then c2 else c3

def HasVerifiedPermPath (log : PermLog) (root top16 : Digest) (i : Index)
    (entry : Entry) (eh : Digest) : Prop :=
  LeafPermCovered log entry eh ∧
  ∃ (capNode c0 c1 c2 c3 : Nat → Digest),
    capNode 0 = top16 ∧
    capNode 4 = root ∧
    (∀ l < 4,
      capNode l = pick4 (((i.val / 2 ^ CAP_START) / 4 ^ l) % 4) (c0 l) (c1 l) (c2 l) (c3 l) ∧
      Cap4Covered log l (c0 l) (c1 l) (c2 l) (c3 l) (capNode (l + 1)))

theorem hasVerifiedPermPath_mono {log₁ log₂ : PermLog}
    (hext : ∀ e ∈ log₁.entries, e ∈ log₂.entries)
    {root top16 : Digest} {i : Index} {entry : Entry} {eh : Digest}
    (hp : HasVerifiedPermPath log₁ root top16 i entry eh) :
    HasVerifiedPermPath log₂ root top16 i entry eh := by
  obtain ⟨⟨s1, s2, b1, b2, h1, h2, heh⟩, capNode, c0, c1, c2, c3, h0, h4, hsteps⟩ := hp
  refine ⟨⟨s1, s2, b1, b2, hext _ h1, hext _ h2, heh⟩, capNode, c0, c1, c2, c3, h0, h4, fun l hl => ?_⟩
  obtain ⟨hp4, y, b, hy, hd⟩ := hsteps l hl
  exact ⟨hp4, y, b, hext _ hy, hd⟩

theorem hasVerifiedPermPath_unique {log : PermLog} (hgood : ¬ PermBad log)
    {root top16₀ top16₁ : Digest} {i : Index} {e₀ e₁ : Entry} {eh₀ eh₁ : Digest}
    (hp0 : HasVerifiedPermPath log root top16₀ i e₀ eh₀)
    (hp1 : HasVerifiedPermPath log root top16₁ i e₁ eh₁) :
    top16₀ = top16₁ ∧ (eh₀ = eh₁ → e₀ = e₁) := by
  obtain ⟨⟨s1a, s2a, b1a, b2a, h1a, h2a, heha⟩, cn0, a0, a1, a2, a3, ht0, hr0, hs0⟩ := hp0
  obtain ⟨⟨s1b, s2b, b1b, b2b, h1b, h2b, hehb⟩, cn1, b0, b1, b2, b3, ht1, hr1, hs1⟩ := hp1
  have hwalk : ∀ rem l, l + rem = 4 → cn0 l = cn1 l := by
    intro rem
    induction rem with
    | zero =>
      intro l hl
      have h4 : l = 4 := by omega
      subst h4; exact hr0.trans hr1.symm
    | succ rem ih =>
      intro l hl
      have hlt : l < 4 := by omega
      have hpar := ih (l + 1) (by omega)
      obtain ⟨hp0l, ya, ba, hya, hda⟩ := hs0 l hlt
      obtain ⟨hp1l, yb, bb, hyb, hdb⟩ := hs1 l hlt
      have hout : out256 ya = out256 yb := hda.symm.trans (hpar.trans hdb)
      obtain ⟨e0, e1, e2, e3⟩ := permLog_cap4_inj hgood hlt hya hyb hout
      rw [hp0l, hp1l, e0, e1, e2, e3]
  have htop : top16₀ = top16₁ := ht0.symm.trans ((hwalk 4 0 rfl).trans ht1)
  refine ⟨htop, fun heh => ?_⟩
  have hout : out256 s2a = out256 s2b := heha.symm.trans (heh.trans hehb)
  exact permLog_leafSponge_inj hgood h1a h2a h1b h2b hout

private theorem card_bitvec_eq' (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by simp

theorem permRun_entries_le (comp : Compression) {α : Type}
    (computation : OracleComp World α) (budget : Nat)
    (bounded : PublicQueryBound computation budget) (c₁ : PermLog)
    (res : α × PermLog) (hmem : res ∈ support (permRun comp computation c₁)) :
    res.2.entries.length ≤ c₁.entries.length + budget := by
  induction computation using OracleComp.inductionOn generalizing budget c₁ res with
  | pure v =>
    rw [permRun_pure, support_pure, Set.mem_singleton_iff] at hmem; subst res; simp
  | query_bind query next ih =>
    change Oracle.callCost query ≤ budget ∧
      (∀ a, PublicQueryBound (next a) (budget - Oracle.callCost query)) at bounded
    rcases query with coin | pub
    · rw [permRun_private, mem_support_bind_iff] at hmem
      obtain ⟨a, _, ha⟩ := hmem
      exact ih a budget (by simpa [Oracle.callCost] using bounded.2 a) c₁ res ha
    · have hpos : 1 ≤ budget := bounded.1
      rcases pub with x | (x | y)
      · rw [permRun_compress] at hmem
        have := ih (comp x) (budget - 1) (bounded.2 _) c₁ res hmem; omega
      · cases hget : c₁.fwdGet x with
        | some y =>
          rw [permRun_fwd_some comp x y next c₁ hget] at hmem
          have := ih y (budget - 1) (bounded.2 _) c₁ res hmem; omega
        | none =>
          by_cases hlt : c₁.entries.length < 2 ^ PERMUTATION_WIDTH
          · have : Nonempty {y : PermState // y ∉ c₁.rngSet} := by
              have hcard : c₁.rngSet.card < Fintype.card PermState := by
                rw [c₁.rngSet_card, card_bitvec_eq']; exact hlt
              obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
              exact ⟨⟨y, hy⟩⟩
            rw [permRun_fwd_none comp x next c₁ hget hlt, mem_support_bind_iff] at hmem
            obtain ⟨y, _, hy⟩ := hmem
            have := ih y.1 (budget - 1) (bounded.2 _) (c₁.add x y.1 true (c₁.fwdGet_none_not_mem hget) y.2) res hy
            simp only [PermLog.add, List.length_cons] at this; omega
          · rw [permRun_fwd_full comp x next c₁ hget hlt] at hmem
            have := ih (0 : PermState) (budget - 1) (bounded.2 _) c₁ res hmem; omega
      · cases hget : c₁.bwdGet y with
        | some x =>
          rw [permRun_bwd_some comp x y next c₁ hget] at hmem
          have := ih x (budget - 1) (bounded.2 _) c₁ res hmem; omega
        | none =>
          by_cases hlt : c₁.entries.length < 2 ^ PERMUTATION_WIDTH
          · have : Nonempty {x : PermState // x ∉ c₁.domSet} := by
              have hcard : c₁.domSet.card < Fintype.card PermState := by
                rw [c₁.domSet_card, card_bitvec_eq']; exact hlt
              obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
              exact ⟨⟨x, hx⟩⟩
            rw [permRun_bwd_none comp y next c₁ hget hlt, mem_support_bind_iff] at hmem
            obtain ⟨x, _, hx⟩ := hmem
            have := ih x.1 (budget - 1) (bounded.2 _) (c₁.add x.1 y false x.2 (c₁.bwdGet_none_not_mem hget)) res hx
            simp only [PermLog.add, List.length_cons] at this; omega
          · rw [permRun_bwd_full comp y next c₁ hget hlt] at hmem
            have := ih (0 : PermState) (budget - 1) (bounded.2 _) c₁ res hmem; omega

private theorem permQ_log_mem (comp : Compression) (x : PermState) (c₁ : PermLog)
    (hlt : c₁.entries.length < 2 ^ PERMUTATION_WIDTH)
    (res : PermState × PermLog) (hmem : res ∈ support (permRun comp (permQ x) c₁)) :
    ∃ b : Bool, (x, res.1, b) ∈ res.2.entries := by
  have h1 : permQ x = ((liftM (World.query (.inr (.inr (.inl x)))) : OracleComp World _) >>= pure) :=
    (bind_pure _).symm
  rw [h1] at hmem
  cases hget : c₁.fwdGet x with
  | some y =>
    rw [permRun_fwd_some comp x y pure c₁ hget, permRun_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst res; exact c₁.fwdGet_some_mem hget
  | none =>
    have : Nonempty {y : PermState // y ∉ c₁.rngSet} := by
      have hcard : c₁.rngSet.card < Fintype.card PermState := by
        rw [c₁.rngSet_card, card_bitvec_eq']; exact hlt
      obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      exact ⟨⟨y, hy⟩⟩
    rw [permRun_fwd_none comp x pure c₁ hget hlt, mem_support_bind_iff] at hmem
    obtain ⟨y, _, hy⟩ := hmem
    rw [permRun_pure, support_pure, Set.mem_singleton_iff] at hy
    subst res; exact ⟨true, List.mem_cons_self⟩

private theorem leafEHashQ_permCovered (comp : Compression) (entry : Entry) (c₁ : PermLog)
    (hlt : c₁.entries.length + 2 ≤ 2 ^ PERMUTATION_WIDTH)
    (res : Digest × PermLog) (hmem : res ∈ support (permRun comp (leafEHashQ entry) c₁)) :
    LeafPermCovered res.2 entry res.1 := by
  unfold leafEHashQ at hmem
  rw [permRun_bind, mem_support_bind_iff] at hmem; obtain ⟨⟨s1, c2⟩, h1, hmem⟩ := hmem
  rw [permRun_bind, mem_support_bind_iff] at hmem; obtain ⟨⟨s2, c3⟩, h2, hmem⟩ := hmem
  rw [permRun_pure, support_pure, Set.mem_singleton_iff] at hmem; subst res
  have hlen2 : c2.entries.length ≤ c₁.entries.length + 1 :=
    permRun_entries_le comp _ 1 (permQ_query_bound _) c₁ _ h1
  obtain ⟨b1, hm1⟩ := permQ_log_mem comp _ c₁ (by omega) (s1, c2) h1
  obtain ⟨b2, hm2⟩ := permQ_log_mem comp _ c2 (by omega) (s2, c3) h2
  have hext := permRun_mono comp _ c2 (s2, c3) h2
  exact ⟨s1, s2, b1, b2, hext _ hm1, hm2, rfl⟩

private theorem cap4DigestQ_permCovered (comp : Compression) (l : Nat) (c0 c1 c2 c3 : Digest)
    (log₁ : PermLog) (hlt : log₁.entries.length < 2 ^ PERMUTATION_WIDTH)
    (res : Digest × PermLog) (hmem : res ∈ support (permRun comp (cap4DigestQ l c0 c1 c2 c3) log₁)) :
    Cap4Covered res.2 l c0 c1 c2 c3 res.1 := by
  unfold cap4DigestQ at hmem
  rw [permRun_bind, mem_support_bind_iff] at hmem; obtain ⟨⟨y, log2⟩, hy, hmem⟩ := hmem
  rw [permRun_pure, support_pure, Set.mem_singleton_iff] at hmem; subst res
  obtain ⟨b, hmb⟩ := permQ_log_mem comp _ log₁ hlt (y, log2) hy
  exact ⟨y, b, hmb, rfl⟩

private theorem slot4ConsumeVal_mem_case {c : Nat} {cur : List (Nat × Digest)} {sibs : List Digest}
    (hs : (cur.map Prod.fst).Pairwise (· < ·)) (hge : ∀ p ∈ cur, c ≤ p.1)
    {a : Nat} {v : Digest} (hm : (a, v) ∈ cur) :
    (a = c ∧ (slot4ConsumeVal c cur sibs).1 = v) ∨
    (c + 1 ≤ a ∧ (a, v) ∈ (slot4ConsumeVal c cur sibs).2.1) := by
  cases cur with
  | nil => simp at hm
  | cons p t =>
    rcases p with ⟨h0, v0⟩
    have hh0 : c ≤ h0 := hge (h0, v0) (by simp)
    have hp := List.pairwise_cons.mp hs
    unfold slot4ConsumeVal
    by_cases heq : h0 = c
    · subst heq
      simp only [↓reduceIte]
      rcases List.mem_cons.mp hm with hEq | hmt
      · cases hEq; exact Or.inl ⟨rfl, rfl⟩
      · have hlt := hp.1 a (List.mem_map_of_mem hmt)
        exact Or.inr ⟨by omega, hmt⟩
    · simp only [heq, ↓reduceIte]
      have ha_gt : c + 1 ≤ a := by
        rcases List.mem_cons.mp hm with hEq | hmt
        · cases hEq; omega
        · have hlt := hp.1 a (List.mem_map_of_mem hmt); omega
      cases sibs with
      | nil => exact Or.inr ⟨ha_gt, hm⟩
      | cons s sr => exact Or.inr ⟨ha_gt, hm⟩

private theorem slot4ConsumeVal_rem_ge {c : Nat} {cur : List (Nat × Digest)} {sibs : List Digest}
    (hs : (cur.map Prod.fst).Pairwise (· < ·)) (hge : ∀ p ∈ cur, c ≤ p.1) :
    ∀ p ∈ (slot4ConsumeVal c cur sibs).2.1, c + 1 ≤ p.1 := by
  intro p hp
  have hsub : (slot4ConsumeVal c cur sibs).2.1.Sublist cur := by
    cases cur with
    | nil => cases sibs <;> simp [slot4ConsumeVal]
    | cons q t =>
      rcases q with ⟨a, v⟩; unfold slot4ConsumeVal; dsimp only; split_ifs
      · exact List.sublist_cons_self _ _
      · cases sibs <;> exact List.Sublist.refl _
  have hm := hsub.subset hp
  rcases slot4ConsumeVal_mem_case (sibs := sibs) hs hge hm with ⟨hp_eq, _⟩ | ⟨hgt, _⟩
  · -- Impossible since head `(c, _)` was popped and `cur` is strictly increasing!
    cases cur with
    | nil => simp at hm
    | cons q t =>
      rcases q with ⟨a, v⟩
      have hpair := List.pairwise_cons.mp hs
      have hca : c ≤ a := hge (a, v) (by simp)
      unfold slot4ConsumeVal at hp; dsimp only at hp
      by_cases ha : a = c
      · subst ha; simp only [↓reduceIte] at hp
        have := hpair.1 p.1 (List.mem_map_of_mem hp); omega
      · exfalso
        rcases List.mem_cons.mp hm with hEq | hmt
        · cases hEq; exact ha hp_eq
        · have := hpair.1 p.1 (List.mem_map_of_mem hmt); omega
  · exact hgt

private theorem group4SplitVal_mem_or_rem {g : Nat} {cur : List (Nat × Digest)} {sibs : List Digest}
    (hs : (cur.map Prod.fst).Pairwise (· < ·)) (hge : ∀ p ∈ cur, 4 * g ≤ p.1)
    {a : Nat} {v : Digest} (hm : (a, v) ∈ cur) :
    (a / 4 = g ∧
      v = pick4 (a % 4) (group4SplitVal g cur sibs).1.1 (group4SplitVal g cur sibs).1.2.1
        (group4SplitVal g cur sibs).1.2.2.1 (group4SplitVal g cur sibs).1.2.2.2) ∨
    (4 * g + 4 ≤ a ∧ (a, v) ∈ (group4SplitVal g cur sibs).2.1) := by
  unfold group4SplitVal
  set r0 := (slot4ConsumeVal (4 * g) cur sibs).2.1
  set s0 := (slot4ConsumeVal (4 * g) cur sibs).2.2
  set r1 := (slot4ConsumeVal (4 * g + 1) r0 s0).2.1
  set s1 := (slot4ConsumeVal (4 * g + 1) r0 s0).2.2
  set r2 := (slot4ConsumeVal (4 * g + 2) r1 s1).2.1
  set s2 := (slot4ConsumeVal (4 * g + 2) r1 s1).2.2
  have hs0 : (r0.map Prod.fst).Pairwise (· < ·) := by
    rw [slot4ConsumeVal_fst_map]; exact hs.sublist (by
      cases cur with
      | nil => simp [slot4Consume]
      | cons p t => simp only [List.map_cons, slot4Consume]; split_ifs <;> simp [List.sublist_cons_self])
  have hge0 : ∀ p ∈ r0, 4 * g + 1 ≤ p.1 := slot4ConsumeVal_rem_ge hs hge
  have hs1 : (r1.map Prod.fst).Pairwise (· < ·) := by
    rw [slot4ConsumeVal_fst_map]; exact hs0.sublist (by
      cases r0 with
      | nil => simp [slot4Consume]
      | cons p t => simp only [List.map_cons, slot4Consume]; split_ifs <;> simp [List.sublist_cons_self])
  have hge1 : ∀ p ∈ r1, 4 * g + 2 ≤ p.1 := slot4ConsumeVal_rem_ge hs0 hge0
  have hs2 : (r2.map Prod.fst).Pairwise (· < ·) := by
    rw [slot4ConsumeVal_fst_map]; exact hs1.sublist (by
      cases r1 with
      | nil => simp [slot4Consume]
      | cons p t => simp only [List.map_cons, slot4Consume]; split_ifs <;> simp [List.sublist_cons_self])
  have hge2 : ∀ p ∈ r2, 4 * g + 3 ≤ p.1 := slot4ConsumeVal_rem_ge hs1 hge1
  rcases slot4ConsumeVal_mem_case (sibs := sibs) hs hge hm with ⟨ha0, hv0⟩ | ⟨_, hm0⟩
  · left; subst ha0
    exact ⟨by omega, by simp [pick4, Nat.mul_mod_right, hv0]⟩
  · rcases slot4ConsumeVal_mem_case (sibs := s0) hs0 hge0 hm0 with ⟨ha1, hv1⟩ | ⟨_, hm1⟩
    · left; subst ha1
      exact ⟨by omega, by simp only [pick4, show (4 * g + 1) % 4 = 1 by omega]; exact hv1.symm⟩
    · rcases slot4ConsumeVal_mem_case (sibs := s1) hs1 hge1 hm1 with ⟨ha2, hv2⟩ | ⟨_, hm2⟩
      · left; subst ha2
        exact ⟨by omega, by simp only [pick4, show (4 * g + 2) % 4 = 2 by omega]; exact hv2.symm⟩
      · rcases slot4ConsumeVal_mem_case (sibs := s2) hs2 hge2 hm2 with ⟨ha3, hv3⟩ | ⟨hge4, hm3⟩
        · left; subst ha3
          exact ⟨by omega, by simp only [pick4, show (4 * g + 3) % 4 = 3 by omega]; exact hv3.symm⟩
        · exact Or.inr ⟨hge4, hm3⟩

private theorem specMerge4StepQ_permInvariants (comp : Compression) (l B : Nat)
    (cur : List (Nat × Digest)) (sibs : List Digest) (log₁ : PermLog)
    (hsort : (cur.map Prod.fst).Pairwise (· < ·))
    (hltB : ∀ p ∈ cur, p.1 < 4 * B)
    (hcap : log₁.entries.length + cur.length ≤ 2 ^ PERMUTATION_WIDTH)
    (res : (List (Nat × Digest) × List Digest) × PermLog)
    (hmem : res ∈ support (permRun comp (specMerge4StepQ l cur sibs) log₁)) :
    ((res.1.1.map Prod.fst).Pairwise (· < ·)) ∧
    (∀ p ∈ res.1.1, p.1 < B) ∧
    (cur ≠ [] → res.1.1 ≠ []) ∧
    (∀ p ∈ cur, ∃ pVal c0 c1 c2 c3 : Digest,
      (p.1 / 4, pVal) ∈ res.1.1 ∧
      p.2 = pick4 (p.1 % 4) c0 c1 c2 c3 ∧
      Cap4Covered res.2 l c0 c1 c2 c3 pVal) := by
  induction cur, sibs using specMerge4StepQ.induct generalizing log₁ res with
  | case1 sibs =>
    rw [specMerge4StepQ, permRun_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst res; exact ⟨by simp, by simp, by simp, by simp⟩
  | case2 u vu rest sibs g sp ih =>
    dsimp only [g, sp] at ih
    rw [specMerge4StepQ] at hmem
    simp only [permRun_bind, mem_support_bind_iff, permRun_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, log2⟩, hp, ⟨⟨nxt, fin⟩, log3⟩, hnxt, rfl⟩ := hmem
    set sp0 := group4SplitVal (u / 4) ((u, vu) :: rest) sibs
    have hlt_sp : sp0.2.1.length < ((u, vu) :: rest).length := group4SplitVal_lt u vu rest sibs
    have hsub_sp := group4SplitVal_sublist (u / 4) ((u, vu) :: rest) sibs
    have hsort_sp : (sp0.2.1.map Prod.fst).Pairwise (· < ·) := hsort.sublist (hsub_sp.map Prod.fst)
    have hlt_log2 : log2.entries.length ≤ log₁.entries.length + 1 :=
      permRun_entries_le comp _ 1 (cap4DigestQ_query_bound l _ _ _ _) log₁ _ hp
    have hcov_p := cap4DigestQ_permCovered comp l _ _ _ _ log₁ (by simp at hcap; omega) (p, log2) hp
    have hext := permRun_mono comp _ log2 ((nxt, fin), log3) hnxt
    have ⟨hs_n, hlt_n, _, hstep_n⟩ := ih log2 hsort_sp
      (fun q hq => hltB q (hsub_sp.subset hq)) (by simp at hlt_sp hcap; omega) ((nxt, fin), log3) hnxt
    have hge_cur : ∀ q ∈ (u, vu) :: rest, 4 * (u / 4) ≤ q.1 := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hm
      · omega
      · have := (List.pairwise_cons.mp hsort).1 q.1 (List.mem_map_of_mem hm); omega
    have hrem_ge : ∀ q ∈ sp0.2.1, 4 * (u / 4) + 4 ≤ q.1 := by
      intro q hq
      have hf := group4SplitVal_fst_map (u / 4) ((u, vu) :: rest) sibs
      simp only [List.map_cons] at hf
      have hq' : q.1 ∈ (group4Split (u / 4) (u :: rest.map Prod.fst)).2 := by
        rw [← hf]; exact List.mem_map_of_mem hq
      exact group4Split_rem_ge hsort q.1 hq'
    have hhead_lt : ∀ w ∈ nxt.map Prod.fst, u / 4 < w := by
      intro w hw
      -- Use `specMerge4StepQ` preserves `map Prod.fst = (octopus4Step (cur.map Prod.fst)).1`
      -- Even simpler: every `w ∈ nxt.map Prod.fst` comes from some `q ∈ sp0.2.1` via `hstep_n`?
      -- Actually prove `∃ q ∈ sp0.2.1, w = q.1 / 4` directly by `hlt_n`? No, prove helper!
      have hfst_mem : ∀ (xs : List (Nat × Digest)) (sb : List Digest) (lg : PermLog)
          (r : (List (Nat × Digest) × List Digest) × PermLog),
          r ∈ support (permRun comp (specMerge4StepQ l xs sb) lg) →
          ∀ z ∈ r.1.1.map Prod.fst, ∃ x ∈ xs.map Prod.fst, z = x / 4 := by
        intro xs sb lg r hr
        induction xs, sb using specMerge4StepQ.induct generalizing lg r with
        | case1 sb =>
          rw [specMerge4StepQ, permRun_pure, support_pure, Set.mem_singleton_iff] at hr
          subst r; simp
        | case2 u' vu' rest' sb' g' sp' ih' =>
          dsimp only [g', sp'] at ih'
          rw [specMerge4StepQ] at hr
          simp only [permRun_bind, mem_support_bind_iff, permRun_pure, support_pure, Set.mem_singleton_iff] at hr
          obtain ⟨⟨p', lg2⟩, _, ⟨⟨n', f'⟩, lg3⟩, hn', rfl⟩ := hr
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzm
          · exact ⟨u', by simp, rfl⟩
          · obtain ⟨x, hx, rfl⟩ := ih' lg2 ((n', f'), lg3) hn' z hzm
            exact ⟨x, ((group4SplitVal_sublist _ _ _).map Prod.fst).subset hx, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hfst_mem sp0.2.1 sp0.2.2 log2 ((nxt, fin), log3) hnxt w hw
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have := hrem_ge q hq; omega
    have hu_lt : u < 4 * B := hltB (u, vu) (by simp)
    refine ⟨List.pairwise_cons.mpr ⟨hhead_lt, hs_n⟩,
      fun q hq => by rcases List.mem_cons.mp hq with rfl | hm; omega; exact hlt_n q hm,
      fun _ => by simp, fun q hq => ?_⟩
    rcases group4SplitVal_mem_or_rem (sibs := sibs) hsort hge_cur hq with ⟨hqg, hqv⟩ | ⟨_, hqrem⟩
    · obtain ⟨y, b, hy, hd⟩ := hcov_p
      exact ⟨p, sp0.1.1, sp0.1.2.1, sp0.1.2.2.1, sp0.1.2.2.2, by simp [hqg], hqv, y, b, hext _ hy, hd⟩
    · obtain ⟨pVal, c0, c1, c2, c3, hmem_n, hpk, hcov_n⟩ := hstep_n q hqrem
      exact ⟨pVal, c0, c1, c2, c3, List.mem_cons_of_mem _ hmem_n, hpk, hcov_n⟩

private theorem specMergeCapQGo_permPath (comp : Compression) (rem l : Nat) (hl : l + rem = 4)
    (cur : List (Nat × Digest)) (ls16 cs : List Digest) (log₁ : PermLog)
    (hsort : (cur.map Prod.fst).Pairwise (· < ·))
    (hne : cur ≠ [])
    (hlt : ∀ p ∈ cur, p.1 < 4 ^ rem)
    (hcap : log₁.entries.length + cur.length * rem ≤ 2 ^ PERMUTATION_WIDTH)
    (res : Digest × PermLog)
    (hmem : res ∈ support (permRun comp (specMergeCapQGo l cur ls16 cs) log₁)) :
    ∀ p ∈ cur, ∃ capNode c0 c1 c2 c3 : Nat → Digest,
      capNode l = p.2 ∧
      capNode 4 = res.1 ∧
      (∀ t, l ≤ t → t < 4 →
        capNode t = pick4 ((p.1 / 4 ^ (t - l)) % 4) (c0 t) (c1 t) (c2 t) (c3 t) ∧
        Cap4Covered res.2 t (c0 t) (c1 t) (c2 t) (c3 t) (capNode (t + 1))) := by
  induction rem generalizing l cur ls16 cs log₁ res with
  | zero =>
    have h4 : l = 4 := by omega
    subst h4
    unfold specMergeCapQGo at hmem; simp only [ge_iff_le, le_refl, ↓reduceIte] at hmem
    cases cur with
    | nil => exact (hne rfl).elim
    | cons hd tl =>
      rw [permRun_pure, support_pure, Set.mem_singleton_iff] at hmem; subst res
      have htl : tl = [] := by
        cases tl with
        | nil => rfl
        | cons b _ =>
          have h1 : hd.1 < b.1 := (List.pairwise_cons.mp hsort).1 b.1 (by simp)
          have h2 : hd.1 < 1 := by simpa using hlt hd (by simp)
          have h3 : b.1 < 1 := by simpa using hlt b (by simp)
          omega
      subst htl
      intro p hp; simp only [List.mem_singleton] at hp; subst p
      exact ⟨fun _ => hd.2, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, rfl, rfl,
        fun t ht1 ht2 => by omega⟩
  | succ rem ih =>
    unfold specMergeCapQGo at hmem
    have hnot : ¬ l ≥ 4 := by omega
    simp only [hnot, ↓reduceIte] at hmem
    have h4B : ∀ p ∈ cur, p.1 < 4 * 4 ^ rem := fun p hp => by simpa only [pow_succ'] using hlt p hp
    have hstep_branch : ∀ (sibs : List Digest) (lsNext csNext : List Digest)
        (stepRes : (List (Nat × Digest) × List Digest) × PermLog)
        (hstep : stepRes ∈ support (permRun comp (specMerge4StepQ l cur sibs) log₁))
        (hnext : res ∈ support (permRun comp (specMergeCapQGo (l + 1) stepRes.1.1 lsNext csNext) stepRes.2)),
        ∀ p ∈ cur, ∃ capNode c0 c1 c2 c3 : Nat → Digest,
          capNode l = p.2 ∧ capNode 4 = res.1 ∧
          (∀ t, l ≤ t → t < 4 →
            capNode t = pick4 ((p.1 / 4 ^ (t - l)) % 4) (c0 t) (c1 t) (c2 t) (c3 t) ∧
            Cap4Covered res.2 t (c0 t) (c1 t) (c2 t) (c3 t) (capNode (t + 1))) := by
      intro sibs lsNext csNext stepRes hstep hnext p hp
      have hcap1 : log₁.entries.length + cur.length ≤ 2 ^ PERMUTATION_WIDTH := by
        have : cur.length * 1 ≤ cur.length * (rem + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      have ⟨hs_n, hlt_n, hne_n, hstep_n⟩ :=
        specMerge4StepQ_permInvariants comp l (4 ^ rem) cur sibs log₁ hsort h4B hcap1 stepRes hstep
      have hlen_step := permRun_entries_le comp _ cur.length (specMerge4StepQ_query_bound l cur sibs) log₁ stepRes hstep
      have hlen_cur_n : stepRes.1.1.length ≤ cur.length := by
        -- From `specMerge4StepQ` length decrease (proved directly on `permRun`)
        have : ∀ (xs : List (Nat × Digest)) (sb : List Digest) (lg : PermLog)
            (r : (List (Nat × Digest) × List Digest) × PermLog),
            r ∈ support (permRun comp (specMerge4StepQ l xs sb) lg) → r.1.1.length ≤ xs.length := by
          intro xs sb lg r hr
          induction xs, sb using specMerge4StepQ.induct generalizing lg r with
          | case1 sb =>
            rw [specMerge4StepQ, permRun_pure, support_pure, Set.mem_singleton_iff] at hr; subst r; simp
          | case2 u' vu' rest' sb' g' sp' ih' =>
            dsimp only [g', sp'] at ih'
            rw [specMerge4StepQ] at hr
            simp only [permRun_bind, mem_support_bind_iff, permRun_pure, support_pure, Set.mem_singleton_iff] at hr
            obtain ⟨⟨_, lg2⟩, _, ⟨⟨n', f'⟩, lg3⟩, hn', rfl⟩ := hr
            have h1 := ih' lg2 ((n', f'), lg3) hn'
            have hlt' := group4SplitVal_lt u' vu' rest' sb'
            simp only [List.length_cons] at h1 hlt' ⊢; omega
        exact this cur sibs log₁ stepRes hstep
      have hcap2 : stepRes.2.entries.length + stepRes.1.1.length * rem ≤ 2 ^ PERMUTATION_WIDTH := by
        have hmul : stepRes.1.1.length * rem ≤ cur.length * rem := Nat.mul_le_mul_right rem hlen_cur_n
        have hsum : cur.length + cur.length * rem = cur.length * (rem + 1) := by ring
        omega
      have hext := permRun_mono comp _ stepRes.2 res hnext
      obtain ⟨pVal, c0', c1', c2', c3', hmem_n, hpk, y, b, hy, hd⟩ := hstep_n p hp
      obtain ⟨cn', a0, a1, a2, a3, hn0, hr4, hsteps'⟩ :=
        ih (l + 1) (by omega) stepRes.1.1 lsNext csNext stepRes.2 hs_n (hne_n hne) hlt_n hcap2 res hnext
          (p.1 / 4, pVal) hmem_n
      refine ⟨fun t => if t = l then p.2 else cn' t,
              fun t => if t = l then c0' else a0 t,
              fun t => if t = l then c1' else a1 t,
              fun t => if t = l then c2' else a2 t,
              fun t => if t = l then c3' else a3 t,
              by simp, by simp [show 4 ≠ l by omega, hr4], ?_⟩
      intro t ht1 ht2
      by_cases htl : t = l
      · subst t
        have hne1 : l + 1 ≠ l := by omega
        simp only [↓reduceIte, hne1, Nat.sub_self, pow_zero, Nat.div_one, hn0]
        exact ⟨hpk, y, b, hext _ hy, hd⟩
      · have hgt : l + 1 ≤ t := by omega
        have hne1 : t + 1 ≠ l := by omega
        simp only [htl, hne1, ↓reduceIte]
        have hdiv : p.1 / 4 ^ (t - l) = (p.1 / 4) / 4 ^ (t - (l + 1)) := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ', show (t - (l + 1)) + 1 = t - l by omega]
        rw [hdiv]; exact hsteps' t hgt ht2
    by_cases hl0 : l = 0
    · subst hl0; simp only [↓reduceIte, permRun_bind, mem_support_bind_iff] at hmem
      obtain ⟨stepRes, hstep, hnext⟩ := hmem
      exact hstep_branch ls16 [] cs stepRes hstep hnext
    · simp only [hl0, ↓reduceIte, permRun_bind, mem_support_bind_iff] at hmem
      obtain ⟨stepRes, hstep, hnext⟩ := hmem
      exact hstep_branch cs ls16 stepRes.1.2 stepRes hstep hnext

private theorem permRun_compQ_support (comp : Compression) (x : BitVec 512) (lg : PermLog)
    (r : Digest × PermLog) (hr : r ∈ support (permRun comp (compQ x) lg)) :
    r = (comp x, lg) := by
  let x' : BitVec COMPRESSION_INPUT_LENGTH := x
  have h : permRun comp (compQ x) lg = (pure ((comp x' : Digest), lg) : ProbComp (Digest × PermLog)) := by
    have h1 : permRun comp (compQ x) lg =
        permRun comp ((liftM (World.query (.inr (.inl x'))) : OracleComp World _) >>=
          fun (d : World.Range (.inr (.inl x'))) => pure (d : Digest)) lg := by
      unfold compQ; rw [bind_pure]; rfl
    rw [h1, permRun_compress, permRun_pure]; rfl
  rw [h, support_pure, Set.mem_singleton_iff] at hr
  exact hr

private theorem permRun_binGo_deterministic (comp : Compression) (rem h : Nat) (hh : h + rem = CAP_START)
    (cur : List (Nat × Digest)) (ls : List Digest) (log₁ : PermLog)
    (res : (List (Nat × Digest) × List Digest) × PermLog)
    (hmem : res ∈ support (permRun comp (specMergeBinQGo h cur ls) log₁)) :
    res.1 = specMergeBinGo comp h cur ls ∧ res.2 = log₁ := by
  have hcomp_det : ∀ (x : BitVec 512) (lg : PermLog) (r : Digest × PermLog),
      r ∈ support (permRun comp (compQ x) lg) → r = (comp x, lg) := permRun_compQ_support comp
  have hh4_det : ∀ (y0 : Digest) (tb : Nat) (lg : PermLog) (r : Digest × PermLog),
      r ∈ support (permRun comp (harden4Q y0 tb) lg) → r = (harden4 comp y0 tb, lg) := by
    intro y0 tb lg r hr; unfold harden4Q at hr
    simp only [permRun_bind, mem_support_bind_iff] at hr
    obtain ⟨r1, h1, r2, h2, r3, h3, r4, h4, hf⟩ := hr
    rw [hcomp_det _ _ _ h1] at h2; rw [hcomp_det _ _ _ h2] at h3
    rw [hcomp_det _ _ _ h3] at h4; rw [hcomp_det _ _ _ h4] at hf
    rw [permRun_pure, support_pure, Set.mem_singleton_iff] at hf; exact hf
  have hh5_det : ∀ (y0 : Digest) (tb : Nat) (lg : PermLog) (r : Digest × PermLog),
      r ∈ support (permRun comp (harden5Q y0 tb) lg) → r = (harden5 comp y0 tb, lg) := by
    intro y0 tb lg r hr; unfold harden5Q at hr
    simp only [permRun_bind, mem_support_bind_iff] at hr
    obtain ⟨r1, h1, r2, h2, r3, h3, r4, h4, r5, h5, hf⟩ := hr
    rw [hcomp_det _ _ _ h1] at h2; rw [hcomp_det _ _ _ h2] at h3
    rw [hcomp_det _ _ _ h3] at h4; rw [hcomp_det _ _ _ h4] at h5; rw [hcomp_det _ _ _ h5] at hf
    rw [permRun_pure, support_pure, Set.mem_singleton_iff] at hf; exact hf
  have hpar_det : ∀ (pH : Nat) (L R : Digest) (lg : PermLog) (r : Digest × PermLog),
      r ∈ support (permRun comp (parentDigestQ pH L R) lg) → r = (parentDigest comp pH L R, lg) := by
    intro pH L R lg r hr; unfold parentDigestQ at hr
    rw [permRun_bind, mem_support_bind_iff] at hr
    obtain ⟨r0, h0, hf⟩ := hr; rw [hcomp_det _ _ _ h0] at hf
    unfold parentDigest; split_ifs at hf ⊢
    · exact hh4_det _ _ _ _ hf
    · exact hh5_det _ _ _ _ hf
  have hstep_det : ∀ (pH : Nat) (xs : List (Nat × Digest)) (sb : List Digest) (lg : PermLog)
      (r : (List (Nat × Digest) × List Digest) × PermLog),
      r ∈ support (permRun comp (specMergeStepQ pH xs sb) lg) →
      r = (specMergeStep comp pH xs sb, lg) := by
    intro pH xs sb lg r hr
    induction xs, sb using specMergeStepQ.induct generalizing lg r with
    | case1 sb =>
      simp only [specMergeStepQ, permRun_pure, support_pure, Set.mem_singleton_iff] at hr
      simpa [specMergeStep] using hr
    | case2 u v s rest =>
      simp only [specMergeStepQ, permRun_bind, mem_support_bind_iff] at hr
      obtain ⟨rp, hp, hf⟩ := hr; rw [hpar_det _ _ _ _ _ hp] at hf
      rw [permRun_pure, support_pure, Set.mem_singleton_iff] at hf; simpa [specMergeStep] using hf
    | case3 u v =>
      simp only [specMergeStepQ, permRun_bind, mem_support_bind_iff] at hr
      obtain ⟨rp, hp, hf⟩ := hr; rw [hpar_det _ _ _ _ _ hp] at hf
      rw [permRun_pure, support_pure, Set.mem_singleton_iff] at hf; simpa [specMergeStep] using hf
    | case4 u vu v vv rest sb hpair ih =>
      simp only [specMergeStepQ, hpair, and_self, ↓reduceIte, permRun_bind, mem_support_bind_iff] at hr
      obtain ⟨rp, hp, rn, hn, hf⟩ := hr
      have hrp := hpar_det _ _ _ _ _ hp; subst rp
      have hrn := ih lg rn hn; subst rn
      rw [permRun_pure, support_pure, Set.mem_singleton_iff] at hf
      simpa [specMergeStep, hpair] using hf
    | case5 u vu v vv rest hnp s srest ih =>
      simp only [specMergeStepQ, hnp, ↓reduceIte, permRun_bind, mem_support_bind_iff] at hr
      obtain ⟨rp, hp, rn, hn, hf⟩ := hr
      have hrp := hpar_det _ _ _ _ _ hp; subst rp
      have hrn := ih lg rn hn; subst rn
      rw [permRun_pure, support_pure, Set.mem_singleton_iff] at hf
      simpa [specMergeStep, hnp] using hf
    | case6 u vu v vv rest hnp ih =>
      simp only [specMergeStepQ, hnp, ↓reduceIte, permRun_bind, mem_support_bind_iff] at hr
      obtain ⟨rp, hp, rn, hn, hf⟩ := hr
      have hrp := hpar_det _ _ _ _ _ hp; subst rp
      have hrn := ih lg rn hn; subst rn
      rw [permRun_pure, support_pure, Set.mem_singleton_iff] at hf
      simpa [specMergeStep, hnp] using hf
  induction rem generalizing h cur ls log₁ res with
  | zero =>
    have hC : h = CAP_START := by omega
    subst hC
    unfold specMergeBinQGo at hmem; unfold specMergeBinGo
    simp only [ge_iff_le, le_refl, ↓reduceIte, permRun_pure, support_pure, Set.mem_singleton_iff] at hmem ⊢
    cases hmem; exact ⟨rfl, rfl⟩
  | succ rem ih =>
    unfold specMergeBinQGo at hmem; unfold specMergeBinGo
    have hnot : ¬ h ≥ CAP_START := by omega
    simp only [hnot, ↓reduceIte, permRun_bind, mem_support_bind_iff] at hmem ⊢
    obtain ⟨rs, hs, ht⟩ := hmem
    rw [hstep_det (h + 1) cur ls log₁ rs hs] at ht
    exact ih (h + 1) (by omega) _ _ log₁ res ht

private theorem specMergeStep_fst_eq (comp : Compression) (pH : Nat)
    (cur : List (Nat × Digest)) (sibs : List Digest) :
    (specMergeStep comp pH cur sibs).1.map Prod.fst = (octopusStep (cur.map Prod.fst)).1 := by
  induction cur, sibs using specMergeStepQ.induct with
  | case1 sibs => simp [specMergeStep, octopusStep]
  | case2 u v s rest => simp [specMergeStep, octopusStep]
  | case3 u v => simp [specMergeStep, octopusStep]
  | case4 u vu v vv rest sibs hpair ih =>
    simp only [specMergeStep, hpair, and_self, ↓reduceIte, List.map_cons, octopusStep, ih]
  | case5 u vu v vv rest hnp s srest ih =>
    simp only [specMergeStep, hnp, ↓reduceIte, List.map_cons, octopusStep]
    simpa only [List.map_cons] using congrArg ((u / 2) :: ·) ih
  | case6 u vu v vv rest hnp ih =>
    simp only [specMergeStep, hnp, ↓reduceIte, List.map_cons, octopusStep]
    simpa only [List.map_cons] using congrArg ((u / 2) :: ·) ih

private theorem specMergeBinGo_fst_eq (comp : Compression) (rem h : Nat) (hh : h + rem = CAP_START)
    (cur : List (Nat × Digest)) (ls : List Digest) :
    (specMergeBinGo comp h cur ls).1.map Prod.fst = activeAt (cur.map Prod.fst) rem := by
  induction rem generalizing h cur ls with
  | zero =>
    have hC : h = CAP_START := by omega
    subst hC
    unfold specMergeBinGo; simp [activeAt]
  | succ rem ih =>
    unfold specMergeBinGo
    have hnot : ¬ h ≥ CAP_START := by omega
    simp only [hnot, ↓reduceIte]
    rw [ih (h + 1) (by omega), specMergeStep_fst_eq]
    have hshift : ∀ (n : Nat) (xs : List Nat), activeAt (octopusStep xs).1 n = activeAt xs (n + 1) := by
      intro n; induction n with
      | zero => intro xs; rfl
      | succ n ihn => intro xs; simp only [activeAt, ihn]
    exact hshift rem (cur.map Prod.fst)

private theorem mapM_triples_permCovered (comp : Compression) (positions : Positions)
    (values : Values positions) (sorted : List positions) (salts : List Salt) (idxs : List Nat)
    (log₁ : PermLog) (hcap : log₁.entries.length + 2 * idxs.length ≤ 2 ^ PERMUTATION_WIDTH)
    (res : List (Nat × Digest × Digest) × PermLog)
    (hmem : res ∈ support (permRun comp (idxs.mapM fun j =>
        match sorted[j]? with
        | some i => do let (eh, d) ← leafDigestWithEH (salts.getD j 0) i.1 (values i); pure (i.1.val, eh, d)
        | none => pure (0, 0, 0)) log₁)) :
    (res.1.map Prod.fst = idxs.map fun j => match sorted[j]? with | some i => i.1.val | none => 0) ∧
    (res.2.entries.length ≤ log₁.entries.length + 2 * idxs.length) ∧
    (∀ j ∈ idxs, ∀ i : positions, sorted[j]? = some i →
      ∃ eh d : Digest, (i.1.val, eh, d) ∈ res.1 ∧ LeafPermCovered res.2 (values i) eh) := by
  induction idxs generalizing log₁ res with
  | nil =>
    simp only [List.mapM_nil, permRun_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst res; simp
  | cons j rest ih =>
    rw [List.mapM_cons, permRun_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨hd, log2⟩, hhd, htail⟩ := hmem
    rw [permRun_bind, mem_support_bind_iff] at htail
    obtain ⟨⟨tl, log3⟩, htl, hpure⟩ := htail
    rw [permRun_pure, support_pure, Set.mem_singleton_iff] at hpure; subst res
    have hext := permRun_mono comp _ log2 (tl, log3) htl
    cases hsj : sorted[j]? with
    | none =>
      simp only [hsj, permRun_pure, support_pure, Set.mem_singleton_iff] at hhd; cases hhd
      have ⟨hfst, hlen, hcov⟩ := ih log₁ (by simp only [List.length_cons] at hcap; omega) (tl, log3) htl
      refine ⟨by simp [hsj, hfst], by simp only [List.length_cons] at hcap ⊢; dsimp only at hlen ⊢; omega, fun j' hj' i hsi => ?_⟩
      rcases List.mem_cons.mp hj' with rfl | hjm
      · rw [hsj] at hsi; cases hsi
      · obtain ⟨eh, d, hm, hlc⟩ := hcov j' hjm i hsi; exact ⟨eh, d, List.mem_cons_of_mem _ hm, hlc⟩
    | some i0 =>
      simp only [hsj, permRun_bind, mem_support_bind_iff, permRun_pure, support_pure,
        Set.mem_singleton_iff] at hhd
      obtain ⟨⟨⟨eh0, d0⟩, log2'⟩, hd0, hpair⟩ := hhd; cases hpair
      unfold leafDigestWithEH at hd0
      simp only [permRun_bind, mem_support_bind_iff, permRun_pure, support_pure,
        Set.mem_singleton_iff] at hd0
      obtain ⟨⟨eh', lgA⟩, hA, ⟨y0, lgB⟩, hB, ⟨d', lgC⟩, hC, hfin⟩ := hd0
      cases hfin
      have hlenA : lgA.entries.length ≤ log₁.entries.length + 2 :=
        permRun_entries_le comp _ 2 (leafEHashQ_query_bound _) log₁ _ hA
      have hcd : ∀ (x : BitVec 512) (lg : PermLog) (r : Digest × PermLog),
          r ∈ support (permRun comp (compQ x) lg) → r.2 = lg := fun x lg r hr =>
        congrArg Prod.snd (permRun_compQ_support comp x lg r hr)
      have hlgB : lgB = lgA := hcd _ _ (y0, lgB) hB
      have hlgC : lgC = lgB := by
        unfold harden8Q at hC
        simp only [permRun_bind, mem_support_bind_iff, permRun_pure, support_pure, Set.mem_singleton_iff] at hC
        obtain ⟨r1, h1, r2, h2, r3, h3, r4, h4, r5, h5, r6, h6, r7, h7, r8, h8, hEq⟩ := hC
        have hEq2 : lgC = r8.2 := congrArg Prod.snd hEq
        rw [hEq2, hcd _ _ _ h8, hcd _ _ _ h7, hcd _ _ _ h6, hcd _ _ _ h5,
            hcd _ _ _ h4, hcd _ _ _ h3, hcd _ _ _ h2, hcd _ _ _ h1]
      subst lgB
      subst lgC
      dsimp only at htl hext
      have hlp0 := leafEHashQ_permCovered comp (values i0) log₁ (by simp only [List.length_cons] at hcap; omega) (eh', lgA) hA
      have ⟨hfst, hlen, hcov⟩ := ih lgA (by simp only [List.length_cons] at hcap; omega) (tl, log3) htl
      refine ⟨by simp [hsj, hfst], by simp only [List.length_cons]; dsimp only at hlen ⊢; omega, fun j' hj' i hsi => ?_⟩
      rcases List.mem_cons.mp hj' with rfl | hjm
      · rw [hsj, Option.some.injEq] at hsi; subst i
        obtain ⟨s1, s2, b1, b2, hm1, hm2, heh⟩ := hlp0
        exact ⟨eh', d', by simp, s1, s2, b1, b2, hext _ hm1, hext _ hm2, heh⟩
      · obtain ⟨eh, d, hm, hlc⟩ := hcov j' hjm i hsi
        exact ⟨eh, d, List.mem_cons_of_mem _ hm, hlc⟩

theorem specCheckTraceQ_permPath (comp : Compression) (root : Commitment) (positions : Positions)
    (values : Values positions) (proof : Proof) (log₁ : PermLog)
    (hcap : log₁.entries.length + 100 * positions.card ≤ 2 ^ PERMUTATION_WIDTH)
    (ehs h16s : List (Nat × Digest)) (logFinal : PermLog)
    (hmem : (some (ehs, h16s), logFinal) ∈ support (permRun comp (specCheckTraceQ root positions values proof) log₁)) :
    ∀ (i : Index) (hi : i ∈ positions),
      ∃ eh top16 : Digest,
        ehs.lookup i.val = some eh ∧
        h16s.lookup (i.val / 2 ^ CAP_START) = some top16 ∧
        HasVerifiedPermPath logFinal root top16 i (values ⟨i, hi⟩) eh := by
  intro i hi
  unfold specCheckTraceQ at hmem
  set k := positions.card
  set sorted := positions.attach.sort (fun a b => a.1 ≤ b.1)
  set active0 := sorted.map fun a => a.1.val
  have hk_pos : k ≠ 0 := by
    intro hk0; have hemp := Finset.card_eq_zero.mp hk0; subst hemp; exact Finset.notMem_empty i hi
  simp only [hk_pos, ↓reduceIte] at hmem
  cases hdec : specDecodeProof k (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) proof with
  | none => rw [hdec, permRun_pure, support_pure, Set.mem_singleton_iff] at hmem; cases hmem
  | some decoded =>
    rcases decoded with ⟨salts, lowSibs, capSibs⟩
    rw [hdec] at hmem
    simp only [permRun_bind, mem_support_bind_iff, permRun_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨triples, log2⟩, htr, ⟨⟨cur16, ls16⟩, log3⟩, hbin, ⟨rt, log4⟩, hcapRun, hfin⟩ := hmem
    by_cases hrt : (rt == root) = true
    · simp only [hrt, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at hfin
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hfin
      have hrt_eq : rt = (root : Digest) := beq_iff_eq.mp hrt
      obtain ⟨hfst, hlen2, hcov_tr⟩ :=
        mapM_triples_permCovered comp positions values sorted salts (List.range k) log₁
          (by rw [List.length_range]; omega) (triples, log2) htr
      obtain ⟨hbin_eq, hlog3⟩ := permRun_binGo_deterministic comp CAP_START 0 (by omega)
        (triples.map fun t => (t.1, t.2.2)) lowSibs log2 ((h16s, ls16), log3) hbin
      dsimp only at hlog3 hfst hlen2 hcov_tr hbin_eq hcapRun
      subst log3
      have hlen_s : sorted.length = k := by simp [sorted, k, Finset.length_sort]
      have hfst_eq : triples.map Prod.fst = active0 := by
        rw [hfst]; apply List.ext_getElem (by simp [active0, hlen_s])
        intro j hj1 _; have hjk : j < k := by simpa using hj1
        simp [active0, List.getElem?_eq_getElem (hlen_s.symm ▸ hjk)]
      have hsort_act : active0.Pairwise (· < ·) := sorted_active0_pairwise positions
      have hsort_ehs : ((triples.map fun t => (t.1, t.2.1)).map Prod.fst).Pairwise (· < ·) := by
        rw [List.map_map]; change (triples.map Prod.fst).Pairwise (· < ·); rw [hfst_eq]; exact hsort_act
      have hcur16_fst : h16s.map Prod.fst = activeAt active0 CAP_START := by
        have h1 : h16s = (specMergeBinGo comp 0 (triples.map fun t => (t.1, t.2.2)) lowSibs).1 :=
          congrArg Prod.fst hbin_eq
        rw [h1, specMergeBinGo_fst_eq comp CAP_START 0 (by omega)]
        congr 1; rw [List.map_map]; exact hfst_eq
      have hne_act : active0 ≠ [] := by
        intro hnil; have : active0.length = 0 := by simp [hnil]
        simp [active0, hlen_s] at this; exact hk_pos this
      have hlt_act : ∀ u ∈ active0, u < 2 ^ DEPTH := by
        intro u hu; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
        simpa [DEPTH, LENGTH] using a.1.isLt
      have hsort16 : (h16s.map Prod.fst).Pairwise (· < ·) := hcur16_fst ▸ activeAt_sorted hsort_act CAP_START
      have hne16 : h16s ≠ [] := by
        intro hnil; have : (activeAt active0 CAP_START) = [] := by rw [← hcur16_fst, hnil]; rfl
        exact activeAt_nonempty hne_act CAP_START this
      have hlt16 : ∀ p ∈ h16s, p.1 < 4 ^ 4 := by
        intro p hp
        have hp' : p.1 ∈ activeAt active0 CAP_START := hcur16_fst ▸ List.mem_map_of_mem hp
        simpa [CAP_START, DEPTH, LOG_LENGTH] using activeAt_lt hlt_act CAP_START (by decide) p.1 hp'
      have hlen16 : h16s.length ≤ k := by
        have h1 : h16s.length = (activeAt active0 CAP_START).length := by
          rw [← List.length_map (f := Prod.fst), hcur16_fst]
        rw [h1]; exact (activeAt_length_le active0 CAP_START).trans (by simp [active0, hlen_s])
      have hcap_rem : log2.entries.length + h16s.length * 4 ≤ 2 ^ PERMUTATION_WIDTH := by
        rw [List.length_range] at hlen2; omega
      have hcap_paths := specMergeCapQGo_permPath comp 4 0 (by omega) h16s ls16 capSibs log2
        hsort16 hne16 hlt16 hcap_rem (rt, logFinal) hcapRun
      have hext := permRun_mono comp _ log2 (rt, logFinal) hcapRun
      have hmem_s : (⟨i, hi⟩ : positions) ∈ sorted := by simp [sorted, Finset.mem_sort]
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem_s
      have hsj : sorted[j]? = some ⟨i, hi⟩ := by rw [List.getElem?_eq_getElem hj_lt, hj_eq]
      obtain ⟨eh, d, htr_mem, hlp⟩ := hcov_tr j (List.mem_range.mpr (hlen_s ▸ hj_lt)) ⟨i, hi⟩ hsj
      have heh_mem : (i.val, eh) ∈ triples.map fun t => (t.1, t.2.1) :=
        List.mem_map.mpr ⟨(i.val, eh, d), htr_mem, rfl⟩
      have hact_mem : ∀ h : Nat, i.val / 2 ^ h ∈ activeAt active0 h := by
        intro h; induction h with
        | zero =>
          simp only [pow_zero, Nat.div_one, activeAt, active0]
          exact List.mem_map.mpr ⟨⟨i, hi⟩, hmem_s, rfl⟩
        | succ h ih =>
          rw [activeAt, show i.val / 2 ^ (h + 1) = (i.val / 2 ^ h) / 2 by rw [pow_succ, Nat.div_div_eq_div_mul]]
          have hstep_mem : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x / 2 ∈ (octopusStep xs).1 := by
            intro xs x hx
            induction xs using octopusStep.induct with
            | case1 => simp at hx
            | case2 u => simp [octopusStep] at hx ⊢; subst hx; rfl
            | case3 u v rest hpair ihp =>
              simp only [octopusStep, hpair, and_self, ↓reduceIte, List.mem_cons] at hx ⊢
              rcases hx with rfl | rfl | hm
              · exact Or.inl rfl
              · exact Or.inl (by omega)
              · exact Or.inr (ihp hm)
            | case4 u v rest hnp ihp =>
              simp only [octopusStep, hnp, ↓reduceIte, List.mem_cons] at hx ⊢
              rcases hx with rfl | hm
              · exact Or.inl rfl
              · exact Or.inr (ihp (List.mem_cons.mpr hm))
          exact hstep_mem _ _ ih
      have hi16_mem : i.val / 2 ^ CAP_START ∈ h16s.map Prod.fst := hcur16_fst.symm ▸ hact_mem CAP_START
      obtain ⟨⟨u16, top16⟩, h16_mem, hu16⟩ := List.mem_map.mp hi16_mem
      dsimp only at hu16; subst hu16
      obtain ⟨cn, c0, c1, c2, c3, hn0, hr4, hsteps⟩ := hcap_paths (i.val / 2 ^ CAP_START, top16) h16_mem
      obtain ⟨s1, s2, b1, b2, hm1, hm2, heh⟩ := hlp
      refine ⟨eh, top16, list_lookup_of_pairwise hsort_ehs heh_mem,
        list_lookup_of_pairwise hsort16 h16_mem,
        ⟨s1, s2, b1, b2, hext _ hm1, hext _ hm2, heh⟩,
        cn, c0, c1, c2, c3, hn0, hr4.trans hrt_eq, fun l hl => ?_⟩
      simpa only [Nat.sub_zero] using hsteps l (Nat.zero_le l) hl
    · simp only [hrt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hfin; cases hfin.1

/-! ### Complete Decoupled Position Binding Theorem (`≤ q / 2^120`) -/

def SpecBreaks (oracle : Oracle) (claim : Scheme.Claim) : Prop :=
  claim.Conflicting ∧
    specCheckEval oracle.compression oracle.permutation claim.root claim.positions₀ claim.values₀ claim.proof₀ = true ∧
    specCheckEval oracle.compression oracle.permutation claim.root claim.positions₁ claim.values₁ claim.proof₁ = true

/-- Replay returning `some (eh₀, top16₀, eh₁, top16₁)` at the canonical conflicting index
whenever the adversary outputs a conflicting claim whose two proofs both pass `specCheckTraceQ`. -/
noncomputable def boundedSpecReplay (adversary : Scheme.Adversary) (q : Nat) :
    OracleComp World (Option (Digest × Digest × Digest × Digest)) := by
  classical
  exact do
    let res ← limitPublicQueries adversary q
    match res with
    | none => pure none
    | some claim =>
      if hconf : claim.Conflicting then
        let i := Classical.choose hconf
        let r0 ← specCheckTraceQ claim.root claim.positions₀ claim.values₀ claim.proof₀
        let r1 ← specCheckTraceQ claim.root claim.positions₁ claim.values₁ claim.proof₁
        match r0, r1 with
        | some (ehs0, h16s0), some (ehs1, h16s1) =>
          match ehs0.lookup i.val, h16s0.lookup (i.val / 2 ^ CAP_START),
                ehs1.lookup i.val, h16s1.lookup (i.val / 2 ^ CAP_START) with
          | some eh0, some t0, some eh1, some t1 => pure (some (eh0, t0, eh1, t1))
          | _, _, _, _ => pure none
        | _, _ => pure none
      else pure none

def CompWin (o : Option (Digest × Digest × Digest × Digest)) : Prop :=
  ∃ eh0 t0 eh1 t1, o = some (eh0, t0, eh1, t1) ∧ t0 = t1 ∧ eh0 ≠ eh1

def PermWin (o : Option (Digest × Digest × Digest × Digest)) : Prop :=
  ∃ eh0 t0 eh1 t1, o = some (eh0, t0, eh1, t1) ∧ (t0 ≠ t1 ∨ eh0 = eh1)

theorem boundedSpecReplay_query_bound (adversary : Scheme.Adversary) (q : Nat) :
    PublicQueryBound (boundedSpecReplay adversary q) (q + 2 ^ 32) := by
  classical
  unfold boundedSpecReplay
  apply public_query_bound_bind (limit_public_bound adversary q)
  intro res
  cases res with
  | none => exact (show PublicQueryBound (pure none) 0 from trivial).mono (Nat.zero_le _)
  | some claim =>
    by_cases hconf : claim.Conflicting
    · simp only [hconf, ↓reduceDIte]
      have hc0 : claim.positions₀.card ≤ LENGTH := by
        simpa only [Index, Fintype.card_fin] using Finset.card_le_univ claim.positions₀
      have hc1 : claim.positions₁.card ≤ LENGTH := by
        simpa only [Index, Fintype.card_fin] using Finset.card_le_univ claim.positions₁
      refine (public_query_bound_bind (specCheckTraceQ_query_bound claim.root claim.positions₀
          claim.values₀ claim.proof₀) fun r0 =>
        public_query_bound_bind (specCheckTraceQ_query_bound claim.root claim.positions₁
          claim.values₁ claim.proof₁) fun r1 => by
          cases r0 <;> cases r1 <;>
            (try exact (show PublicQueryBound (pure none) 0 from trivial))
          rename_i p0 p1; rcases p0 with ⟨a0, b0⟩; rcases p1 with ⟨a1, b1⟩
          dsimp only
          cases a0.lookup _ <;> cases b0.lookup _ <;> cases a1.lookup _ <;> cases b1.lookup _ <;>
            exact (show PublicQueryBound (pure _) 0 from trivial)).mono ?_
      have hlen : LENGTH = 2 ^ 24 := rfl
      omega
    · simp only [hconf, ↓reduceDIte]
      exact (show PublicQueryBound (pure none) 0 from trivial).mono (Nat.zero_le _)

private theorem fixed_specCheckTraceQ_of_eval_true (oracle : Oracle) (root : Commitment)
    (positions : Positions) (values : Values positions) (proof : Proof)
    (htrue : specCheckEval oracle.compression oracle.permutation root positions values proof = true)
    (i : Index) (hi : i ∈ positions) :
    ∃ ehs h16s eh top16,
      fixedOracleRun oracle (specCheckTraceQ root positions values proof) = pure (some (ehs, h16s)) ∧
      ehs.lookup i.val = some eh ∧
      h16s.lookup (i.val / 2 ^ CAP_START) = some top16 := by
  have h1 := specCheckTraceQ_fixed_isSome oracle root positions values proof
  -- Also run `specCheckTraceQ` via `fixed_oracle_run` deterministically
  have hdet : ∃ out, fixedOracleRun oracle (specCheckTraceQ root positions values proof) = pure out := by
    unfold specCheckTraceQ
    set k := positions.card
    set sorted := positions.attach.sort (fun a b => a.1 ≤ b.1)
    set active0 := sorted.map fun a => a.1.val
    by_cases hk0 : k = 0
    · exact ⟨if proof.isEmpty then some ([], []) else none, by simp only [hk0, ↓reduceIte, fixed_oracle_run_pure]⟩
    · simp only [hk0, ↓reduceIte]
      cases specDecodeProof k (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) proof with
      | none => exact ⟨none, fixed_oracle_run_pure oracle none⟩
      | some dec =>
        rcases dec with ⟨salts, lowSibs, capSibs⟩
        let triples := (List.range k).map fun j => match sorted[j]? with
          | some a => (a.1.val, leafEHash oracle.permutation (values a),
                       leafDigest oracle.compression oracle.permutation (salts.getD j 0) a.1 (values a))
          | none => (0, 0, 0)
        let binRes := specMergeBinGo oracle.compression 0 (triples.map fun t => (t.1, t.2.2)) lowSibs
        let rt := specMergeCapGo oracle.permutation 0 binRes.1 binRes.2 capSibs
        refine ⟨if rt == root then some (triples.map fun t => (t.1, t.2.1), binRes.1) else none, ?_⟩
        rw [fixed_oracle_run_bind',
          fixed_mapM oracle (List.range k) _
            (fun j => match sorted[j]? with
              | some a => (a.1.val, leafEHash oracle.permutation (values a),
                           leafDigest oracle.compression oracle.permutation (salts.getD j 0) a.1 (values a))
              | none => (0, 0, 0))
            (fun j _ => by
              cases sorted[j]? with
              | none => exact fixed_oracle_run_pure oracle _
              | some a => simp only [fixed_oracle_run_bind', fixed_leafDigestWithEH, prob_pure_bind, fixed_oracle_run_pure]),
          prob_pure_bind, fixed_oracle_run_bind',
          fixed_specMergeBinQGo oracle CAP_START 0 _ lowSibs (by omega), prob_pure_bind,
          fixed_oracle_run_bind', fixed_specMergeCapQGo oracle 4 0 _ _ capSibs (by omega),
          prob_pure_bind, fixed_oracle_run_pure]
  obtain ⟨out, hout⟩ := hdet
  rw [hout, map_pure] at h1
  have hisSome : out.isSome = true := by
    have := congrArg (fun m : ProbComp Bool => true ∈ support m) h1
    simp only [support_pure, Set.mem_singleton_iff, htrue] at this
    exact (this.mpr trivial).symm
  cases out with
  | none => simp at hisSome
  | some p =>
    rcases p with ⟨ehs, h16s⟩
    have hout_orig := hout
    unfold specCheckTraceQ at hout
    set k := positions.card
    set sorted := positions.attach.sort (fun a b => a.1 ≤ b.1)
    set active0 := sorted.map fun a => a.1.val
    have hk_pos : k ≠ 0 := by
      intro hk0; have hemp := Finset.card_eq_zero.mp hk0; subst hemp; exact Finset.notMem_empty i hi
    simp only [hk_pos, ↓reduceIte] at hout
    cases hdec : specDecodeProof k (mLow0 active0) (mLow5 active0) (mLow6 active0) (mHigh active0) proof with
    | none =>
      rw [hdec, fixed_oracle_run_pure] at hout
      have := congrArg (fun m : ProbComp _ => (none : Option _) ∈ support m) hout
      simp at this
    | some decoded =>
      rcases decoded with ⟨salts, lowSibs, capSibs⟩
      rw [hdec] at hout
      set triples := (List.range k).map fun j => match sorted[j]? with
        | some a => (a.1.val, leafEHash oracle.permutation (values a),
                     leafDigest oracle.compression oracle.permutation (salts.getD j 0) a.1 (values a))
        | none => (0, 0, 0)
      set binRes := specMergeBinGo oracle.compression 0 (triples.map fun t => (t.1, t.2.2)) lowSibs
      rw [fixed_oracle_run_bind',
        fixed_mapM oracle (List.range k) _
          (fun j => match sorted[j]? with
            | some a => (a.1.val, leafEHash oracle.permutation (values a),
                         leafDigest oracle.compression oracle.permutation (salts.getD j 0) a.1 (values a))
            | none => (0, 0, 0))
          (fun j _ => by
            cases sorted[j]? with
            | none => exact fixed_oracle_run_pure oracle _
            | some a => simp only [fixed_oracle_run_bind', fixed_leafDigestWithEH, prob_pure_bind, fixed_oracle_run_pure]),
        prob_pure_bind, fixed_oracle_run_bind',
        fixed_specMergeBinQGo oracle CAP_START 0 _ lowSibs (by omega), prob_pure_bind,
        fixed_oracle_run_bind', fixed_specMergeCapQGo oracle 4 0 _ _ capSibs (by omega),
        prob_pure_bind, fixed_oracle_run_pure] at hout
      have hEq : (if specMergeCapGo oracle.permutation 0 binRes.1 binRes.2 capSibs == root then
            some (triples.map fun t => (t.1, t.2.1), binRes.1)
          else none) = some (ehs, h16s) := by
        have hmem := congrArg (fun m : ProbComp _ => some (ehs, h16s) ∈ support m) hout
        simp only [support_pure, Set.mem_singleton_iff] at hmem
        exact (hmem.mpr trivial).symm
      split_ifs at hEq with hrt
      cases hEq
      have hlen_s : sorted.length = k := by simp [sorted, k, Finset.length_sort]
      have hsort_act : active0.Pairwise (· < ·) := sorted_active0_pairwise positions
      have hfst_tr : triples.map Prod.fst = active0 := by
        simp only [triples, List.map_map]; apply List.ext_getElem (by simp [active0, hlen_s])
        intro j hj1 _; have hjk : j < k := by simpa using hj1
        simp [active0, List.getElem?_eq_getElem (hlen_s.symm ▸ hjk)]
      have hsort_ehs : ((triples.map fun t => (t.1, t.2.1)).map Prod.fst).Pairwise (· < ·) := by
        rw [List.map_map]; change (triples.map Prod.fst).Pairwise (· < ·); rw [hfst_tr]; exact hsort_act
      have hcur16_fst : binRes.1.map Prod.fst = activeAt active0 CAP_START := by
        simp only [binRes]; rw [specMergeBinGo_fst_eq oracle.compression CAP_START 0 (by omega)]
        congr 1; rw [List.map_map]; exact hfst_tr
      have hsort16 : (binRes.1.map Prod.fst).Pairwise (· < ·) :=
        hcur16_fst ▸ activeAt_sorted hsort_act CAP_START
      have hmem_s : (⟨i, hi⟩ : positions) ∈ sorted := by simp [sorted, Finset.mem_sort]
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem_s
      have hjk : j < k := hlen_s ▸ hj_lt
      have hsj : sorted[j]? = some ⟨i, hi⟩ := by rw [List.getElem?_eq_getElem hj_lt, hj_eq]
      have heh_mem : (i.val, leafEHash oracle.permutation (values ⟨i, hi⟩)) ∈
          triples.map fun t => (t.1, t.2.1) := by
        refine List.mem_map.mpr ⟨(i.val, leafEHash oracle.permutation (values ⟨i, hi⟩),
          leafDigest oracle.compression oracle.permutation (salts.getD j 0) i (values ⟨i, hi⟩)), ?_, rfl⟩
        refine List.mem_map.mpr ⟨j, List.mem_range.mpr hjk, ?_⟩
        simp [hsj]
      have hact_mem : ∀ h : Nat, i.val / 2 ^ h ∈ activeAt active0 h := by
        intro h; induction h with
        | zero =>
          simp only [pow_zero, Nat.div_one, activeAt, active0]
          exact List.mem_map.mpr ⟨⟨i, hi⟩, hmem_s, rfl⟩
        | succ h ih =>
          rw [activeAt, show i.val / 2 ^ (h + 1) = (i.val / 2 ^ h) / 2 by rw [pow_succ, Nat.div_div_eq_div_mul]]
          have hsm : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x / 2 ∈ (octopusStep xs).1 := by
            intro xs x hx; induction xs using octopusStep.induct with
            | case1 => simp at hx
            | case2 u => simp [octopusStep] at hx ⊢; subst hx; rfl
            | case3 u v rest hpair ihp =>
              simp only [octopusStep, hpair, and_self, ↓reduceIte, List.mem_cons] at hx ⊢
              rcases hx with rfl | rfl | hm; exact Or.inl rfl; exact Or.inl (by omega); exact Or.inr (ihp hm)
            | case4 u v rest hnp ihp =>
              simp only [octopusStep, hnp, ↓reduceIte, List.mem_cons] at hx ⊢
              rcases hx with rfl | hm; exact Or.inl rfl; exact Or.inr (ihp (List.mem_cons.mpr hm))
          exact hsm _ _ ih
      have hi16_mem : i.val / 2 ^ CAP_START ∈ binRes.1.map Prod.fst :=
        hcur16_fst.symm ▸ hact_mem CAP_START
      obtain ⟨⟨u16, top16⟩, h16_mem, hu16⟩ := List.mem_map.mp hi16_mem
      dsimp only at hu16; subst hu16
      exact ⟨_, _, leafEHash oracle.permutation (values ⟨i, hi⟩), top16, hout_orig,
        list_lookup_of_pairwise hsort_ehs heh_mem,
        list_lookup_of_pairwise hsort16 h16_mem⟩

private theorem boundedSpecReplay_fixed_le (oracle : Oracle) (adversary : Scheme.Adversary) (q : Nat) :
    (prEvent ((fun r => SpecBreaks oracle r.1 ∧ r.2 ≤ q) <$> oracle.run adversary)) ≤
    (prEvent ((fun o => o.isSome = true) <$> fixedOracleRun oracle (boundedSpecReplay adversary q))) := by
  classical
  rw [← limit_public_probability oracle adversary q (SpecBreaks oracle)]
  unfold boundedSpecReplay
  rw [fixed_oracle_run_bind']
  change (prEvent ((fun r : Option Scheme.Claim × Nat => ∃ c, r.1 = some c ∧ SpecBreaks oracle c) <$>
        oracle.run (limitPublicQueries adversary q))) ≤
      prEvent ((fun o : Option _ => o.isSome = true) <$>
        ((Prod.fst <$> oracle.run (limitPublicQueries adversary q)) >>= fun res => _))
  simp only [bind_map_left]
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
  apply ENNReal.tsum_le_tsum
  rintro ⟨res, calls⟩
  cases res with
  | none => simp [fixed_oracle_run_pure]
  | some claim =>
    dsimp only
    by_cases hconf : claim.Conflicting
    · simp only [hconf, ↓reduceDIte, Option.some.injEq, exists_eq_left']
      by_cases hwin : SpecBreaks oracle claim
      · have ⟨_, hb0, hb1⟩ := hwin
        set i := Classical.choose hconf
        obtain ⟨hi0, hi1, _⟩ := Classical.choose_spec hconf
        obtain ⟨ehs0, h16s0, eh0, t0, hr0, hl0e, hl0t⟩ :=
          fixed_specCheckTraceQ_of_eval_true oracle claim.root claim.positions₀ claim.values₀ claim.proof₀ hb0 i hi0
        obtain ⟨ehs1, h16s1, eh1, t1, hr1, hl1e, hl1t⟩ :=
          fixed_specCheckTraceQ_of_eval_true oracle claim.root claim.positions₁ claim.values₁ claim.proof₁ hb1 i hi1
        simp only [hwin, ↓reduceIte, fixed_oracle_run_bind', hr0, hr1, prob_pure_bind,
          hl0e, hl0t, hl1e, hl1t, fixed_oracle_run_pure, prEvent_pure, Option.isSome_some, mul_one]
        exact le_rfl
      · simp [hwin]
    · simp only [hconf, ↓reduceDIte, Option.some.injEq, exists_eq_left', SpecBreaks, false_and,
        ↓reduceIte, fixed_oracle_run_pure, prEvent_pure]
      exact zero_le

private theorem boundedSpecReplay_compBad (perm : Perm) (adversary : Scheme.Adversary) (q : Nat)
    (res : Option (Digest × Digest × Digest × Digest) × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (boundedSpecReplay adversary q) ∅))
    (hwin : CompWin res.1) :
    CacheBad res.2 := by
  classical
  obtain ⟨eh0, t0, eh1, t1, hres1, ht_eq, heh_ne⟩ := hwin
  unfold boundedSpecReplay at hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem
  obtain ⟨⟨outcome, c1⟩, _, hmem⟩ := hmem
  cases outcome with
  | none =>
    simp only [compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst res; simp at hres1
  | some claim =>
    by_cases hconf : claim.Conflicting
    · simp only [hconf, ↓reduceDIte, compression_run_bind', mem_support_bind_iff] at hmem
      obtain ⟨⟨r0, c2⟩, hr0, ⟨r1, c3⟩, hr1, hfin⟩ := hmem
      cases r0 with
      | none =>
        simp only [compression_run_pure, support_pure, Set.mem_singleton_iff] at hfin
        subst res; simp at hres1
      | some p0 =>
        cases r1 with
        | none =>
          simp only [compression_run_pure, support_pure, Set.mem_singleton_iff] at hfin
          subst res; simp at hres1
        | some p1 =>
          rcases p0 with ⟨ehs0, h16s0⟩; rcases p1 with ⟨ehs1, h16s1⟩
          set i := Classical.choose hconf
          obtain ⟨hi0, hi1, _⟩ := Classical.choose_spec hconf
          obtain ⟨eh0', t0', hl0e, hl0t, hp0⟩ :=
            specCheckTraceQ_compPath perm claim.root claim.positions₀ claim.values₀ claim.proof₀ c1 ehs0 h16s0 c2 hr0 i hi0
          obtain ⟨eh1', t1', hl1e, hl1t, hp1⟩ :=
            specCheckTraceQ_compPath perm claim.root claim.positions₁ claim.values₁ claim.proof₁ c2 ehs1 h16s1 c3 hr1 i hi1
          simp only [hl0e, hl0t, hl1e, hl1t, compression_run_pure, support_pure, Set.mem_singleton_iff] at hfin
          subst res
          simp only [Option.some.injEq, Prod.mk.injEq] at hres1
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hres1
          subst ht_eq
          have hext := compressionRun_cacheExtends perm _ c2 (some (ehs1, h16s1), c3) hr1
          by_contra hgood
          exact heh_ne (hasVerifiedCompPath_unique hgood (hasVerifiedCompPath_mono hext hp0) hp1)
    · simp only [hconf, ↓reduceDIte, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst res; simp at hres1

private theorem boundedSpecReplay_permBad (comp : Compression) (adversary : Scheme.Adversary)
    (q : Nat) (hqmax : q ≤ 2 ^ BINDING_SECURITY_BITS)
    (res : Option (Digest × Digest × Digest × Digest) × PermLog)
    (hmem : res ∈ support (permRun comp (boundedSpecReplay adversary q) PermLog.empty))
    (hwin : PermWin res.1) :
    PermBad res.2 := by
  classical
  obtain ⟨eh0, t0, eh1, t1, hres1, hdisj⟩ := hwin
  unfold boundedSpecReplay at hmem
  rw [permRun_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨outcome, log1⟩, hlim, hmem⟩ := hmem
  have hlen1 : log1.entries.length ≤ q := by
    have := permRun_entries_le comp _ q (limit_public_bound adversary q) PermLog.empty (outcome, log1) hlim
    simpa [PermLog.empty] using this
  cases outcome with
  | none =>
    simp only [permRun_pure, support_pure, Set.mem_singleton_iff] at hmem; subst res; simp at hres1
  | some claim =>
    by_cases hconf : claim.Conflicting
    · simp only [hconf, ↓reduceDIte, permRun_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨r0, log2⟩, hr0, ⟨r1, log3⟩, hr1, hfin⟩ := hmem
      have hc0 : claim.positions₀.card ≤ LENGTH := by
        simpa only [Index, Fintype.card_fin] using Finset.card_le_univ claim.positions₀
      have hc1 : claim.positions₁.card ≤ LENGTH := by
        simpa only [Index, Fintype.card_fin] using Finset.card_le_univ claim.positions₁
      have hpow_big : 2 ^ 120 + 200 * LENGTH ≤ 2 ^ PERMUTATION_WIDTH := by
        have h1 : 2 ^ 120 + 200 * LENGTH ≤ 2 ^ 122 := by
          have : 200 * LENGTH ≤ 2 ^ 120 := by decide
          have : 2 ^ 120 + 2 ^ 120 ≤ 2 ^ 122 := by
            rw [show (122 : Nat) = 120 + 2 by rfl, pow_add]; omega
          omega
        exact h1.trans (Nat.pow_le_pow_right (by decide) (by decide))
      have hlen2 : log2.entries.length ≤ log1.entries.length + 100 * claim.positions₀.card :=
        permRun_entries_le comp _ _ (specCheckTraceQ_query_bound _ _ _ _) log1 _ hr0
      have hcap1 : log1.entries.length + 100 * claim.positions₀.card ≤ 2 ^ PERMUTATION_WIDTH := by
        have : q ≤ 2 ^ 120 := hqmax; omega
      have hcap2 : log2.entries.length + 100 * claim.positions₁.card ≤ 2 ^ PERMUTATION_WIDTH := by
        have : q ≤ 2 ^ 120 := hqmax; omega
      cases r0 with
      | none =>
        simp only [permRun_pure, support_pure, Set.mem_singleton_iff] at hfin; subst res; simp at hres1
      | some p0 =>
        cases r1 with
        | none =>
          simp only [permRun_pure, support_pure, Set.mem_singleton_iff] at hfin; subst res; simp at hres1
        | some p1 =>
          rcases p0 with ⟨ehs0, h16s0⟩; rcases p1 with ⟨ehs1, h16s1⟩
          set i := Classical.choose hconf
          obtain ⟨hi0, hi1, hne_e⟩ := Classical.choose_spec hconf
          obtain ⟨eh0', t0', hl0e, hl0t, hp0⟩ :=
            specCheckTraceQ_permPath comp claim.root claim.positions₀ claim.values₀ claim.proof₀ log1 hcap1 ehs0 h16s0 log2 hr0 i hi0
          obtain ⟨eh1', t1', hl1e, hl1t, hp1⟩ :=
            specCheckTraceQ_permPath comp claim.root claim.positions₁ claim.values₁ claim.proof₁ log2 hcap2 ehs1 h16s1 log3 hr1 i hi1
          simp only [hl0e, hl0t, hl1e, hl1t, permRun_pure, support_pure, Set.mem_singleton_iff] at hfin
          subst res
          simp only [Option.some.injEq, Prod.mk.injEq] at hres1
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hres1
          have hext := permRun_mono comp _ log2 (some (ehs1, h16s1), log3) hr1
          by_contra hgood
          obtain ⟨ht_eq, he_imp⟩ := hasVerifiedPermPath_unique hgood (hasVerifiedPermPath_mono hext hp0) hp1
          rcases hdisj with ht_ne | heh_eq
          · exact ht_ne ht_eq
          · exact hne_e (he_imp heh_eq)
    · simp only [hconf, ↓reduceDIte, permRun_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst res; simp at hres1

/-- Complete decoupled position binding for our hybrid Design Beta-Clean tree:
every classical adversary making at most `q ≥ 1` public queries breaks binding with
probability at most `q / 2^120`! -/
theorem spec_binding_theorem (adversary : Scheme.Adversary) (q : Nat) (hq1 : 1 ≤ q) :
    Pr{let (π, claim, calls) ← Scheme.bindingGame adversary}[SpecBreaks π claim ∧ calls ≤ q] ≤
      (q : ENNReal) / 2 ^ BINDING_SECURITY_BITS := by
  by_cases hlarge : 2 ^ BINDING_SECURITY_BITS ≤ q
  · calc Pr{let (π, claim, calls) ← Scheme.bindingGame adversary}[SpecBreaks π claim ∧ calls ≤ q]
        ≤ 1 := prEvent_le_one _
      _ ≤ (q : ENNReal) / 2 ^ BINDING_SECURITY_BITS := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), one_mul]
          exact_mod_cast hlarge
  · have hqmax : q ≤ 2 ^ BINDING_SECURITY_BITS := by omega
    set Q := q + 2 ^ 32
    have hQ122 : Q ≤ 2 ^ 122 := by
      have : q ≤ 2 ^ 120 := hqmax
      have : 2 ^ 32 ≤ 2 ^ 120 := Nat.pow_le_pow_right (by decide) (by decide)
      have : 2 ^ 120 + 2 ^ 120 ≤ 2 ^ 122 := by rw [show (122 : Nat) = 120 + 2 by rfl, pow_add]; omega
      omega
    have hQ1600 : Q ≤ 2 ^ PERMUTATION_WIDTH :=
      hQ122.trans (Nat.pow_le_pow_right (by decide) (by decide))
    -- Step 1: reduce binding game to `boundedSpecReplay` returning `some _`
    have hred : Pr{let (π, claim, calls) ← Scheme.bindingGame adversary}[SpecBreaks π claim ∧ calls ≤ q] ≤
        Pr{let π ← Oracle.sample
           let o ← fixedOracleRun π (boundedSpecReplay adversary q)}[o.isSome = true] := by
      let _ : MeasurableSpace Oracle := ⊤
      unfold Scheme.bindingGame
      have hlhs_int := prEvent_bind_eq_lintegral_of_discrete Oracle.sample
        (fun oracle => do let (claim, calls) ← oracle.run adversary; pure (oracle, claim, calls))
        (fun z : Oracle × Scheme.Claim × Nat => match z with | (π, claim, calls) => SpecBreaks π claim ∧ calls ≤ q)
      have hrhs_int := prEvent_bind_eq_lintegral_of_discrete Oracle.sample
        (fun oracle => fixedOracleRun oracle (boundedSpecReplay adversary q))
        (fun o : Option (Digest × Digest × Digest × Digest) => o.isSome = true)
      simp only [map_bind] at hrhs_int
      rw [hlhs_int, hrhs_int]
      apply MeasureTheory.lintegral_mono; intro oracle
      have hlhs : prEvent ((fun z : Oracle × Scheme.Claim × Nat =>
            match z with | (π, claim, calls) => SpecBreaks π claim ∧ calls ≤ q) <$>
            (do let (claim, calls) ← oracle.run adversary; pure (oracle, claim, calls))) =
          prEvent ((fun r => SpecBreaks oracle r.1 ∧ r.2 ≤ q) <$> oracle.run adversary) := by
        rw [map_eq_bind_pure_comp, bind_assoc]
        conv_rhs => rw [map_eq_bind_pure_comp]
        congr 1
      dsimp only; rw [hlhs]
      exact boundedSpecReplay_fixed_le oracle adversary q
    -- Step 2: union bound `o.isSome → CompWin o ∨ PermWin o`
    have hunion :
        Pr{let π ← Oracle.sample
           let o ← fixedOracleRun π (boundedSpecReplay adversary q)}[o.isSome = true] ≤
        Pr{let π ← Oracle.sample
           let o ← fixedOracleRun π (boundedSpecReplay adversary q)}[CompWin o] +
        Pr{let π ← Oracle.sample
           let o ← fixedOracleRun π (boundedSpecReplay adversary q)}[PermWin o] := by
      let runGame := do let π ← Oracle.sample; fixedOracleRun π (boundedSpecReplay adversary q)
      have hrew_game : ∀ P : Option (Digest × Digest × Digest × Digest) → Prop,
          Pr{let π ← Oracle.sample
             let o ← fixedOracleRun π (boundedSpecReplay adversary q)}[P o] =
          Pr{let o ← runGame}[P o] := fun P => by
        change prEvent (Oracle.sample >>= fun π => P <$> fixedOracleRun π (boundedSpecReplay adversary q)) =
               prEvent (P <$> (Oracle.sample >>= fun π => fixedOracleRun π (boundedSpecReplay adversary q)))
        rw [map_bind]
      rw [hrew_game, hrew_game, hrew_game]
      have himp : Pr{let o ← runGame}[o.isSome = true] ≤
          Pr{let o ← runGame}[CompWin o ∨ PermWin o] :=
        prEvent_mono_of_support runGame _ _ fun o _ ho => by
          cases o with
          | none => simp at ho
          | some t =>
            rcases t with ⟨eh0, t0, eh1, t1⟩
            by_cases ht : t0 = t1
            · by_cases heh : eh0 = eh1
              · exact Or.inr ⟨eh0, t0, eh1, t1, rfl, Or.inr heh⟩
              · exact Or.inl ⟨eh0, t0, eh1, t1, rfl, ht, heh⟩
            · exact Or.inr ⟨eh0, t0, eh1, t1, rfl, Or.inl ht⟩
      exact himp.trans (prEvent_or_le runGame CompWin PermWin)
    -- Step 3: bound `CompWin` by fixing `perm`, lazy `compressionRun` (`HardenedBinding`)
    have hcomp_bound :
        Pr{let π ← Oracle.sample
           let o ← fixedOracleRun π (boundedSpecReplay adversary q)}[CompWin o] ≤
        ENNReal.ofReal (weightedBound 0 Q) + ((Q * (Q - 1) : Nat) : ENNReal) / 2 ^ 256 := by
      have hswap := distribution_bind_comm ($ᵗ Compression) ($ᵗ Perm)
        (fun comp perm => fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q))
      have hprob := (EvalDistEq.of_evalDist_eq hswap).prEvent_eq CompWin
      have hrew : Pr{let π ← Oracle.sample
                     let o ← fixedOracleRun π (boundedSpecReplay adversary q)}[CompWin o] =
          Pr{let perm ← $ᵗ Perm
             let comp ← $ᵗ Compression
             let o ← fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q)}[CompWin o] := by
        simp only [Oracle.sample, bind_assoc, pure_bind]
        simpa only [map_bind] using hprob
      rw [hrew]
      let _ : MeasurableSpace Perm := ⊤
      have hl := prEvent_bind_eq_lintegral_of_discrete ($ᵗ Perm)
        (fun perm => do let comp ← $ᵗ Compression; fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q))
        CompWin
      simp only [map_bind] at hl; rw [hl]
      have hpoint : ∀ perm : Perm,
          Pr{let comp ← $ᵗ Compression
             let o ← fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q)}[CompWin o] ≤
            ENNReal.ofReal (weightedBound 0 Q) + ((Q * (Q - 1) : Nat) : ENNReal) / 2 ^ 256 := by
        intro perm
        have heq := (EvalDistEq.of_evalDist_eq
          (compression_sampling_empty perm (boundedSpecReplay adversary q))).prEvent_eq CompWin
        simp only [prEvent_map, map_bind] at heq; rw [← heq]
        have hbad : (prEvent ((fun r => CompWin r.1) <$>
              compressionRun perm (boundedSpecReplay adversary q) ∅)) ≤
            (prEvent ((fun r => CacheBad r.2) <$>
              compressionRun perm (boundedSpecReplay adversary q) ∅)) :=
          prEvent_mono_of_support _ _ _ fun r hr hw =>
            boundedSpecReplay_compBad perm adversary q r hr hw
        exact hbad.trans (hardened_cache_bad_bound perm (boundedSpecReplay adversary q) Q hQ122
          (boundedSpecReplay_query_bound adversary q))
      calc ∫⁻ perm, Pr{let comp ← $ᵗ Compression
                       let o ← fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q)}[CompWin o] ∂𝒟[$ᵗ Perm]
          ≤ ∫⁻ _perm, (ENNReal.ofReal (weightedBound 0 Q) + ((Q * (Q - 1) : Nat) : ENNReal) / 2 ^ 256) ∂𝒟[$ᵗ Perm] :=
              MeasureTheory.lintegral_mono hpoint
        _ = ENNReal.ofReal (weightedBound 0 Q) + ((Q * (Q - 1) : Nat) : ENNReal) / 2 ^ 256 := by
              rw [MeasureTheory.lintegral_const]
              have hone : 𝒟[$ᵗ Perm] Set.univ = 1 := by
                have h := prEvent_true_add_prFail ($ᵗ Perm)
                rw [OracleComp.prFail_eq_zero, add_zero, prEvent_true_eq_evalDist_apply_univ] at h; exact h
              rw [hone, mul_one]
    -- Step 4: bound `PermWin` by fixing `comp`, lazy `permRun` (`PermSampling`)
    have hperm_bound :
        Pr{let π ← Oracle.sample
           let o ← fixedOracleRun π (boundedSpecReplay adversary q)}[PermWin o] ≤
        ((4 * (Q * Q) : Nat) : ENNReal) / 2 ^ 256 := by
      have hrew : Pr{let π ← Oracle.sample
                     let o ← fixedOracleRun π (boundedSpecReplay adversary q)}[PermWin o] =
          Pr{let comp ← $ᵗ Compression
             let perm ← $ᵗ Perm
             let o ← fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q)}[PermWin o] := by
        simp only [Oracle.sample, bind_assoc, pure_bind]
      rw [hrew]
      let _ : MeasurableSpace Compression := ⊤
      have hl := prEvent_bind_eq_lintegral_of_discrete ($ᵗ Compression)
        (fun comp => do let perm ← $ᵗ Perm; fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q))
        PermWin
      simp only [map_bind] at hl; rw [hl]
      have hpoint : ∀ comp : Compression,
          Pr{let perm ← $ᵗ Perm
             let o ← fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q)}[PermWin o] ≤
            ((4 * (Q * Q) : Nat) : ENNReal) / 2 ^ 256 := by
        intro comp
        have heq := (EvalDistEq.of_evalDist_eq
          (perm_sampling_empty comp (boundedSpecReplay adversary q) Q
            (boundedSpecReplay_query_bound adversary q) hQ1600)).prEvent_eq PermWin
        simp only [prEvent_map, map_bind] at heq; rw [← heq]
        have hbad : (prEvent ((fun r => PermWin r.1) <$>
              permRun comp (boundedSpecReplay adversary q) PermLog.empty)) ≤
            (prEvent ((fun r => PermBad r.2) <$>
              permRun comp (boundedSpecReplay adversary q) PermLog.empty)) :=
          prEvent_mono_of_support _ _ _ fun r hr hw =>
            boundedSpecReplay_permBad comp adversary q hqmax r hr hw
        exact hbad.trans (perm_bad_bound comp (boundedSpecReplay adversary q) Q hQ122 (by omega)
          (boundedSpecReplay_query_bound adversary q))
      calc ∫⁻ comp, Pr{let perm ← $ᵗ Perm
                       let o ← fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q)}[PermWin o] ∂𝒟[$ᵗ Compression]
          ≤ ∫⁻ _comp, (((4 * (Q * Q) : Nat) : ENNReal) / 2 ^ 256) ∂𝒟[$ᵗ Compression] :=
              MeasureTheory.lintegral_mono hpoint
        _ = ((4 * (Q * Q) : Nat) : ENNReal) / 2 ^ 256 := by
              rw [MeasureTheory.lintegral_const]
              have hone : 𝒟[$ᵗ Compression] Set.univ = 1 := by
                have h := prEvent_true_add_prFail ($ᵗ Compression)
                rw [OracleComp.prFail_eq_zero, add_zero, prEvent_true_eq_evalDist_apply_univ] at h; exact h
              rw [hone, mul_one]
    -- Step 5: sum ≤ `q / 2^120` via `binding_analytic_bound`!
    exact (hred.trans (hunion.trans (add_le_add hcomp_bound hperm_bound))).trans
      (binding_analytic_bound q hq1 hqmax)

end CommitGolfCandidate
