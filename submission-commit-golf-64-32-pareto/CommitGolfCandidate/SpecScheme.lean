import CommitGolfCandidate.OctopusSpec
import CommitGolfCandidate.HardenedBinding
import CommitGolfCandidate.DirectHiding120

/-! Complete pure mathematical reference scheme (`specHeap`, `specOpen`, `specCheck`,
`specCheckQ`), bridging `OctopusSpec`, `HardenedBinding`, and `DirectHiding120`.
Once `CommitProof`, `OpeningProof`, and `CheckProof` show that the three submitted
RV64IM images refine these pure functions, every cryptographic certificate field
(`Completeness`, `HonestBudgets`, `ProofSize 65321`, `Binding`, `Hiding`) follows directly. -/

namespace CommitGolfCandidate
open CommitGolf OracleComp OracleSpec

/-! ### Full Canonical Heap Tree (`specHeap`) -/

/-- Recursive height-indexed node evaluation: `treeNode compress leafFn h u` is the digest
of node `u` at height `h` (`0 ≤ h ≤ DEPTH`, `u < 2^(DEPTH - h)`). -/
def treeNode (compress : Compression) (leafFn : Nat → Digest) : Nat → Nat → Digest
  | 0, u => leafFn u
  | h + 1, u =>
      parentDigest compress (h + 1)
        (treeNode compress leafFn h (2 * u))
        (treeNode compress leafFn h (2 * u + 1))

/-- Canonical leaf digest function for a message and salt vector. -/
def honestLeafFn (compress : Compression) (message : Message) (salts : Index → Salt) (u : Nat) : Digest :=
  if h : u < LENGTH then leafDigest compress (salts ⟨u, h⟩) ⟨u, h⟩ (message ⟨u, h⟩) else 0

/-- Leaf digest function overriding hidden leaves' `leafAbsorb` outputs directly (used in Hiding). -/
def idealLeafFn (compress : Compression) (message : Message) (salts : Index → Salt)
    (positions : Positions) (y7 : Index → Digest) (u : Nat) : Digest :=
  if h : u < LENGTH then
    if (⟨u, h⟩ : Index) ∈ positions then
      leafDigest compress (salts ⟨u, h⟩) ⟨u, h⟩ (message ⟨u, h⟩)
    else
      harden4 compress (y7 ⟨u, h⟩) 0x20
  else 0

theorem honestLeafFn_clean248 (compress : Compression) (message : Message) (salts : Index → Salt) (u : Nat) :
    (honestLeafFn compress message salts u).extractLsb' 248 8 = 0#8 := by
  unfold honestLeafFn
  split_ifs
  · exact leafDigest_clean248 _ _ _ _
  · rfl

theorem treeNode_clean248 (compress : Compression) (leafFn : Nat → Digest)
    (hleaf : ∀ u, (leafFn u).extractLsb' 248 8 = 0#8) (h : Nat) (hlt : h < DEPTH) (u : Nat) :
    (treeNode compress leafFn h u).extractLsb' 248 8 = 0#8 := by
  cases h with
  | zero => exact hleaf u
  | succ h' => exact parentDigest_clean248 compress (h' + 1) _ _ hlt

/-- Convert heap slot `slot ∈ [1 .. 2*LENGTH - 1]` to `(height, index-within-height)`.
Specifically, at height `h ∈ 0..DEPTH`, node `u < 2^(DEPTH - h)` sits at heap slot `2^(DEPTH - h) + u`. -/
def heapSlot (h u : Nat) : Nat := 2 ^ (DEPTH - h) + u

/-! ### Serialized Proof Encoding & Decoding (`specEncodeProof`, `specDecodeProof`) -/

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

/-- Canonical check for a lower sibling: `d = reduce17 d`. -/
def IsCanonicalLow (d : Digest) : Prop :=
  d.toNat < 2 ^ 234 ∧ (d.toNat / 2 ^ 227) < 67

theorem reduce17_isCanonicalLow (d : Digest) : IsCanonicalLow (reduce17 d) := by
  refine ⟨reduce17_toNat_lt d, ?_⟩
  unfold reduce17
  rw [embedReduce17_toNat]
  have h1 : (reduce17Key d).1.toNat < 2 ^ 227 := (reduce17Key d).1.isLt
  rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 227), Nat.div_eq_of_lt h1, Nat.zero_add]
  exact (reduce17Key d).2.isLt

/-- Canonical check for a cap sibling: top 8 bits are zero (`d.toNat < 2^248`). -/
def IsCanonicalCap (d : Digest) : Prop := d.extractLsb' 248 8 = 0#8

theorem mask248_isCanonicalCap (d : Digest) : IsCanonicalCap (mask248 d) :=
  mask248_clean248 d

/-- Collect `(lowSibs, capSibs)` digests from `treeNode` along Octopus paths of sorted `positions`. -/
def collectSiblings (tree : Nat → Nat → Digest) (active0 : List Nat) : List Digest × List Digest :=
  let low := (List.range CAP_START).flatMap fun h =>
    (sibsAt active0 h).map fun u => tree h u
  let cap := (List.range (DEPTH - CAP_START)).flatMap fun d =>
    (sibsAt active0 (CAP_START + d)).map fun u => tree (CAP_START + d) u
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

theorem collectSiblings_low_length (tree : Nat → Nat → Digest) (active0 : List Nat) :
    (collectSiblings tree active0).1.length = mLow active0 := by
  unfold collectSiblings mLow
  rw [List.length_flatMap]
  have hmap : ((List.range CAP_START).map fun h => ((sibsAt active0 h).map (tree h)).length) =
      (List.range CAP_START).map (fun h => (sibsAt active0 h).length) :=
    List.map_congr_left fun _ _ => by simp
  rw [hmap, list_sum_range]

theorem collectSiblings_cap_length (tree : Nat → Nat → Digest) (active0 : List Nat) :
    (collectSiblings tree active0).2.length = mHigh active0 := by
  unfold collectSiblings mHigh
  rw [List.length_flatMap]
  have hmap : ((List.range (DEPTH - CAP_START)).map fun d =>
      ((sibsAt active0 (CAP_START + d)).map (tree (CAP_START + d))).length) =
      (List.range (DEPTH - CAP_START)).map (fun d => (sibsAt active0 (CAP_START + d)).length) :=
    List.map_congr_left fun _ _ => by simp
  rw [hmap, list_sum_range]
  symm
  apply Finset.sum_nbij (fun h => h - CAP_START)
  · intro h hh
    have hm := Finset.mem_Ico.mp hh
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    have hma := Finset.mem_Ico.mp ha
    have hmb := Finset.mem_Ico.mp hb
    dsimp only at hab
    omega
  · intro d hd
    have hdm : d < 24 - 17 := Finset.mem_range.mp hd
    refine ⟨17 + d, Finset.mem_Ico.mpr ⟨by unfold CAP_START; omega, by unfold DEPTH LOG_LENGTH; omega⟩, ?_⟩
    dsimp only; unfold CAP_START; omega
  · intro h hh
    have hm := Finset.mem_Ico.mp hh
    have hadd : CAP_START + (h - CAP_START) = h := by omega
    rw [hadd]

/-- 11 chunk bytes: low 88 bits of `X = encodeBase67 ds` for a full group of 15 digits. -/
def chunkLow (ds : List Nat) : List Byte :=
  natToBytesLE 11 (encodeBase67 ds % 2 ^ 88)

/-- The byte stored in the 3-bit item array for a chunk: `X >> 88` (`< 8` for canonical digits). -/
def chunkHigh (ds : List Nat) : Nat :=
  (encodeBase67 ds / 2 ^ 88) % 256

theorem chunkLow_length (ds : List Nat) : (chunkLow ds).length = 11 := by
  simp [chunkLow, natToBytesLE]

/-- Full 15-digit groups of the top digits; the `ml % 15` leftover digits are emitted one byte each. -/
def fullChunks (xs : List Nat) : List (List Nat) :=
  chunksOf 15 (by decide) (xs.take (15 * (xs.length / 15)))

theorem fullChunks_length (xs : List Nat) : (fullChunks xs).length = xs.length / 15 := by
  unfold fullChunks
  rw [chunksOf_length, List.length_take, Nat.min_eq_left (Nat.mul_div_le _ _)]
  omega

theorem chunkLow_total (xs : List Nat) :
    ((fullChunks xs).flatMap chunkLow).length = 11 * (xs.length / 15) := by
  rw [List.length_flatMap]
  have h1 : ((fullChunks xs).map fun ds => (chunkLow ds).length) = (fullChunks xs).map fun _ => 11 :=
    List.map_congr_left fun _ _ => chunkLow_length _
  rw [h1]
  have hsum : ∀ (l : List (List Nat)), (l.map fun _ => 11).sum = 11 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  rw [hsum, fullChunks_length]

/-- Pure functional proof encoder matching `opening` byte-for-byte (D1 format). -/
def specEncodeProof (salts : List Salt) (lowSibs capSibs : List Digest) : Proof :=
  if salts.isEmpty then []
  else
    let saltBytes := salts.flatMap fun s => natToBytesLE 14 (s.toNat % 2 ^ 112)
    let salt5 := salts.map fun s => s.toNat / 2 ^ 112
    let low28Bytes := lowSibs.flatMap fun d => digestToBytes 28 d
    let low3 := lowSibs.map fun d => (d.toNat / 2 ^ 224) % 8
    let topDigits := lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128
    let chunks := fullChunks topDigits
    let chunkBytes := chunks.flatMap chunkLow
    let tailBytes : List Byte := (topDigits.drop (15 * (topDigits.length / 15))).map fun d => BitVec.ofNat 8 d
    let bits5Bytes := pack5 salt5
    let bits3Bytes := pack3 (low3 ++ chunks.map chunkHigh)
    let cap31Bytes := capSibs.flatMap fun d => digestToBytes 31 d
    saltBytes ++ low28Bytes ++ chunkBytes ++ tailBytes ++ bits5Bytes ++ bits3Bytes ++ cap31Bytes

theorem specEncodeProof_length (salts : List Salt) (lowSibs capSibs : List Digest) :
    (specEncodeProof salts lowSibs capSibs).length =
      expectedProofLen salts.length lowSibs.length capSibs.length := by
  unfold specEncodeProof expectedProofLen
  cases salts with
  | nil => simp
  | cons s rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, List.length_append]
    have hs : ((s :: rest).flatMap fun x => natToBytesLE 14 (x.toNat % 2 ^ 112)).length = 14 * (rest.length + 1) := by
      rw [List.length_flatMap]
      have h1 : ((s :: rest).map fun x => (natToBytesLE 14 (x.toNat % 2 ^ 112)).length) =
          (s :: rest).map fun _ => 14 := List.map_congr_left fun _ _ => by simp [natToBytesLE]
      rw [h1, list_sum_map_const, List.length_cons]
      exact Nat.mul_comm _ _
    have hl28 : (lowSibs.flatMap fun d => digestToBytes 28 d).length = 28 * lowSibs.length := by
      rw [List.length_flatMap]
      have h1 : (lowSibs.map fun d => (digestToBytes 28 d).length) =
          lowSibs.map fun _ => 28 := List.map_congr_left fun _ _ => by simp [digestToBytes]
      rw [h1, list_sum_map_const]; ring
    have hch := fullChunks_length (lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128)
    have hcb := chunkLow_total (lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128)
    rw [List.length_map] at hch hcb
    have htl : ((List.drop (15 * ((lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128).length / 15))
        (lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128)).map fun d => BitVec.ofNat 8 d).length =
        lowSibs.length % 15 := by
      rw [List.length_map, List.length_drop, List.length_map]
      omega
    have hb5 : (pack5 ((s :: rest).map fun x => x.toNat / 2 ^ 112)).length =
        (5 * (rest.length + 1) + 7) / 8 := by
      rw [pack5_length, List.length_map, List.length_cons]
    have hb3 : (pack3 ((lowSibs.map fun d => (d.toNat / 2 ^ 224) % 8) ++
          (fullChunks (lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128)).map chunkHigh)).length =
        (3 * (lowSibs.length + lowSibs.length / 15) + 7) / 8 := by
      rw [pack3_length, List.length_append, List.length_map, List.length_map, hch]
    have hc31 : (capSibs.flatMap fun d => digestToBytes 31 d).length = 31 * capSibs.length := by
      rw [List.length_flatMap]
      have h1 : (capSibs.map fun d => (digestToBytes 31 d).length) =
          capSibs.map fun _ => 31 := List.map_congr_left fun _ _ => by simp [digestToBytes]
      rw [h1, list_sum_map_const]; ring
    rw [hs, hl28, hcb, htl, hb5, hb3, hc31]
    omega

/-- One leftover digit byte: rejected when `≥ 67`. -/
def decodeTailDigit (b : Byte) : Option Nat := if b.toNat < 67 then some b.toNat else none

/-- Pure functional proof decoder matching `check` Phase 2 byte-for-byte (D1 format). -/
def specDecodeProof (k ml mh : Nat) (proof : Proof) : Option (List Salt × List Digest × List Digest) :=
  if k = 0 then
    if proof.isEmpty then some ([], [], []) else none
  else
    let c := ml / 15
    let expLen := expectedProofLen k ml mh
    if proof.length ≠ expLen then none
    else
      let saltRaw := proof.take (14 * k)
      let rest1 := proof.drop (14 * k)
      let low28Raw := rest1.take (28 * ml)
      let rest2 := rest1.drop (28 * ml)
      let chunkRaw := rest2.take (11 * c)
      let rest3 := rest2.drop (11 * c)
      let tailRaw := rest3.take (ml % 15)
      let rest4 := rest3.drop (ml % 15)
      let bits5Raw := rest4.take ((5 * k + 7) / 8)
      let rest5 := rest4.drop ((5 * k + 7) / 8)
      let bits3Raw := rest5.take ((3 * (ml + c) + 7) / 8)
      let cap31Raw := rest5.drop ((3 * (ml + c) + 7) / 8)
      match unpack5 bits5Raw k with
      | none => none
      | some salt5 =>
        match unpack3 bits3Raw (ml + c) with
        | none => none
        | some bits3 =>
          let low3 := bits3.take ml
          let top3 := bits3.drop ml
          -- Decode salts (k chunks of 14 bytes + 5 high bits = 117 bits)
          let salts : List Salt := (List.range k).map fun j =>
            BitVec.ofNat 117 (bytesToNatLE ((saltRaw.drop (14 * j)).take 14) + salt5.getD j 0 * 2 ^ 112)
          -- Decode base-67 chunks (15 digits in 11 bytes + 3 bits)
          let decChunks : Option (List (List Nat)) :=
            (List.range c).mapM fun ch =>
              decodeBase67 15 (bytesToNatLE ((chunkRaw.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88)
          match decChunks with
          | none => none
          | some dss =>
            match tailRaw.mapM decodeTailDigit with
            | none => none
            | some tl =>
              let tops := dss.flatten ++ tl
              let lowSibs : List Digest := (List.range ml).map fun t =>
                let lo224 := bytesToNatLE ((low28Raw.drop (28 * t)).take 28)
                let rem3 := low3.getD t 0
                let d67 := tops.getD t 0
                BitVec.ofNat 256 (lo224 + rem3 * 2 ^ 224 + d67 * 2 ^ 227)
              let capSibs : List Digest := (List.range mh).map fun t =>
                BitVec.ofNat 256 (bytesToNatLE ((cap31Raw.drop (31 * t)).take 31))
              some (salts, lowSibs, capSibs)

/-! ### Bottom-Up Octopus Merge (`specMergeLevel`, `specCheckEval`, `specCheckQ`) -/

/-- One pure level merge of `(active, vals)` consuming siblings from `sibs` for parent height `parentH`.
Returns `(nextActive, nextVals, remainingSibs)`. -/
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

/-- Pure level-0..23 Octopus bottom-up merge helper. -/
def specMergeAllGo (compress : Compression) (h : Nat) (cur : List (Nat × Digest))
    (ls cs : List Digest) : Digest :=
  if h ≥ DEPTH then
    match cur with
    | (_, rt) :: _ => rt
    | [] => 0
  else if h < CAP_START then
    let (nxt, ls') := specMergeStep compress (h + 1) cur ls
    specMergeAllGo compress (h + 1) nxt ls' cs
  else
    let (nxt, cs') := specMergeStep compress (h + 1) cur cs
    specMergeAllGo compress (h + 1) nxt ls cs'
termination_by DEPTH - h

/-- Pure level-0..23 Octopus bottom-up merge returning the single reconstructed root digest. -/
def specMergeAll (compress : Compression) (leaves : List (Nat × Digest))
    (lowSibs capSibs : List Digest) : Digest :=
  specMergeAllGo compress 0 leaves lowSibs capSibs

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
    have h1 : (1 : Nat).testBit (j + 1) = false := by
      rw [Nat.testBit_succ]; simp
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

/-- Key invariant: when every active node `(u, val)` matches `tree h u` and `sibs` starts with
`(sibsAt active0 h).map (tree h)`, `specMergeStep` produces `activeAt active0 (h+1)` paired
with `tree (h+1)` and consumes exactly `sibsAt active0 h`! -/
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
      simp only [hev, ↓reduceIte]
      rw [nat_xor_one_even hev, h0]
    · have h1 : 2 * (u / 2) + 1 = u := by omega
      have h0 : 2 * (u / 2) = u - 1 := by omega
      simp only [hev, ↓reduceIte]
      rw [nat_xor_one_odd hev, h1, h0]
  | case3 u v rest hpair ih =>
    simp only [octopusStep, hpair, and_self, ↓reduceIte, List.map_cons, specMergeStep]
    rw [ih]
    have h0 : 2 * (u / 2) = u := by omega
    have hhead : parentDigest compress (h + 1) (treeNode compress leafFn h u) (treeNode compress leafFn h (u + 1)) =
        treeNode compress leafFn (h + 1) (u / 2) := by
      rw [treeNode, h0]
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
        simp only [hev, ↓reduceIte]
        rw [nat_xor_one_even hev, h0]
      · have h1 : 2 * (u / 2) + 1 = u := by omega
        have h0 : 2 * (u / 2) = u - 1 := by omega
        simp only [hev, ↓reduceIte]
        rw [nat_xor_one_odd hev, h1, h0]
    rw [hhead]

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

private theorem fullChunks_elem_length (xs : List Nat) (ch : Nat) (hch : ch < (fullChunks xs).length) :
    (fullChunks xs)[ch].length = 15 := by
  have hc : ch < xs.length / 15 := by rw [fullChunks_length] at hch; exact hch
  have h := chunksOf_length_elem 15 (by decide) (xs.take (15 * (xs.length / 15))) ch hch
  rw [List.length_take, Nat.min_eq_left (Nat.mul_div_le _ _)] at h
  have h1 : 15 ≤ 15 * (xs.length / 15) - 15 * ch := by omega
  rw [Nat.min_eq_left h1] at h
  exact h

private theorem fullChunks_flatten_append (xs : List Nat) :
    (fullChunks xs).flatten ++ xs.drop (15 * (xs.length / 15)) = xs := by
  unfold fullChunks
  rw [chunksOf_flatten]
  exact List.take_append_drop _ _

private theorem mapM_decodeTailDigit (ds : List Nat) (hds : ∀ d ∈ ds, d < 67) :
    (ds.map fun d => (BitVec.ofNat 8 d : Byte)).mapM decodeTailDigit = some ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    have hd : d < 67 := hds d (by simp)
    have hb : (BitVec.ofNat 8 d : Byte).toNat = d := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [List.map_cons, List.mapM_cons]
    have h1 : decodeTailDigit (BitVec.ofNat 8 d) = some d := by
      unfold decodeTailDigit; rw [hb]; simp [hd]
    rw [h1, ih (fun x hx => hds x (by simp [hx]))]
    rfl

/-- Full round-trip correctness: decoding an honestly encoded proof recovers exact
`(salts, lowSibs, capSibs)`. -/
theorem specDecodeProof_specEncodeProof (salts : List Salt) (lowSibs capSibs : List Digest)
    (hzero : salts.length = 0 → lowSibs = [] ∧ capSibs = [])
    (hlow : ∀ d ∈ lowSibs, IsCanonicalLow d)
    (hcap : ∀ d ∈ capSibs, IsCanonicalCap d) :
    specDecodeProof salts.length lowSibs.length capSibs.length
      (specEncodeProof salts lowSibs capSibs) = some (salts, lowSibs, capSibs) := by
  cases salts with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hzero rfl
    simp [specEncodeProof, specDecodeProof]
  | cons s0 srest =>
    set salts' := s0 :: srest
    set k := salts'.length
    set ml := lowSibs.length
    set mh := capSibs.length
    set c := ml / 15
    have hk_ne : k ≠ 0 := by simp [k, salts']
    have hlen_pf : (specEncodeProof salts' lowSibs capSibs).length = expectedProofLen k ml mh :=
      specEncodeProof_length salts' lowSibs capSibs
    set saltBytes := salts'.flatMap fun s => natToBytesLE 14 (s.toNat % 2 ^ 112)
    set salt5 := salts'.map fun s => s.toNat / 2 ^ 112
    set low28Bytes := lowSibs.flatMap fun d => digestToBytes 28 d
    set low3 := lowSibs.map fun d => (d.toNat / 2 ^ 224) % 8
    set topDigits := lowSibs.map fun d => (d.toNat / 2 ^ 227) % 128
    set chunks := fullChunks topDigits
    set chunkBytes := chunks.flatMap chunkLow
    set tailDigits := topDigits.drop (15 * (topDigits.length / 15))
    set tailBytes : List Byte := tailDigits.map fun d => BitVec.ofNat 8 d
    set top3 := chunks.map chunkHigh
    set bits5Bytes := pack5 salt5
    set bits3Bytes := pack3 (low3 ++ top3)
    set cap31Bytes := capSibs.flatMap fun d => digestToBytes 31 d
    have htd_len : topDigits.length = ml := by simp [topDigits, ml]
    have hs_len : saltBytes.length = 14 * k := by
      simp only [saltBytes, List.length_flatMap, k]
      have h1 : (salts'.map fun s => (natToBytesLE 14 (s.toNat % 2 ^ 112)).length) = salts'.map fun _ => 14 :=
        List.map_congr_left fun _ _ => by simp [natToBytesLE]
      rw [h1, list_sum_map_const]; ring
    have hl28_len : low28Bytes.length = 28 * ml := by
      simp only [low28Bytes, List.length_flatMap, ml]
      have h1 : (lowSibs.map fun d => (digestToBytes 28 d).length) = lowSibs.map fun _ => 28 :=
        List.map_congr_left fun _ _ => by simp [digestToBytes]
      rw [h1, list_sum_map_const]; ring
    have hch_len : chunks.length = c := by
      simp only [chunks, c, fullChunks_length, htd_len]
    have hcb_len : chunkBytes.length = 11 * c := by
      have := chunkLow_total topDigits
      rw [htd_len] at this
      exact this
    have htl_len : tailBytes.length = ml % 15 := by
      simp only [tailBytes, tailDigits, List.length_map, List.length_drop, htd_len]
      omega
    have hb5_len : bits5Bytes.length = (5 * k + 7) / 8 := by
      simp only [bits5Bytes, pack5_length, salt5, List.length_map, k]
    have hb3_len : bits3Bytes.length = (3 * (ml + c) + 7) / 8 := by
      simp only [bits3Bytes, pack3_length, List.length_append, low3, top3, List.length_map, hch_len, ml]
    have hsalt5_lt : ∀ v ∈ salt5, v < 32 := by
      intro v hv
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hv
      have hs := s.isLt
      exact Nat.div_lt_of_lt_mul (by simpa [show 2 ^ 112 * 32 = 2 ^ 117 by decide] using hs)
    have hlow3_lt : ∀ v ∈ low3, v < 8 := by
      intro v hv
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hv
      exact Nat.mod_lt _ (by decide)
    have htop_lt : ∀ d ∈ topDigits, d < 67 := by
      intro d hd
      obtain ⟨dig, hdig, rfl⟩ := List.mem_map.mp hd
      have hcan := (hlow dig hdig).2
      rw [Nat.mod_eq_of_lt (by omega : dig.toNat / 2 ^ 227 < 128)]
      exact hcan
    have hchunk_digits : ∀ ch ∈ chunks, ch.length = 15 ∧ ∀ d ∈ ch, d < 67 := by
      intro ch hch
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hch
      refine ⟨fullChunks_elem_length topDigits i hi, ?_⟩
      intro d hd
      have hd_flat : d ∈ chunks.flatten := List.mem_flatten.mpr ⟨chunks[i], List.getElem_mem hi, hd⟩
      have hsub : d ∈ topDigits := by
        have h := fullChunks_flatten_append topDigits
        rw [← h]
        exact List.mem_append_left _ hd_flat
      exact htop_lt d hsub
    have hchunk_lt : ∀ ch ∈ chunks, encodeBase67 ch < 2 ^ 91 := by
      intro ch hch
      obtain ⟨hlen_ch, hdig_ch⟩ := hchunk_digits ch hch
      exact encodeBase67_lt_pow91 ch hdig_ch (by omega)
    have htop3_lt : ∀ v ∈ top3, v < 8 := by
      intro v hv
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hv
      have hlt := hchunk_lt ch hch
      unfold chunkHigh
      have h1 : encodeBase67 ch / 2 ^ 88 < 8 := by
        apply Nat.div_lt_of_lt_mul
        calc encodeBase67 ch < 2 ^ 91 := hlt
          _ = 2 ^ 88 * 8 := by norm_num
      omega
    have hunp5 : unpack5 bits5Bytes k = some salt5 := by
      have htot : salt5.length = k := by simp [salt5, k]
      rw [← htot]
      exact unpack5_pack5 salt5 hsalt5_lt
    have hunp3 : unpack3 bits3Bytes (ml + c) = some (low3 ++ top3) := by
      have htot : (low3 ++ top3).length = ml + c := by
        simp [low3, top3, hch_len, ml]
      rw [← htot]
      exact unpack3_pack3 (low3 ++ top3) (fun v hv => by
        rcases List.mem_append.mp hv with h1 | h2
        · exact hlow3_lt v h1
        · exact htop3_lt v h2)
    have hpf_eq : specEncodeProof salts' lowSibs capSibs =
        saltBytes ++ (low28Bytes ++ (chunkBytes ++ (tailBytes ++ (bits5Bytes ++ (bits3Bytes ++ cap31Bytes))))) := by
      simp [specEncodeProof, salts', saltBytes, salt5, low28Bytes, low3, topDigits, chunks,
        chunkBytes, tailBytes, tailDigits, top3, bits5Bytes, bits3Bytes, cap31Bytes, List.append_assoc]
    -- Unfold specDecodeProof and simplify each slice recovery
    unfold specDecodeProof
    simp only [hk_ne, ↓reduceIte, hlen_pf, ne_eq, not_true_eq_false]
    rw [hpf_eq]
    have htake1 : (saltBytes ++ (low28Bytes ++ (chunkBytes ++ (tailBytes ++ (bits5Bytes ++ (bits3Bytes ++ cap31Bytes)))))).take (14 * k) = saltBytes := by
      rw [← hs_len, List.take_left]
    have hdrop1 : (saltBytes ++ (low28Bytes ++ (chunkBytes ++ (tailBytes ++ (bits5Bytes ++ (bits3Bytes ++ cap31Bytes)))))).drop (14 * k) =
        low28Bytes ++ (chunkBytes ++ (tailBytes ++ (bits5Bytes ++ (bits3Bytes ++ cap31Bytes)))) := by
      rw [← hs_len, List.drop_left]
    have htake2 : (low28Bytes ++ (chunkBytes ++ (tailBytes ++ (bits5Bytes ++ (bits3Bytes ++ cap31Bytes))))).take (28 * ml) = low28Bytes := by
      rw [← hl28_len, List.take_left]
    have hdrop2 : (low28Bytes ++ (chunkBytes ++ (tailBytes ++ (bits5Bytes ++ (bits3Bytes ++ cap31Bytes))))).drop (28 * ml) =
        chunkBytes ++ (tailBytes ++ (bits5Bytes ++ (bits3Bytes ++ cap31Bytes))) := by
      rw [← hl28_len, List.drop_left]
    have htake3 : (chunkBytes ++ (tailBytes ++ (bits5Bytes ++ (bits3Bytes ++ cap31Bytes)))).take (11 * c) = chunkBytes := by
      rw [← hcb_len, List.take_left]
    have hdrop3 : (chunkBytes ++ (tailBytes ++ (bits5Bytes ++ (bits3Bytes ++ cap31Bytes)))).drop (11 * c) =
        tailBytes ++ (bits5Bytes ++ (bits3Bytes ++ cap31Bytes)) := by
      rw [← hcb_len, List.drop_left]
    have htake4 : (tailBytes ++ (bits5Bytes ++ (bits3Bytes ++ cap31Bytes))).take (ml % 15) = tailBytes := by
      rw [← htl_len, List.take_left]
    have hdrop4 : (tailBytes ++ (bits5Bytes ++ (bits3Bytes ++ cap31Bytes))).drop (ml % 15) =
        bits5Bytes ++ (bits3Bytes ++ cap31Bytes) := by
      rw [← htl_len, List.drop_left]
    have htake5 : (bits5Bytes ++ (bits3Bytes ++ cap31Bytes)).take ((5 * k + 7) / 8) = bits5Bytes := by
      rw [← hb5_len, List.take_left]
    have hdrop5 : (bits5Bytes ++ (bits3Bytes ++ cap31Bytes)).drop ((5 * k + 7) / 8) = bits3Bytes ++ cap31Bytes := by
      rw [← hb5_len, List.drop_left]
    have htake6 : (bits3Bytes ++ cap31Bytes).take ((3 * (ml + c) + 7) / 8) = bits3Bytes := by
      rw [← hb3_len, List.take_left]
    have hdrop6 : (bits3Bytes ++ cap31Bytes).drop ((3 * (ml + c) + 7) / 8) = cap31Bytes := by
      rw [← hb3_len, List.drop_left]
    simp only [c, htake1, hdrop1, htake2, hdrop2, htake3, hdrop3, htake4, hdrop4, htake5, hdrop5,
      htake6, hdrop6, hunp5, hunp3]
    have hlow3_len : low3.length = ml := by simp [low3, ml]
    have htake_low3 : (low3 ++ top3).take ml = low3 := by rw [← hlow3_len, List.take_left]
    have hdrop_top3 : (low3 ++ top3).drop ml = top3 := by rw [← hlow3_len, List.drop_left]
    simp only [htake_low3, hdrop_top3]
    -- Recover each decoded chunk
    have hchunks_dec : (List.range c).mapM (fun ch =>
        decodeBase67 15 (bytesToNatLE ((chunkBytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88)) =
        some chunks := by
      have hmapM : ∀ (l : List Nat), (∀ ch ∈ l, ch < c) →
          l.mapM (fun ch =>
            decodeBase67 15 (bytesToNatLE ((chunkBytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88)) =
          some (l.map fun ch => chunks.getD ch []) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons ch rest ih =>
          have hch : ch < c := hl ch (by simp)
          have hch' : ch < chunks.length := hch_len.symm ▸ hch
          have hmem : chunks[ch] ∈ chunks := List.getElem_mem hch'
          have hlen15 : chunks[ch].length = 15 := (hchunk_digits _ hmem).1
          have hX := hchunk_lt _ hmem
          have hhi : top3.getD ch 0 = encodeBase67 chunks[ch] / 2 ^ 88 := by
            have ht3_lt : ch < top3.length := by simp [top3, hch']
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht3_lt, Option.getD_some]
            simp only [top3, List.getElem_map, chunkHigh]
            have h1 : encodeBase67 chunks[ch] / 2 ^ 88 < 8 := by
              apply Nat.div_lt_of_lt_mul
              calc encodeBase67 chunks[ch] < 2 ^ 91 := hX
                _ = 2 ^ 88 * 8 := by norm_num
            exact Nat.mod_eq_of_lt (by omega)
          have hslice := flatMap_slice_take chunks chunkLow 11 (fun a _ => chunkLow_length a) ch hch'
          have hacc_eq : bytesToNatLE ((chunkBytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88 =
              encodeBase67 chunks[ch] := by
            rw [hslice, hhi]
            simp only [chunkLow]
            rw [bytesToNatLE_natToBytesLE _ _ (Nat.mod_lt _ (by positivity)), Nat.mul_comm (encodeBase67 _ / _), Nat.add_comm]
            exact Nat.div_add_mod _ _
          have hdec_ch : decodeBase67 15
              (bytesToNatLE ((chunkBytes.drop (11 * ch)).take 11) + top3.getD ch 0 * 2 ^ 88) =
              some chunks[ch] := by
            rw [hacc_eq, ← hlen15]
            exact decodeBase67_encodeBase67 chunks[ch] (hchunk_digits _ hmem).2
          rw [List.mapM_cons, hdec_ch, ih (fun x hx => hl x (by simp [hx]))]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hch']
      rw [hmapM (List.range c) (fun ch hch => List.mem_range.mp hch)]
      congr 1
      apply List.ext_getElem (by simp [hch_len])
      intro i hi1 hi2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    have htail_dec : tailBytes.mapM decodeTailDigit = some tailDigits :=
      mapM_decodeTailDigit tailDigits (fun d hd => htop_lt d (List.mem_of_mem_drop hd))
    rw [hchunks_dec]
    simp only [htail_dec]
    simp only [Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · -- Salts recovery
      apply List.ext_getElem (by simp [k])
      intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      have hslice := flatMap_slice_take salts' (fun s => natToBytesLE 14 (s.toNat % 2 ^ 112)) 14
        (fun _ _ => by simp [natToBytesLE]) j hj2
      have hhi5 : salt5.getD j 0 = salts'[j].toNat / 2 ^ 112 := by
        simp [salt5, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
      rw [hslice, bytesToNatLE_natToBytesLE 14 _ (Nat.mod_lt _ (by positivity)), hhi5]
      have hrecon : salts'[j].toNat % 2 ^ 112 + salts'[j].toNat / 2 ^ 112 * 2 ^ 112 = salts'[j].toNat := by
        rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod _ _
      rw [hrecon]
      exact BitVec.eq_of_toNat_eq (by simp)
    · -- Low siblings recovery
      have hflat : chunks.flatten ++ tailDigits = topDigits := fullChunks_flatten_append topDigits
      rw [hflat]
      apply List.ext_getElem (by simp [ml])
      intro t ht1 ht2
      simp only [List.getElem_map, List.getElem_range]
      have hslice := flatMap_slice_take lowSibs (fun d => digestToBytes 28 d) 28
        (fun _ _ => by simp [digestToBytes]) t ht2
      have hlow_d := hlow lowSibs[t] (List.getElem_mem ht2)
      have hlo224 : bytesToNatLE ((low28Bytes.drop (28 * t)).take 28) = lowSibs[t].toNat % 2 ^ 224 := by
        rw [hslice]
        have heq : digestToBytes 28 lowSibs[t] = natToBytesLE 28 (lowSibs[t].toNat % 2 ^ 224) := by
          unfold digestToBytes natToBytesLE
          apply List.map_congr_left
          intro b hb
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
        rw [heq]
        exact bytesToNatLE_natToBytesLE 28 _ (Nat.mod_lt _ (by positivity))
      have hrem3 : low3.getD t 0 = (lowSibs[t].toNat / 2 ^ 224) % 8 := by
        simp [low3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2]
      have hd67 : topDigits.getD t 0 = lowSibs[t].toNat / 2 ^ 227 := by
        simp only [topDigits, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem ht2, Option.map_some, Option.getD_some]
        exact Nat.mod_eq_of_lt (by have := hlow_d.2; omega : lowSibs[t].toNat / 2 ^ 227 < 128)
      rw [hlo224, hrem3, hd67]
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
      rw [hrecon]
      exact BitVec.eq_of_toNat_eq (by simp)
    · -- Cap siblings recovery
      apply List.ext_getElem (by simp [mh])
      intro t ht1 ht2
      simp only [List.getElem_map, List.getElem_range]
      have hslice := flatMap_slice_take capSibs (fun d => digestToBytes 31 d) 31
        (fun _ _ => by simp [digestToBytes]) t ht2
      have hcap_d := hcap capSibs[t] (List.getElem_mem ht2)
      have hlt248 : capSibs[t].toNat < 2 ^ (8 * 31) := by
        have htop : (capSibs[t].extractLsb' 248 8).toNat = 0 := by rw [hcap_d]; rfl
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at htop
        have hlt256 : capSibs[t].toNat < 2 ^ 256 := capSibs[t].isLt
        have hdiv : capSibs[t].toNat / 2 ^ 248 < 2 ^ 8 := by
          apply Nat.div_lt_of_lt_mul; exact lt_of_lt_of_le hlt256 (by norm_num)
        rw [Nat.mod_eq_of_lt hdiv] at htop
        have hpow : 2 ^ (8 * 31) = 2 ^ 248 := rfl
        rw [hpow]
        by_contra hge
        have : 1 ≤ capSibs[t].toNat / 2 ^ 248 := Nat.div_pos (Nat.le_of_not_lt hge) (by positivity)
        omega
      rw [hslice, bytesToNatLE_digestToBytes 31 _ hlt248]
      exact BitVec.eq_of_toNat_eq (by simp)

/-! ### Pure Reference Scheme (`specOpen`, `specCheckEval`, `specCheckQ`) -/

def specRoot (compress : Compression) (message : Message) (salts : Index → Salt) : Commitment :=
  treeNode compress (honestLeafFn compress message salts) DEPTH 0

def specOpen (compress : Compression) (message : Message) (salts : Index → Salt)
    (positions : Positions) : Proof :=
  let sorted := positions.sort (· ≤ ·)
  let active0 := sorted.map Fin.val
  let saltList := sorted.map salts
  let (lowSibs, capSibs) := collectSiblings (treeNode compress (honestLeafFn compress message salts)) active0
  specEncodeProof saltList lowSibs capSibs

def specCheckEval (compress : Compression) (root : Commitment) (positions : Positions)
    (values : Values positions) (proof : Proof) : Bool :=
  let k := positions.card
  let sorted := positions.attach.sort (fun i j => i.1 ≤ j.1)
  let active0 := sorted.map fun i => i.1.val
  if k = 0 then
    proof.isEmpty
  else
    match specDecodeProof k (mLow active0) (mHigh active0) proof with
    | none => false
    | some (salts, lowSibs, capSibs) =>
        let leaves := (List.range k).map fun j =>
          match sorted[j]? with
          | some i => (i.1.val, leafDigest compress (salts.getD j 0) i.1 (values i))
          | none => (0, 0)
        specMergeAll compress leaves lowSibs capSibs == root

/-! ### Completeness of the Pure Reference Scheme -/

private theorem treeNode_isCanonicalLow (compress : Compression) (message : Message) (salts : Index → Salt)
    (h : Nat) (hlt : h < CAP_START) (u : Nat) :
    IsCanonicalLow (treeNode compress (honestLeafFn compress message salts) h u) := by
  cases h with
  | zero =>
    unfold treeNode honestLeafFn
    split_ifs
    · unfold leafDigest harden4; exact reduce17_isCanonicalLow _
    · exact ⟨by simp, by simp⟩
  | succ h' =>
    unfold treeNode parentDigest
    have hlt' : h' + 1 < CAP_START := hlt
    simp only [hlt', ↓reduceIte]
    unfold harden4
    exact reduce17_isCanonicalLow _

private theorem treeNode_isCanonicalCap (compress : Compression) (message : Message) (salts : Index → Salt)
    (h : Nat) (_hge : CAP_START ≤ h) (hlt : h < DEPTH) (u : Nat) :
    IsCanonicalCap (treeNode compress (honestLeafFn compress message salts) h u) := by
  unfold IsCanonicalCap
  exact treeNode_clean248 compress (honestLeafFn compress message salts)
    (honestLeafFn_clean248 compress message salts) h hlt u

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

private theorem specMergeAll_go_tree (compress : Compression) (leafFn : Nat → Digest)
    (active0 : List Nat) (h : Nat) (hle : h ≤ DEPTH)
    (hnonempty : active0 ≠ []) (hbound : ∀ u ∈ active0, u < LENGTH) :
    specMergeAllGo compress h
      ((activeAt active0 h).map fun u => (u, treeNode compress leafFn h u))
      ((List.range (CAP_START - min h CAP_START)).flatMap fun d =>
        (sibsAt active0 (min h CAP_START + d)).map (treeNode compress leafFn (min h CAP_START + d)))
      ((List.range (DEPTH - max h CAP_START)).flatMap fun d =>
        (sibsAt active0 (max h CAP_START + d)).map (treeNode compress leafFn (max h CAP_START + d))) =
    treeNode compress leafFn DEPTH 0 := by
  -- Induction on remaining levels `rem = DEPTH - h`
  suffices ∀ (rem : Nat) (h : Nat), h + rem = DEPTH →
      specMergeAllGo compress h
        ((activeAt active0 h).map fun u => (u, treeNode compress leafFn h u))
        ((List.range (CAP_START - min h CAP_START)).flatMap fun d =>
          (sibsAt active0 (min h CAP_START + d)).map (treeNode compress leafFn (min h CAP_START + d)))
        ((List.range (DEPTH - max h CAP_START)).flatMap fun d =>
          (sibsAt active0 (max h CAP_START + d)).map (treeNode compress leafFn (max h CAP_START + d))) =
      treeNode compress leafFn DEPTH 0 by
    exact this (DEPTH - h) h (by omega)
  intro rem
  induction rem with
  | zero =>
    intro h hh
    have hD : h = DEPTH := by omega
    subst hD
    unfold specMergeAllGo
    simp only [ge_iff_le, le_refl, ↓reduceIte]
    -- At height DEPTH = 24, activeAt active0 24 starts with 0 (in fact equals [0])!
    have hne : activeAt active0 DEPTH ≠ [] := by
      have hall : ∀ t, activeAt active0 t ≠ [] := by
        intro t
        induction t with
        | zero => exact hnonempty
        | succ t iht =>
          rw [activeAt]
          cases hcur : activeAt active0 t with
          | nil => exact (iht hcur).elim
          | cons u rest =>
            cases rest with
            | nil => simp [octopusStep]
            | cons v rest' => unfold octopusStep; split_ifs <;> simp
      exact hall DEPTH
    have hlt0 : ∀ u ∈ activeAt active0 DEPTH, u < 2 ^ (DEPTH - DEPTH) := by
      have hall : ∀ t u, u ∈ activeAt active0 t → u < 2 ^ (DEPTH - t) := by
        intro t
        induction t with
        | zero =>
          intro u hu
          simpa [activeAt, DEPTH, LENGTH, LOG_LENGTH] using hbound u hu
        | succ t iht =>
          intro u hu
          have hstep : ∀ (xs : List Nat), (∀ a ∈ xs, a < 2 ^ (DEPTH - t)) →
              ∀ b ∈ (octopusStep xs).1, b < 2 ^ (DEPTH - (t + 1)) := by
            intro xs hxs
            induction xs using octopusStep.induct with
            | case1 => intro b hb; simp [octopusStep] at hb
            | case2 a =>
              intro b hb
              simp only [octopusStep, List.mem_singleton] at hb; subst b
              have ha := hxs a (by simp)
              by_cases htd : t < DEPTH
              · have hpow : 2 ^ (DEPTH - t) = 2 * 2 ^ (DEPTH - (t + 1)) := by
                  rw [show DEPTH - t = (DEPTH - (t + 1)) + 1 by omega, pow_succ, mul_comm]
                omega
              · have : DEPTH - t = 0 := by omega
                have : DEPTH - (t + 1) = 0 := by omega
                simp_all
            | case3 a c rest hpair ihp =>
              intro b hb
              simp only [octopusStep, hpair, and_self, ↓reduceIte, List.mem_cons] at hb
              rcases hb with rfl | hb'
              · have ha := hxs a (by simp)
                by_cases htd : t < DEPTH
                · have hpow : 2 ^ (DEPTH - t) = 2 * 2 ^ (DEPTH - (t + 1)) := by
                    rw [show DEPTH - t = (DEPTH - (t + 1)) + 1 by omega, pow_succ, mul_comm]
                  omega
                · have : DEPTH - t = 0 := by omega
                  have : DEPTH - (t + 1) = 0 := by omega
                  simp_all
              · exact ihp (fun x hx => hxs x (by simp [hx])) b hb'
            | case4 a c rest hnp ihp =>
              intro b hb
              simp only [octopusStep, hnp, ↓reduceIte, List.mem_cons] at hb
              rcases hb with rfl | hb'
              · have ha := hxs a (by simp)
                by_cases htd : t < DEPTH
                · have hpow : 2 ^ (DEPTH - t) = 2 * 2 ^ (DEPTH - (t + 1)) := by
                    rw [show DEPTH - t = (DEPTH - (t + 1)) + 1 by omega, pow_succ, mul_comm]
                  omega
                · have : DEPTH - t = 0 := by omega
                  have : DEPTH - (t + 1) = 0 := by omega
                  simp_all
              · exact ihp (fun x hx => hxs x (by simp [hx])) b hb'
          exact hstep (activeAt active0 t) (iht) u hu
      exact hall DEPTH
    cases hact : activeAt active0 DEPTH with
    | nil => exact (hne hact).elim
    | cons u rest =>
      have hu0 : u = 0 := by
        have := hlt0 u (by rw [hact]; simp)
        simp at this; exact this
      subst hu0
      simp
  | succ rem ih =>
    intro h hh
    have hltD : h < DEPTH := by omega
    unfold specMergeAllGo
    have hnotge : ¬ h ≥ DEPTH := by omega
    simp only [hnotge, ↓reduceIte]
    by_cases hcap : h < CAP_START
    · simp only [hcap, ↓reduceIte]
      have hmin1 : min h CAP_START = h := Nat.min_eq_left (by omega)
      have hmin2 : min (h + 1) CAP_START = h + 1 := Nat.min_eq_left (by omega)
      have hmax1 : max h CAP_START = CAP_START := Nat.max_eq_right (by omega)
      have hmax2 : max (h + 1) CAP_START = CAP_START := Nat.max_eq_right (by omega)
      have hsplit_ls : ((List.range (CAP_START - min h CAP_START)).flatMap fun d =>
            (sibsAt active0 (min h CAP_START + d)).map (treeNode compress leafFn (min h CAP_START + d))) =
          (octopusStep (activeAt active0 h)).2.map (treeNode compress leafFn h) ++
          ((List.range (CAP_START - min (h + 1) CAP_START)).flatMap fun d =>
            (sibsAt active0 (min (h + 1) CAP_START + d)).map (treeNode compress leafFn (min (h + 1) CAP_START + d))) := by
        rw [hmin1, hmin2, show CAP_START - h = (CAP_START - (h + 1)) + 1 by omega,
          List.range_succ_eq_map, List.flatMap_cons, Nat.add_zero]
        congr 1
        rw [List.flatMap_map]
        apply List.flatMap_congr
        intro d _
        simp only [show h + (d + 1) = h + 1 + d by omega]
      rw [hsplit_ls, specMergeStep_tree]
      change specMergeAllGo compress (h + 1) ((activeAt active0 (h + 1)).map fun u => (u, treeNode compress leafFn (h + 1) u)) _ _ = _
      have hmax_eq : max h CAP_START = max (h + 1) CAP_START := by omega
      rw [hmax_eq]
      exact ih (h + 1) (by omega)
    · simp only [hcap, ↓reduceIte]
      have hmin1 : min h CAP_START = CAP_START := Nat.min_eq_right (by omega)
      have hmin2 : min (h + 1) CAP_START = CAP_START := Nat.min_eq_right (by omega)
      have hmax1 : max h CAP_START = h := Nat.max_eq_left (by omega)
      have hmax2 : max (h + 1) CAP_START = h + 1 := Nat.max_eq_left (by omega)
      have hsplit_cs : ((List.range (DEPTH - max h CAP_START)).flatMap fun d =>
            (sibsAt active0 (max h CAP_START + d)).map (treeNode compress leafFn (max h CAP_START + d))) =
          (octopusStep (activeAt active0 h)).2.map (treeNode compress leafFn h) ++
          ((List.range (DEPTH - max (h + 1) CAP_START)).flatMap fun d =>
            (sibsAt active0 (max (h + 1) CAP_START + d)).map (treeNode compress leafFn (max (h + 1) CAP_START + d))) := by
        rw [hmax1, hmax2, show DEPTH - h = (DEPTH - (h + 1)) + 1 by omega,
          List.range_succ_eq_map, List.flatMap_cons, Nat.add_zero]
        congr 1
        rw [List.flatMap_map]
        apply List.flatMap_congr
        intro d _
        simp only [show h + (d + 1) = h + 1 + d by omega]
      rw [hsplit_cs, specMergeStep_tree]
      change specMergeAllGo compress (h + 1) ((activeAt active0 (h + 1)).map fun u => (u, treeNode compress leafFn (h + 1) u)) _ _ = _
      have hmin_eq : min h CAP_START = min (h + 1) CAP_START := by omega
      rw [hmin_eq]
      exact ih (h + 1) (by omega)

/-- Perfect completeness of the pure reference scheme on ALL messages, salts, and positions! -/
theorem spec_completeness (compress : Compression) (message : Message) (salts : Index → Salt)
    (positions : Positions) :
    specCheckEval compress (specRoot compress message salts) positions
      (message.restrict positions) (specOpen compress message salts positions) = true := by
  unfold specCheckEval specOpen specRoot
  dsimp only
  set sorted := positions.sort (· ≤ ·)
  set sortedA := positions.attach.sort (fun i j => i.1 ≤ j.1)
  have hmapA : sortedA.map Subtype.val = sorted := sorted_attach_map_val positions
  have hact_eq : (sortedA.map fun i => i.1.val) = sorted.map Fin.val := by
    rw [← hmapA, List.map_map]; rfl
  rw [hact_eq]
  set active0 := sorted.map Fin.val
  set tree := treeNode compress (honestLeafFn compress message salts)
  set lowSibs := (collectSiblings tree active0).1
  set capSibs := (collectSiblings tree active0).2
  by_cases hk0 : positions.card = 0
  · have hpos_empty : positions = ∅ := Finset.card_eq_zero.mp hk0
    have hsorted_nil : sorted = [] := by simp [sorted, hpos_empty]
    simp [hk0, hsorted_nil, specEncodeProof]
  · simp only [hk0, ↓reduceIte]
    have hlen_salts : (sorted.map salts).length = positions.card := by
      simp [sorted, Finset.length_sort]
    have hlen_low : lowSibs.length = mLow active0 := collectSiblings_low_length tree active0
    have hlen_cap : capSibs.length = mHigh active0 := collectSiblings_cap_length tree active0
    have hlow_can : ∀ d ∈ lowSibs, IsCanonicalLow d := by
      intro d hd
      simp only [lowSibs, collectSiblings, List.mem_flatMap, List.mem_range, List.mem_map] at hd
      obtain ⟨h, hh, u, _, rfl⟩ := hd
      exact treeNode_isCanonicalLow compress message salts h hh u
    have hcap_can : ∀ d ∈ capSibs, IsCanonicalCap d := by
      intro d hd
      simp only [capSibs, collectSiblings, List.mem_flatMap, List.mem_range, List.mem_map] at hd
      obtain ⟨r, hr, u, _, rfl⟩ := hd
      exact treeNode_isCanonicalCap compress message salts (CAP_START + r) (by omega) (by omega) u
    have hdec : specDecodeProof positions.card (mLow active0) (mHigh active0)
        (specEncodeProof (sorted.map salts) lowSibs capSibs) =
        some (sorted.map salts, lowSibs, capSibs) := by
      rw [← hlen_salts, ← hlen_low, ← hlen_cap]
      exact specDecodeProof_specEncodeProof _ _ _ (fun h => by rw [hlen_salts] at h; exact (hk0 h).elim)
        hlow_can hcap_can
    rw [hdec]
    simp only [beq_iff_eq]
    have hleaves : ((List.range positions.card).map fun j =>
        match sortedA[j]? with
        | some i => (i.1.val, leafDigest compress ((sorted.map salts).getD j 0) i.1 (message.restrict positions i))
        | none => (0, 0)) =
        active0.map fun u => (u, tree 0 u) := by
      have hlenA : sortedA.length = positions.card := by simp [sortedA, Finset.length_sort]
      have hlenS : sorted.length = positions.card := by simp [sorted, Finset.length_sort]
      apply List.ext_getElem (by simp [active0, hlenS])
      intro j hj1 hj2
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
      simp only [active0, List.getElem_map, tree, treeNode, honestLeafFn, Message.restrict,
        hi_eq, hsalt_eq, Fin.isLt, ↓reduceDIte]
    rw [hleaves]
    have hne : active0 ≠ [] := by
      intro hnil
      have : active0.length = 0 := by simp [hnil]
      simp [active0, sorted, Finset.length_sort] at this
      exact hk0 (Finset.card_eq_zero.mpr this)
    have hbd : ∀ u ∈ active0, u < LENGTH := by
      intro u hu
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      exact i.isLt
    have hgo := specMergeAll_go_tree compress (honestLeafFn compress message salts) active0 0
      (Nat.zero_le _) hne hbd
    simpa [specMergeAll, activeAt, collectSiblings, lowSibs, capSibs, tree] using hgo

/-! ### Paid Oracle Replay (`specCheckQ`) and Cache-Covered Binding Reduction -/

/-- Monomorphic paid compression query in `OracleComp World`. -/
def compQ (x : BitVec 512) : OracleComp World Digest :=
  liftM (World.query (.inr (.inl x)))

def harden4Q (y0 : Digest) (tagBase : Nat) : OracleComp World Digest := do
  let y1 ← compQ (hardenInput y0 (BitVec.ofNat 8 tagBase))
  let y2 ← compQ (hardenInput y1 (BitVec.ofNat 8 (tagBase + 1)))
  let y3 ← compQ (hardenInput y2 (BitVec.ofNat 8 (tagBase + 2)))
  let y4 ← compQ (hardenInput y3 (BitVec.ofNat 8 (tagBase + 3)))
  pure (reduce17 y4)

def leafDigestQ (salt : Salt) (idx : Index) (entry : Entry) : OracleComp World Digest := do
  let y0 ← compQ (leafCall0Input salt idx entry)
  let y1 ← compQ (leafCallJInput y0 entry 1)
  let y2 ← compQ (leafCallJInput y1 entry 2)
  let y3 ← compQ (leafCallJInput y2 entry 3)
  let y4 ← compQ (leafCallJInput y3 entry 4)
  let y5 ← compQ (leafCallJInput y4 entry 5)
  let y6 ← compQ (leafCallJInput y5 entry 6)
  let y7 ← compQ (leafCallJInput y6 entry 7)
  harden4Q y7 0x20

def parentDigestQ (parentH : Nat) (L R : Digest) : OracleComp World Digest :=
  if parentH < CAP_START then do
    let y0 ← compQ (packPair31 L R (BitVec.ofNat 8 (0x10 + (parentH - 1))))
    harden4Q y0 (0x20 + 4 * parentH)
  else if parentH < DEPTH then do
    let y ← compQ (packPair31 L R (BitVec.ofNat 8 (0x70 + (parentH - CAP_START))))
    pure (mask248 y)
  else
    compQ (packPair31 L R (BitVec.ofNat 8 (0x70 + (DEPTH - CAP_START))))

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

def specMergeAllQGo (h : Nat) (cur : List (Nat × Digest)) (ls cs : List Digest) :
    OracleComp World Digest :=
  if h ≥ DEPTH then
    match cur with
    | (_, rt) :: _ => pure rt
    | [] => pure 0
  else if h < CAP_START then do
    let (nxt, ls') ← specMergeStepQ (h + 1) cur ls
    specMergeAllQGo (h + 1) nxt ls' cs
  else do
    let (nxt, cs') ← specMergeStepQ (h + 1) cur cs
    specMergeAllQGo (h + 1) nxt ls cs'
termination_by DEPTH - h

def specMergeAllQ (leaves : List (Nat × Digest)) (lowSibs capSibs : List Digest) :
    OracleComp World Digest :=
  specMergeAllQGo 0 leaves lowSibs capSibs

def specCheckQ (root : Commitment) (positions : Positions) (values : Values positions)
    (proof : Proof) : OracleComp World Bool :=
  let k := positions.card
  let sorted := positions.attach.sort (fun i j => i.1 ≤ j.1)
  let active0 := sorted.map fun i => i.1.val
  if k = 0 then
    pure proof.isEmpty
  else
    match specDecodeProof k (mLow active0) (mHigh active0) proof with
    | none => pure false
    | some (salts, lowSibs, capSibs) => do
        let leaves ← (List.range k).mapM fun j =>
          match sorted[j]? with
          | some i => do
              let d ← leafDigestQ (salts.getD j 0) i.1 (values i)
              pure (i.1.val, d)
          | none => pure (0, 0)
        let rt ← specMergeAllQ leaves lowSibs capSibs
        pure (rt == root)

/-! ### Cache-Covered Single-Node Injectivity Under `¬ CacheBad` -/

def Harden4Covered (cache : CompressionCache) (h : Nat) (x0 : BitVec 512) (y0 d : Digest) : Prop :=
  h < CAP_START ∧
  isStage0Tag h x0 ∧
  cacheGet cache x0 = some y0 ∧
  ∃ y1 y2 y3 y4 : Digest,
    cacheGet cache (hardenInput y0 (BitVec.ofNat 8 (0x20 + 4 * h))) = some y1 ∧
    cacheGet cache (hardenInput y1 (BitVec.ofNat 8 (0x20 + 4 * h + 1))) = some y2 ∧
    cacheGet cache (hardenInput y2 (BitVec.ofNat 8 (0x20 + 4 * h + 2))) = some y3 ∧
    cacheGet cache (hardenInput y3 (BitVec.ofNat 8 (0x20 + 4 * h + 3))) = some y4 ∧
    d = reduce17 y4

def LeafCovered (cache : CompressionCache) (salt : Salt) (idx : Index) (entry : Entry) (d : Digest) : Prop :=
  ∃ y0 y1 y2 y3 y4 y5 y6 y7 : Digest,
    cacheGet cache (leafCall0Input salt idx entry) = some y0 ∧
    cacheGet cache (leafCallJInput y0 entry 1) = some y1 ∧
    cacheGet cache (leafCallJInput y1 entry 2) = some y2 ∧
    cacheGet cache (leafCallJInput y2 entry 3) = some y3 ∧
    cacheGet cache (leafCallJInput y3 entry 4) = some y4 ∧
    cacheGet cache (leafCallJInput y4 entry 5) = some y5 ∧
    cacheGet cache (leafCallJInput y5 entry 6) = some y6 ∧
    cacheGet cache (leafCallJInput y6 entry 7) = some y7 ∧
    Harden4Covered cache 0 (leafCallJInput y6 entry 7) y7 d

def ParentCovered (cache : CompressionCache) (parentH : Nat) (L R d : Digest) : Prop :=
  if parentH < CAP_START then
    ∃ y0 : Digest,
      Harden4Covered cache parentH (packPair31 L R (BitVec.ofNat 8 (0x10 + (parentH - 1)))) y0 d
  else if parentH < DEPTH then
    ∃ y : Digest,
      cacheGet cache (packPair31 L R (BitVec.ofNat 8 (0x70 + (parentH - CAP_START)))) = some y ∧
      d = mask248 y
  else
    cacheGet cache (packPair31 L R (BitVec.ofNat 8 (0x70 + (DEPTH - CAP_START)))) = some d

private theorem cache_inj_of_not_bad {cache : CompressionCache} (hgood : ¬ CacheBad cache)
    {x₁ x₂ : BitVec 512} {y : Digest}
    (h1 : cacheGet cache x₁ = some y) (h2 : cacheGet cache x₂ = some y) :
    x₁ = x₂ := by
  by_contra hne
  exact hgood (Or.inl ⟨x₁, x₂, y, y, hne, h1, h2, HEq.rfl⟩)

theorem harden4Covered_inj {cache : CompressionCache} (hgood : ¬ CacheBad cache)
    {h : Nat} {x0a x0b : BitVec 512} {y0a y0b d : Digest}
    (ha : Harden4Covered cache h x0a y0a d) (hb : Harden4Covered cache h x0b y0b d) :
    x0a = x0b := by
  obtain ⟨hh, hst_a, hc0a, y1a, y2a, y3a, y4a, hc1a, hc2a, hc3a, hc4a, hda⟩ := ha
  obtain ⟨_, hst_b, hc0b, y1b, y2b, y3b, y4b, hc1b, hc2b, hc3b, hc4b, hdb⟩ := hb
  have hkey : reduce17Key y4a = reduce17Key y4b := (reduce17_eq_iff y4a y4b).mp (hda.symm.trans hdb)
  have hva : IsValidStage4 cache (hardenInput y3a (BitVec.ofNat 8 (0x20 + 4 * h + 3))) :=
    ⟨by simp [hc4a], ⟨h, hh, x0a, y0a, y1a, y2a, y3a, hst_a, hc0a, hc1a, hc2a, hc3a, rfl⟩⟩
  have hvb : IsValidStage4 cache (hardenInput y3b (BitVec.ofNat 8 (0x20 + 4 * h + 3))) :=
    ⟨by simp [hc4b], ⟨h, hh, x0b, y0b, y1b, y2b, y3b, hst_b, hc0b, hc1b, hc2b, hc3b, rfl⟩⟩
  have hx4 : hardenInput y3a (BitVec.ofNat 8 (0x20 + 4 * h + 3)) =
      hardenInput y3b (BitVec.ofNat 8 (0x20 + 4 * h + 3)) := by
    by_contra hne
    exact hgood (Or.inr (Or.inr ⟨_, _, y4a, y4b, hva, hvb, hne, hc4a, hc4b, hkey⟩))
  have hy3 : y3a = y3b := (hardenInput_inj hx4).1
  have hx3 := cache_inj_of_not_bad hgood hc3a (hy3 ▸ hc3b)
  have hy2 : y2a = y2b := (hardenInput_inj hx3).1
  have hx2 := cache_inj_of_not_bad hgood hc2a (hy2 ▸ hc2b)
  have hy1 : y1a = y1b := (hardenInput_inj hx2).1
  have hx1 := cache_inj_of_not_bad hgood hc1a (hy1 ▸ hc1b)
  have hy0 : y0a = y0b := (hardenInput_inj hx1).1
  exact cache_inj_of_not_bad hgood hc0a (hy0 ▸ hc0b)

theorem parentCovered_inj {cache : CompressionCache} (hgood : ¬ CacheBad cache)
    {parentH : Nat} (_hge1 : 1 ≤ parentH) (_hleD : parentH ≤ DEPTH)
    {L₀ R₀ L₁ R₁ d : Digest}
    (hL0 : L₀.extractLsb' 248 8 = 0#8) (hR0 : R₀.extractLsb' 248 8 = 0#8)
    (hL1 : L₁.extractLsb' 248 8 = 0#8) (hR1 : R₁.extractLsb' 248 8 = 0#8)
    (h0 : ParentCovered cache parentH L₀ R₀ d)
    (h1 : ParentCovered cache parentH L₁ R₁ d) :
    L₀ = L₁ ∧ R₀ = R₁ := by
  unfold ParentCovered at h0 h1
  split_ifs at h0 h1 with hlow hcap
  · obtain ⟨y0a, ha⟩ := h0
    obtain ⟨y0b, hb⟩ := h1
    have hpack := harden4Covered_inj hgood ha hb
    exact ⟨(packPair31_inj hL0 hR0 hL1 hR1 hpack).1, (packPair31_inj hL0 hR0 hL1 hR1 hpack).2.1⟩
  · obtain ⟨ya, hca, hda⟩ := h0
    obtain ⟨yb, hcb, hdb⟩ := h1
    have hlow248 : low248 ya = low248 yb := (mask248_eq_iff ya yb).mp (hda.symm.trans hdb)
    have hisCap : ∀ (L R : Digest), isCapQuery (packPair31 L R (BitVec.ofNat 8 (0x70 + (parentH - CAP_START)))) := by
      intro L R
      unfold isCapQuery
      have h17 : 17 ≤ parentH := by unfold CAP_START at hlow; omega
      have h24 : parentH < 24 := by unfold DEPTH LOG_LENGTH at hcap; omega
      have hlt256 : 0x70 + (parentH - CAP_START) < 256 := by unfold CAP_START; omega
      rw [tagByte_packPair31, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
      have hcs : CAP_START = 17 := rfl
      rw [hcs]
      omega
    have hpack : packPair31 L₀ R₀ (BitVec.ofNat 8 (0x70 + (parentH - CAP_START))) =
        packPair31 L₁ R₁ (BitVec.ofNat 8 (0x70 + (parentH - CAP_START))) := by
      by_contra hne
      exact hgood (Or.inr (Or.inl ⟨_, _, ya, yb, hisCap L₀ R₀, hisCap L₁ R₁, hne, hca, hcb, hlow248⟩))
    exact ⟨(packPair31_inj hL0 hR0 hL1 hR1 hpack).1, (packPair31_inj hL0 hR0 hL1 hR1 hpack).2.1⟩
  · have hpack := cache_inj_of_not_bad hgood h0 h1
    exact ⟨(packPair31_inj hL0 hR0 hL1 hR1 hpack).1, (packPair31_inj hL0 hR0 hL1 hR1 hpack).2.1⟩

theorem leafCovered_inj {cache : CompressionCache} (hgood : ¬ CacheBad cache)
    {s₀ s₁ : Salt} {idx : Index} {entry₀ entry₁ : Entry} {dig : Digest}
    (h0 : LeafCovered cache s₀ idx entry₀ dig)
    (h1 : LeafCovered cache s₁ idx entry₁ dig) :
    entry₀ = entry₁ := by
  obtain ⟨y0a, y1a, y2a, y3a, y4a, y5a, y6a, y7a, c0a, c1a, c2a, c3a, c4a, c5a, c6a, c7a, hh4a⟩ := h0
  obtain ⟨y0b, y1b, y2b, y3b, y4b, y5b, y6b, y7b, c0b, c1b, c2b, c3b, c4b, c5b, c6b, c7b, hh4b⟩ := h1
  have hcall7 : leafCallJInput y6a entry₀ 7 = leafCallJInput y6b entry₁ 7 :=
    harden4Covered_inj hgood hh4a hh4b
  have hy6 : y6a = y6b := by
    have := congrArg low256Input hcall7
    simpa only [low256Input_leafCallJInput] using this
  have hcall6 : leafCallJInput y5a entry₀ 6 = leafCallJInput y5b entry₁ 6 :=
    cache_inj_of_not_bad hgood c6a (hy6 ▸ c6b)
  have hy5 : y5a = y5b := by
    have := congrArg low256Input hcall6
    simpa only [low256Input_leafCallJInput] using this
  have hcall5 : leafCallJInput y4a entry₀ 5 = leafCallJInput y4b entry₁ 5 :=
    cache_inj_of_not_bad hgood c5a (hy5 ▸ c5b)
  have hy4 : y4a = y4b := by
    have := congrArg low256Input hcall5
    simpa only [low256Input_leafCallJInput] using this
  have hcall4 : leafCallJInput y3a entry₀ 4 = leafCallJInput y3b entry₁ 4 :=
    cache_inj_of_not_bad hgood c4a (hy4 ▸ c4b)
  have hy3 : y3a = y3b := by
    have := congrArg low256Input hcall4
    simpa only [low256Input_leafCallJInput] using this
  have hcall3 : leafCallJInput y2a entry₀ 3 = leafCallJInput y2b entry₁ 3 :=
    cache_inj_of_not_bad hgood c3a (hy3 ▸ c3b)
  have hy2 : y2a = y2b := by
    have := congrArg low256Input hcall3
    simpa only [low256Input_leafCallJInput] using this
  have hcall2 : leafCallJInput y1a entry₀ 2 = leafCallJInput y1b entry₁ 2 :=
    cache_inj_of_not_bad hgood c2a (hy2 ▸ c2b)
  have hy1 : y1a = y1b := by
    have := congrArg low256Input hcall2
    simpa only [low256Input_leafCallJInput] using this
  have hcall1 : leafCallJInput y0a entry₀ 1 = leafCallJInput y0b entry₁ 1 :=
    cache_inj_of_not_bad hgood c1a (hy1 ▸ c1b)
  have hy0 : y0a = y0b := by
    have := congrArg low256Input hcall1
    simpa only [low256Input_leafCallJInput] using this
  have hcall0 : leafCall0Input s₀ idx entry₀ = leafCall0Input s₁ idx entry₁ :=
    cache_inj_of_not_bad hgood c0a (hy0 ▸ c0b)
  let ya : Fin 7 → Digest := fun j => match j.val with
    | 0 => y0a | 1 => y1a | 2 => y2a | 3 => y3a | 4 => y4a | 5 => y5a | _ => y6a
  let yb : Fin 7 → Digest := fun j => match j.val with
    | 0 => y0b | 1 => y1b | 2 => y2b | 3 => y3b | 4 => y4b | 5 => y5b | _ => y6b
  exact leaf_inputs_determine_entry (y₁ := ya) (y₂ := yb) hcall0 fun j => by
    fin_cases j
    · exact hcall1
    · exact hcall2
    · exact hcall3
    · exact hcall4
    · exact hcall5
    · exact hcall6
    · exact hcall7

/-! ### Verified Merkle Path & Two-Opening Contradiction (`hasVerifiedPath_unique`) -/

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
      obtain ⟨a, _, htail⟩ := hmem
      exact ih a c₁ htail
    · rcases pub with input | (input | input)
      · rw [compression_run_compress] at hmem
        cases hcached : c₁ input with
        | some ans =>
          rw [hcached] at hmem
          exact ih ans c₁ hmem
        | none =>
          rw [hcached, mem_support_bind_iff] at hmem
          obtain ⟨ans, _, htail⟩ := hmem
          have hstep : CacheExtends c₁ (c₁.cacheQuery input ans) := by
            intro x y hxy
            have hne : x ≠ input := by
              intro hEq; subst hEq
              change c₁ x = some y at hxy
              rw [hcached] at hxy; cases hxy
            change (c₁.cacheQuery input ans) x = some y
            rw [QueryCache.cacheQuery_of_ne c₁ ans hne]
            exact hxy
          exact cacheExtends_trans hstep (ih ans (c₁.cacheQuery input ans) htail)
      · rw [compression_run_permute] at hmem
        exact ih _ c₁ hmem
      · rw [compression_run_inverse] at hmem
        exact ih _ c₁ hmem

theorem harden4Covered_mono {c₁ c₂ : CompressionCache} (hext : CacheExtends c₁ c₂)
    {h : Nat} {x0 : BitVec 512} {y0 d : Digest} (hc : Harden4Covered c₁ h x0 y0 d) :
    Harden4Covered c₂ h x0 y0 d := by
  obtain ⟨hh, hst, hc0, y1, y2, y3, y4, hc1, hc2, hc3, hc4, hd⟩ := hc
  exact ⟨hh, hst, hext _ _ hc0, y1, y2, y3, y4, hext _ _ hc1, hext _ _ hc2, hext _ _ hc3, hext _ _ hc4, hd⟩

theorem leafCovered_mono {c₁ c₂ : CompressionCache} (hext : CacheExtends c₁ c₂)
    {s : Salt} {idx : Index} {entry : Entry} {d : Digest} (hc : LeafCovered c₁ s idx entry d) :
    LeafCovered c₂ s idx entry d := by
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, c0, c1, c2, c3, c4, c5, c6, c7, hh4⟩ := hc
  exact ⟨y0, y1, y2, y3, y4, y5, y6, y7, hext _ _ c0, hext _ _ c1, hext _ _ c2, hext _ _ c3,
    hext _ _ c4, hext _ _ c5, hext _ _ c6, hext _ _ c7, harden4Covered_mono hext hh4⟩

theorem parentCovered_mono {c₁ c₂ : CompressionCache} (hext : CacheExtends c₁ c₂)
    {parentH : Nat} {L R d : Digest} (hc : ParentCovered c₁ parentH L R d) :
    ParentCovered c₂ parentH L R d := by
  unfold ParentCovered at hc ⊢
  split_ifs at hc ⊢
  · obtain ⟨y0, hh4⟩ := hc; exact ⟨y0, harden4Covered_mono hext hh4⟩
  · obtain ⟨y, hcy, hd⟩ := hc; exact ⟨y, hext _ _ hcy, hd⟩
  · exact hext _ _ hc

/-- A complete cache-backed authentication path from leaf `(i, entry)` up to `root`. -/
def HasVerifiedPath (cache : CompressionCache) (root : Commitment) (i : Index) (entry : Entry) : Prop :=
  ∃ (s : Salt) (node sib : Nat → Digest),
    LeafCovered cache s i entry (node 0) ∧
    node DEPTH = root ∧
    (∀ h < DEPTH, (node h).extractLsb' 248 8 = 0#8 ∧ (sib h).extractLsb' 248 8 = 0#8 ∧
      ParentCovered cache (h + 1)
        (if (i.val / 2 ^ h) % 2 = 0 then node h else sib h)
        (if (i.val / 2 ^ h) % 2 = 0 then sib h else node h)
        (node (h + 1)))

theorem hasVerifiedPath_mono {c₁ c₂ : CompressionCache} (hext : CacheExtends c₁ c₂)
    {root : Commitment} {i : Index} {entry : Entry} (hp : HasVerifiedPath c₁ root i entry) :
    HasVerifiedPath c₂ root i entry := by
  obtain ⟨s, node, sib, hleaf, hrt, hsteps⟩ := hp
  exact ⟨s, node, sib, leafCovered_mono hext hleaf, hrt, fun h hh =>
    let ⟨h1, h2, h3⟩ := hsteps h hh
    ⟨h1, h2, parentCovered_mono hext h3⟩⟩

/-- Under `¬ CacheBad cache`, two cache-backed paths to the same `root` at the same index `i`
must authenticate the EXACT same leaf entry `entry₀ = entry₁`! -/
theorem hasVerifiedPath_unique {cache : CompressionCache} (hgood : ¬ CacheBad cache)
    {root : Commitment} {i : Index} {entry₀ entry₁ : Entry}
    (hp0 : HasVerifiedPath cache root i entry₀)
    (hp1 : HasVerifiedPath cache root i entry₁) :
    entry₀ = entry₁ := by
  obtain ⟨s0, node0, sib0, hleaf0, hrt0, hsteps0⟩ := hp0
  obtain ⟨s1, node1, sib1, hleaf1, hrt1, hsteps1⟩ := hp1
  have hwalk : ∀ rem h, h + rem = DEPTH → node0 h = node1 h := by
    intro rem
    induction rem with
    | zero =>
      intro h hh
      have hD : h = DEPTH := by omega
      subst hD; exact hrt0.trans hrt1.symm
    | succ rem ih =>
      intro h hh
      have hlt : h < DEPTH := by omega
      have hpar := ih (h + 1) (by omega)
      obtain ⟨hn0, hs0, hp0'⟩ := hsteps0 h hlt
      obtain ⟨hn1, hs1, hp1'⟩ := hsteps1 h hlt
      rw [hpar] at hp0'
      by_cases hev : (i.val / 2 ^ h) % 2 = 0
      · simp only [hev, ↓reduceIte] at hp0' hp1'
        exact (parentCovered_inj hgood (by omega) (by omega) hn0 hs0 hn1 hs1 hp0' hp1').1
      · simp only [hev, ↓reduceIte] at hp0' hp1'
        exact (parentCovered_inj hgood (by omega) (by omega) hs0 hn0 hs1 hn1 hp0' hp1').2
  have h0 : node0 0 = node1 0 := hwalk DEPTH 0 (by omega)
  rw [h0] at hleaf0
  exact leafCovered_inj hgood hleaf0 hleaf1

/-! ### Paid Query Bounds for `specCheckQ` (`≤ 100 * k ≤ 2^31`) -/

theorem compQ_query_bound (x : BitVec 512) : PublicQueryBound (compQ x) 1 := by
  change Oracle.callCost (.inr (.inl x)) ≤ 1 ∧ ∀ _, True
  exact ⟨le_refl 1, fun _ => trivial⟩

theorem harden4Q_query_bound (y0 : Digest) (tagBase : Nat) :
    PublicQueryBound (harden4Q y0 tagBase) 4 := by
  unfold harden4Q
  refine (public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
      (show PublicQueryBound (pure _) 0 from trivial)).mono (by omega)

theorem leafDigestQ_query_bound (salt : Salt) (idx : Index) (entry : Entry) :
    PublicQueryBound (leafDigestQ salt idx entry) 12 := by
  unfold leafDigestQ
  refine (public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
    public_query_bound_bind (compQ_query_bound _) fun _ =>
      harden4Q_query_bound _ _).mono (by omega)

theorem parentDigestQ_query_bound (parentH : Nat) (L R : Digest) :
    PublicQueryBound (parentDigestQ parentH L R) (if parentH < CAP_START then 5 else 1) := by
  unfold parentDigestQ
  split_ifs with h1 h2
  · exact (public_query_bound_bind (compQ_query_bound _) fun _ => harden4Q_query_bound _ _).mono (by omega)
  · exact (public_query_bound_bind (compQ_query_bound _) fun _ =>
      (show PublicQueryBound (pure _) 0 from trivial)).mono (by omega)
  · exact compQ_query_bound _

theorem specMergeStepQ_query_bound (parentH : Nat) (cur : List (Nat × Digest)) (sibs : List Digest) :
    PublicQueryBound (specMergeStepQ parentH cur sibs)
      (cur.length * (if parentH < CAP_START then 5 else 1)) := by
  set c := if parentH < CAP_START then 5 else 1
  induction cur, sibs using specMergeStepQ.induct with
  | case1 sibs =>
    simp [specMergeStepQ]; trivial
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
    rw [Nat.add_zero, show (rest.length + 1 + 1) * c = rest.length * c + c + c by ring]
    omega
  | case5 u vu v vv rest hnp s srest ih =>
    simp only [specMergeStepQ, hnp, ↓reduceIte, List.length_cons]
    refine (public_query_bound_bind (parentDigestQ_query_bound parentH _ _) fun _ =>
      public_query_bound_bind ih fun _ => (show PublicQueryBound (pure _) 0 from trivial)).mono ?_
    change c + ((rest.length + 1) * c + 0) ≤ (rest.length + 1 + 1) * c
    rw [Nat.add_zero, show (rest.length + 1 + 1) * c = (rest.length + 1) * c + c by ring]
    omega
  | case6 u vu v vv rest hnp ih =>
    simp only [specMergeStepQ, hnp, ↓reduceIte, List.length_cons]
    refine (public_query_bound_bind (parentDigestQ_query_bound parentH _ _) fun _ =>
      public_query_bound_bind ih fun _ => (show PublicQueryBound (pure _) 0 from trivial)).mono ?_
    change c + ((rest.length + 1) * c + 0) ≤ (rest.length + 1 + 1) * c
    rw [Nat.add_zero, show (rest.length + 1 + 1) * c = (rest.length + 1) * c + c by ring]
    omega

private theorem specMergeStepQ_support_len (parentH : Nat) (cur : List (Nat × Digest))
    (sibs : List Digest) (res : List (Nat × Digest) × List Digest)
    (hmem : res ∈ support (specMergeStepQ parentH cur sibs)) :
    res.1.length ≤ cur.length := by
  induction cur, sibs using specMergeStepQ.induct generalizing res with
  | case1 sibs =>
    simp only [specMergeStepQ, support_pure, Set.mem_singleton_iff] at hmem
    subst res; simp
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
    have := ih (nxt, rem) hsub
    simp at this ⊢; omega
  | case5 u vu v vv rest hnp s srest ih =>
    simp only [specMergeStepQ, hnp, ↓reduceIte, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, _, ⟨nxt, rem⟩, hsub, rfl⟩ := hmem
    have := ih (nxt, rem) hsub
    simp at this ⊢; omega
  | case6 u vu v vv rest hnp ih =>
    simp only [specMergeStepQ, hnp, ↓reduceIte, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, _, ⟨nxt, rem⟩, hsub, rfl⟩ := hmem
    have := ih (nxt, rem) hsub
    simp at this ⊢; omega

/-- Helper: query bound on `List.mapM` when each item costs at most `cost`. -/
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

/-- Length of `List.mapM` output is always equal to the input list length. -/
private theorem mapM_support_len {α β : Type} (l : List α) (f : α → OracleComp World β)
    (res : List β) (hmem : res ∈ support (l.mapM f)) :
    res.length = l.length := by
  induction l generalizing res with
  | nil =>
    simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at hmem
    subst res; rfl
  | cons a rest ih =>
    rw [List.mapM_cons] at hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨b, _, bs, hbs, rfl⟩ := hmem
    simp [ih bs hbs]

theorem specCheckQ_query_bound (root : Commitment) (positions : Positions)
    (values : Values positions) (proof : Proof) :
    PublicQueryBound (specCheckQ root positions values proof) (100 * positions.card) := by
  unfold specCheckQ
  set k := positions.card
  set sorted := positions.attach.sort (fun i j => i.1 ≤ j.1)
  set active0 := sorted.map fun i => i.1.val
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte]; trivial
  · simp only [hk0, ↓reduceIte]
    cases hdec : specDecodeProof k (mLow active0) (mHigh active0) proof with
    | none => trivial
    | some decoded =>
      rcases decoded with ⟨salts, lowSibs, capSibs⟩
      have hleaves_qb : PublicQueryBound
          ((List.range k).mapM fun j =>
            match sorted[j]? with
            | some i => do let d ← leafDigestQ (salts.getD j 0) i.1 (values i); pure (i.1.val, d)
            | none => pure (0, 0)) (k * 12) := by
        simpa only [List.length_range] using mapM_query_bound (List.range k) _ 12 fun j _ => by
          cases sorted[j]? with
          | none => exact (show PublicQueryBound (pure ((0 : Nat), (0 : Digest))) 0 from trivial).mono (Nat.zero_le 12)
          | some i => exact (public_query_bound_bind (leafDigestQ_query_bound _ _ _) fun _ =>
              (show PublicQueryBound (pure _) 0 from trivial)).mono (by omega)
      have hmerge_qb : ∀ (rem h : Nat) (cur : List (Nat × Digest)) (ls cs : List Digest),
          h + rem = DEPTH → cur.length ≤ k →
          PublicQueryBound (specMergeAllQGo h cur ls cs)
            (k * (5 * (CAP_START - 1 - min h (CAP_START - 1)) + (DEPTH - max h (CAP_START - 1)))) := by
        intro rem
        induction rem with
        | zero =>
          intro h cur ls cs hh _
          have hD : h = DEPTH := by omega
          subst hD
          unfold specMergeAllQGo
          simp only [ge_iff_le, le_refl, ↓reduceIte]
          cases cur <;> exact (show PublicQueryBound (pure _) 0 from trivial).mono (Nat.zero_le _)
        | succ rem ih =>
          intro h cur ls cs hh hlen
          unfold specMergeAllQGo
          have hnotge : ¬ h ≥ DEPTH := by omega
          simp only [hnotge, ↓reduceIte]
          have hstep_cost : ∀ (sibs : List Digest),
              PublicQueryBound (specMergeStepQ (h + 1) cur sibs)
                (k * (if h + 1 < CAP_START then 5 else 1)) := fun sibs =>
            (specMergeStepQ_query_bound (h + 1) cur sibs).mono
              (Nat.mul_le_mul_right _ hlen)
          have harith : k * (if h + 1 < CAP_START then 5 else 1) +
              k * (5 * (CAP_START - 1 - min (h + 1) (CAP_START - 1)) +
                (DEPTH - max (h + 1) (CAP_START - 1))) ≤
              k * (5 * (CAP_START - 1 - min h (CAP_START - 1)) + (DEPTH - max h (CAP_START - 1))) := by
            rw [← Nat.mul_add]
            apply Nat.mul_le_mul_left
            unfold CAP_START DEPTH at *
            split_ifs <;> omega
          by_cases hcap : h < CAP_START
          · simp only [hcap, ↓reduceIte]
            refine (public_query_bound_bind_of_support (hstep_cost ls) fun res hmem => ?_).mono harith
            exact ih (h + 1) res.1 res.2 cs (by omega) ((specMergeStepQ_support_len _ _ _ _ hmem).trans hlen)
          · simp only [hcap, ↓reduceIte]
            refine (public_query_bound_bind_of_support (hstep_cost cs) fun res hmem => ?_).mono harith
            exact ih (h + 1) res.1 ls res.2 (by omega) ((specMergeStepQ_support_len _ _ _ _ hmem).trans hlen)
      have hbind : PublicQueryBound
          ((List.range k).mapM (fun j =>
              match sorted[j]? with
              | some i => do let d ← leafDigestQ (salts.getD j 0) i.1 (values i); pure (i.1.val, d)
              | none => pure (0, 0)) >>= fun leaves =>
            do let rt ← specMergeAllQ leaves lowSibs capSibs; pure (rt == root))
          (k * 12 + (k * (5 * (CAP_START - 1 - min 0 (CAP_START - 1)) +
            (DEPTH - max 0 (CAP_START - 1))) + 0)) :=
        public_query_bound_bind_of_support hleaves_qb fun leaves hmem => by
          have hlen : leaves.length ≤ k := by
            have := mapM_support_len (List.range k) _ leaves hmem
            simp only [List.length_range] at this
            omega
          exact public_query_bound_bind
            (hmerge_qb DEPTH 0 leaves lowSibs capSibs (by omega) hlen)
            fun _ => (show PublicQueryBound (pure _) 0 from trivial)
      refine hbind.mono ?_
      have hcoef : 5 * (CAP_START - 1 - min 0 (CAP_START - 1)) + (DEPTH - max 0 (CAP_START - 1)) = 88 := by
        decide
      rw [hcoef]
      omega

/-! ### Fixed-Oracle Equivalence (`specCheckQ` Refines `specCheckEval`) -/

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
  simp only [bind_pure, fixed_oracle_run_pure] at h
  exact h

theorem fixed_compQ_bind (oracle : Oracle) (x : BitVec 512) {β : Type}
    (next : Digest → OracleComp World β) :
    fixedOracleRun oracle (compQ x >>= next) =
      fixedOracleRun oracle (next (oracle.compression x)) := by
  rw [fixed_oracle_run_bind', fixed_compQ]
  exact pure_bind _ _

private theorem prob_pure_bind {α β : Type} (x : α) (f : α → ProbComp β) :
    (pure x >>= f) = f x := pure_bind x f

theorem fixed_harden4Q (oracle : Oracle) (y0 : Digest) (tagBase : Nat) :
    fixedOracleRun oracle (harden4Q y0 tagBase) = pure (harden4 oracle.compression y0 tagBase) := by
  unfold harden4Q harden4 harden4Raw
  simp only [fixed_compQ_bind, fixed_oracle_run_pure]

theorem fixed_leafDigestQ (oracle : Oracle) (salt : Salt) (idx : Index) (entry : Entry) :
    fixedOracleRun oracle (leafDigestQ salt idx entry) =
      pure (leafDigest oracle.compression salt idx entry) := by
  unfold leafDigestQ leafDigest leafAbsorb
  simp only [fixed_compQ_bind]
  exact fixed_harden4Q oracle _ _

theorem fixed_parentDigestQ (oracle : Oracle) (parentH : Nat) (L R : Digest) :
    fixedOracleRun oracle (parentDigestQ parentH L R) =
      pure (parentDigest oracle.compression parentH L R) := by
  unfold parentDigestQ parentDigest
  by_cases h1 : parentH < CAP_START
  · simp only [h1, ↓reduceIte, fixed_compQ_bind]
    exact fixed_harden4Q oracle _ _
  · simp only [h1, ↓reduceIte]
    by_cases h2 : parentH < DEPTH
    · simp only [h2, ↓reduceIte, fixed_compQ_bind, fixed_oracle_run_pure]
    · simp only [h2, ↓reduceIte]
      exact fixed_compQ oracle _

private theorem fixed_specMergeStepQ (oracle : Oracle) (parentH : Nat)
    (cur : List (Nat × Digest)) (sibs : List Digest) :
    fixedOracleRun oracle (specMergeStepQ parentH cur sibs) =
      pure (specMergeStep oracle.compression parentH cur sibs) := by
  induction cur, sibs using specMergeStepQ.induct with
  | case1 sibs =>
    simp [specMergeStepQ, specMergeStep, fixed_oracle_run_pure]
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

private theorem fixed_specMergeAllQ_go (oracle : Oracle) (rem h : Nat)
    (cur : List (Nat × Digest)) (ls cs : List Digest) (hh : h + rem = DEPTH) :
    fixedOracleRun oracle (specMergeAllQGo h cur ls cs) =
      pure (specMergeAllGo oracle.compression h cur ls cs) := by
  induction rem generalizing h cur ls cs with
  | zero =>
    have hD : h = DEPTH := by omega
    subst hD
    unfold specMergeAllQGo specMergeAllGo
    simp only [ge_iff_le, le_refl, ↓reduceIte]
    cases cur <;> exact fixed_oracle_run_pure oracle _
  | succ rem ih =>
    unfold specMergeAllQGo specMergeAllGo
    have hnotge : ¬ h ≥ DEPTH := by omega
    simp only [hnotge, ↓reduceIte]
    by_cases hcap : h < CAP_START
    · simp only [hcap, ↓reduceIte, fixed_oracle_run_bind', fixed_specMergeStepQ, prob_pure_bind]
      exact ih (h + 1) _ _ cs (by omega)
    · simp only [hcap, ↓reduceIte, fixed_oracle_run_bind', fixed_specMergeStepQ, prob_pure_bind]
      exact ih (h + 1) _ ls _ (by omega)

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

theorem specCheckQ_fixed_eq (oracle : Oracle) (root : Commitment) (positions : Positions)
    (values : Values positions) (proof : Proof) :
    fixedOracleRun oracle (specCheckQ root positions values proof) =
      pure (specCheckEval oracle.compression root positions values proof) := by
  unfold specCheckQ specCheckEval
  dsimp only
  set k := positions.card
  set sorted := positions.attach.sort (fun i j => i.1 ≤ j.1)
  set active0 := sorted.map fun i => i.1.val
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, fixed_oracle_run_pure]
  · simp only [hk0, ↓reduceIte]
    cases hdec : specDecodeProof k (mLow active0) (mHigh active0) proof with
    | none => exact fixed_oracle_run_pure oracle false
    | some decoded =>
      rcases decoded with ⟨salts, lowSibs, capSibs⟩
      dsimp only
      simp only [fixed_oracle_run_bind']
      rw [fixed_mapM oracle (List.range k) _
        (fun j => match sorted[j]? with
          | some i => (i.1.val, leafDigest oracle.compression (salts.getD j 0) i.1 (values i))
          | none => (0, 0))
        (fun j _ => by
          cases sorted[j]? with
          | none => exact fixed_oracle_run_pure oracle _
          | some i => simp only [fixed_oracle_run_bind', fixed_leafDigestQ, prob_pure_bind, fixed_oracle_run_pure]),
        prob_pure_bind]
      change (fixedOracleRun oracle (specMergeAllQGo 0 _ lowSibs capSibs) >>= fun rt =>
          fixedOracleRun oracle (pure (rt == root))) = _
      rw [fixed_specMergeAllQ_go oracle DEPTH 0 _ lowSibs capSibs (by omega), prob_pure_bind,
        fixed_oracle_run_pure]
      rfl

/-! ### Clean-248 Invariant on Decoded Proof Siblings -/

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
    simp only [unpack3Loop] at h
    split_ifs at h
    cases h; simp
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
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst out; simp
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

theorem specDecodeProof_clean248 {k ml mh : Nat} {proof : Proof}
    {salts : List Salt} {lowSibs capSibs : List Digest}
    (hdec : specDecodeProof k ml mh proof = some (salts, lowSibs, capSibs)) :
    (∀ d ∈ lowSibs, d.extractLsb' 248 8 = 0#8) ∧
    (∀ d ∈ capSibs, d.extractLsb' 248 8 = 0#8) := by
  unfold specDecodeProof at hdec
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte] at hdec
    split_ifs at hdec
    cases hdec; simp
  · simp only [hk0, ↓reduceIte] at hdec
    by_cases hlen : proof.length ≠ expectedProofLen k ml mh
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlen)] at hdec; cases hdec
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlen)] at hdec
      try dsimp only at hdec
      cases hunp5 : unpack5 _ k with
      | none => rw [hunp5] at hdec; cases hdec
      | some salt5 =>
        rw [hunp5] at hdec
        dsimp only at hdec
        cases hunp3 : unpack3 _ (ml + ml / 15) with
        | none => rw [hunp3] at hdec; cases hdec
        | some bits3 =>
          rw [hunp3] at hdec
          dsimp only at hdec
          cases hch : (List.range (ml / 15)).mapM (m := Option) _ with
          | none => rw [hch] at hdec; cases hdec
          | some dss =>
            rw [hch] at hdec
            dsimp only at hdec
            cases htl : List.mapM (m := Option) decodeTailDigit _ with
            | none => rw [htl] at hdec; cases hdec
            | some tl =>
              rw [htl] at hdec
              dsimp only at hdec
              injection hdec with htuple
              injection htuple with hsalts hrest_eq
              injection hrest_eq with hlow_eq hcap_eq
              subst hlow_eq; subst hcap_eq
              have hbits3_lt : ∀ v ∈ bits3, v < 8 := unpack3Loop_vals_lt _ _ _ _ bits3 hunp3
              have htops_lt : ∀ d ∈ dss.flatten ++ tl, d < 67 := by
                intro d hd
                rcases List.mem_append.mp hd with hd1 | hd2
                · obtain ⟨ds, hds, hmem⟩ := List.mem_flatten.mp hd1
                  obtain ⟨ch, _, hdecCh⟩ := mapM_option_mem _ _ dss hch ds hds
                  exact (decodeBase67_digits_lt hdecCh).2 d hmem
                · obtain ⟨b, _, hb⟩ := mapM_option_mem _ _ tl htl d hd2
                  unfold decodeTailDigit at hb
                  split_ifs at hb with hlt
                  cases hb
                  exact hlt
              constructor
              · intro dig hdig
                obtain ⟨t, _, rfl⟩ := List.mem_map.mp hdig
                apply ofNat_clean248
                have hlo : bytesToNatLE (((proof.drop (14 * k)).take (28 * ml) |>.drop (28 * t)).take 28) < 2 ^ 224 := by
                  have hlt := bytesToNatLE_lt_pow (((proof.drop (14 * k)).take (28 * ml) |>.drop (28 * t)).take 28)
                  have hlen28 : (((proof.drop (14 * k)).take (28 * ml) |>.drop (28 * t)).take 28).length ≤ 28 :=
                    List.length_take_le _ _
                  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
                have hrem : (bits3.take ml).getD t 0 < 8 := by
                  rw [List.getD_eq_getElem?_getD]
                  cases hg : (bits3.take ml)[t]? with
                  | none => decide
                  | some v => exact hbits3_lt v (List.mem_of_mem_take (List.mem_of_getElem? hg))
                have hd67 : (dss.flatten ++ tl).getD t 0 < 67 := by
                  rw [List.getD_eq_getElem?_getD]
                  cases hg : (dss.flatten ++ tl)[t]? with
                  | none => decide
                  | some v => exact htops_lt v (List.mem_of_getElem? hg)
                have hpow : 2 ^ 224 + 7 * 2 ^ 224 + 66 * 2 ^ 227 < 2 ^ 248 := by norm_num
                nlinarith
              · intro dig hdig
                obtain ⟨t, _, rfl⟩ := List.mem_map.mp hdig
                apply ofNat_clean248
                refine lt_of_lt_of_le (bytesToNatLE_lt_pow _) (Nat.pow_le_pow_right (by decide) ?_)
                have hlen31 := List.length_take_le 31
                  (List.drop (31 * t) (List.drop ((3 * (ml + ml / 15) + 7) / 8) (List.drop ((5 * k + 7) / 8)
                    (List.drop (ml % 15) (List.drop (11 * (ml / 15)) (List.drop (28 * ml) (List.drop (14 * k) proof)))))))
                omega

/-! ### Cache-Covered Extraction from Lazy `specCheckQ` Execution -/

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
    have hEq : res = (ans, c₁) := hmem
    subst hEq; exact hc
  | none =>
    rw [hc] at hmem; dsimp only at hmem
    rw [mem_support_bind_iff] at hmem
    obtain ⟨ans, _, htail⟩ := hmem
    change res ∈ support (compressionRun perm (pure (ans : Digest)) (c₁.cacheQuery x ans)) at htail
    rw [compression_run_pure, support_pure] at htail
    have hEq : res = (ans, c₁.cacheQuery x ans) := htail
    subst hEq
    exact QueryCache.cacheQuery_self c₁ x ans

private theorem harden4Q_covered (perm : Perm) (h : Nat) (hh : h < CAP_START)
    (x0 : BitVec 512) (hst0 : isStage0Tag h x0) (y0 : Digest) (c₁ : CompressionCache)
    (hc0 : cacheGet c₁ x0 = some y0)
    (res : Digest × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (harden4Q y0 (0x20 + 4 * h)) c₁)) :
    Harden4Covered res.2 h x0 y0 res.1 ∧ res.1.extractLsb' 248 8 = 0#8 := by
  unfold harden4Q at hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem
  obtain ⟨⟨y1, ca⟩, ha, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem
  obtain ⟨⟨y2, cb⟩, hb, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem
  obtain ⟨⟨y3, cc⟩, hc, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem
  obtain ⟨⟨y4, cd⟩, hd, hmem⟩ := hmem
  rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
  subst res
  have e1 := compressionRun_cacheExtends perm _ c₁ (y1, ca) ha
  have e2 := compressionRun_cacheExtends perm _ ca (y2, cb) hb
  have e3 := compressionRun_cacheExtends perm _ cb (y3, cc) hc
  have e4 := compressionRun_cacheExtends perm _ cc (y4, cd) hd
  have e14 := cacheExtends_trans e1 (cacheExtends_trans e2 (cacheExtends_trans e3 e4))
  have e24 := cacheExtends_trans e2 (cacheExtends_trans e3 e4)
  have e34 := cacheExtends_trans e3 e4
  refine ⟨⟨hh, hst0, e14 _ _ hc0, y1, y2, y3, y4,
    e24 _ _ (compQ_cache perm _ c₁ _ ha),
    e34 _ _ (compQ_cache perm _ ca _ hb),
    e4 _ _ (compQ_cache perm _ cb _ hc),
    compQ_cache perm _ cc _ hd, rfl⟩, reduce17_clean248 y4⟩

private theorem leafDigestQ_covered (perm : Perm) (salt : Salt) (idx : Index) (entry : Entry)
    (c₁ : CompressionCache) (res : Digest × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (leafDigestQ salt idx entry) c₁)) :
    LeafCovered res.2 salt idx entry res.1 ∧ res.1.extractLsb' 248 8 = 0#8 := by
  unfold leafDigestQ at hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y0, c0⟩, h0, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y1, ca⟩, h1, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y2, cb⟩, h2, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y3, cc⟩, h3, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y4, cd⟩, h4, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y5, ce⟩, h5, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y6, cf⟩, h6, hmem⟩ := hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem; obtain ⟨⟨y7, cg⟩, h7, hmem⟩ := hmem
  have e0 := compressionRun_cacheExtends perm _ c₁ _ h0
  have e1 := compressionRun_cacheExtends perm _ c0 _ h1
  have e2 := compressionRun_cacheExtends perm _ ca _ h2
  have e3 := compressionRun_cacheExtends perm _ cb _ h3
  have e4 := compressionRun_cacheExtends perm _ cc _ h4
  have e5 := compressionRun_cacheExtends perm _ cd _ h5
  have e6 := compressionRun_cacheExtends perm _ ce _ h6
  have e7 := compressionRun_cacheExtends perm _ cf _ h7
  have e8 := compressionRun_cacheExtends perm _ cg res hmem
  have hst0 : isStage0Tag 0 (leafCallJInput y6 entry 7) := by
    unfold isStage0Tag
    simp only [↓reduceIte, tagByte_leafCallJInput]; decide
  have ⟨hh4, hcl⟩ := harden4Q_covered perm 0 (by unfold CAP_START; omega)
    (leafCallJInput y6 entry 7) hst0 y7 cg (compQ_cache perm _ cf _ h7) res
    (by simpa using hmem)
  refine ⟨⟨y0, y1, y2, y3, y4, y5, y6, y7,
    cacheExtends_trans e1 (cacheExtends_trans e2 (cacheExtends_trans e3 (cacheExtends_trans e4
      (cacheExtends_trans e5 (cacheExtends_trans e6 (cacheExtends_trans e7 e8)))))) _ _ (compQ_cache perm _ _ _ h0),
    cacheExtends_trans e2 (cacheExtends_trans e3 (cacheExtends_trans e4
      (cacheExtends_trans e5 (cacheExtends_trans e6 (cacheExtends_trans e7 e8))))) _ _ (compQ_cache perm _ _ _ h1),
    cacheExtends_trans e3 (cacheExtends_trans e4
      (cacheExtends_trans e5 (cacheExtends_trans e6 (cacheExtends_trans e7 e8)))) _ _ (compQ_cache perm _ _ _ h2),
    cacheExtends_trans e4
      (cacheExtends_trans e5 (cacheExtends_trans e6 (cacheExtends_trans e7 e8))) _ _ (compQ_cache perm _ _ _ h3),
    cacheExtends_trans e5 (cacheExtends_trans e6 (cacheExtends_trans e7 e8)) _ _ (compQ_cache perm _ _ _ h4),
    cacheExtends_trans e6 (cacheExtends_trans e7 e8) _ _ (compQ_cache perm _ _ _ h5),
    cacheExtends_trans e7 e8 _ _ (compQ_cache perm _ _ _ h6),
    e8 _ _ (compQ_cache perm _ _ _ h7),
    hh4⟩, hcl⟩

private theorem parentDigestQ_covered (perm : Perm) (parentH : Nat) (hge1 : 1 ≤ parentH)
    (L R : Digest) (c₁ : CompressionCache) (res : Digest × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (parentDigestQ parentH L R) c₁)) :
    ParentCovered res.2 parentH L R res.1 ∧
      (parentH < DEPTH → res.1.extractLsb' 248 8 = 0#8) := by
  unfold parentDigestQ at hmem
  unfold ParentCovered
  split_ifs at hmem ⊢ with hlow hcap
  · rw [compression_run_bind', mem_support_bind_iff] at hmem
    obtain ⟨⟨y0, c0⟩, h0, hmem⟩ := hmem
    have hst : isStage0Tag parentH (packPair31 L R (BitVec.ofNat 8 (0x10 + (parentH - 1)))) := by
      unfold isStage0Tag
      have hne0 : parentH ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, tagByte_packPair31]
      exact ⟨hlow, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold CAP_START at hlow; omega)]⟩
    have ⟨hh4, hcl⟩ := harden4Q_covered perm parentH hlow _ hst y0 c0 (compQ_cache perm _ _ _ h0) res hmem
    exact ⟨⟨y0, hh4⟩, fun _ => hcl⟩
  · rw [compression_run_bind', mem_support_bind_iff] at hmem
    obtain ⟨⟨y, c0⟩, h0, hmem⟩ := hmem
    rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst res
    exact ⟨⟨y, compQ_cache perm _ _ _ h0, rfl⟩, fun _ => mask248_clean248 y⟩
  · exact ⟨compQ_cache perm _ _ _ hmem, fun hlt => (hcap hlt).elim⟩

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
    obtain ⟨⟨p, c2⟩, _, rfl⟩ := hmem
    intro w hw; simp at hw; exact ⟨u, by simp, hw⟩
  | case3 u v =>
    simp only [specMergeStepQ, compression_run_bind', mem_support_bind_iff,
      compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, _, rfl⟩ := hmem
    intro w hw; simp at hw; exact ⟨u, by simp, hw⟩
  | case4 u vu v vv rest sibs hpair ih =>
    simp only [specMergeStepQ, hpair, and_self, ↓reduceIte, compression_run_bind',
      mem_support_bind_iff, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, _, ⟨⟨nxt, rem⟩, c3⟩, hnxt, rfl⟩ := hmem
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwm
    · exact ⟨u, by simp, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := ih c2 ((nxt, rem), c3) hnxt w hwm
      exact ⟨x, by simp [hx], rfl⟩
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

private theorem specMergeStepQ_invariants (perm : Perm) (parentH B : Nat) (hge1 : 1 ≤ parentH)
    (cur : List (Nat × Digest)) (sibs : List Digest) (c₁ : CompressionCache)
    (hsort : (cur.map Prod.fst).Pairwise (· < ·))
    (hltB : ∀ p ∈ cur, p.1 < 2 * B)
    (hcur_cl : ∀ p ∈ cur, p.2.extractLsb' 248 8 = 0#8)
    (hsibs_cl : ∀ s ∈ sibs, s.extractLsb' 248 8 = 0#8)
    (res : (List (Nat × Digest) × List Digest) × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (specMergeStepQ parentH cur sibs) c₁)) :
    ((res.1.1.map Prod.fst).Pairwise (· < ·)) ∧
    (∀ p ∈ res.1.1, p.1 < B) ∧
    (cur ≠ [] → res.1.1 ≠ []) ∧
    (parentH < DEPTH → ∀ p ∈ res.1.1, p.2.extractLsb' 248 8 = 0#8) ∧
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
    subst res
    exact ⟨by simp, by simp, by simp, by simp, hsibs_cl, by simp⟩
  | case2 u v s rest =>
    simp only [specMergeStepQ, compression_run_bind', mem_support_bind_iff,
      compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, hp, rfl⟩ := hmem
    have ⟨hcov, hcl⟩ := parentDigestQ_covered perm parentH hge1 _ _ c₁ (p, c2) hp
    have hu : u < 2 * B := hltB (u, v) (by simp)
    have hs : s.extractLsb' 248 8 = 0#8 := hsibs_cl s (by simp)
    refine ⟨by simp, fun q hq => by simp at hq; rcases hq with rfl; omega,
      fun _ => by simp, fun hD q hq => by simp at hq; rcases hq with rfl; exact hcl hD,
      fun x hx => hsibs_cl x (by simp [hx]), fun q hq => ?_⟩
    simp only [List.mem_singleton] at hq; subst q
    exact ⟨p, s, by simp, hs, hcov⟩
  | case3 u v =>
    simp only [specMergeStepQ, compression_run_bind', mem_support_bind_iff,
      compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, hp, rfl⟩ := hmem
    have ⟨hcov, hcl⟩ := parentDigestQ_covered perm parentH hge1 _ _ c₁ (p, c2) hp
    have hu : u < 2 * B := hltB (u, v) (by simp)
    refine ⟨by simp, fun q hq => by simp at hq; rcases hq with rfl; omega,
      fun _ => by simp, fun hD q hq => by simp at hq; rcases hq with rfl; exact hcl hD,
      by simp, fun q hq => ?_⟩
    simp only [List.mem_singleton] at hq; subst q
    exact ⟨p, 0, by simp, rfl, hcov⟩
  | case4 u vu v vv rest sibs hpair ih =>
    simp only [specMergeStepQ, hpair, and_self, ↓reduceIte, compression_run_bind',
      mem_support_bind_iff, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, hp, ⟨⟨nxt, rem⟩, c3⟩, hnxt, rfl⟩ := hmem
    have ⟨hcov_p, hcl_p⟩ := parentDigestQ_covered perm parentH hge1 vu vv c₁ (p, c2) hp
    have hext := compressionRun_cacheExtends perm _ c2 ((nxt, rem), c3) hnxt
    have hsort1 := (List.pairwise_cons.mp hsort)
    have hsort2 := (List.pairwise_cons.mp hsort1.2)
    have ⟨hs_n, hlt_n, _, hcl_n, hrem_cl, hstep_n⟩ := ih c2
      hsort2.2 (fun q hq => hltB q (by simp [hq])) (fun q hq => hcur_cl q (by simp [hq]))
      hsibs_cl ((nxt, rem), c3) hnxt
    have hu : u < 2 * B := hltB (u, vu) (by simp)
    have hhead_lt : ∀ w ∈ nxt.map Prod.fst, u / 2 < w := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := specMergeStepQ_fst_mem perm parentH rest sibs c2 ((nxt, rem), c3) hnxt w hw
      have hvx : v < x := hsort2.1 x hx
      omega
    refine ⟨List.pairwise_cons.mpr ⟨hhead_lt, hs_n⟩,
      fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hm
        · omega
        · exact hlt_n q hm,
      fun _ => by simp,
      fun hD q hq => by
        rcases List.mem_cons.mp hq with rfl | hm
        · exact hcl_p hD
        · exact hcl_n hD q hm,
      hrem_cl, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · refine ⟨p, vv, by simp, hcur_cl (v, vv) (by simp), ?_⟩
      simp only [hpair.1, ↓reduceIte]
      exact parentCovered_mono hext hcov_p
    · rcases List.mem_cons.mp hq' with rfl | hq''
      · have hv_odd : v % 2 ≠ 0 := by omega
        have hv_div : v / 2 = u / 2 := by omega
        refine ⟨p, vu, by simp [hv_div], hcur_cl (u, vu) (by simp), ?_⟩
        simp only [hv_odd, ↓reduceIte]
        exact parentCovered_mono hext hcov_p
      · obtain ⟨pVal, sVal, hmem_n, hs_cl, hcov_n⟩ := hstep_n q hq''
        exact ⟨pVal, sVal, List.mem_cons_of_mem _ hmem_n, hs_cl, hcov_n⟩
  | case5 u vu v vv rest hnp s srest ih =>
    simp only [specMergeStepQ, hnp, ↓reduceIte, compression_run_bind',
      mem_support_bind_iff, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, hp, ⟨⟨nxt, rem⟩, c3⟩, hnxt, rfl⟩ := hmem
    have ⟨hcov_p, hcl_p⟩ := parentDigestQ_covered perm parentH hge1 _ _ c₁ (p, c2) hp
    have hext := compressionRun_cacheExtends perm _ c2 ((nxt, rem), c3) hnxt
    have hsort1 := List.pairwise_cons.mp hsort
    have hsort2 := List.pairwise_cons.mp hsort1.2
    have ⟨hs_n, hlt_n, _, hcl_n, hrem_cl, hstep_n⟩ := ih c2
      hsort1.2 (fun q hq => hltB q (by simp [hq])) (fun q hq => hcur_cl q (by simp [hq]))
      (fun x hx => hsibs_cl x (by simp [hx])) ((nxt, rem), c3) hnxt
    have hu : u < 2 * B := hltB (u, vu) (by simp)
    have hhead_lt : ∀ w ∈ nxt.map Prod.fst, u / 2 < w := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := specMergeStepQ_fst_mem perm parentH ((v, vv) :: rest) srest c2 ((nxt, rem), c3) hnxt w hw
      have huv : u < v := hsort1.1 v (by simp)
      rcases List.mem_cons.mp hx with rfl | hxr
      · omega
      · have hvx : v < x := hsort2.1 x hxr
        omega
    refine ⟨List.pairwise_cons.mpr ⟨hhead_lt, hs_n⟩,
      fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hm
        · omega
        · exact hlt_n q hm,
      fun _ => by simp,
      fun hD q hq => by
        rcases List.mem_cons.mp hq with rfl | hm
        · exact hcl_p hD
        · exact hcl_n hD q hm,
      hrem_cl, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨p, s, by simp, hsibs_cl s (by simp), parentCovered_mono hext hcov_p⟩
    · obtain ⟨pVal, sVal, hmem_n, hs_cl, hcov_n⟩ := hstep_n q hq'
      exact ⟨pVal, sVal, List.mem_cons_of_mem _ hmem_n, hs_cl, hcov_n⟩
  | case6 u vu v vv rest hnp ih =>
    simp only [specMergeStepQ, hnp, ↓reduceIte, compression_run_bind',
      mem_support_bind_iff, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨p, c2⟩, hp, ⟨⟨nxt, rem⟩, c3⟩, hnxt, rfl⟩ := hmem
    have ⟨hcov_p, hcl_p⟩ := parentDigestQ_covered perm parentH hge1 _ _ c₁ (p, c2) hp
    have hext := compressionRun_cacheExtends perm _ c2 ((nxt, rem), c3) hnxt
    have hsort1 := List.pairwise_cons.mp hsort
    have hsort2 := List.pairwise_cons.mp hsort1.2
    have ⟨hs_n, hlt_n, _, hcl_n, hrem_cl, hstep_n⟩ := ih c2
      hsort1.2 (fun q hq => hltB q (by simp [hq])) (fun q hq => hcur_cl q (by simp [hq]))
      hsibs_cl ((nxt, rem), c3) hnxt
    have hu : u < 2 * B := hltB (u, vu) (by simp)
    have hhead_lt : ∀ w ∈ nxt.map Prod.fst, u / 2 < w := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := specMergeStepQ_fst_mem perm parentH ((v, vv) :: rest) [] c2 ((nxt, rem), c3) hnxt w hw
      have huv : u < v := hsort1.1 v (by simp)
      rcases List.mem_cons.mp hx with rfl | hxr
      · omega
      · have hvx : v < x := hsort2.1 x hxr
        omega
    refine ⟨List.pairwise_cons.mpr ⟨hhead_lt, hs_n⟩,
      fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hm
        · omega
        · exact hlt_n q hm,
      fun _ => by simp,
      fun hD q hq => by
        rcases List.mem_cons.mp hq with rfl | hm
        · exact hcl_p hD
        · exact hcl_n hD q hm,
      hrem_cl, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨p, 0, by simp, rfl, parentCovered_mono hext hcov_p⟩
    · obtain ⟨pVal, sVal, hmem_n, hs_cl, hcov_n⟩ := hstep_n q hq'
      exact ⟨pVal, sVal, List.mem_cons_of_mem _ hmem_n, hs_cl, hcov_n⟩

private theorem specMergeAllQ_path (perm : Perm) (rem h : Nat) (hh : h + rem = DEPTH)
    (cur : List (Nat × Digest)) (ls cs : List Digest) (c₁ : CompressionCache)
    (hsort : (cur.map Prod.fst).Pairwise (· < ·))
    (hne : cur ≠ [])
    (hlt : ∀ p ∈ cur, p.1 < 2 ^ rem)
    (hcur_cl : rem > 0 → ∀ p ∈ cur, p.2.extractLsb' 248 8 = 0#8)
    (hls_cl : ∀ s ∈ ls, s.extractLsb' 248 8 = 0#8)
    (hcs_cl : ∀ s ∈ cs, s.extractLsb' 248 8 = 0#8)
    (res : Digest × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (specMergeAllQGo h cur ls cs) c₁)) :
    ∀ p ∈ cur, ∃ node sib : Nat → Digest,
      node h = p.2 ∧
      node DEPTH = res.1 ∧
      (∀ t, h ≤ t → t < DEPTH →
        (node t).extractLsb' 248 8 = 0#8 ∧
        (sib t).extractLsb' 248 8 = 0#8 ∧
        ParentCovered res.2 (t + 1)
          (if (p.1 / 2 ^ (t - h)) % 2 = 0 then node t else sib t)
          (if (p.1 / 2 ^ (t - h)) % 2 = 0 then sib t else node t)
          (node (t + 1))) := by
  induction rem generalizing h cur ls cs c₁ res with
  | zero =>
    have hD : h = DEPTH := by omega
    subst hD
    unfold specMergeAllQGo at hmem
    simp only [ge_iff_le, le_refl, ↓reduceIte] at hmem
    cases cur with
    | nil => exact (hne rfl).elim
    | cons hd tl =>
      rw [compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst res
      have htl_nil : tl = [] := by
        cases tl with
        | nil => rfl
        | cons b _ =>
          have h1 : hd.1 < b.1 := (List.pairwise_cons.mp hsort).1 b.1 (by simp)
          have h2 : hd.1 < 1 := by simpa using hlt hd (by simp)
          have h3 : b.1 < 1 := by simpa using hlt b (by simp)
          omega
      subst htl_nil
      intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      exact ⟨fun _ => hd.2, fun _ => 0, rfl, rfl, fun t ht1 ht2 => by omega⟩
  | succ rem ih =>
    unfold specMergeAllQGo at hmem
    have hnotge : ¬ h ≥ DEPTH := by omega
    simp only [hnotge, ↓reduceIte] at hmem
    have h2B : ∀ p ∈ cur, p.1 < 2 * 2 ^ rem := by
      intro p hp
      simpa only [pow_succ'] using hlt p hp
    have hcur_cl' : ∀ p ∈ cur, p.2.extractLsb' 248 8 = 0#8 := hcur_cl (Nat.succ_pos rem)
    have hstep_branch : ∀ (sibs : List Digest) (hsibs_cl : ∀ s ∈ sibs, s.extractLsb' 248 8 = 0#8)
        (lsNext csNext : List Digest)
        (stepRes : (List (Nat × Digest) × List Digest) × CompressionCache)
        (hstep : stepRes ∈ support (compressionRun perm (specMergeStepQ (h + 1) cur sibs) c₁))
        (hnext : res ∈ support (compressionRun perm (specMergeAllQGo (h + 1) stepRes.1.1 lsNext csNext) stepRes.2))
        (hls_next : ∀ s ∈ lsNext, s.extractLsb' 248 8 = 0#8)
        (hcs_next : ∀ s ∈ csNext, s.extractLsb' 248 8 = 0#8),
        ∀ p ∈ cur, ∃ node sib : Nat → Digest,
          node h = p.2 ∧
          node DEPTH = res.1 ∧
          (∀ t, h ≤ t → t < DEPTH →
            (node t).extractLsb' 248 8 = 0#8 ∧
            (sib t).extractLsb' 248 8 = 0#8 ∧
            ParentCovered res.2 (t + 1)
              (if (p.1 / 2 ^ (t - h)) % 2 = 0 then node t else sib t)
              (if (p.1 / 2 ^ (t - h)) % 2 = 0 then sib t else node t)
              (node (t + 1))) := by
      intro sibs hsibs_cl lsNext csNext stepRes hstep hnext hls_next hcs_next p hp
      have ⟨hs_n, hlt_n, hne_n, hcl_n, _, hstep_n⟩ :=
        specMergeStepQ_invariants perm (h + 1) (2 ^ rem) (by omega) cur sibs c₁
          hsort h2B hcur_cl' hsibs_cl stepRes hstep
      have hext := compressionRun_cacheExtends perm _ stepRes.2 res hnext
      obtain ⟨pVal, sVal, hmem_n, hs_cl, hcov_p⟩ := hstep_n p hp
      obtain ⟨node', sib', hn0, hrt, hsteps'⟩ := ih (h + 1) (by omega) stepRes.1.1 lsNext csNext stepRes.2
        hs_n (hne_n hne) hlt_n (fun hpos => hcl_n (by omega)) hls_next hcs_next res hnext (p.1 / 2, pVal) hmem_n
      refine ⟨fun t => if t = h then p.2 else node' t,
              fun t => if t = h then sVal else sib' t,
              by simp,
              by simp [show DEPTH ≠ h by omega, hrt], ?_⟩
      intro t ht1 ht2
      by_cases hth : t = h
      · subst t
        have hne1 : h + 1 ≠ h := by omega
        simp only [↓reduceIte, hne1, Nat.sub_self, pow_zero, Nat.div_one, hn0]
        exact ⟨hcur_cl' p hp, hs_cl, parentCovered_mono hext hcov_p⟩
      · have hgt : h + 1 ≤ t := by omega
        have hne1 : t + 1 ≠ h := by omega
        simp only [hth, hne1, ↓reduceIte]
        have hdiv : p.1 / 2 ^ (t - h) = (p.1 / 2) / 2 ^ (t - (h + 1)) := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ', show (t - (h + 1)) + 1 = t - h by omega]
        rw [hdiv]
        exact hsteps' t hgt ht2
    by_cases hcap : h < CAP_START
    · simp only [hcap, ↓reduceIte, compression_run_bind', mem_support_bind_iff] at hmem
      obtain ⟨stepRes, hstep, hnext⟩ := hmem
      have hrem_cl := (specMergeStepQ_invariants perm (h + 1) (2 ^ rem) (by omega) cur ls c₁
        hsort h2B hcur_cl' hls_cl stepRes hstep).2.2.2.2.1
      exact hstep_branch ls hls_cl stepRes.1.2 cs stepRes hstep hnext hrem_cl hcs_cl
    · simp only [hcap, ↓reduceIte, compression_run_bind', mem_support_bind_iff] at hmem
      obtain ⟨stepRes, hstep, hnext⟩ := hmem
      have hrem_cl := (specMergeStepQ_invariants perm (h + 1) (2 ^ rem) (by omega) cur cs c₁
        hsort h2B hcur_cl' hcs_cl stepRes hstep).2.2.2.2.1
      exact hstep_branch cs hcs_cl ls stepRes.1.2 stepRes hstep hnext hls_cl hrem_cl

private theorem mapM_leaves_covered (perm : Perm) (positions : Positions) (values : Values positions)
    (sorted : List positions) (salts : List Salt) (idxs : List Nat) (c₁ : CompressionCache)
    (res : List (Nat × Digest) × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (idxs.mapM fun j =>
        match sorted[j]? with
        | some i => do let d ← leafDigestQ (salts.getD j 0) i.1 (values i); pure (i.1.val, d)
        | none => pure (0, 0)) c₁)) :
    (res.1.map Prod.fst = idxs.map fun j => match sorted[j]? with | some i => i.1.val | none => 0) ∧
    (∀ p ∈ res.1, p.2.extractLsb' 248 8 = 0#8) ∧
    (∀ j ∈ idxs, ∀ i : positions, sorted[j]? = some i →
      ∃ d : Digest, (i.1.val, d) ∈ res.1 ∧ LeafCovered res.2 (salts.getD j 0) i.1 (values i) d) := by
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
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hm
        · change (0 : Digest).extractLsb' 248 8 = 0#8; decide
        · exact hcl_tl p hm
      · intro j' hj' i hsi
        rcases List.mem_cons.mp hj' with rfl | hjm
        · rw [hsj] at hsi; cases hsi
        · obtain ⟨d, hm, hlc⟩ := hcov_tl j' hjm i hsi
          exact ⟨d, List.mem_cons_of_mem _ hm, hlc⟩
    | some i0 =>
      simp only [hsj, compression_run_bind', mem_support_bind_iff,
        compression_run_pure, support_pure, Set.mem_singleton_iff] at hhd
      obtain ⟨⟨d0, c2'⟩, hd0, hpair⟩ := hhd
      cases hpair
      have ⟨hlc0, hcl0⟩ := leafDigestQ_covered perm (salts.getD j 0) i0.1 (values i0) c₁ (d0, c2') hd0
      refine ⟨by simp [hsj, hfst_tl], ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hm
        · exact hcl0
        · exact hcl_tl p hm
      · intro j' hj' i hsi
        rcases List.mem_cons.mp hj' with rfl | hjm
        · rw [hsj, Option.some.injEq] at hsi; subst i
          exact ⟨d0, by simp, leafCovered_mono hext hlc0⟩
        · obtain ⟨d, hm, hlc⟩ := hcov_tl j' hjm i hsi
          exact ⟨d, List.mem_cons_of_mem _ hm, hlc⟩

/-- Soundness of lazy `specCheckQ`: if `specCheckQ` accepts (`res.1 = true`), then EVERY opened
position `i ∈ positions` has a complete cache-backed `HasVerifiedPath` in the resulting cache! -/
theorem specCheckQ_hasVerifiedPath (perm : Perm) (root : Commitment) (positions : Positions)
    (values : Values positions) (proof : Proof) (c₁ : CompressionCache)
    (res : Bool × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (specCheckQ root positions values proof) c₁))
    (hacc : res.1 = true) :
    ∀ (i : Index) (hi : i ∈ positions), HasVerifiedPath res.2 root i (values ⟨i, hi⟩) := by
  intro i hi
  unfold specCheckQ at hmem
  set k := positions.card
  set sorted := positions.attach.sort (fun a b => a.1 ≤ b.1)
  set active0 := sorted.map fun a => a.1.val
  have hk_pos : k ≠ 0 := by
    intro hk0
    have hemp : positions = ∅ := Finset.card_eq_zero.mp hk0
    subst hemp; exact Finset.notMem_empty i hi
  simp only [hk_pos, ↓reduceIte] at hmem
  cases hdec : specDecodeProof k (mLow active0) (mHigh active0) proof with
  | none =>
    rw [hdec] at hmem
    simp only [compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst res; simp at hacc
  | some decoded =>
    rcases decoded with ⟨salts, lowSibs, capSibs⟩
    rw [hdec] at hmem
    simp only [compression_run_bind', mem_support_bind_iff,
      compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨⟨leaves, c2⟩, hleaves, ⟨rt, c3⟩, hmerge, rfl⟩ := hmem
    dsimp only at hacc
    have hrt_eq : rt = (root : Digest) := beq_iff_eq.mp hacc
    subst hrt_eq
    have hext := compressionRun_cacheExtends perm _ c2 (rt, c3) hmerge
    obtain ⟨hfst, hcl_leaves, hcov_leaves⟩ :=
      mapM_leaves_covered perm positions values sorted salts (List.range k) c₁ (leaves, c2) hleaves
    have hlen_s : sorted.length = k := by simp [sorted, k, Finset.length_sort]
    have hfst_eq : leaves.map Prod.fst = active0 := by
      rw [hfst]
      apply List.ext_getElem (by simp [active0, hlen_s])
      intro j hj1 hj2
      have hjk : j < k := by simpa using hj1
      have hjs : j < sorted.length := hlen_s.symm ▸ hjk
      simp [active0, List.getElem?_eq_getElem hjs]
    have hsort_act : active0.Pairwise (· < ·) := by
      have hnodup : sorted.Nodup := Finset.sort_nodup _ _
      have hle : sorted.Pairwise (fun a b : positions => a.1 ≤ b.1) := Finset.pairwise_sort _ _
      have hlt : sorted.Pairwise (fun a b : positions => a.1.val < b.1.val) := by
        rw [List.pairwise_iff_getElem] at hle ⊢
        intro p q hp hq hpq
        have hne : sorted[p] ≠ sorted[q] := by
          intro heq
          have hinj : (⟨p, hp⟩ : Fin sorted.length) = ⟨q, hq⟩ :=
            (List.nodup_iff_injective_getElem.mp hnodup) heq
          have hpq' : p = q := congrArg Fin.val hinj
          omega
        have hle' := hle p q hp hq hpq
        have hne_val : sorted[p].1.val ≠ sorted[q].1.val := fun hv => hne (Subtype.ext (Fin.ext hv))
        exact lt_of_le_of_ne hle' hne_val
      unfold active0
      rw [List.pairwise_map]
      exact hlt
    have hsort_leaves : (leaves.map Prod.fst).Pairwise (· < ·) := hfst_eq ▸ hsort_act
    have hne_leaves : leaves ≠ [] := by
      intro hnil
      have : active0.length = 0 := by rw [← hfst_eq, hnil]; simp
      simp [active0, hlen_s] at this
      exact hk_pos this
    have hlt_leaves : ∀ p ∈ leaves, p.1 < 2 ^ DEPTH := by
      intro p hp
      have hp1 : p.1 ∈ active0 := hfst_eq ▸ List.mem_map_of_mem hp
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hp1
      rw [← ha]
      exact a.1.isLt
    have ⟨hls_cl, hcs_cl⟩ := specDecodeProof_clean248 hdec
    have hmem_s : (⟨i, hi⟩ : positions) ∈ sorted := by
      simp [sorted, Finset.mem_sort]
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem_s
    have hj_k : j < k := hlen_s ▸ hj_lt
    have hsj : sorted[j]? = some ⟨i, hi⟩ := by
      rw [List.getElem?_eq_getElem hj_lt, hj_eq]
    obtain ⟨d, hd_mem, hlc⟩ := hcov_leaves j (List.mem_range.mpr hj_k) ⟨i, hi⟩ hsj
    obtain ⟨node, sib, hn0, hrt, hsteps⟩ := specMergeAllQ_path perm DEPTH 0 (by omega)
      leaves lowSibs capSibs c2 hsort_leaves hne_leaves hlt_leaves (fun _ => hcl_leaves)
      hls_cl hcs_cl (rt, c3) hmerge (i.val, d) hd_mem
    refine ⟨salts.getD j 0, node, sib, ?_, hrt, fun h hh => ?_⟩
    · rw [hn0]; exact leafCovered_mono hext hlc
    · simpa only [Nat.sub_zero] using hsteps h (Nat.zero_le h) hh

/-! ### Complete Pure-Spec Position Binding Theorem (`≤ q / 2^120`) -/

def SpecBreaks (oracle : Oracle) (claim : Scheme.Claim) : Prop :=
  claim.Conflicting ∧
    specCheckEval oracle.compression claim.root claim.positions₀ claim.values₀ claim.proof₀ = true ∧
    specCheckEval oracle.compression claim.root claim.positions₁ claim.values₁ claim.proof₁ = true

noncomputable def boundedSpecReplay (adversary : Scheme.Adversary) (q : Nat) :
    OracleComp World Bool := by
  classical
  exact do
    let res ← limitPublicQueries adversary q
    match res with
    | none => pure false
    | some claim =>
      if claim.Conflicting then
        let b0 ← specCheckQ claim.root claim.positions₀ claim.values₀ claim.proof₀
        let b1 ← specCheckQ claim.root claim.positions₁ claim.values₁ claim.proof₁
        pure (b0 && b1)
      else pure false

theorem boundedSpecReplay_query_bound (adversary : Scheme.Adversary) (q : Nat) :
    PublicQueryBound (boundedSpecReplay adversary q) (q + 2 ^ 32) := by
  classical
  unfold boundedSpecReplay
  apply public_query_bound_bind (limit_public_bound adversary q)
  intro res
  cases res with
  | none => exact (show PublicQueryBound (pure false) 0 from trivial).mono (Nat.zero_le _)
  | some claim =>
    by_cases hconf : claim.Conflicting
    · simp only [hconf, ↓reduceIte]
      have hc0 : claim.positions₀.card ≤ LENGTH := by
        simpa only [Index, Fintype.card_fin] using Finset.card_le_univ claim.positions₀
      have hc1 : claim.positions₁.card ≤ LENGTH := by
        simpa only [Index, Fintype.card_fin] using Finset.card_le_univ claim.positions₁
      refine (public_query_bound_bind (specCheckQ_query_bound claim.root claim.positions₀
          claim.values₀ claim.proof₀) fun _ =>
        public_query_bound_bind (specCheckQ_query_bound claim.root claim.positions₁
          claim.values₁ claim.proof₁) fun _ => (show PublicQueryBound (pure _) 0 from trivial)).mono ?_
      have hlen : LENGTH = 2 ^ 24 := rfl
      omega
    · simp only [hconf, ↓reduceIte]
      exact (show PublicQueryBound (pure false) 0 from trivial).mono (Nat.zero_le _)

private theorem boundedSpecReplay_fixed_le (oracle : Oracle) (adversary : Scheme.Adversary) (q : Nat) :
    (prEvent ((fun r => SpecBreaks oracle r.1 ∧ r.2 ≤ q) <$> oracle.run adversary)) ≤
    (prEvent ((fun b => b = true) <$> fixedOracleRun oracle (boundedSpecReplay adversary q))) := by
  classical
  rw [← limit_public_probability oracle adversary q (SpecBreaks oracle)]
  unfold boundedSpecReplay
  rw [fixed_oracle_run_bind']
  change (prEvent ((fun r : Option Scheme.Claim × Nat => ∃ c, r.1 = some c ∧ SpecBreaks oracle c) <$>
        oracle.run (limitPublicQueries adversary q))) ≤
      prEvent ((fun b => b = true) <$>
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
    · simp only [hconf, ↓reduceIte, fixed_oracle_run_bind', specCheckQ_fixed_eq, prob_pure_bind,
        Option.some.injEq, exists_eq_left']
      by_cases hwin : SpecBreaks oracle claim
      · obtain ⟨_, hb0, hb1⟩ := hwin
        simp [SpecBreaks, hconf, hb0, hb1, fixed_oracle_run_pure]
      · simp [hwin]
    · simp only [hconf, ↓reduceIte, Option.some.injEq,
        exists_eq_left', SpecBreaks, false_and, ↓reduceIte, fixed_oracle_run_pure, prEvent_pure]
      exact zero_le

private theorem boundedSpecReplay_cacheBad (perm : Perm) (adversary : Scheme.Adversary) (q : Nat)
    (res : Bool × CompressionCache)
    (hmem : res ∈ support (compressionRun perm (boundedSpecReplay adversary q) ∅))
    (hwin : res.1 = true) :
    CacheBad res.2 := by
  classical
  unfold boundedSpecReplay at hmem
  rw [compression_run_bind', mem_support_bind_iff] at hmem
  obtain ⟨⟨outcome, c1⟩, _, hmem⟩ := hmem
  cases outcome with
  | none =>
    simp only [compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst res; simp at hwin
  | some claim =>
    by_cases hconf : claim.Conflicting
    · simp only [hconf, ↓reduceIte, compression_run_bind', mem_support_bind_iff,
        compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
      obtain ⟨⟨b0, c2⟩, hb0, ⟨b1, c3⟩, hb1, rfl⟩ := hmem
      simp only [Bool.and_eq_true] at hwin
      obtain ⟨rfl, rfl⟩ := hwin
      obtain ⟨i, hi0, hi1, hne⟩ := hconf
      have hext := compressionRun_cacheExtends perm _ c2 (true, c3) hb1
      have hp0 := hasVerifiedPath_mono hext (specCheckQ_hasVerifiedPath perm claim.root
        claim.positions₀ claim.values₀ claim.proof₀ c1 (true, c2) hb0 rfl i hi0)
      have hp1 := specCheckQ_hasVerifiedPath perm claim.root
        claim.positions₁ claim.values₁ claim.proof₁ c2 (true, c3) hb1 rfl i hi1
      by_contra hgood
      exact hne (hasVerifiedPath_unique hgood hp0 hp1)
    · simp only [hconf, ↓reduceIte, compression_run_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst res; simp at hwin

/-- Complete position binding for our hardened mixed-radix Merkle tree specification:
every classical adversary making at most `q ≥ 1` public queries breaks binding with
probability at most `q / 2^120`. -/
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
    have hred : Pr{let (π, claim, calls) ← Scheme.bindingGame adversary}[SpecBreaks π claim ∧ calls ≤ q] ≤
        Pr{let π ← Oracle.sample
           let b ← fixedOracleRun π (boundedSpecReplay adversary q)}[b = true] := by
      let _ : MeasurableSpace Oracle := ⊤
      unfold Scheme.bindingGame
      have hlhs_int := prEvent_bind_eq_lintegral_of_discrete Oracle.sample
        (fun oracle => do let (claim, calls) ← oracle.run adversary; pure (oracle, claim, calls))
        (fun z : Oracle × Scheme.Claim × Nat => match z with | (π, claim, calls) => SpecBreaks π claim ∧ calls ≤ q)
      have hrhs_int := prEvent_bind_eq_lintegral_of_discrete Oracle.sample
        (fun oracle => fixedOracleRun oracle (boundedSpecReplay adversary q))
        (fun b : Bool => b = true)
      simp only [map_bind] at hrhs_int
      rw [hlhs_int, hrhs_int]
      apply MeasureTheory.lintegral_mono
      intro oracle
      have hlhs : prEvent ((fun z : Oracle × Scheme.Claim × Nat =>
            match z with | (π, claim, calls) => SpecBreaks π claim ∧ calls ≤ q) <$>
            (do let (claim, calls) ← oracle.run adversary; pure (oracle, claim, calls))) =
          prEvent ((fun r => SpecBreaks oracle r.1 ∧ r.2 ≤ q) <$> oracle.run adversary) := by
        rw [map_eq_bind_pure_comp, bind_assoc]
        conv_rhs => rw [map_eq_bind_pure_comp]
        congr 1
      dsimp only
      rw [hlhs]
      exact boundedSpecReplay_fixed_le oracle adversary q
    refine hred.trans ?_
    have hswap := distribution_bind_comm ($ᵗ Compression) ($ᵗ Perm)
      (fun comp perm => fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q))
    have hprob := (EvalDistEq.of_evalDist_eq hswap).prEvent_eq (fun b => b = true)
    have hrew : Pr{let π ← Oracle.sample
                   let b ← fixedOracleRun π (boundedSpecReplay adversary q)}[b = true] =
        Pr{let perm ← $ᵗ Perm
           let comp ← $ᵗ Compression
           let b ← fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q)}[b = true] := by
      simp only [Oracle.sample, bind_assoc, pure_bind]
      simpa only [map_bind] using hprob
    rw [hrew]
    let _ : MeasurableSpace Perm := ⊤
    have hl : Pr{let perm ← $ᵗ Perm
                 let comp ← $ᵗ Compression
                 let b ← fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q)}[b = true] =
        ∫⁻ perm, Pr{let comp ← $ᵗ Compression
                    let b ← fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q)}[b = true] ∂𝒟[$ᵗ Perm] := by
      have h1 := prEvent_bind_eq_lintegral_of_discrete ($ᵗ Perm)
        (fun perm => do let comp ← $ᵗ Compression; fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q))
        (fun b : Bool => b = true)
      simpa only [map_bind] using h1
    rw [hl]
    have hpoint : ∀ perm : Perm,
        Pr{let comp ← $ᵗ Compression
           let b ← fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q)}[b = true] ≤
          (q : ENNReal) / 2 ^ BINDING_SECURITY_BITS := by
      intro perm
      have heq := (EvalDistEq.of_evalDist_eq
        (compression_sampling_empty perm (boundedSpecReplay adversary q))).prEvent_eq
        (fun b => b = true)
      simp only [prEvent_map, map_bind] at heq
      rw [← heq]
      have hbad : (prEvent ((fun r => r.1 = true) <$>
            compressionRun perm (boundedSpecReplay adversary q) ∅)) ≤
          (prEvent ((fun r => CacheBad r.2) <$>
            compressionRun perm (boundedSpecReplay adversary q) ∅)) :=
        prEvent_mono_of_support _ _ _ fun r hr hwin =>
          boundedSpecReplay_cacheBad perm adversary q r hr hwin
      exact hbad.trans ((hardened_cache_bad_bound perm (boundedSpecReplay adversary q) (q + 2 ^ 32)
        (boundedSpecReplay_query_bound adversary q)).trans (binding_analytic_bound q hq1 hqmax))
    calc ∫⁻ perm, Pr{let comp ← $ᵗ Compression
                     let b ← fixedOracleRun ⟨comp, perm⟩ (boundedSpecReplay adversary q)}[b = true] ∂𝒟[$ᵗ Perm]
        ≤ ∫⁻ _perm, ((q : ENNReal) / 2 ^ BINDING_SECURITY_BITS) ∂𝒟[$ᵗ Perm] :=
            MeasureTheory.lintegral_mono hpoint
      _ = (q : ENNReal) / 2 ^ BINDING_SECURITY_BITS := by
            rw [MeasureTheory.lintegral_const]
            have hone : 𝒟[$ᵗ Perm] Set.univ = 1 := by
              have h := prEvent_true_add_prFail ($ᵗ Perm)
              rw [OracleComp.prFail_eq_zero, add_zero, prEvent_true_eq_evalDist_apply_univ] at h
              exact h
            rw [hone, mul_one]

end CommitGolfCandidate
