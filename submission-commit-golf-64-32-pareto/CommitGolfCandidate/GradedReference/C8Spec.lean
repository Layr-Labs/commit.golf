import CommitGolfCandidate.GradedReference.C3PHidingScheme
import CommitGolfCandidate.GradedReference.TwoPermutationHybridPaths
import CommitGolfCandidate.GradedReference.TwoPermutationTranscript
import CommitGolfCandidate.GradedReference.C7Tag.GPaths

/-! # C8 Phases A–B: the corrected reference model of the frozen candidate

**Phase A (tag convention).** C5's reference model (`C5Hiding`) imported the C3 reduction
`C3GPaths` and opened `C2`/`C2.Rows`, so its hardened parents used C2LCore's index tags
`h.val + 1` / `h.val + 257`. The frozen images, the C4 generators (`mkcommit.py`,
`mkopencheck.py`) and the C reference (`ref.h`) all write **absolute parent height + 1 / + 257**,
the coordinator-approved reference convention, which is `C2.T` (C7Tag):
`firstTag h = h.val + 10`, `contTag h = h.val + 266` for parent height `9 + h.val`.

This module restates the model over `C2.T`/`C2.T.Rows` (definitions otherwise verbatim from
`C5Hiding`), re-establishes the generic hiding reduction for the corrected builder, and proves that
its hardened keys are the binding reference's `hardKey`.

**Phase B (H4, level-0 sibling source).** `c4Proof` reads the level-0 sibling from the digest tape;
the C reference encoder `ref_encode` and the opener read it from the sibling's stored permutation
reply, and recover each salt by inverse permutation of the position's own stored reply.
`tdProof` transcribes `ref_encode` over the trapdoor layout; `tdProof_honest` proves it equals
`c4Proof` of the honest heap whenever the trapdoor holds the honest heap nodes and the honest
permutation replies. No correction of `c4Proof` (or of the builder's inputs) is needed. The remaining
dependency is the commit-side fact that the trapdoor holds those values (H1, salt tape H2). -/

namespace GradedParent.C8
open CommitGolf GradedParent GradedParent.C2.T GradedParent.C2.T.Rows
open GradedTwoPermutation.Sampling

set_option autoImplicit false

/-! ### The approved tag convention -/

/-- First tag: absolute parent height `9 + h` plus one. -/
theorem firstTag_abs (h : H) : firstTag h = BitVec.ofNat 16 ((9 + h.val) + 1) := by
  unfold firstTag; congr 1; omega

/-- Continuation tag: absolute parent height `9 + h` plus 257. -/
theorem contTag_abs (h : H) : contTag h = BitVec.ofNat 16 ((9 + h.val) + 257) := by
  unfold contTag; congr 1; omega

/-! ### The graded heap (verbatim from C5, over `C2.T`) -/

/-- The hardened index of a heap address in `[256, 65536)`: parent height `24 - log₂ node`, index
`height - 9`. -/
def hardIndex (node : Nat) : H :=
  if node < 512 then 7 else if node < 1024 then 6 else if node < 2048 then 5
  else if node < 4096 then 4 else if node < 8192 then 3 else if node < 16384 then 2
  else if node < 32768 then 1 else 0

/-- `n` continuation calls from state `y`. -/
def chainFrom (compress : Compression) (h : H) : Nat → State → State
  | 0, y => y
  | n + 1, y => chainFrom compress h n (compress (cont h y))

/-- A hardened parent: `C(first h l r)`, then `k_h - 1` continuations, stored as the low `b_h` bits. -/
def hardParent (compress : Compression) (h : H) (left right : Digest) : Digest :=
  hardStore h (chainFrom compress h (k h - 1) (compress (first h (c238 left) (c238 right))))

/-- The hiding model's hardened first key is the binding reference's `hardKey` for the left child
(even address) and the right child as sibling. -/
theorem hardParent_hardKey (compress : Compression) (h : H) (n : Nat) (left right : Digest) :
    hardParent compress h left right =
      hardStore h (chainFrom compress h (k h - 1) (compress (hardKey h (2 * n) (c238 left) (c238 right)))) := by
  rw [hardKey, ite_eq_left (Nat.mul_mod_right 2 n)]
  rfl

/-- The graded candidate heap over a leaf-digest tape (node `LENGTH + i` is leaf `i`). -/
def gradedHeap (compress : Compression) (leaves : DigestTape) (node : Nat) : Digest :=
  if branch : 0 < node ∧ node < LENGTH then
    if 256 ≤ node ∧ node < 65536 then
      hardParent compress (hardIndex node) (gradedHeap compress leaves (2 * node))
        (gradedHeap compress leaves (2 * node + 1))
    else
      if node < LENGTH / 2 then
        if node < 524288 then
          narrowStore
            (combine compress (gradedHeap compress leaves (2 * node)) (gradedHeap compress leaves (2 * node + 1)))
        else
          wideStore
            (combine compress (gradedHeap compress leaves (2 * node)) (gradedHeap compress leaves (2 * node + 1)))
      else
        combine compress (gradedHeap compress leaves (2 * node)) (gradedHeap compress leaves (2 * node + 1))
  else if leaf : LENGTH ≤ node ∧ node < 2 * LENGTH then leaves ⟨node - LENGTH, by omega⟩
  else 0
termination_by 2 * LENGTH - node
decreasing_by all_goals omega

theorem gradedHeap_leaf (compress : Compression) (leaves : DigestTape) (i : Index) :
    gradedHeap compress leaves (LENGTH + i.val) = leaves i := by
  have hi := i.isLt
  rw [gradedHeap, dite_eq_right (show ¬(0 < LENGTH + i.val ∧ LENGTH + i.val < LENGTH) by omega),
    dite_eq_left (show LENGTH ≤ LENGTH + i.val ∧ LENGTH + i.val < 2 * LENGTH by omega)]
  exact congrArg leaves (Fin.ext (Nat.add_sub_cancel_left (n := LENGTH) (m := i.val)))

/-! ### The split codec (verbatim from C5) -/

/-- Field width of the sibling at `level` (the sibling node has height `level`). -/
def levelWidth (level : Nat) : Nat :=
  if level ≤ 1 then 256 else if level ≤ 5 then 240 else if level ≤ 8 then 238
  else if level ≤ 10 then 235 else if level ≤ 12 then 233 else if level = 13 then 231 else 230

/-- Field width of a cap-frontier node: height 15–16 nodes are `[256, 1024)`. -/
def capWidth (node : Nat) : Nat := if 256 ≤ node then 230 else 238

/-- Serialization word order under `drop22_23`: for truncated fields (`192 ≤ w < 256`),
words 2 and 3 are swapped so Section A carries `[W0, W1, W3]` and Section B carries `W2[0..w-192)`. -/
def encodeVal (w : Nat) (value : Digest) : Digest :=
  if 192 ≤ w ∧ w < 256 then swapW23 value else value

/-- The `w` serialized bits of a value, least significant first. -/
def fieldBits (w : Nat) (value : Digest) : List Bool := (List.range w).map (encodeVal w value).getLsbD

/-- Section A part of a field: its `64 ⌊w/64⌋` aligned low bits. -/
def wordPart (w : Nat) (value : Digest) : List Bool := (fieldBits w value).take (64 * (w / 64))

/-- Section B part of a field: the remaining `w mod 64` bits. -/
def restPart (w : Nat) (value : Digest) : List Bool := (fieldBits w value).drop (64 * (w / 64))

/-- One byte from up to eight bits, least significant first; missing bits are zero. -/
def byteOfBits (bits : List Bool) : Byte :=
  BitVec.ofNat 8 ((List.range 8).foldl (fun acc i => if bits.getD i false then acc + 2 ^ i else acc) 0)

/-- Little-endian bytes of a bit string, zero-padded to a whole byte. -/
def bitsToBytes (bits : List Bool) : List Byte :=
  (List.range ((bits.length + 7) / 8)).map fun j => byteOfBits (bits.drop (8 * j))

/-- The cap group (height-15 heap address) of a position. -/
def c4Group (index : Index) : Nat := (LENGTH + index.val) / 2 ^ 15

/-- The sixteen fields of one opened position: the salt and the siblings at levels 0–14. -/
def positionFields (heap : Nat → Digest) (index : Index) (salt : BitVec 128) : List (Nat × Digest) :=
  (128, salt.setWidth 256) ::
    (List.range 15).map fun level => (levelWidth level, heap (((LENGTH + index.val) / 2 ^ level) ^^^ 1))

/-- The split-codec proof of the candidate (C4 `ref_encode`), verbatim from C5. -/
def c4Proof (heap : Nat → Digest) (positions : Positions) (salts : OpenedSalts positions) : Proof :=
  if positions.card = 0 then []
  else
    let ordered := positions.attach.sort (fun i j => i.val ≤ j.val)
    let frontier := capFrontierNodes (ordered.map (c4Group ∘ Subtype.val)) 1 9
    let fields := ordered.flatMap (fun index => positionFields heap index.val (salts index)) ++
      frontier.map (fun node => (capWidth node, heap node))
    bitsToBytes (fields.flatMap fun f => wordPart f.1 f.2) ++
      bitsToBytes (fields.flatMap fun f => restPart f.1 f.2)

/-- Section A then section B of a field list. -/
def encodeFields (fields : List (Nat × Digest)) : Proof :=
  bitsToBytes (fields.flatMap fun f => wordPart f.1 f.2) ++
    bitsToBytes (fields.flatMap fun f => restPart f.1 f.2)

/-- The cap groups of the sorted positions. -/
def sortedGroups (positions : Positions) : List Nat :=
  (positions.attach.sort (fun i j => i.val ≤ j.val)).map (c4Group ∘ Subtype.val)

theorem c4Proof_eq (heap : Nat → Digest) (positions : Positions) (salts : OpenedSalts positions) :
    c4Proof heap positions salts =
      if positions.card = 0 then []
      else encodeFields ((positions.attach.sort (fun i j => i.val ≤ j.val)).flatMap
          (fun index => positionFields heap index.val (salts index)) ++
        (capFrontierNodes (sortedGroups positions) 1 9).map (fun node => (capWidth node, heap node))) :=
  rfl

/-- **The corrected C4 transcript builder**: commitment `gradedHeap 1`, proof `c4Proof`. Its inputs
are exactly those of a `TranscriptBuilder` (no additional private input). -/
def c4Builder : TranscriptBuilder := fun compress positions salts leaves =>
  let heap := gradedHeap compress leaves
  (heap 1, c4Proof heap positions salts)

/-! ### Hiding, re-established for the corrected builder -/

theorem hiding_error_eq :
    HIDING_ERROR = fun (_ budget : Nat) => min 1 (((budget : ℝ) + 1) / 2 ^ 120) := by
  funext q t
  rfl

/-- **Hiding of the graded candidate (corrected tags), from its transcript refinement.** -/
theorem c8_hiding_of_refines (scheme : Scheme) (refines : C3PTranscriptRefines scheme c4Builder) :
    scheme.Hiding HIDING_ERROR := by
  rw [hiding_error_eq]
  exact scheme_hiding_of_c3p_transcript scheme c4Builder refines

/-! ### Phase B: the trapdoor reference encoder and the level-0 sibling source -/

/-- The sibling leaf of a position. -/
def mate (index : Index) : Index :=
  ⟨index.val ^^^ 1, Nat.xor_lt_two_pow (n := 24) index.isLt (by decide)⟩

theorem leaf_mate_node (i : Nat) (hi : i < LENGTH) : (LENGTH + i) ^^^ 1 = LENGTH + (i ^^^ 1) := by
  have hL : LENGTH = 16777216 := rfl
  by_cases e : i % 2 = 0
  · have a : (LENGTH + i) % 2 = 0 := by omega
    rw [Nat.xor_one_of_even (Nat.even_iff.mpr a), Nat.xor_one_of_even (Nat.even_iff.mpr e)]; omega
  · have a : (LENGTH + i) % 2 = 1 := by omega
    have e' : i % 2 = 1 := by omega
    rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr a), Nat.xor_one_of_odd (Nat.odd_iff.mpr e')]; omega

/-- The seventeen fields as `ref_encode` reads them from a trapdoor: the salt recovered by inverse
permutation of the position's stored reply (`c3pSaltField` of its layout), the level-0 sibling from the
mate's stored reply (its digest window), the levels 1–15 from the stored heap. -/
def tdPositionFields (td : Nat → Digest) (reply : Index → Block) (inv : Block → Block) (index : Index) :
    List (Nat × Digest) :=
  (128, (c3pSaltField (c3pSide index) (inv (reply index))).setWidth 256) ::
    (List.range 15).map fun level => (levelWidth level,
      if level = 0 then c3pDigestWindow (mate index) (reply (mate index))
      else td (((LENGTH + index.val) / 2 ^ level) ^^^ 1))

/-- **The trapdoor reference encoder** (C4 `ref_encode`, `emu/ref.h`): heap node `n` at `td n`,
the permutation reply of leaf `i` at `reply i`, salts by inverse permutation. -/
def tdProof (td : Nat → Digest) (reply : Index → Block) (inv : Block → Block) (positions : Positions) : Proof :=
  if positions.card = 0 then []
  else
    encodeFields ((positions.attach.sort (fun i j => i.val ≤ j.val)).flatMap
        (fun index => tdPositionFields td reply inv index.val) ++
      (capFrontierNodes (sortedGroups positions) 1 9).map (fun node => (capWidth node, td node)))

/-- The honest permutation input of leaf `i`. -/
def honestInput (compress : Compression) (message : Message) (salts : CompleteSaltTape) (i : Index) : Block :=
  c3pPermInput compress i (saltWords (salts i)) (messageWords message i)

/-- Salt recovery: the salt field of an honest permutation input is the leaf's salt. -/
theorem salt_of_input (compress : Compression) (message : Message) (salts : CompleteSaltTape) (i : Index) :
    c3pSaltField (c3pSide i) (honestInput compress message salts i) = salts i := by
  unfold honestInput c3pPermInput
  by_cases even : c3pEven i
  · rw [c3p_side_even even, c3p_salt_field_even_words]
    obtain ⟨h1, h0⟩ := c3p_even_salt_words compress i even (saltWords (salts i)) (messageWords message i)
    rw [h1, h0]
    exact c3p_salt_words (salts i)
  · rw [c3p_side_odd even, c3p_salt_field_odd_words]
    obtain ⟨h1, h0⟩ := c3p_odd_salt_words compress i even (saltWords (salts i)) (messageWords message i)
    rw [h1, h0]
    exact c3p_salt_words (salts i)

/-- **H4, level-0 sibling source (specification level).** In an honest commitment the digest-tape
value that `c4Proof` reads for the level-0 sibling is the digest window of the mate's permutation
reply, which is what `ref_encode` and the opener read from the stored reply. -/
theorem level0_sibling (compress : Compression) (p : BiPermutation Block) (message : Message)
    (salts : CompleteSaltTape) (i : Index) :
    gradedHeap compress (c3pFullLeafDigests compress p message salts) (((LENGTH + i.val) / 2 ^ 0) ^^^ 1) =
      c3pDigestWindow (mate i) (p.forward (honestInput compress message salts (mate i))) := by
  rw [pow_zero, Nat.div_one, leaf_mate_node i.val i.isLt]
  exact gradedHeap_leaf compress _ (mate i)

/-- The trapdoor holds the honest values at every address the encoder reads: heap nodes
`1 … LENGTH-1` and every leaf's permutation reply. -/
structure HonestTrapdoor (compress : Compression) (p : BiPermutation Block) (message : Message)
    (salts : CompleteSaltTape) (td : Nat → Digest) (reply : Index → Block) : Prop where
  heap : ∀ n, 0 < n → n < LENGTH → td n = gradedHeap compress (c3pFullLeafDigests compress p message salts) n
  replies : ∀ i, reply i = p.forward (honestInput compress message salts i)

theorem level_node_pos (i : Nat) (hi : i < LENGTH) (level : Nat) (h1 : 1 ≤ level) (h2 : level < 16) :
    0 < ((LENGTH + i) / 2 ^ level) ^^^ 1 ∧ ((LENGTH + i) / 2 ^ level) ^^^ 1 < LENGTH := by
  have hL : LENGTH = 16777216 := rfl
  have q24 : (2 : Nat) ^ 24 = 16777216 := by norm_num
  have q25 : (2 : Nat) ^ 25 = 33554432 := by norm_num
  have lo : 2 ^ (24 - level) ≤ (LENGTH + i) / 2 ^ level := by
    rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, show 24 - level + level = 24 by omega]
    omega
  have up : (LENGTH + i) / 2 ^ level < 2 ^ (25 - level) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 25 - level + level = 25 by omega]
    omega
  have p9 : 512 ≤ 2 ^ (24 - level) :=
    calc 512 = 2 ^ 9 := by norm_num
      _ ≤ 2 ^ (24 - level) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p24 : 2 ^ (25 - level) ≤ 16777216 :=
    calc 2 ^ (25 - level) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 16777216 := q24
  generalize (LENGTH + i) / 2 ^ level = x at lo up ⊢
  rcases Nat.even_or_odd x with e | o
  · have e' := Nat.even_iff.mp e
    rw [Nat.xor_one_of_even e]; constructor <;> omega
  · have o' := Nat.odd_iff.mp o
    rw [Nat.xor_one_of_odd o]; constructor <;> omega

/-- Every cap-frontier node lies in `[1, 1024)` (invariant `(node + 1) · 2^height ≤ 1024`). -/
theorem frontier_range (groups : List Nat) : ∀ (height node : Nat), 1 ≤ node →
    (node + 1) * 2 ^ height ≤ 1024 → ∀ n ∈ capFrontierNodes groups node height, 0 < n ∧ n < 1024
  | 0, node, h1, h2, n, hn => by
    simp only [capFrontierNodes] at hn
    split at hn
    · simp at hn
    · simp only [List.mem_singleton] at hn
      subst hn
      simp only [pow_zero, Nat.mul_one] at h2
      omega
  | height + 1, node, h1, h2, n, hn => by
    simp only [capFrontierNodes] at hn
    split at hn
    · have e : (node + 1) * 2 ^ (height + 1) = (2 * node + 1 + 1) * 2 ^ height := by rw [pow_succ]; ring
      have e2 : (2 * node + 1) * 2 ^ height ≤ (2 * node + 1 + 1) * 2 ^ height :=
        Nat.mul_le_mul_right _ (by omega)
      rcases List.mem_append.mp hn with l | r
      · exact frontier_range groups height (2 * node) (by omega) (by omega) n l
      · exact frontier_range groups height (2 * node + 1) (by omega) (by omega) n r
    · simp only [List.mem_singleton] at hn
      subst hn
      have : n + 1 ≤ (n + 1) * 2 ^ (height + 1) := Nat.le_mul_of_pos_right _ (by positivity)
      omega

/-- **The trapdoor encoder computes the specification proof.** For an honest trapdoor, the fields
`ref_encode` reads (recovered salt, mate's reply window, stored heap) are those of `c4Proof` over the
honest heap with the opened salts. -/
theorem tdPositionFields_honest (compress : Compression) (p : BiPermutation Block) (message : Message)
    (salts : CompleteSaltTape) (td : Nat → Digest) (reply : Index → Block)
    (honest : HonestTrapdoor compress p message salts td reply) (i : Index) :
    tdPositionFields td reply p.inverse i =
      positionFields (gradedHeap compress (c3pFullLeafDigests compress p message salts)) i (salts i) := by
  unfold tdPositionFields positionFields
  rw [honest.replies i, p.leftInverse, salt_of_input]
  congr 1
  refine List.map_congr_left fun level hl => ?_
  have hl' := List.mem_range.mp hl
  by_cases l0 : level = 0
  · subst l0
    rw [ite_eq_left rfl, honest.replies (mate i), level0_sibling]
  · rw [ite_eq_right l0]
    obtain ⟨a, b⟩ := level_node_pos i.val i.isLt level (by omega) (by omega)
    rw [honest.heap _ a b]

theorem tdProof_honest (compress : Compression) (p : BiPermutation Block) (message : Message)
    (salts : CompleteSaltTape) (td : Nat → Digest) (reply : Index → Block)
    (honest : HonestTrapdoor compress p message salts td reply) (positions : Positions) :
    tdProof td reply p.inverse positions =
      c4Proof (gradedHeap compress (c3pFullLeafDigests compress p message salts)) positions
        (fun index => salts index.val) := by
  rw [c4Proof_eq]
  unfold tdProof
  split_ifs with hc
  · rfl
  · congr 2
    · congr 1
      funext index
      exact tdPositionFields_honest compress p message salts td reply honest index.val
    · refine List.map_congr_left fun node hn => ?_
      obtain ⟨a, b⟩ := frontier_range (sortedGroups positions) 9 1 le_rfl (by norm_num) node hn
      rw [honest.heap node a (by have : LENGTH = 16777216 := rfl; omega)]

/-- **H4 at the specification level, as a builder statement**: the honest transcript view of the
corrected builder has the trapdoor encoder's proof. -/
theorem honest_view_proof (compress : Compression) (p : BiPermutation Block) (message : Message)
    (positions : Positions) (salts : CompleteSaltTape) (td : Nat → Digest) (reply : Index → Block)
    (honest : HonestTrapdoor compress p message salts td reply) :
    (c3pHonestView c4Builder compress p message positions salts).2 = tdProof td reply p.inverse positions := by
  exact (tdProof_honest compress p message salts td reply honest positions).symm

/-! ### Frozen-schedule sanity facts (checked by evaluation) -/

theorem hardIndex_frozen :
    [256, 511, 512, 1023, 1024, 2047, 2048, 4095, 4096, 8191, 8192, 16383, 16384, 32767, 32768, 65535].map
      (fun n => (k (hardIndex n), b (hardIndex n))) =
    [(17,230), (17,230), (17,230), (17,230), (12,231), (12,231), (12,231), (12,231),
     (12,231), (12,231), (6,233), (6,233), (6,233), (6,233), (3,235), (3,235)] := by decide

theorem levelWidth_frozen :
    (List.range 16).map levelWidth = [256, 256, 240, 240, 240, 240, 238, 238, 238, 235, 235, 233, 233, 231, 230, 230] := by
  decide

/-- The record of one position carries `52` aligned words and `613` remainder bits. -/
theorem position_field_split :
    ((128 :: (List.range 16).map levelWidth).map (fun w => w / 64)).sum = 52 ∧
      ((128 :: (List.range 16).map levelWidth).map (fun w => w % 64)).sum = 613 := by decide

/-- The sixteen fields of one opened position with a 128-bit salt (historical name retained). -/
def positionFields120 (heap : Nat → Digest) (index : Index) (salt : BitVec 128) : List (Nat × Digest) :=
  (128, salt.setWidth 256) ::
    (List.range 15).map fun level => (levelWidth level, heap (((LENGTH + index.val) / 2 ^ level) ^^^ 1))

/-- The split-codec proof of the 128-bit salt candidate. -/
def c4Proof120 (heap : Nat → Digest) (positions : Positions)
    (salts : {i : Index // i ∈ positions} → BitVec 128) : Proof :=
  if positions.card = 0 then []
  else
    let ordered := positions.attach.sort (fun i j => i.val ≤ j.val)
    let frontier := capFrontierNodes (ordered.map (c4Group ∘ Subtype.val)) 1 9
    let fields := ordered.flatMap (fun index => positionFields120 heap index.val (salts index)) ++
      frontier.map (fun node => (capWidth node, heap node))
    bitsToBytes (fields.flatMap fun f => wordPart f.1 f.2) ++
      bitsToBytes (fields.flatMap fun f => restPart f.1 f.2)

theorem c4Proof120_eq (heap : Nat → Digest) (positions : Positions)
    (salts : {i : Index // i ∈ positions} → BitVec 128) :
    c4Proof120 heap positions salts =
      if positions.card = 0 then []
      else encodeFields ((positions.attach.sort (fun i j => i.val ≤ j.val)).flatMap
          (fun index => positionFields120 heap index.val (salts index)) ++
        (capFrontierNodes (sortedGroups positions) 1 9).map (fun node => (capWidth node, heap node))) :=
  rfl

/-- The 128-bit salt C4 transcript builder. -/
def c4Builder120 : Compression → (positions : Positions) →
    ({i : Index // i ∈ positions} → BitVec 128) → DigestTape → Commitment × Proof :=
  fun compress positions salts leaves =>
    let heap := gradedHeap compress leaves
    (heap 1, c4Proof120 heap positions salts)

/-- The 128-bit salt record of one position carries `49` aligned words and `575` remainder bits. -/
theorem position_field_split120 :
    ((128 :: (List.range 15).map levelWidth).map (fun w => w / 64)).sum = 49 ∧
      ((128 :: (List.range 15).map levelWidth).map (fun w => w % 64)).sum = 575 := by decide

#print axioms c8_hiding_of_refines
#print axioms tdProof_honest
#print axioms honest_view_proof

end GradedParent.C8
