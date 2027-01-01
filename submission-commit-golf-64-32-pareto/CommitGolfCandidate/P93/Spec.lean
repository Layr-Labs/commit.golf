import CommitGolfCandidate.GradedReference.C8Spec
import CommitGolfCandidate.C18.Leaf
import CommitGolfCandidate.C18.CapSpec

/-! # P93 — reference specification

P93 = R1 (`C8.gradedHeap`, `C8.c4Builder120`, `C18.honestView`) with

* the hardening schedule `k = 3,6,6,12,12,12,17,17`, stored widths `b = 235,233,233,231,231,231,230,230`
  at parent heights `9 … 16` (`k93`, `b93`; tags unchanged, `C2.T.firstTag`/`contTag`);
* sibling field widths, levels `0 … 14`: `256,256,240,240,240,240,238,238,238,235,233,233,231,231,231`
  (`levelWidth93`); 230 bits at heights 15–16, 238 at height 17, 256 for cap nodes (`capW93`);
* the 6/5/5 permutation cap above height 17 (`capWindow`, `capNode`, `heap93`): the 128 height-17
  nodes (heap `128 + c`, stored by `narrowStore` exactly as in R1) feed 22 windows (`T_j`, level 1,
  children `128 + 6j … 128 + 6j + 5`), then 5 windows (`U_k`, level 2, children `T_{5k} … T_{5k+4}`),
  then the root window (level 3, children `U_0 … U_4`). Missing children are zero.
  A cap node is the low 256 bits (bytes `0..32`) of the forward permutation of its window.
  Trapdoor slots: `T_j` at node `32 + j`, `U_k` at node `16 + k`, root at node `1`.

Window layout (200 bytes, little endian; 64-bit words `0 … 24`): words `0 … 19` = children `c0 … c4`
(four words each), word 20 = `c5.w0`, word 21 = `2^(level-1) << 48` (i.e. `(1,2,4) << 48` for levels
1,2,3), word 22 = `c5.w1`, word 23 = `c5.w3`, word 24 = `c5.w2`.

The proof (`c4Proof93`) is the R1 split codec: the sorted records (salt 128 + levels 0–14 with
`levelWidth93`), then `CapSpec.capFrontier655` of the records' height-15 groups with widths `capW93`.
The transcript builder now also receives the forward permutation (`TranscriptBuilder93`). -/

namespace GradedParent.P93
open CommitGolf GradedParent GradedParent.C2.T GradedParent.C2.T.Rows GradedParent.C8 GradedParent.C4
open GradedTwoPermutation.Sampling

set_option autoImplicit false

/-! ### Schedule -/

/-- Hardened chain length at parent height `9 + h`. -/
def k93 (h : H) : Nat := match h.val with
  | 0 => 3 | 1 => 6 | 2 => 6 | 3 => 12 | 4 => 12 | 5 => 12 | _ => 17

/-- Stored width at parent height `9 + h`. -/
def b93 (h : H) : Nat := match h.val with
  | 0 => 235 | 1 => 233 | 2 => 233 | 3 => 231 | 4 => 231 | 5 => 231 | _ => 230

theorem k93_pos (h : H) : 0 < k93 h := by fin_cases h <;> decide
theorem k93_ge_three (h : H) : 3 ≤ k93 h := by fin_cases h <;> decide
theorem b93_ge (h : H) : 230 ≤ b93 h := by fin_cases h <;> decide
theorem b93_le (h : H) : b93 h ≤ 235 := by fin_cases h <;> decide
theorem hardened_calls93 : (∑ h : H, k93 h) = 85 := by decide

/-- Sibling field width at `level` (sibling node height `level`). -/
def levelWidth93 (level : Nat) : Nat :=
  if level ≤ 1 then 256 else if level ≤ 5 then 240 else if level ≤ 8 then 238
  else if level = 9 then 235 else if level ≤ 11 then 233 else if level ≤ 14 then 231 else 230

theorem levelWidth93_frozen :
    (List.range 15).map levelWidth93 =
      [256, 256, 240, 240, 240, 240, 238, 238, 238, 235, 233, 233, 231, 231, 231] := by decide

/-- A hardened sibling's field width is its stored width. -/
theorem levelWidth93_b93 : ∀ h : H, h.val < 6 → levelWidth93 (9 + h.val) = b93 h := by decide

/-- Field width of a cap-frontier node (CapSpec `cw`): 230 at heights 15–16, 238 at height 17,
256 for `T_j`/`U_k`. -/
def capW93 : Nat → Nat := cw 230 238 256

/-- The P93 record: `49` aligned words and `572` remainder bits. -/
theorem position_field_split93 :
    ((128 :: (List.range 15).map levelWidth93).map (fun w => w / 64)).sum = 49 ∧
      ((128 :: (List.range 15).map levelWidth93).map (fun w => w % 64)).sum = 572 := by decide

/-! ### The binary part of the heap (nodes `≥ 128`) -/

/-- Stored value at a hardened height under `drop22_23`, with the P93 widths. -/
def hardStore93 (h : H) (final : State) : State := swapW23 (BitVec.ofNat 256 (low (b93 h) final))

/-- A P93 hardened parent: `C(first h l r)`, then `k93 h - 1` continuations, stored as `b93 h` bits. -/
def hardParent93 (compress : Compression) (h : H) (left right : Digest) : Digest :=
  hardStore93 h (chainFrom compress h (k93 h - 1) (compress (first h (c238 left) (c238 right))))

/-- The graded binary heap with the P93 schedule (as `C8.gradedHeap`, only `hardParent` changes).
Only nodes `≥ 128` (heights `≤ 17`) are used by P93. -/
def gradedHeap93 (compress : Compression) (leaves : DigestTape) (node : Nat) : Digest :=
  if branch : 0 < node ∧ node < LENGTH then
    if 256 ≤ node ∧ node < 65536 then
      hardParent93 compress (hardIndex node) (gradedHeap93 compress leaves (2 * node))
        (gradedHeap93 compress leaves (2 * node + 1))
    else
      if node < LENGTH / 2 then
        if node < 524288 then
          narrowStore
            (combine compress (gradedHeap93 compress leaves (2 * node)) (gradedHeap93 compress leaves (2 * node + 1)))
        else
          wideStore
            (combine compress (gradedHeap93 compress leaves (2 * node)) (gradedHeap93 compress leaves (2 * node + 1)))
      else
        combine compress (gradedHeap93 compress leaves (2 * node)) (gradedHeap93 compress leaves (2 * node + 1))
  else if leaf : LENGTH ≤ node ∧ node < 2 * LENGTH then leaves ⟨node - LENGTH, by omega⟩
  else 0
termination_by 2 * LENGTH - node
decreasing_by all_goals omega

theorem gradedHeap93_leaf (compress : Compression) (leaves : DigestTape) (i : Index) :
    gradedHeap93 compress leaves (LENGTH + i.val) = leaves i := by
  have hi := i.isLt
  rw [gradedHeap93, dite_eq_right (show ¬(0 < LENGTH + i.val ∧ LENGTH + i.val < LENGTH) by omega),
    dite_eq_left (show LENGTH ≤ LENGTH + i.val ∧ LENGTH + i.val < 2 * LENGTH by omega)]
  exact congrArg leaves (Fin.ext (Nat.add_sub_cancel_left (n := LENGTH) (m := i.val)))

/-! ### The 6/5/5 permutation cap -/

/-- 64-bit word `n` (bits `[64n, 64n+64)`, bytes `[8n, 8n+8)`) of a digest. -/
def w64 (d : Digest) (n : Nat) : BitVec 64 := d.extractLsb' (64 * n) 64

/-- The level constant of cap level `1, 2, 3`: `(1, 2, 4) << 48`. -/
def capConst (level : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ (level - 1) * 2 ^ 48)

/-- Child `i` of a window (zero when missing). -/
def capChild (cs : List Digest) (i : Nat) : Digest := cs.getD i 0

/-- **The 200-byte cap window** of cap level `level ∈ {1,2,3}` with children `cs` (at most six):
`c0 … c4 | c5.w0 | const | c5.w1 | c5.w3 | c5.w2` (low bits first). -/
def capWindow (level : Nat) (cs : List Digest) : Block :=
  BitVec.cast (show 64 + 64 + 64 + 64 + 64 + 256 + 256 + 256 + 256 + 256 = PERMUTATION_WIDTH from rfl)
    (w64 (capChild cs 5) 2 ++ w64 (capChild cs 5) 3 ++ w64 (capChild cs 5) 1 ++ capConst level ++
      w64 (capChild cs 5) 0 ++ capChild cs 4 ++ capChild cs 3 ++ capChild cs 2 ++ capChild cs 1 ++
      capChild cs 0)

/-- **A cap node**: the first 256 bits of the forward permutation of its window. -/
def capNode (perm : Block → Block) (level : Nat) (cs : List Digest) : Digest :=
  (perm (capWindow level cs)).extractLsb' 0 256

/-- `T_j` (`j < 22`, slot `32 + j`): level 1 over the height-17 nodes `128 + c`, `c ∈ tChildren j`. -/
def tNode (compress : Compression) (perm : Block → Block) (leaves : DigestTape) (j : Nat) : Digest :=
  capNode perm 1 ((tChildren j).map fun c => gradedHeap93 compress leaves (128 + c))

/-- `U_k` (`k < 5`, slot `16 + k`): level 2 over `T_j`, `j ∈ uChildren k`. -/
def uNode (compress : Compression) (perm : Block → Block) (leaves : DigestTape) (k : Nat) : Digest :=
  capNode perm 2 ((uChildren k).map (tNode compress perm leaves))

/-- The root (slot 1): level 3 over `U_0 … U_4`. -/
def rootNode (compress : Compression) (perm : Block → Block) (leaves : DigestTape) : Digest :=
  capNode perm 3 ((List.range 5).map (uNode compress perm leaves))

/-- **The P93 heap** as stored in the trapdoor: nodes `≥ 128` are the binary graded heap,
`32 + j` is `T_j`, `16 + k` is `U_k`, node `1` the root; every other address reads zero. -/
def heap93 (compress : Compression) (perm : Block → Block) (leaves : DigestTape) (node : Nat) : Digest :=
  if 128 ≤ node then gradedHeap93 compress leaves node
  else if 32 ≤ node ∧ node < 54 then tNode compress perm leaves (node - 32)
  else if 16 ≤ node ∧ node < 21 then uNode compress perm leaves (node - 16)
  else if node = 1 then rootNode compress perm leaves
  else 0

/-- The addresses of `heap93` that carry values. -/
def Slot93 (node : Nat) : Prop :=
  node = 1 ∨ (16 ≤ node ∧ node < 21) ∨ (32 ≤ node ∧ node < 54) ∨ 128 ≤ node

instance (node : Nat) : Decidable (Slot93 node) := by unfold Slot93; infer_instance

theorem heap93_high (compress : Compression) (perm : Block → Block) (leaves : DigestTape) (node : Nat)
    (h : 128 ≤ node) : heap93 compress perm leaves node = gradedHeap93 compress leaves node := by
  simp [heap93, h]

theorem heap93_leaf (compress : Compression) (perm : Block → Block) (leaves : DigestTape) (i : Index) :
    heap93 compress perm leaves (LENGTH + i.val) = leaves i := by
  rw [heap93_high _ _ _ _ (by have : LENGTH = 16777216 := rfl; omega), gradedHeap93_leaf]

theorem heap93_t (compress : Compression) (perm : Block → Block) (leaves : DigestTape) (j : Nat)
    (hj : j < 22) : heap93 compress perm leaves (32 + j) = tNode compress perm leaves j := by
  rw [heap93, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem heap93_u (compress : Compression) (perm : Block → Block) (leaves : DigestTape) (k : Nat)
    (hk : k < 5) : heap93 compress perm leaves (16 + k) = uNode compress perm leaves k := by
  rw [heap93, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem heap93_root (compress : Compression) (perm : Block → Block) (leaves : DigestTape) :
    heap93 compress perm leaves 1 = rootNode compress perm leaves := by
  simp [heap93]

/-! ### The split codec and the transcript builder -/

/-- The sixteen fields of one opened position: the salt and the siblings at levels 0–14. -/
def positionFields93 (heap : Nat → Digest) (index : Index) (salt : BitVec 128) : List (Nat × Digest) :=
  (128, salt.setWidth 256) ::
    (List.range 15).map fun level => (levelWidth93 level, heap (((LENGTH + index.val) / 2 ^ level) ^^^ 1))

/-- The frontier fields of the P93 cap (DFS pre-order, `CapSpec.capFrontier655`). -/
def frontierFields93 (heap : Nat → Digest) (positions : Positions) : List (Nat × Digest) :=
  (capFrontier655 (sortedGroups positions)).map (fun node => (capW93 node, heap node))

/-- **The P93 proof**: records in index order, then the cap frontier; section A then section B. -/
def c4Proof93 (heap : Nat → Digest) (positions : Positions)
    (salts : {i : Index // i ∈ positions} → BitVec 128) : Proof :=
  if positions.card = 0 then []
  else encodeFields ((positions.attach.sort (fun i j => i.val ≤ j.val)).flatMap
      (fun index => positionFields93 heap index.val (salts index)) ++ frontierFields93 heap positions)

/-- Transcript builders that may query the forward permutation (the cap needs it). -/
abbrev TranscriptBuilder93 := Compression → (Block → Block) → (positions : Positions) →
  GradedTwoPermutation.Sampling.C18.OpenedSalts120 positions → DigestTape → Commitment × Proof

/-- **The P93 transcript builder**: commitment = root of `heap93`, proof = `c4Proof93`. -/
def builder93 : TranscriptBuilder93 := fun compress perm positions salts leaves =>
  let heap := heap93 compress perm leaves
  (heap 1, c4Proof93 heap positions salts)

/-- The honest transcript view of a P93 builder (as `C18.honestView`, the builder also gets
`p.forward`). -/
def honestView93 (build : TranscriptBuilder93) : GradedTwoPermutation.Sampling.C18.TranscriptView120 :=
  fun c p msg pos salts =>
    build c p.forward pos (fun i => salts i.val)
      (fun i => GradedTwoPermutation.Sampling.C18.digest c p.forward i (messageWords msg i) (salts i))

theorem view93_eq (build : TranscriptBuilder93) (c : Compression) (p : BiPermutation Block)
    (msg : Message) (pos : Positions) (salts : GradedTwoPermutation.Sampling.C18.CompleteSaltTape120) :
    honestView93 build c p msg pos salts =
      build c p.forward pos (fun i => salts i.val)
        (fun i => GradedTwoPermutation.Sampling.C18.digest c p.forward i (messageWords msg i) (salts i)) := rfl

/-- The honest leaf-digest tape (as `C18.tape`). -/
def tape93 (c : Compression) (p : BiPermutation Block) (m : Message)
    (s : GradedTwoPermutation.Sampling.C18.CompleteSaltTape120) : DigestTape :=
  fun i => GradedTwoPermutation.Sampling.C18.digest c p.forward i (messageWords m i) (s i)

theorem view93_builder (c : Compression) (p : BiPermutation Block) (msg : Message) (pos : Positions)
    (salts : GradedTwoPermutation.Sampling.C18.CompleteSaltTape120) :
    honestView93 builder93 c p msg pos salts =
      (heap93 c p.forward (tape93 c p msg salts) 1,
        c4Proof93 (heap93 c p.forward (tape93 c p msg salts)) pos (fun i => salts i.val)) := rfl

/-- **The P93 view refinement** (R1's `Refinement`, `TranscriptRefinesView120 … (honestView c4Builder120)`). -/
abbrev Refinement93 (scheme : Scheme) : Prop :=
  GradedTwoPermutation.Sampling.C18.TranscriptRefinesView120 scheme (honestView93 builder93)

end GradedParent.P93
