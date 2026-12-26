import CommitGolfCandidate.TwoPermutationPinnedTranscript
import CommitGolfCandidate.TwoPermutationCheckerPaths
import CommitGolfCandidate.YGateFields

/-! # The Y leaf (Y-bin)

Leaf `i` of value `E` (256 bytes) with 120-bit salt `σ`:

* `q = C(E[0:64))`, `r = C(E[192:256))` (two compression calls);
* the permutation window `W` (200 bytes, little-endian bit order):
  `W = q[8:31) ‖ A ‖ r[0:31) ‖ B ‖ σ ‖ C ‖ E[64:192)` with tag bytes `A = i&255`, `B = (i>>8)&255`,
  `C = i>>16`, i.e. `wF W = fOf q`, `wG W = low248 r`, `wMid W = E[64:192)` in `YGateFields` terms;
* one permutation call, with the low word of `q` fed forward into the low word of the reply:
  `yReply = P(W) ⊕ (q[0:8) ‖ 0)`. Its low 240 bits are the leaf digest `masked (P W) q` of the Y gate.

The commitment writes the low 32 bytes of `yReply` into the leaf's heap slot and tags bytes 30..31 with
0xffff; the checker recomputes the same 240 bits from the opened value and salt. -/

namespace TwoPermutationPrototype.Sampling
open CommitGolf CommitGolfCandidate CommitGolfCandidate.YGate

/-- Compression input of `q`: bytes 0..63 of the value. -/
def yQKey (e : Entry) : BitVec 512 := e.extractLsb' 0 512
/-- Compression input of `r`: bytes 192..255 of the value. -/
def yRKey (e : Entry) : BitVec 512 := e.extractLsb' 1536 512
/-- Bytes 64..191 of the value: the last 128 bytes of the window. -/
def yMid (e : Entry) : BitVec 1024 := e.extractLsb' 512 1024

def yTagA (i : Index) : BitVec 8 := BitVec.ofNat 8 i.val
def yTagB (i : Index) : BitVec 8 := BitVec.ofNat 8 (i.val / 256)
def yTagC (i : Index) : BitVec 8 := BitVec.ofNat 8 (i.val / 65536)

/-- The 1600-bit permutation input. -/
def yWindow (i : Index) (salt : BitVec 120) (q r : BitVec 256) (mid : BitVec 1024) : BitVec 1600 :=
  mid ++ (yTagC i ++ (salt ++ (yTagB i ++ (low248 r ++ (yTagA i ++ fOf q)))))

/-- The feed-forward mask: the low 64 bits of `q`, zero above. -/
def yFeed (q : BitVec 256) : BitVec 1600 := (ffOf q).setWidth 1600

/-- The window of leaf `i` for value `e` and salt `salt` under the compression function `compress`. -/
def yInput (compress : Compression) (i : Index) (salt : BitVec 120) (e : Entry) : BitVec 1600 :=
  yWindow i salt (compress (yQKey e)) (compress (yRKey e)) (yMid e)

/-- The folded reply `P(W) ⊕ (q[0:8) ‖ 0)`: its low 32 bytes are the leaf's heap words (before the tag). -/
def yReply (perm : Block → Block) (compress : Compression) (i : Index) (salt : BitVec 120) (e : Entry) : Block :=
  BitVec.xor (perm (yInput compress i salt e)) (yFeed (compress (yQKey e)))

/-- The 120-bit salt carried by two little-endian words (the top byte of the second word is unused). -/
def ySaltOf (n : Words 2) : BitVec 120 := (n 1).setWidth 56 ++ n 0

/-- The value whose 32 little-endian words are `msg` (inverse of `entryWords`). -/
def yEntryOf (msg : Words 32) : Entry := BitVec.ofNat 2048 (∑ j : Fin 32, (msg j).toNat * 2 ^ (64 * j.val))

/-- The reply of the checker's leaf block for opened words `msg` and salt words `n`. -/
def yReplyW (perm : Block → Block) (compress : Compression) (i : Index) (n : Words 2) (msg : Words 32) : Block :=
  yReply perm compress i (ySaltOf n) (yEntryOf msg)

/-- Leaf digests of the honest Y tree as a 256-bit tape (the tree keeps the low 240 bits). -/
def yFullLeafDigests (p : BiPermutation Block) (compress : Compression) (message : Message)
    (salts : CompleteSaltTape) : DigestTape :=
  fun i => outputDigest (yReply p.forward compress i ((salts i).setWidth 120) (message i))

/-- The honest commitment and proof for the Y leaf. -/
def yHonestView (build : TranscriptBuilder) (compress : Compression) (p : BiPermutation Block)
    (message : Message) (positions : Positions) (salts : CompleteSaltTape) : Commitment × Proof :=
  build compress positions (fun index => salts index.val) (yFullLeafDigests p compress message salts)

/-- The three public rows of one Y leaf evaluation. -/
def yRows (perm : Block → Block) (compress : Compression) (i : Index) (salt : BitVec 120) (e : Entry) :
    List PublicRow :=
  [PublicRow.compression (yQKey e) (compress (yQKey e)), PublicRow.compression (yRKey e) (compress (yRKey e)),
   PublicRow.permutation (yInput compress i salt e) (perm (yInput compress i salt e))]

/-- Two recorded Y-leaf evaluations at one position with equal 240-bit digests and different values,
in row form (the joint-state form is `YGate.YLeafWitness`). -/
def YLeafRows (rows : List PublicRow) : Prop :=
  ∃ (perm : Block → Block) (compress : Compression) (index : Index) (salt₀ salt₁ : BitVec 120) (e₀ e₁ : Entry),
    (∀ row ∈ yRows perm compress index salt₀ e₀, row ∈ rows) ∧
    (∀ row ∈ yRows perm compress index salt₁ e₁, row ∈ rows) ∧
    leafDigestW 240 (yReply perm compress index salt₀ e₀) = leafDigestW 240 (yReply perm compress index salt₁ e₁) ∧
    e₀ ≠ e₁

theorem y_window_fields (i : Index) (salt : BitVec 120) (q r : BitVec 256) (mid : BitVec 1024) :
    wF (yWindow i salt q r mid) = fOf q ∧ wG (yWindow i salt q r mid) = low248 r ∧
      wMid (yWindow i salt q r mid) = mid := by
  unfold wF wG wMid yWindow
  refine ⟨?_,?_,?_⟩
  · rw [BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_append_eq_of_add_le (by decide),
      BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_append_eq_of_add_le (by decide),
      BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    exact BitVec.extractLsb'_append_eq_right
  · rw [BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_append_eq_of_add_le (by decide),
      BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    exact BitVec.extractLsb'_append_eq_left
  · exact BitVec.extractLsb'_append_eq_left

/-- `y_reply_digest` on plain bit vectors (the oracle types unfold to these widths). -/
private theorem reply_digest_bits (P : BitVec 1600) (Q : BitVec 256) :
    truncDigestW 240 ((BitVec.xor P ((Q.extractLsb' 0 64).setWidth 1600)).extractLsb' 0 256) =
      (P.extractLsb' 0 240 ^^^ (Q.extractLsb' 0 64).setWidth 240).setWidth 256 := by
  have fold : BitVec.xor P ((Q.extractLsb' 0 64).setWidth 1600) = P ^^^ (Q.extractLsb' 0 64).setWidth 1600 := rfl
  rw [fold]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  unfold truncDigestW
  rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, BitVec.testBit_toNat, BitVec.getLsbD_setWidth]
  by_cases low : k < 240
  · by_cases ff : k < 64
    · simp [low, ff, hk, show k < 1600 by omega]
    · simp [low, ff, hk, show k < 1600 by omega]
  · simp [low, hk]

theorem y_reply_digest (perm : Block → Block) (compress : Compression) (i : Index) (salt : BitVec 120) (e : Entry) :
    leafDigestW 240 (yReply perm compress i salt e) =
      (masked (perm (yInput compress i salt e)) (compress (yQKey e))).setWidth 256 :=
  reply_digest_bits (perm (yInput compress i salt e)) (compress (yQKey e))

private theorem y_digit_sum (x : Nat) : ∀ n : Nat,
    (∑ j : Fin n, (x >>> (64 * j.val)) % 2 ^ 64 * 2 ^ (64 * j.val)) = x % 2 ^ (64 * n)
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [y_digit_sum x n]
    have e : 2 ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by rw [← Nat.pow_add]; ring_nf
    rw [e, Nat.mod_mul, Nat.shiftRight_eq_div_pow]
    ring

theorem y_entry_of_words (e : Entry) : yEntryOf (entryWords e) = e := by
  apply BitVec.eq_of_toNat_eq
  have h := y_digit_sum e.toNat 32
  simp only [yEntryOf, entryWords, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat]
  rw [h]
  have lt : e.toNat < 2 ^ (64 * 32) := e.isLt
  rw [Nat.mod_eq_of_lt lt]
  exact Nat.mod_eq_of_lt e.isLt

/-- The opener's two salt words carry the low 120 bits of the 128-bit tape entry. -/
theorem y_salt_of_words (t : BitVec 128) : ySaltOf (saltWords t) = t.setWidth 120 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ySaltOf, saltWords, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', Fin.val_zero, Fin.val_one]
  by_cases h : i < 64
  · simp [h, hi]
  · have h1 : i - 64 < 56 := by omega
    have h2 : i - 64 < 64 := by omega
    have h3 : 64 + (i - 64) = i := by omega
    simp [h, h1, h2, h3, hi]

theorem y_keys_injective {e₀ e₁ : Entry} (ne : e₀ ≠ e₁) :
    yQKey e₀ ≠ yQKey e₁ ∨ yRKey e₀ ≠ yRKey e₁ ∨ yMid e₀ ≠ yMid e₁ := by
  by_contra hc
  simp only [not_or, not_not] at hc
  obtain ⟨hq, hr, hm⟩ := hc
  apply ne
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 2048 at hi
  by_cases h1 : i < 512
  · have e := congrArg (fun t => t.getLsbD i) hq
    simpa [yQKey, h1] using e
  · by_cases h2 : i < 1536
    · have e := congrArg (fun t => t.getLsbD (i - 512)) hm
      have l : i - 512 < 1024 := by omega
      have s : 512 + (i - 512) = i := by omega
      simpa [yMid, l, s] using e
    · have e := congrArg (fun t => t.getLsbD (i - 1536)) hr
      have l : i - 1536 < 512 := by omega
      have s : 1536 + (i - 1536) = i := by omega
      simpa [yRKey, l, s] using e

end TwoPermutationPrototype.Sampling
