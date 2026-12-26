import CommitGolfCandidate.ReconstructedYLeaf
import CommitGolfCandidate.TwoPermutationBindingLeaf
import RiscvZkvm.Rv64.Word

/-! # Lane Y leaf: the window and the reply word by word

The 25 words of the Y permutation window `yWindow` (low word first), the feed-forward fold of
`yReply` on the reply words, and the compression key as 8 little-endian words. -/

namespace CommitGolfCandidate.Reconstruction.YLeafBits
open CommitGolf CommitGolfCandidate.YGate TwoPermutationPrototype.Sampling TwoPermutationPrototype.RV64
open TwoPermutationPrototype (Words)
open RiscvZkvm.Rv64 (replaceByte)

set_option maxRecDepth 8192

/-! ## Words of a block -/

theorem block_eq_of_words (a b : BitVec 1600)
    (words : ∀ j : Fin 25, a.extractLsb' (64 * j.val) 64 = b.extractLsb' (64 * j.val) 64) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  have same := congrArg (fun chunk : BitVec 64 => chunk.getLsbD (bit % 64)) (words ⟨bit / 64, by omega⟩)
  have inner : bit % 64 < 64 := by omega
  have address : 64 * (bit / 64) + bit % 64 = bit := by omega
  simpa [inner, address] using same

theorem pack_eq (words : Words 25) (b : BitVec 1600)
    (h : ∀ j : Fin 25, words j = b.extractLsb' (64 * j.val) 64) : packBuffer words = b :=
  block_eq_of_words _ _ fun j => (packed_word words j).trans (h j)

/-! ## The top byte of a word -/

theorem replace_top (w : BitVec 64) (x : BitVec 8) (b : Nat) (hb : b < 64) :
    (replaceByte w 7 x).getLsbD b = if b < 56 then w.getLsbD b else x.getLsbD (b - 56) := by
  interval_cases b <;> simp [replaceByte]

/-- A tag byte on top of the last 56 bits of `y`. -/
theorem top_tag {n : Nat} (off : Nat) (x : BitVec 8) (y : BitVec n) (z : BitVec 64) (hn : off + 56 = n)
    (low : ∀ b < 56, z.getLsbD b = y.getLsbD (off + b)) :
    (x ++ y).extractLsb' off 64 = replaceByte z 7 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [replace_top z x b hb, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hb, Bool.true_and]
  by_cases h : b < 56
  · rw [if_pos h, if_pos (by omega), low b h]
  · rw [if_neg h, if_neg (by omega), show off + b - n = b - 56 by omega]

theorem nested {n : Nat} (x : BitVec n) {outer width start len : Nat} (room : start + len ≤ width) :
    (x.extractLsb' outer width).extractLsb' start len = x.extractLsb' (outer + start) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  have mid : start + i < width := by omega
  simp [mid, inside, Nat.add_assoc]

/-! ## The 25 words of the window -/

section window
variable (i : Index) (salt : BitVec 120) (q r : BitVec 256) (mid : BitVec 1024)

theorem yw_q (k : Nat) (hk : k < 2) :
    (yWindow i salt q r mid).extractLsb' (64*k) 64 = q.extractLsb' (64*(k+1)) 64 := by
  unfold yWindow
  rw [BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_append_eq_of_add_le (by omega),
    BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_append_eq_of_add_le (by omega),
    BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_append_eq_of_add_le (by omega)]
  unfold fOf
  rw [nested _ (by omega)]
  congr 1; omega

theorem yw_a : (yWindow i salt q r mid).extractLsb' 128 64 = replaceByte (q.extractLsb' 192 64) 7 (yTagA i) := by
  unfold yWindow
  rw [BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_append_eq_of_add_le (by omega),
    BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_append_eq_of_add_le (by omega),
    BitVec.extractLsb'_append_eq_of_add_le (by omega)]
  refine top_tag 128 _ _ _ (by decide) ?_
  intro b hb
  unfold fOf
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', decide_eq_true (show b < 64 by omega),
    decide_eq_true (show 128 + b < 184 by omega)]
  congr 2; omega

theorem yw_r (k : Nat) (lo : 3 ≤ k) (hk : k < 6) :
    (yWindow i salt q r mid).extractLsb' (64*k) 64 = r.extractLsb' (64*(k-3)) 64 := by
  unfold yWindow
  rw [BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_append_eq_of_add_le (by omega),
    BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_append_eq_of_add_le (by omega),
    BitVec.extractLsb'_append_eq_of_le (by omega)]
  unfold low248
  rw [nested _ (by omega)]
  congr 1; omega

theorem yw_b : (yWindow i salt q r mid).extractLsb' 384 64 = replaceByte (r.extractLsb' 192 64) 7 (yTagB i) := by
  unfold yWindow
  rw [BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_append_eq_of_add_le (by omega),
    BitVec.extractLsb'_append_eq_of_add_le (by omega)]
  refine top_tag 384 _ _ _ (by decide) ?_
  intro b hb
  rw [BitVec.getLsbD_append, if_neg (by omega)]
  unfold low248
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', decide_eq_true (show b < 64 by omega),
    decide_eq_true (show 384 + b - (8 + 184) < 248 by omega)]
  congr 2; omega

theorem yw_s : (yWindow i salt q r mid).extractLsb' 448 64 = salt.extractLsb' 0 64 := by
  unfold yWindow
  rw [BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_append_eq_of_add_le (by omega),
    BitVec.extractLsb'_append_eq_of_le (by omega)]

theorem yw_c (z : BitVec 64) (low : ∀ b < 56, z.getLsbD b = salt.getLsbD (64 + b)) :
    (yWindow i salt q r mid).extractLsb' 512 64 = replaceByte z 7 (yTagC i) := by
  unfold yWindow
  rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
  refine top_tag 512 _ _ _ (by decide) ?_
  intro b hb
  rw [low b hb, BitVec.getLsbD_append, if_neg (by omega)]
  congr 1; omega

theorem yw_mid (k : Nat) (lo : 9 ≤ k) (hk : k < 25) :
    (yWindow i salt q r mid).extractLsb' (64*k) 64 = mid.extractLsb' (64*(k-9)) 64 := by
  unfold yWindow
  rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
  congr 1; omega

end window

/-! ## The folded reply -/

theorem reply_feed (P : BitVec 1600) (q : BitVec 256) (k : Fin 25) :
    replyWords (BitVec.xor P (yFeed q)) k =
      if k.val = 0 then replyWords P k ^^^ ffOf q else replyWords P k := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have bound : 64 * k.val + b < 1600 := by have := k.isLt; omega
  have fold : BitVec.xor P (yFeed q) = P ^^^ yFeed q := rfl
  rw [fold]
  by_cases z : k.val = 0
  · rw [if_pos z]
    simp [replyWords, yFeed, ffOf, z, hb, bound, show b < 1600 by omega]
  · rw [if_neg z]
    simp [replyWords, yFeed, ffOf, hb, bound, show ¬ 64 * k.val + b < 64 by omega]

/-! ## Compression keys from words -/

/-- The compression input read from 8 consecutive words (low word first), as the syscall reads it. -/
def packKey (w : Words 8) : BitVec 512 :=
  (((w 7 ++ w 6) ++ w 5) ++ w 4) ++ (((w 3 ++ w 2) ++ w 1) ++ w 0)

/-- A 256-bit oracle answer as 4 little-endian words. -/
def digestWords (y : BitVec 256) : Words 4 := fun j => y.extractLsb' (64*j.val) 64

theorem packKey_slice {n : Nat} (e : BitVec n) (w : Words 8) (b : Nat)
    (h : ∀ k : Fin 8, w k = e.extractLsb' (64*(b+k.val)) 64) :
    packKey w = e.extractLsb' (64*b) 512 := by
  have h0 : w 0 = e.extractLsb' (64*(b+0)) 64 := h 0
  have h1 : w 1 = e.extractLsb' (64*(b+1)) 64 := h 1
  have h2 : w 2 = e.extractLsb' (64*(b+2)) 64 := h 2
  have h3 : w 3 = e.extractLsb' (64*(b+3)) 64 := h 3
  have h4 : w 4 = e.extractLsb' (64*(b+4)) 64 := h 4
  have h5 : w 5 = e.extractLsb' (64*(b+5)) 64 := h 5
  have h6 : w 6 = e.extractLsb' (64*(b+6)) 64 := h 6
  have h7 : w 7 = e.extractLsb' (64*(b+7)) 64 := h 7
  unfold packKey
  rw [h0, h1, h2, h3, h4, h5, h6, h7,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 64*(b+7) = 64*(b+6)+64 by omega),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 64*(b+6) = 64*(b+5)+64 by omega),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 64*(b+5) = 64*(b+4)+64 by omega),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 64*(b+3) = 64*(b+2)+64 by omega),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 64*(b+2) = 64*(b+1)+64 by omega),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 64*(b+1) = 64*(b+0)+64 by omega),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 64*(b+4) = 64*(b+0)+(64+64+64+64) by omega)]
  rfl

end CommitGolfCandidate.Reconstruction.YLeafBits
