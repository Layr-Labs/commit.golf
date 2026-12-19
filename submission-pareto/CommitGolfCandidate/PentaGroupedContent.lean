import CommitGolfCandidate.PentaGroupedEval
import CommitGolfCandidate.TwoPermutationPinnedWindows
import CommitGolfCandidate.TwoPermutationBindingLeaf
import CommitGolfCandidate.TwoPermutationPinnedCommitSpec
import CommitGolfCandidate.TwoPermutationProductionLeaf
import CommitGolfCandidate.TaggedPinnedBitLayout

/-! Memory semantics of one paired+linked leaf packet (loop packets and trailing leaf `2^24 - 1`). -/
namespace TwoPermutationPrototype.PentaGrouped
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling TwoPermutationPrototype.Quad.Commit
open TwoPermutationPrototype.RV64.PackedLeaves
open CommitGolfCandidate.Permutation.CounterSalt (coord firstLeaf input parts)
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2048

def callReply (o : Oracle) (m : Memory) (a : Nat) := o.permutation (packBuffer (window m a))

/-- A slot: A leaf first call `[w+7, w+32) → [w-25, w)`. -/
def aMem1 (o : Oracle) (m : Memory) (i : Nat) :=
  writeWindow m (msgWord i - 25) (replyWords (callReply o m (msgWord i + 7)))

/-- C leaf first call `[w+32, w+57) → [w+28, w+53)`. -/
def cFirst (o : Oracle) (m : Memory) (i : Nat) := callReply o (aMem1 o m i) (msgWord i + 32)
def aMem2 (o : Oracle) (m : Memory) (i : Nat) :=
  writeWindow (aMem1 o m i) (msgWord i + 28) (replyWords (cFirst o m i))

/-- Keyed head stores the C-leaf byte address at `keyWord`; linked head stores nothing. -/
def seededMem (o : Oracle) (m : Memory) (i : Nat) :=
  if keyed (i % 3740) then writeWord (aMem2 o m i) keyWord (wordAddress (msgWord i + 32)) else aMem2 o m i

/-- Generator source: key block (keyed head) or previous head's generator reply at `w - 336` (linked head). -/
def genSource (i : Nat) := if keyed (i % 3740) then keyWord else msgWord i - 336
def generated (o : Oracle) (m : Memory) (i : Nat) := callReply o (seededMem o m i) (genSource i)

/-- Generator reply at `[w+16, w+41)` and A tag at `w-5`. -/
def headMem (o : Oracle) (m : Memory) (i : Nat) :=
  writeWord (writeWindow (seededMem o m i) (msgWord i + 16) (replyWords (generated o m i)))
    (msgWord i - 5) (wordAddress (msgWord i - 7))

/-- C slot: tag (`x10` = `w+7`) at `w+9`. -/
def cMem (regs : Reg → Word) (m : Memory) (i : Nat) := writeWord m (msgWord i + 9) (regs .x10)

/-- Follower: first call `[w, w+25) → [w-4, w+21)`, tag at `w+9`. -/
def fMem1 (o : Oracle) (m : Memory) (i : Nat) :=
  writeWord (writeWindow m (msgWord i - 4) (replyWords (callReply o m (msgWord i)))) (msgWord i + 9)
    (wordAddress (msgWord i + 7))

/-- Follower: salt words into `w+7, w+8` (from memory for ranks `2..9`, from `x14, x15` for rank `10`). -/
def followerMem (o : Oracle) (regs : Reg → Word) (m : Memory) (i : Nat) : Memory :=
  if rank i ≤ 9 then
    writeWord (writeWord (fMem1 o m i) (msgWord i + 7) (fMem1 o m i (sourceWord i))) (msgWord i + 8)
      (writeWord (fMem1 o m i) (msgWord i + 7) (fMem1 o m i (sourceWord i)) (sourceWord i + 1))
  else
    writeWord (writeWord (fMem1 o m i) (msgWord i + 7) (regs .x14)) (msgWord i + 8) (regs .x15)

def preSecond (o : Oracle) (regs : Reg → Word) (m : Memory) (i : Nat) :=
  if rank i = 0 then headMem o m i else if rank i = 1 then cMem regs m i else followerMem o regs m i

def digestReply (o : Oracle) (regs : Reg → Word) (m : Memory) (i : Nat) :=
  callReply o (preSecond o regs m i) (secondWord i)

def packetMem (o : Oracle) (regs : Reg → Word) (m : Memory) (i : Nat) :=
  writeWindow (preSecond o regs m i) (leafWord i) (replyWords (digestReply o regs m i))

attribute [local irreducible] packBuffer writeWord writeWindow window

theorem plan_meaning (o : Oracle) (v : View) (i : Nat) :
    ((plan i).foldl (viewStep o) v).mem = packetMem o v.regs v.mem i := by
  have hr := rank_lt i
  by_cases r0 : rank i = 0
  · by_cases kd : keyed (i % 3740) = true <;> by_cases shift : rebase (i % 3740) <;>
      simp [plan, within_rank, within_period, eq_true r0, kd, shift, viewStep, View.reg, View.store, View.reply,
        packetMem, digestReply, preSecond, secondWord, headMem, generated, genSource, seededMem, aMem2, cFirst, aMem1, callReply]
  by_cases r1 : rank i = 1
  · by_cases shift : rebase (i % 3740) <;>
      simp [plan, within_rank, within_period, eq_false r0, eq_true r1, shift, viewStep, View.reg, View.store, View.reply,
        packetMem, digestReply, preSecond, secondWord, cMem, callReply]
  by_cases r8 : rank i ≤ 8
  · by_cases e8 : rank i = 8 <;> by_cases shift : rebase (i % 3740) <;>
      simp [plan, within_rank, within_period, eq_false r0, eq_false r1, eq_true r8, show rank i ≤ 9 by omega,
        e8, show ¬rank i = 10 by omega, shift, viewStep, View.reg, View.store, View.reply,
        packetMem, digestReply, preSecond, secondWord, followerMem, fMem1, callReply]
  · by_cases e9 : rank i = 9 <;> by_cases shift : rebase (i % 3740) <;>
      simp [plan, within_rank, within_period, eq_false r0, eq_false r1, eq_false r8, e9,
        show rank i ≤ 9 ↔ rank i = 9 by omega, show rank i = 10 ↔ ¬rank i = 9 by omega,
        shift, viewStep, View.reg, View.store, View.reply,
        packetMem, digestReply, preSecond, secondWord, followerMem, fMem1, callReply]

theorem trailing_plan_meaning (o : Oracle) (v : View) :
    (trailingPlan.foldl (viewStep o) v).mem = packetMem o v.regs v.mem 16777215 := by
  have hr0 : rank 16777215 ≠ 0 := by decide
  have hr1 : rank 16777215 ≠ 1 := by decide
  have hr9 : rank 16777215 ≤ 9 := by decide
  simp [trailingPlan, packetMem, digestReply, preSecond, secondWord, hr0, hr1, hr9, followerMem, fMem1,
    callReply, viewStep, View.reg, View.store, View.reply]

theorem plan_prefetch (o : Oracle) (v : View) (i : Nat) :
    (rank i = 8 →
      ((plan i).foldl (viewStep o) v).regs .x14 = preSecond o v.regs v.mem i (genWord i + 18) ∧
      ((plan i).foldl (viewStep o) v).regs .x15 = preSecond o v.regs v.mem i (genWord i + 19)) ∧
    (rank i ≠ 8 →
      ((plan i).foldl (viewStep o) v).regs .x14 = v.regs .x14 ∧
      ((plan i).foldl (viewStep o) v).regs .x15 = v.regs .x15) := by
  have hr := rank_lt i
  refine ⟨?_, ?_⟩
  · intro e8
    have r0 : rank i ≠ 0 := by omega
    have r1 : rank i ≠ 1 := by omega
    have r8 : rank i ≤ 8 := by omega
    have r9 : rank i ≤ 9 := by omega
    have n10 : rank i ≠ 10 := by omega
    by_cases shift : rebase (i % 3740) <;>
      simp [plan, within_rank, within_period, eq_false r0, eq_false r1, eq_true r8, eq_true e8, eq_true r9,
        eq_false n10, shift, viewStep, View.reg, View.store, View.reply, preSecond, followerMem, fMem1, callReply]
  · intro n8
    by_cases r0 : rank i = 0
    · by_cases kd : keyed (i % 3740) = true <;> by_cases shift : rebase (i % 3740) <;>
        simp [plan, within_rank, within_period, eq_true r0, kd, shift, viewStep, View.reg, View.store, View.reply]
    by_cases r1 : rank i = 1
    · by_cases shift : rebase (i % 3740) <;>
        simp [plan, within_rank, within_period, eq_false r0, eq_true r1, shift, viewStep, View.reg, View.store, View.reply]
    by_cases r8 : rank i ≤ 8
    · by_cases shift : rebase (i % 3740) <;>
        simp [plan, within_rank, within_period, eq_false r0, eq_false r1, eq_true r8, eq_false n8,
          show ¬rank i = 10 by omega, shift, viewStep, View.reg, View.store, View.reply]
    · by_cases e9 : rank i = 9 <;> by_cases shift : rebase (i % 3740) <;>
        simp [plan, within_rank, within_period, eq_false r0, eq_false r1, eq_false r8, e9,
          show rank i = 10 ↔ ¬rank i = 9 by omega, shift, viewStep, View.reg, View.store, View.reply]

theorem coordinate_first (i : Index) : firstLeaf (coord i).1 = i.val - rank i.val := by
  unfold firstLeaf coord rank
  dsimp only
  have small : i.val % 3740 / 11 < 340 := by omega
  rw [show (340 * (i.val / 3740) + i.val % 3740 / 11) / 340 = i.val / 3740 by omega,
    show (340 * (i.val / 3740) + i.val % 3740 / 11) % 340 = i.val % 3740 / 11 by omega]
  omega

theorem reply_pack (v : BitVec 1600) : packBuffer (replyWords v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  let j : Fin 25 := ⟨k / 64, by omega⟩
  have h := congrArg (fun w : BitVec 64 => w.getLsbD (k % 64)) (packed_word (replyWords v) j)
  have b : k % 64 < 64 := by omega
  unfold replyWords at h
  dsimp only [j] at h
  change ((packBuffer _).extractLsb' (64 * (k / 64)) 64).getLsbD (k % 64) =
    (v.extractLsb' (64 * (k / 64)) 64).getLsbD (k % 64) at h
  unfold replyWords
  simpa only [BitVec.getLsbD_extractLsb', b, decide_true, Bool.true_and, Nat.div_add_mod] using h

def keyBlock (key : BitVec 192) (j : Nat) : Word := key.extractLsb' (64 * (j - 1)) 64

/-- The generator input: word 0 is the counter `4096 + 256 * (firstLeaf + 1)` (the C leaf). -/
theorem input_word (idx : Index) (key : BitVec 192) (j : Fin 25) :
    replyWords (input (coord idx).1 key) j =
      (if j.val = 0 then wordAddress (msgWord (idx.val - rank idx.val + 1)) else keyBlock key j.val) := by
  unfold input replyWords
  have h := j.isLt
  by_cases zero : j.val = 0
  · simp only [zero, ite_true, Nat.mul_zero]
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 64 ≤ 256),
      BitVec.extractLsb'_append_eq_right]
    unfold Permutation.CounterSalt.ctr
    rw [coordinate_first]; unfold wordAddress msgWord; congr 1
    have : rank idx.val ≤ idx.val := by rw [rank_eq_mod]; exact Nat.mod_le _ _
    omega
  · rw [if_neg zero]
    by_cases low : j.val < 4
    · rw [BitVec.extractLsb'_append_eq_of_add_le (by omega : 64 * j.val + 64 ≤ 256),
          BitVec.extractLsb'_append_eq_of_le (by omega : 64 ≤ 64 * j.val)]
      unfold keyBlock; congr 1 <;> omega
    · rw [BitVec.extractLsb'_append_eq_of_le (by omega : 256 ≤ 64 * j.val)]
      unfold keyBlock
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hk, show 192 ≤ 64 * (j.val - 1) + k by omega]

def KeyIntact (m : Memory) (key : BitVec 192) := ∀ j, 0 < j → j < 25 → m (keyWord + j) = keyBlock key j

attribute [local semireducible] window writeWord writeWindow

theorem keyed_tile (i : Nat) : keyed (i % 3740) = true ↔ i % 3740 / 11 % 34 = 0 := by
  unfold keyed; rw [within_period]; simp

theorem generated_eq (o : Oracle) (m : Memory) (idx : Index) (key : BitVec 192)
    (intact : KeyIntact m key) (head : rank idx.val = 0) (kd : idx.val % 3740 / 11 % 34 = 0) :
    generated o m idx.val = o.permutation (input (coord idx).1 key) := by
  have kt : keyed (idx.val % 3740) = true := (keyed_tile _).2 kd
  unfold generated callReply genSource
  rw [if_pos kt]
  apply congrArg o.permutation
  rw [← reply_pack (input (coord idx).1 key)]
  apply congrArg packBuffer; funext j
  rw [input_word]; unfold seededMem; rw [if_pos kt]; unfold aMem2 aMem1 window writeWord writeWindow
  have v : idx.val < 16777216 := idx.isLt
  by_cases zero : j.val = 0
  · have e : msgWord (idx.val + 1) = msgWord idx.val + 32 := by unfold msgWord; omega
    simp [zero, head, e]
  · have far1 : ¬(msgWord idx.val - 25 ≤ keyWord + j.val ∧ keyWord + j.val < msgWord idx.val - 25 + 25) := by
      unfold msgWord keyWord saltWord; omega
    have far2 : ¬(msgWord idx.val + 28 ≤ keyWord + j.val ∧ keyWord + j.val < msgWord idx.val + 28 + 25) := by
      unfold msgWord keyWord saltWord; omega
    simp only [zero, ite_false, show keyWord + j.val ≠ keyWord by omega, far1, far2, dite_false]
    exact intact _ (by omega) j.isLt

theorem linked_big (i : Nat) (linked : i % 3740 / 11 % 34 ≠ 0) : 11 ≤ i % 3740 := by
  rcases Nat.lt_or_ge (i % 3740) 11 with h | h
  · exfalso; apply linked; rw [Nat.div_eq_of_lt h]
  · exact h

theorem linked_gen (i : Nat) (r0 : rank i = 0) (linked : i % 3740 / 11 % 34 ≠ 0) :
    genWord (i - 11) = msgWord i - 336 := by
  have big := linked_big i linked
  have i11 : 11 ≤ i := Nat.le_trans big (Nat.mod_le _ _)
  have r : rank (i - 11) = 0 := by rw [rank_eq_mod] at r0 ⊢; omega
  unfold genWord; rw [r]; unfold msgWord; omega

theorem generated_linked (o : Oracle) (m : Memory) (i : Nat) (R : BitVec 1600) (hi : i < 16777216)
    (r0 : rank i = 0) (linked : i % 3740 / 11 % 34 ≠ 0) (prev : window m (genWord (i - 11)) = replyWords R) :
    generated o m i = o.permutation R := by
  have i11 : 11 ≤ i := Nat.le_trans (linked_big i linked) (Nat.mod_le _ _)
  have low : 352 ≤ msgWord i := by unfold msgWord; omega
  rw [linked_gen i r0 linked] at prev
  have kt : ¬keyed (i % 3740) = true := fun h => linked ((keyed_tile i).1 h)
  unfold generated callReply genSource
  rw [if_neg kt]
  apply congrArg o.permutation
  rw [← reply_pack R, ← prev]
  apply congrArg packBuffer; funext j
  unfold seededMem; rw [if_neg kt]; unfold aMem2 aMem1 window writeWindow
  have hj := j.isLt
  have far1 : ¬(msgWord i - 25 ≤ msgWord i - 336 + j.val ∧ msgWord i - 336 + j.val < msgWord i - 25 + 25) := by omega
  have far2 : ¬(msgWord i + 28 ≤ msgWord i - 336 + j.val ∧ msgWord i - 336 + j.val < msgWord i + 28 + 25) := by omega
  simp only [far1, far2, dite_false]

end TwoPermutationPrototype.PentaGrouped
