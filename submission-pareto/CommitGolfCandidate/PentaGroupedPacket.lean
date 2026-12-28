import CommitGolfCandidate.PentaGroupedCommitImage
import CommitGolfCandidate.QuadCommitGeometry
import CommitGolfCandidate.TwoPermutationProductionLeaf
import CommitGolfCandidate.TwoPermutationPackedLeafOps

/-! Symbolic action plans and address arithmetic for the 3,740-leaf paired + linked
salt penta commit loop and its trailing leaf `i = 2^24 - 1`. -/
namespace TwoPermutationPrototype.PentaGrouped
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Quad.Commit
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def msgWord (i : Nat) : Nat := 512 + 32 * i
def entryWord (i : Nat) : Nat := if rank i ≤ 1 then msgWord i + 7 else msgWord i
def secondWord (i : Nat) : Nat := if rank i = 0 then msgWord i - 7 else msgWord i + 7
def genWord (i : Nat) : Nat := msgWord (i - rank i) + 16
/-- Key block `K`: word `saltWord 0 = 763364356` (counter word at +0, 24-byte key at +1..3, zeros at +4..24). -/
def keyWord : Nat := saltWord 0
def cursor (i : Nat) : Nat := leafWord 0 + 376 + 782 * rb i
def sourceWord (i : Nat) : Nat := genWord i + 2 * (rank i - 1)

def plan (i : Nat) : List Action :=
  let m := msgWord i
  let n := i % 3740
  if rank n = 0 then
    [.offset .x12 .x10 (-256) (m - 25), .perm (m + 7) (m - 25),
     .offset .x10 .x10 200 (m + 32), .offset .x12 .x10 (-32) (m + 28), .perm (m + 32) (m + 28)] ++
    (if keyed n then
      [.store .x24 .x10 0 keyWord, .offset .x12 .x12 (-96) (m + 16),
       .offset .x10 .x24 0 keyWord, .perm keyWord (m + 16)]
     else
      [.sub .x10 .x12 .x3 (m - 336), .offset .x12 .x12 (-96) (m + 16), .perm (m - 336) (m + 16)]) ++
    [.offset .x10 .x12 (-184) (m - 7), .store .x10 .x10 16 (m - 5),
     .slot n (leafWord i), .perm (m - 7) (leafWord i)] ++
    (if rebase n then [.add .x20 .x20 .x21 (cursor (i + 1))] else []) ++
    [.offset .x10 .x10 368 (entryWord (i + 1))]
  else if rank n = 1 then
    [.store .x10 .x10 16 (m + 9), .slot n (leafWord i), .perm (m + 7) (leafWord i)] ++
    (if rebase n then [.add .x20 .x20 .x21 (cursor (i + 1))] else []) ++
    [.offset .x10 .x10 200 (entryWord (i + 1))]
  else
    [.offset .x12 .x10 (-32) (m - 4), .perm m (m - 4),
     .offset .x10 .x10 56 (m + 7), .store .x10 .x10 16 (m + 9)] ++
    (if rank n ≤ 8 then
      [.load .x31 .x10 (sourceImm n) (sourceWord i), .store .x10 .x31 0 (m + 7),
       .load .x31 .x10 (sourceImm n + 8) (sourceWord i + 1), .store .x10 .x31 8 (m + 8)] ++
      (if rank n = 8 then
        [.load .x14 .x10 (-1832) (genWord i + 18), .load .x15 .x10 (-1824) (genWord i + 19)]
       else [])
     else if rank n = 9 then
      [.load .x31 .x12 (-2016) (sourceWord i), .store .x10 .x31 0 (m + 7),
       .load .x31 .x12 (-2008) (sourceWord i + 1), .store .x10 .x31 8 (m + 8)]
     else
      [.store .x10 .x14 0 (m + 7), .store .x10 .x15 8 (m + 8)]) ++
    [.slot n (leafWord i), .perm (m + 7) (leafWord i),
     .offset .x10 .x10 (if rank n = 10 then 256 else 200) (entryWord (i + 1))] ++
    (if rebase n then [.add .x20 .x20 .x21 (cursor (i + 1))] else [])

/-- Action plan for the trailing leaf `i = 16777215 = 2^24 - 1`. -/
def trailingPlan : List Action :=
  let i := 16777215
  let m := msgWord i
  [.offset .x12 .x10 (-32) (m - 4), .perm m (m - 4),
   .offset .x10 .x10 56 (m + 7), .store .x10 .x10 16 (m + 9),
   .load .x31 .x10 (sourceImm 3315) (sourceWord i), .store .x10 .x31 0 (m + 7),
   .load .x31 .x10 (sourceImm 3315 + 8) (sourceWord i + 1), .store .x10 .x31 8 (m + 8),
   .slot 3315 (leafWord i), .perm (m + 7) (leafWord i),
   .offset .x10 .x10 200 (msgWord (i + 1))]

theorem plan_words (i : Nat) : (plan i).map Action.op = packet (i % 3740) := by
  unfold plan packet; dsimp only
  split_ifs <;> rfl

theorem trailing_plan_words : trailingPlan.map Action.op = trailingPacket := rfl

theorem plan_fetch (i : Nat) : fetchOps (firstWord (i % 3740)) (plan i) := by
  intro j s pc
  have len := congrArg List.length (plan_words i)
  simp only [List.length_map] at len
  have inside : j.val < (packet (i % 3740)).length := len ▸ j.isLt
  have got := fetch_packet ⟨i % 3740, by omega⟩ j.val inside s pc
  rw [← plan_words, List.getElem?_eq_getElem (by simpa using j.isLt)] at got
  change fetch image s = some (.base (plan i)[j.val].op)
  simpa only [List.getElem_map, Option.getD_some] using got

theorem trailing_plan_fetch : fetchOps 45190 trailingPlan := by
  intro j s pc
  have inside : j.val < trailingPacket.length := by simpa [trailingPacket, trailingPlan] using j.isLt
  have got := fetch_trailing j.val inside s pc
  have eqOp : (trailingPacket[j.val]?).getD .EBREAK = trailingPlan[j.val].op := by
    rw [← trailing_plan_words, List.getElem?_map, List.getElem?_eq_getElem j.isLt]; rfl
  rwa [eqOp] at got

structure PacketRegs (s : MachineState) (i : Nat) : Prop where
  msg : s.getReg .x10 = wordAddress (entryWord i)
  heap : s.getReg .x20 = wordAddress (cursor i)
  counter : s.getReg .x24 = wordAddress keyWord
  selector : s.getReg .x5 = 0
  size : s.getReg .x11 = 200
  primitive : s.getReg .x13 = 1
  pins : Pinned s
  stride : s.getReg .x21 = 6256

theorem within_rank (i : Nat) : rank (i % 3740) = rank i := by
  unfold rank; rw [show i % 3740 % 3740 = i % 3740 by omega]

theorem within_period (i : Nat) : i % 3740 % 3740 = i % 3740 := by omega

theorem rank_lt (i : Nat) : rank i < 11 := by unfold rank; omega

theorem rank_eq_mod (i : Nat) : rank i = i % 11 := by unfold rank; omega

theorem rank_next (i : Nat) (h : rank (i + 1) ≠ 0) : rank (i + 1) = rank i + 1 := by
  rw [rank_eq_mod, rank_eq_mod] at *; omega

theorem genWord_rank (i r : Nat) (hr : rank i = r) : genWord i = msgWord i - 32 * r + 16 := by
  have : r ≤ i := by rw [← hr, rank_eq_mod]; exact Nat.mod_le i 11
  unfold genWord msgWord; rw [hr]; omega

theorem heap_address (i : Nat) :
    wordAddress (cursor i) + destinationDelta (i % 3740) = wordAddress (leafWord i) := by
  have tab : ∀ j : Fin 85, wordAddress 376 + destinationDelta j.val =
      wordAddress (46 * (j.val / 5) + 4 * (j.val % 5)) := by decide +kernel
  have h := tab ⟨i % 85, Nat.mod_lt _ (by decide)⟩
  simp only [Fin.val_mk] at h
  have periodic : destinationDelta (i % 3740) = destinationDelta (i % 85) := by
    unfold destinationDelta slotImmediate
    rw [show i % 3740 % 85 = i % 85 by omega, show i % 85 % 85 = i % 85 by omega,
        show i % 3740 % 5 = i % 85 % 5 by omega]
  have cursorEq : cursor i = (leafWord 0 + 782 * (i / 85)) + 376 := by unfold cursor rb; omega
  have leafEq : leafWord i = (leafWord 0 + 782 * (i / 85)) + (46 * (i % 85 / 5) + 4 * (i % 85 % 5)) := by
    unfold leafWord groupWord; omega
  rw [periodic, cursorEq, wordAddress_add, BitVec.add_assoc, h, ← wordAddress_add, ← leafEq]

theorem periodic_rb (i k : Nat) : rb (i + k) = rb (i % 3740 + k) + 44 * (i / 3740) := by
  unfold rb
  rw [show i + k = (i % 3740 + k) + 85 * (44 * (i / 3740)) by omega,
      Nat.add_mul_div_left _ _ (by decide : 0 < 85)]

theorem rebase_cursor (i : Nat) (h : rebase (i % 3740)) :
    wordAddress (cursor i) + 6256#64 = wordAddress (cursor (i + 1)) := by
  have a := periodic_rb i 0
  simp only [Nat.add_zero] at a
  have b := periodic_rb i 1
  have c := rb_succ (i % 3740)
  rw [if_pos h] at c
  have step : cursor (i+1) = cursor i + 782 := by unfold cursor; omega
  rw [step, wordAddress_add]; rfl

theorem no_rebase_cursor (i : Nat) (h : ¬rebase (i % 3740)) : cursor (i+1) = cursor i := by
  have a := periodic_rb i 0
  simp only [Nat.add_zero] at a
  have b := periodic_rb i 1
  have c := rb_succ (i % 3740)
  rw [if_neg h] at c
  unfold cursor; omega

theorem src_address (i : Nat) (d : Fin 2) (lo : 2 ≤ rank i) (hi : rank i ≤ 8) :
    wordAddress (msgWord i + 7) + signExtend12 (sourceImm (i % 3740) + BitVec.ofNat 12 (8 * d.val)) =
      wordAddress (sourceWord i + d.val) := by
  have tab : ∀ r : Fin 9, ∀ j : Fin 2, 2 ≤ r.val →
    signExtend12 (BitVec.ofNat 12 (4152 - 240 * r.val) + BitVec.ofNat 12 (8 * j.val)) =
      -(BitVec.ofNat 64 (240 * r.val - 56 - 8 * j.val)) := by decide +kernel
  have h := tab ⟨rank i, by omega⟩ d lo
  simp only [Fin.val_mk] at h
  unfold sourceImm; rw [within_rank, h]
  have bd : rank i ≤ i := by rw [rank_eq_mod]; exact Nat.mod_le i 11
  have m : 8 * (msgWord i + 7) = 8 * (sourceWord i + d.val) + (240 * rank i - 56 - 8 * d.val) := by
    have dj := d.isLt; unfold sourceWord genWord msgWord; omega
  unfold wordAddress
  rw [m, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.add_zero]

private theorem word_disp (i : Nat) (d : Nat) : wordAddress i + BitVec.ofNat 64 (8 * d) = wordAddress (i + d) :=
  (wordAddress_add i d).symm

private theorem word_sub_disp (i d : Nat) (h : d ≤ i) :
    wordAddress i + -(BitVec.ofNat 64 (8 * d)) = wordAddress (i - d) := by
  have e : i = (i - d) + d := by omega
  conv_lhs => rw [e, wordAddress_add]
  rw [BitVec.add_assoc, BitVec.add_neg_eq_sub, show wordAddress d = BitVec.ofNat 64 (8 * d) from rfl,
    BitVec.sub_self, BitVec.add_zero]

theorem packet_addrs (i : Nat) :
    wordAddress (msgWord i + 7) + signExtend12 (-256) = wordAddress (msgWord i - 25) ∧
    wordAddress (msgWord i + 7) + signExtend12 200 = wordAddress (msgWord i + 32) ∧
    wordAddress (msgWord i + 32) + signExtend12 (-32) = wordAddress (msgWord i + 28) ∧
    wordAddress (msgWord i + 28) - 2912#64 = wordAddress (msgWord i - 336) ∧
    wordAddress (msgWord i + 28) + signExtend12 (-96) = wordAddress (msgWord i + 16) ∧
    wordAddress (msgWord i + 16) + signExtend12 (-184) = wordAddress (msgWord i - 7) ∧
    wordAddress (msgWord i - 7) + signExtend12 16 = wordAddress (msgWord i - 5) ∧
    wordAddress (msgWord i - 7) + signExtend12 368 = wordAddress (msgWord (i + 1) + 7) ∧
    wordAddress (msgWord i) + signExtend12 (-32) = wordAddress (msgWord i - 4) ∧
    wordAddress (msgWord i) + signExtend12 56 = wordAddress (msgWord i + 7) ∧
    wordAddress (msgWord i + 7) + signExtend12 8 = wordAddress (msgWord i + 8) ∧
    wordAddress (msgWord i + 7) + signExtend12 16 = wordAddress (msgWord i + 9) ∧
    wordAddress (msgWord i + 7) + signExtend12 200 = wordAddress (msgWord (i + 1)) ∧
    wordAddress (msgWord i + 7) + signExtend12 256 = wordAddress (msgWord (i + 1) + 7) := by
  have sm : 512 ≤ msgWord i := by unfold msgWord; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (word_sub_disp (msgWord i + 7) 32 (by omega)).trans (congrArg wordAddress (by omega))
  · exact (word_disp (msgWord i + 7) 25).trans (congrArg wordAddress (by omega))
  · exact (word_sub_disp (msgWord i + 32) 4 (by omega)).trans (congrArg wordAddress (by omega))
  · rw [BitVec.sub_eq_add_neg]
    exact (word_sub_disp (msgWord i + 28) 364 (by omega)).trans (congrArg wordAddress (by omega))
  · exact (word_sub_disp (msgWord i + 28) 12 (by omega)).trans (congrArg wordAddress (by omega))
  · exact (word_sub_disp (msgWord i + 16) 23 (by omega)).trans (congrArg wordAddress (by omega))
  · exact (word_disp (msgWord i - 7) 2).trans (congrArg wordAddress (by omega))
  · exact (word_disp (msgWord i - 7) 46).trans (congrArg wordAddress (by unfold msgWord; omega))
  · exact (word_sub_disp (msgWord i) 4 (by omega))
  · exact word_disp (msgWord i) 7
  · exact word_disp (msgWord i + 7) 1
  · exact word_disp (msgWord i + 7) 2
  · exact (word_disp (msgWord i + 7) 25).trans (congrArg wordAddress (by unfold msgWord; omega))
  · exact (word_disp (msgWord i + 7) 32).trans (congrArg wordAddress (by unfold msgWord; omega))

theorem rank8_preload_addrs (i : Nat) (r8 : rank i = 8) :
    wordAddress (msgWord i + 7) + signExtend12 (-1832) = wordAddress (genWord i + 18) ∧
    wordAddress (msgWord i + 7) + signExtend12 (-1824) = wordAddress (genWord i + 19) := by
  have sm : 512 ≤ msgWord i := by unfold msgWord; omega
  have g := genWord_rank i 8 r8
  constructor
  · exact (word_sub_disp (msgWord i + 7) 229 (by omega)).trans (congrArg wordAddress (by omega))
  · exact (word_sub_disp (msgWord i + 7) 228 (by omega)).trans (congrArg wordAddress (by omega))

theorem rank9_src_addrs (i : Nat) (r9 : rank i = 9) :
    wordAddress (msgWord i - 4) + signExtend12 (-2016) = wordAddress (sourceWord i) ∧
    wordAddress (msgWord i - 4) + signExtend12 (-2008) = wordAddress (sourceWord i + 1) := by
  have sm : 512 ≤ msgWord i := by unfold msgWord; omega
  have g := genWord_rank i 9 r9
  constructor
  · exact (word_sub_disp (msgWord i - 4) 252 (by omega)).trans (congrArg wordAddress (by unfold sourceWord; omega))
  · exact (word_sub_disp (msgWord i - 4) 251 (by omega)).trans (congrArg wordAddress (by unfold sourceWord; omega))

theorem entryWord_next (i : Nat) :
    (rank i = 0 → entryWord (i + 1) = msgWord (i + 1) + 7) ∧
    (rank i ≠ 0 → rank i ≠ 10 → entryWord (i + 1) = msgWord (i + 1)) ∧
    (rank i = 10 → entryWord (i + 1) = msgWord (i + 1) + 7) := by
  have h0 := rank_eq_mod i
  have h1 := rank_eq_mod (i + 1)
  refine ⟨fun r => ?_, fun r0 r10 => ?_, fun r => ?_⟩
  · unfold entryWord; rw [if_pos (by omega)]
  · unfold entryWord; rw [if_neg (by omega)]
  · unfold entryWord; rw [if_pos (by omega)]

end TwoPermutationPrototype.PentaGrouped
