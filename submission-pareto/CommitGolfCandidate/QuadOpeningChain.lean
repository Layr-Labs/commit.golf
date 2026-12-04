import CommitGolfCandidate.QuadOpeningFold

/-! # Inline copy bodies (the sibling chains)

The ten sibling fields of a record are copied by one of four straight-line *chains* (one per record
alignment class): each level computes its source, runs the copy body for its destination's alignment
inline (the same instructions as the matching table path, without the `jalr` in and out), and
advances. This file proves the eight inline bodies (32 and 30 bytes, destination `≡ 0, 4, 2, 6`). -/

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64

/-- An inline body of `if big then 32 else 30` bytes, chosen by the destination `x21`'s alignment. -/
def bodyState (big : Bool) (s : MachineState) : MachineState :=
  let t := (s.getReg .x21).toNat % 8
  if big then
    if t = 0 then pairsRun 8 0 0 4 s else if t = 4 then pairsRun 4 0 0 8 s
    else if t = 2 then mergeTail 24 (mergesRun 0 3 (mergeHead s))
    else fixHalf 24 (fixWord 24 (fixesRun 0 3 (fixHead s)))
  else
    if t = 0 then pairsRun 2 28 0 1 (pairsRun 4 24 0 1 (pairsRun 8 0 0 3 s))
    else if t = 4 then pairsRun 2 28 0 1 (pairsRun 4 0 0 7 s)
    else if t = 2 then mergeBody 16 (mergesRun 0 2 (mergeHead s))
    else fixWord 24 (fixesRun 0 3 (fixHead s))

/-- Cycles (and words) of an inline body into `T`. -/
def bodyCost (big : Bool) (T : Nat) : Nat :=
  if big then (if T % 8 = 0 then 8 else if T % 8 = 4 then 16 else if T % 8 = 2 then 21 else 18)
  else (if T % 8 = 0 then 10 else if T % 8 = 4 then 16 else if T % 8 = 2 then 19 else 16)

def bodySize (big : Bool) : Nat := if big then 32 else 30

/-- The code of an inline body at `w` for destination alignment `t`. -/
def BodyAt (w : Nat) (big : Bool) (t : Nat) : Prop :=
  if big then
    if t = 0 then PairsAt w 4 8 0 else if t = 4 then PairsAt w 8 4 0
    else if t = 2 then SplitAt w 0 false ∧ Decodes (w+4) (.LHU .x31 .x7 (BitVec.ofNat 12 6)) ∧
      MergesAt (w+5) 3 ∧ Decodes (w+20) (.SH .x21 .x31 (BitVec.ofNat 12 30))
    else FixHeadAt w ∧ FixesAt (w+3) 3 ∧ Decodes (w+15) (.SW .x21 .x31 (BitVec.ofNat 12 26)) ∧
      FixHalfAt (w+16) 24
  else
    if t = 0 then PairsAt w 3 8 0 ∧ PairsAt (w+6) 1 4 24 ∧ PairsAt (w+8) 1 2 28
    else if t = 4 then PairsAt w 7 4 0 ∧ PairsAt (w+14) 1 2 28
    else if t = 2 then SplitAt w 0 false ∧ Decodes (w+4) (.LHU .x31 .x7 (BitVec.ofNat 12 6)) ∧
      MergesAt (w+5) 2 ∧ MergeBodyAt (w+15) 16
    else FixHeadAt w ∧ FixesAt (w+3) 3 ∧ Decodes (w+15) (.SW .x21 .x31 (BitVec.ofNat 12 26))

instance (w : Nat) (big : Bool) (t : Nat) : Decidable (BodyAt w big t) := by
  unfold BodyAt; split <;> (repeat' split) <;> infer_instance

structure BodyDone (s t : MachineState) (w S T size cost : Nat) : Prop where
  run : RunsOpeningBlock s t cost
  pc : t.pc = BitVec.ofNat 64 (4096+4*(w+cost))
  post : MergePost s t S T size

theorem dword32_body (w : Nat) (s : MachineState) (S T : Nat) (fits : w+8 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (code : PairsAt w 4 8 0) (h : T % 8 = 0) (apart : S+32 ≤ T) (room : T+32 ≤ MEMORY_BYTES) :
    BodyDone s (pairsRun 8 0 0 4 s) w S T 32 8 := by
  obtain ⟨runP, pcP, postP⟩ := run_pairs 8 (by decide) w 0 S T (by simpa using sa)
    (by simpa using h) 4 0 s (by simpa using code) (by omega) (by simpa using pc) src dst
    (by norm_num) (by omega) (by omega)
  exact ⟨runP, by simpa using pcP, by simpa using postP.merge⟩

theorem word32_body (w : Nat) (s : MachineState) (S T : Nat) (fits : w+16 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (code : PairsAt w 8 4 0) (h : T % 8 = 4) (apart : S+32 ≤ T) (room : T+32 ≤ MEMORY_BYTES) :
    BodyDone s (pairsRun 4 0 0 8 s) w S T 32 16 := by
  obtain ⟨runP, pcP, postP⟩ := run_pairs 4 (by decide) w 0 S T (by omega)
    (by omega) 8 0 s (by simpa using code) (by omega) (by simpa using pc) src dst
    (by norm_num) (by omega) (by omega)
  exact ⟨runP, by simpa using pcP, by simpa using postP.merge⟩

theorem merge32_body (w : Nat) (s : MachineState) (S T : Nat) (fits : w+21 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (h32 : SplitAt w 0 false) (l32 : Decodes (w+4) (.LHU .x31 .x7 (BitVec.ofNat 12 6)))
    (m32 : MergesAt (w+5) 3) (t32 : Decodes (w+20) (.SH .x21 .x31 (BitVec.ofNat 12 30)))
    (h : T % 8 = 2) (apart : S+32 ≤ T) (room : T+32 ≤ MEMORY_BYTES) :
    BodyDone s (mergeTail 24 (mergesRun 0 3 (mergeHead s))) w S T 32 21 := by
  obtain ⟨runH, pcH, h31, postH⟩ := merge_head w S T s h32 l32 (by omega)
    pc src dst sa h (by omega) (by omega)
  generalize hh : mergeHead s = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans src
  have dst1 := (postH.regs .x21 (by decide) (by decide)).trans dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_merges (w+5) S T sa h 3 0 hs (by simpa using m32) (by omega)
    (by simpa using pcH) src1 dst1 (by simpa using h31) (by norm_num) (by omega) (by omega)
  generalize hm : mergesRun 0 3 hs = m at runM pcM m31 postM
  obtain ⟨runT, pcT, postT⟩ := merge_tail (w+20) 24 S T m (by simpa using t32) (by omega)
    (by simpa [Nat.add_assoc] using pcM) ((postM.regs .x21 (by decide) (by decide)).trans dst1)
    (by simpa using m31) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  generalize ht : mergeTail 24 m = t at runT pcT postT
  have hm' : MergePost s m S T (6+24) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have all : MergePost s t S T (6+24+2) :=
    merge_join hm' (by simpa [Nat.add_assoc] using postT) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact ⟨by simpa using ((runH.next runM).next runT), by simpa [Nat.add_assoc] using pcT, by simpa using all⟩

theorem fix32_body (w : Nat) (s : MachineState) (S T : Nat) (fits : w+18 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (h32 : FixHeadAt w) (f32 : FixesAt (w+3) 3)
    (w32 : Decodes (w+15) (.SW .x21 .x31 (BitVec.ofNat 12 26))) (t32 : FixHalfAt (w+16) 24)
    (h6 : T % 8 = 6) (apart : S+32 ≤ T) (room : T+32 ≤ MEMORY_BYTES) :
    BodyDone s (fixHalf 24 (fixWord 24 (fixesRun 0 3 (fixHead s)))) w S T 32 18 := by
  obtain ⟨runH, pcH, h31, postH⟩ := fix_head w S T s h32 (by omega) pc src dst sa h6 (by omega) (by omega)
  generalize hh : fixHead s = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans src
  have dst1 := (postH.regs .x21 (by decide) (by decide)).trans dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_fixes (w+3) S T sa h6 3 0 hs (by simpa using f32) (by omega)
    (by simpa using pcH) src1 dst1 (by simpa using h31) (by norm_num) (by omega) (by omega) (by omega)
  generalize hm : fixesRun 0 3 hs = m at runM pcM m31 postM
  have dst2 := (postM.regs .x21 (by decide) (by decide)).trans dst1
  obtain ⟨runW, pcW, w31, postW⟩ := fix_word (w+15) 24 S T m w32 (by omega)
    (by simpa [Nat.add_assoc] using pcM) dst2 (by simpa using m31) (by norm_num) (by omega) (by omega) (by omega)
    (by omega)
  generalize hw : fixWord 24 m = u at runW pcW w31 postW
  obtain ⟨runT, pcT, postT⟩ := fix_half (w+16) 24 S T u t32 (by omega)
    (by simpa [Nat.add_assoc] using pcW) ((postW.regs .x21 (by decide) (by decide)).trans dst2) w31
    (by norm_num) (by omega) (by omega) (by omega) (by omega)
  generalize ht : fixHalf 24 u = t at runT pcT postT
  have a1 : MergePost s m S T (2+24) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have a2 : MergePost s u S T (2+24+4) :=
    merge_join a1 (by simpa [Nat.add_assoc] using postW) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have a3 : MergePost s t S T (2+24+4+2) :=
    merge_join a2 (by simpa [Nat.add_assoc] using postT) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact ⟨by simpa using (((runH.next runM).next runW).next runT), by simpa [Nat.add_assoc] using pcT,
    by simpa using a3⟩

theorem dword30_body (w : Nat) (s : MachineState) (S T : Nat) (fits : w+10 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (p30 : PairsAt w 3 8 0) (p30w : PairsAt (w+6) 1 4 24) (p30h : PairsAt (w+8) 1 2 28)
    (h : T % 8 = 0) (apart : S+30 ≤ T) (room : T+30 ≤ MEMORY_BYTES) :
    BodyDone s (pairsRun 2 28 0 1 (pairsRun 4 24 0 1 (pairsRun 8 0 0 3 s))) w S T 30 10 := by
  obtain ⟨runA, pcA, postA⟩ := run_pairs 8 (by decide) w 0 S T (by simpa using sa)
    (by simpa using h) 3 0 s (by simpa using p30) (by omega) (by simpa using pc) src dst
    (by norm_num) (by omega) (by omega)
  generalize hA : pairsRun 8 0 0 3 s = a at runA pcA postA
  obtain ⟨runB, pcB, postB⟩ := run_pairs 4 (by decide) (w+6) 24 S T (by omega) (by omega) 1 0 a
    (by simpa using p30w) (by omega) (by simpa [Nat.add_assoc] using pcA) ((postA.regs .x7 (by decide)).trans src)
    ((postA.regs .x21 (by decide)).trans dst) (by norm_num) (by omega) (by omega)
  generalize hB : pairsRun 4 24 0 1 a = b at runB pcB postB
  obtain ⟨runC, pcC, postC⟩ := run_pairs 2 (by decide) (w+8) 28 S T (by omega) (by omega) 1 0 b
    (by simpa using p30h) (by omega) (by simpa [Nat.add_assoc] using pcB)
    ((postB.regs .x7 (by decide)).trans ((postA.regs .x7 (by decide)).trans src))
    ((postB.regs .x21 (by decide)).trans ((postA.regs .x21 (by decide)).trans dst)) (by norm_num) (by omega)
    (by omega)
  generalize hC : pairsRun 2 28 0 1 b = c at runC pcC postC
  have ab : BlockPost s b S T (24+4) :=
    post_join (by simpa using postA) (by simpa using postB) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have abc : BlockPost s c S T (24+4+2) :=
    post_join ab (by simpa using postC) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact ⟨by simpa using ((runA.next runB).next runC), by simpa [Nat.add_assoc] using pcC, by simpa using abc.merge⟩

theorem word30_body (w : Nat) (s : MachineState) (S T : Nat) (fits : w+16 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (p30 : PairsAt w 7 4 0) (p30h : PairsAt (w+14) 1 2 28)
    (h : T % 8 = 4) (apart : S+30 ≤ T) (room : T+30 ≤ MEMORY_BYTES) :
    BodyDone s (pairsRun 2 28 0 1 (pairsRun 4 0 0 7 s)) w S T 30 16 := by
  obtain ⟨runA, pcA, postA⟩ := run_pairs 4 (by decide) w 0 S T (by omega) (by omega) 7 0 s
    (by simpa using p30) (by omega) (by simpa using pc) src dst (by norm_num) (by omega)
    (by omega)
  generalize hA : pairsRun 4 0 0 7 s = a at runA pcA postA
  obtain ⟨runB, pcB, postB⟩ := run_pairs 2 (by decide) (w+14) 28 S T (by omega) (by omega) 1 0 a
    (by simpa using p30h) (by omega) (by simpa [Nat.add_assoc] using pcA) ((postA.regs .x7 (by decide)).trans src)
    ((postA.regs .x21 (by decide)).trans dst) (by norm_num) (by omega) (by omega)
  generalize hB : pairsRun 2 28 0 1 a = c at runB pcB postB
  have ab : BlockPost s c S T (28+2) :=
    post_join (by simpa using postA) (by simpa using postB) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact ⟨by simpa using (runA.next runB), by simpa [Nat.add_assoc] using pcB, by simpa using ab.merge⟩

theorem merge30_body (w : Nat) (s : MachineState) (S T : Nat) (fits : w+19 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (h30 : SplitAt w 0 false) (l30 : Decodes (w+4) (.LHU .x31 .x7 (BitVec.ofNat 12 6)))
    (m30 : MergesAt (w+5) 2) (e30 : MergeBodyAt (w+15) 16)
    (h : T % 8 = 2) (apart : S+30 ≤ T) (room : T+30 ≤ MEMORY_BYTES) :
    BodyDone s (mergeBody 16 (mergesRun 0 2 (mergeHead s))) w S T 30 19 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  obtain ⟨runH, pcH, h31, postH⟩ := merge_head w S T s h30 l30
    (by omega) pc src dst sa h (by omega) (by omega)
  generalize hh : mergeHead s = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans src
  have dst1 := (postH.regs .x21 (by decide) (by decide)).trans dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_merges (w+5) S T sa h 2 0 hs (by simpa using m30) (by omega)
    (by simpa [Nat.add_assoc] using pcH) src1 dst1 (by simpa using h31) (by norm_num) (by omega) (by omega)
  generalize hm : mergesRun 0 2 hs = m at runM pcM m31 postM
  have sfit : S+32 ≤ MEMORY_BYTES := by omega
  obtain ⟨runB, pcB, regB, postB⟩ := merge_body (w+15) 16 S T m e30 (by omega)
    (by simpa [Nat.add_assoc] using pcM) ((postM.regs .x7 (by decide) (by decide)).trans src1)
    ((postM.regs .x21 (by decide) (by decide)).trans dst1) (by simpa using m31) (by norm_num) (by omega) (by omega)
    (by omega) (by omega)
  generalize hb : mergeBody 16 m = t at runB pcB regB postB
  have hm' : MergePost s m S T (6+16) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have all : MergePost s t S T (6+16+8) :=
    merge_join hm' (by simpa [Nat.add_assoc] using postB) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact ⟨by simpa using ((runH.next runM).next runB), by simpa [Nat.add_assoc] using pcB, by simpa using all⟩

theorem fix30_body (w : Nat) (s : MachineState) (S T : Nat) (fits : w+16 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (h30 : FixHeadAt w) (f30 : FixesAt (w+3) 3)
    (w30 : Decodes (w+15) (.SW .x21 .x31 (BitVec.ofNat 12 26)))
    (h6 : T % 8 = 6) (apart : S+30 ≤ T) (room : T+30 ≤ MEMORY_BYTES) :
    BodyDone s (fixWord 24 (fixesRun 0 3 (fixHead s))) w S T 30 16 := by
  obtain ⟨runH, pcH, h31, postH⟩ := fix_head w S T s h30 (by omega) pc src dst sa h6 (by omega) (by omega)
  generalize hh : fixHead s = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans src
  have dst1 := (postH.regs .x21 (by decide) (by decide)).trans dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_fixes (w+3) S T sa h6 3 0 hs (by simpa using f30) (by omega)
    (by simpa [Nat.add_assoc] using pcH) src1 dst1 (by simpa using h31) (by norm_num) (by omega) (by omega) (by omega)
  generalize hm : fixesRun 0 3 hs = m at runM pcM m31 postM
  have dst2 := (postM.regs .x21 (by decide) (by decide)).trans dst1
  obtain ⟨runW, pcW, w31, postW⟩ := fix_word (w+15) 24 S T m w30 (by omega)
    (by simpa [Nat.add_assoc] using pcM) dst2 (by simpa using m31) (by norm_num) (by omega) (by omega) (by omega)
    (by omega)
  generalize hw : fixWord 24 m = u at runW pcW w31 postW
  have a1 : MergePost s m S T (2+24) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have a2 : MergePost s u S T (2+24+4) :=
    merge_join a1 (by simpa [Nat.add_assoc] using postW) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact ⟨by simpa using ((runH.next runM).next runW), by simpa [Nat.add_assoc] using pcW, by simpa using a2⟩

/-- An inline body: whatever the destination's alignment, it copies `bodySize big` bytes in
`bodyCost big T` cycles and falls through. -/
theorem body_done (big : Bool) (w : Nat) (s : MachineState) (S T : Nat) (fits : w+bodyCost big T ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (te : T % 2 = 0) (fit : T < 2^64)
    (code : BodyAt w big (T % 8))
    (apart : S+bodySize big ≤ T) (room : T+bodySize big ≤ MEMORY_BYTES) :
    BodyDone s (bodyState big s) w S T (bodySize big) (bodyCost big T) := by
  have t : (s.getReg .x21).toNat % 8 = T % 8 := by
    rw [dst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have cases : T % 8 = 0 ∨ T % 8 = 4 ∨ T % 8 = 2 ∨ T % 8 = 6 := by omega
  unfold bodyCost at fits
  cases big
  · simp only [bodySize, Bool.false_eq_true, if_false] at apart room ⊢
    unfold bodyState bodyCost
    simp only [t, Bool.false_eq_true, if_false]
    simp only [Bool.false_eq_true, if_false] at fits
    unfold BodyAt at code
    simp only [Bool.false_eq_true, if_false] at code
    rcases cases with h | h | h | h <;> simp only [h] at code fits ⊢ <;> simp at code fits ⊢
    · exact dword30_body w s S T (by omega) pc src dst sa code.1 code.2.1 code.2.2 h apart room
    · exact word30_body w s S T (by omega) pc src dst sa code.1 code.2 h apart room
    · exact merge30_body w s S T (by omega) pc src dst sa code.1 code.2.1 code.2.2.1 code.2.2.2 h apart room
    · exact fix30_body w s S T (by omega) pc src dst sa code.1 code.2.1 code.2.2 h apart room
  · simp only [bodySize, if_true] at apart room ⊢
    unfold bodyState bodyCost
    simp only [t, if_true]
    simp only [if_true] at fits
    unfold BodyAt at code
    simp only [if_true] at code
    rcases cases with h | h | h | h <;> simp only [h] at code fits ⊢ <;> simp at code fits ⊢
    · exact dword32_body w s S T (by omega) pc src dst sa code h apart room
    · exact word32_body w s S T (by omega) pc src dst sa code h apart room
    · exact merge32_body w s S T (by omega) pc src dst sa code.1 code.2.1 code.2.2.1 code.2.2.2 h apart room
    · exact fix32_body w s S T (by omega) pc src dst sa code.1 code.2.1 code.2.2.1 code.2.2.2 h apart room

/-! ### Bodies with a folded destination offset -/

/-- An inline body of `if big then 32 else 30` bytes, chosen by the destination `x21`'s alignment. -/
def bodyStateO (o : Nat) (big : Bool) (s : MachineState) : MachineState :=
  let t := ((s.getReg .x21).toNat + o) % 8
  if big then
    if t = 0 then pairsRunO o 8 0 0 4 s else if t = 4 then pairsRunO o 4 0 0 8 s
    else if t = 2 then mergeTailO o 24 (mergesRunO o 0 3 (mergeHeadO o s))
    else fixHalfO o 24 (fixWordO o 24 (fixesRunO o 0 3 (fixHeadO o s)))
  else
    if t = 0 then pairsRunO o 2 28 0 1 (pairsRunO o 4 24 0 1 (pairsRunO o 8 0 0 3 s))
    else if t = 4 then pairsRunO o 2 28 0 1 (pairsRunO o 4 0 0 7 s)
    else if t = 2 then mergeBodyO o 16 (mergesRunO o 0 2 (mergeHeadO o s))
    else fixWordO o 24 (fixesRunO o 0 3 (fixHeadO o s))

/-- The code of an inline body at `w` for destination alignment `t`. -/
def BodyAtO (o : Nat) (w : Nat) (big : Bool) (t : Nat) : Prop :=
  if big then
    if t = 0 then PairsAtO o w 4 8 0 else if t = 4 then PairsAtO o w 8 4 0
    else if t = 2 then SplitAtO o w 0 false ∧ Decodes (w+4) (.LHU .x31 .x7 (BitVec.ofNat 12 6)) ∧
      MergesAtO o (w+5) 3 ∧ Decodes (w+20) (.SH .x21 .x31 (BitVec.ofNat 12 (o+(24+6))))
    else FixHeadAtO o w ∧ FixesAtO o (w+3) 3 ∧ Decodes (w+15) (.SW .x21 .x31 (BitVec.ofNat 12 (o+(24+2)))) ∧
      FixHalfAtO o (w+16) 24
  else
    if t = 0 then PairsAtO o w 3 8 0 ∧ PairsAtO o (w+6) 1 4 24 ∧ PairsAtO o (w+8) 1 2 28
    else if t = 4 then PairsAtO o w 7 4 0 ∧ PairsAtO o (w+14) 1 2 28
    else if t = 2 then SplitAtO o w 0 false ∧ Decodes (w+4) (.LHU .x31 .x7 (BitVec.ofNat 12 6)) ∧
      MergesAtO o (w+5) 2 ∧ MergeBodyAtO o (w+15) 16
    else FixHeadAtO o w ∧ FixesAtO o (w+3) 3 ∧ Decodes (w+15) (.SW .x21 .x31 (BitVec.ofNat 12 (o+(24+2))))

instance (o w : Nat) (big : Bool) (t : Nat) : Decidable (BodyAtO o w big t) := by
  unfold BodyAtO; split <;> (repeat' split) <;> infer_instance

theorem dshift {a b : MachineState} {o T : Nat} (h : a.getReg .x21 = b.getReg .x21)
    (d : b.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T) : a.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T := by
  rw [h]; exact d

theorem dword32_bodyO (o : Nat) (w : Nat) (s : MachineState) (S T : Nat) (fits : w+8 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T) (oSmall : o < 1984)
    (sa : S % 8 = 0) (code : PairsAtO o w 4 8 0) (h : T % 8 = 0) (apart : S+32 ≤ T) (room : T+32 ≤ MEMORY_BYTES) :
    BodyDone s (pairsRunO o 8 0 0 4 s) w S T 32 8 := by
  obtain ⟨runP, pcP, postP⟩ := run_pairsO o 8 (by decide) w 0 S T (by simpa using sa)
    (by simpa using h) 4 0 s (by simpa using code) (by omega) (by simpa using pc) src dst
    (by omega) (by omega) (by omega)
  exact ⟨runP, by simpa using pcP, by simpa using postP.merge⟩

theorem word32_bodyO (o : Nat) (w : Nat) (s : MachineState) (S T : Nat) (fits : w+16 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T) (oSmall : o < 1984)
    (sa : S % 8 = 0) (code : PairsAtO o w 8 4 0) (h : T % 8 = 4) (apart : S+32 ≤ T) (room : T+32 ≤ MEMORY_BYTES) :
    BodyDone s (pairsRunO o 4 0 0 8 s) w S T 32 16 := by
  obtain ⟨runP, pcP, postP⟩ := run_pairsO o 4 (by decide) w 0 S T (by omega)
    (by omega) 8 0 s (by simpa using code) (by omega) (by simpa using pc) src dst
    (by omega) (by omega) (by omega)
  exact ⟨runP, by simpa using pcP, by simpa using postP.merge⟩

theorem merge32_bodyO (o : Nat) (w : Nat) (s : MachineState) (S T : Nat) (fits : w+21 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T) (oSmall : o < 1984)
    (sa : S % 8 = 0) (h32 : SplitAtO o w 0 false) (l32 : Decodes (w+4) (.LHU .x31 .x7 (BitVec.ofNat 12 6)))
    (m32 : MergesAtO o (w+5) 3) (t32 : Decodes (w+20) (.SH .x21 .x31 (BitVec.ofNat 12 (o+(24+6)))))
    (h : T % 8 = 2) (apart : S+32 ≤ T) (room : T+32 ≤ MEMORY_BYTES) :
    BodyDone s (mergeTailO o 24 (mergesRunO o 0 3 (mergeHeadO o s))) w S T 32 21 := by
  obtain ⟨runH, pcH, h31, postH⟩ := merge_headO o w S T s h32 l32 (by omega)
    pc src dst oSmall sa h (by omega) (by omega)
  generalize hh : mergeHeadO o s = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans src
  have dst1 := dshift (postH.regs .x21 (by decide) (by decide)) dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_mergesO o (w+5) S T sa h 3 0 hs (by simpa using m32) (by omega)
    (by simpa using pcH) src1 dst1 (by simpa using h31) (by omega) (by omega) (by omega)
  generalize hm : mergesRunO o 0 3 hs = m at runM pcM m31 postM
  obtain ⟨runT, pcT, postT⟩ := merge_tailO o (w+20) 24 S T m (by simpa using t32) (by omega)
    (by simpa [Nat.add_assoc] using pcM) (dshift (postM.regs .x21 (by decide) (by decide)) dst1)
    (by simpa using m31) (by omega) (by omega) (by omega) (by omega) (by omega)
  generalize ht : mergeTailO o 24 m = t at runT pcT postT
  have hm' : MergePost s m S T (6+24) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have all : MergePost s t S T (6+24+2) :=
    merge_join hm' (by simpa [Nat.add_assoc] using postT) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact ⟨by simpa using ((runH.next runM).next runT), by simpa [Nat.add_assoc] using pcT, by simpa using all⟩

theorem fix32_bodyO (o : Nat) (w : Nat) (s : MachineState) (S T : Nat) (fits : w+18 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T) (oSmall : o < 1984)
    (sa : S % 8 = 0) (h32 : FixHeadAtO o w) (f32 : FixesAtO o (w+3) 3)
    (w32 : Decodes (w+15) (.SW .x21 .x31 (BitVec.ofNat 12 (o+(24+2))))) (t32 : FixHalfAtO o (w+16) 24)
    (h6 : T % 8 = 6) (apart : S+32 ≤ T) (room : T+32 ≤ MEMORY_BYTES) :
    BodyDone s (fixHalfO o 24 (fixWordO o 24 (fixesRunO o 0 3 (fixHeadO o s)))) w S T 32 18 := by
  obtain ⟨runH, pcH, h31, postH⟩ := fix_headO o w S T s h32 (by omega) pc src dst oSmall sa h6 (by omega) (by omega)
  generalize hh : fixHeadO o s = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans src
  have dst1 := dshift (postH.regs .x21 (by decide) (by decide)) dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_fixesO o (w+3) S T sa h6 3 0 hs (by simpa using f32) (by omega)
    (by simpa using pcH) src1 dst1 (by simpa using h31) (by omega) (by omega) (by omega) (by omega)
  generalize hm : fixesRunO o 0 3 hs = m at runM pcM m31 postM
  have dst2 := dshift (postM.regs .x21 (by decide) (by decide)) dst1
  obtain ⟨runW, pcW, w31, postW⟩ := fix_wordO o (w+15) 24 S T m w32 (by omega)
    (by simpa [Nat.add_assoc] using pcM) dst2 (by simpa using m31) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  generalize hw : fixWordO o 24 m = u at runW pcW w31 postW
  obtain ⟨runT, pcT, postT⟩ := fix_halfO o (w+16) 24 S T u t32 (by omega)
    (by simpa [Nat.add_assoc] using pcW) (dshift (postW.regs .x21 (by decide) (by decide)) dst2) w31
    (by omega) (by omega) (by omega) (by omega) (by omega)
  generalize ht : fixHalfO o 24 u = t at runT pcT postT
  have a1 : MergePost s m S T (2+24) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have a2 : MergePost s u S T (2+24+4) :=
    merge_join a1 (by simpa [Nat.add_assoc] using postW) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have a3 : MergePost s t S T (2+24+4+2) :=
    merge_join a2 (by simpa [Nat.add_assoc] using postT) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact ⟨by simpa using (((runH.next runM).next runW).next runT), by simpa [Nat.add_assoc] using pcT,
    by simpa using a3⟩

theorem dword30_bodyO (o : Nat) (w : Nat) (s : MachineState) (S T : Nat) (fits : w+10 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T) (oSmall : o < 1984)
    (sa : S % 8 = 0) (p30 : PairsAtO o w 3 8 0) (p30w : PairsAtO o (w+6) 1 4 24) (p30h : PairsAtO o (w+8) 1 2 28)
    (h : T % 8 = 0) (apart : S+30 ≤ T) (room : T+30 ≤ MEMORY_BYTES) :
    BodyDone s (pairsRunO o 2 28 0 1 (pairsRunO o 4 24 0 1 (pairsRunO o 8 0 0 3 s))) w S T 30 10 := by
  obtain ⟨runA, pcA, postA⟩ := run_pairsO o 8 (by decide) w 0 S T (by simpa using sa)
    (by simpa using h) 3 0 s (by simpa using p30) (by omega) (by simpa using pc) src dst
    (by omega) (by omega) (by omega)
  generalize hA : pairsRunO o 8 0 0 3 s = a at runA pcA postA
  obtain ⟨runB, pcB, postB⟩ := run_pairsO o 4 (by decide) (w+6) 24 S T (by omega) (by omega) 1 0 a
    (by simpa using p30w) (by omega) (by simpa [Nat.add_assoc] using pcA) ((postA.regs .x7 (by decide)).trans src)
    (dshift (postA.regs .x21 (by decide)) dst) (by omega) (by omega) (by omega)
  generalize hB : pairsRunO o 4 24 0 1 a = b at runB pcB postB
  obtain ⟨runC, pcC, postC⟩ := run_pairsO o 2 (by decide) (w+8) 28 S T (by omega) (by omega) 1 0 b
    (by simpa using p30h) (by omega) (by simpa [Nat.add_assoc] using pcB)
    ((postB.regs .x7 (by decide)).trans ((postA.regs .x7 (by decide)).trans src))
    (dshift (postB.regs .x21 (by decide)) (dshift (postA.regs .x21 (by decide)) dst)) (by omega) (by omega)
    (by omega)
  generalize hC : pairsRunO o 2 28 0 1 b = c at runC pcC postC
  have ab : BlockPost s b S T (24+4) :=
    post_join (by simpa using postA) (by simpa using postB) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have abc : BlockPost s c S T (24+4+2) :=
    post_join ab (by simpa using postC) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact ⟨by simpa using ((runA.next runB).next runC), by simpa [Nat.add_assoc] using pcC, by simpa using abc.merge⟩

theorem word30_bodyO (o : Nat) (w : Nat) (s : MachineState) (S T : Nat) (fits : w+16 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T) (oSmall : o < 1984)
    (sa : S % 8 = 0) (p30 : PairsAtO o w 7 4 0) (p30h : PairsAtO o (w+14) 1 2 28)
    (h : T % 8 = 4) (apart : S+30 ≤ T) (room : T+30 ≤ MEMORY_BYTES) :
    BodyDone s (pairsRunO o 2 28 0 1 (pairsRunO o 4 0 0 7 s)) w S T 30 16 := by
  obtain ⟨runA, pcA, postA⟩ := run_pairsO o 4 (by decide) w 0 S T (by omega) (by omega) 7 0 s
    (by simpa using p30) (by omega) (by simpa using pc) src dst (by omega) (by omega)
    (by omega)
  generalize hA : pairsRunO o 4 0 0 7 s = a at runA pcA postA
  obtain ⟨runB, pcB, postB⟩ := run_pairsO o 2 (by decide) (w+14) 28 S T (by omega) (by omega) 1 0 a
    (by simpa using p30h) (by omega) (by simpa [Nat.add_assoc] using pcA) ((postA.regs .x7 (by decide)).trans src)
    (dshift (postA.regs .x21 (by decide)) dst) (by omega) (by omega) (by omega)
  generalize hB : pairsRunO o 2 28 0 1 a = c at runB pcB postB
  have ab : BlockPost s c S T (28+2) :=
    post_join (by simpa using postA) (by simpa using postB) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact ⟨by simpa using (runA.next runB), by simpa [Nat.add_assoc] using pcB, by simpa using ab.merge⟩

theorem merge30_bodyO (o : Nat) (w : Nat) (s : MachineState) (S T : Nat) (fits : w+19 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T) (oSmall : o < 1984)
    (sa : S % 8 = 0) (h30 : SplitAtO o w 0 false) (l30 : Decodes (w+4) (.LHU .x31 .x7 (BitVec.ofNat 12 6)))
    (m30 : MergesAtO o (w+5) 2) (e30 : MergeBodyAtO o (w+15) 16)
    (h : T % 8 = 2) (apart : S+30 ≤ T) (room : T+30 ≤ MEMORY_BYTES) :
    BodyDone s (mergeBodyO o 16 (mergesRunO o 0 2 (mergeHeadO o s))) w S T 30 19 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  obtain ⟨runH, pcH, h31, postH⟩ := merge_headO o w S T s h30 l30
    (by omega) pc src dst oSmall sa h (by omega) (by omega)
  generalize hh : mergeHeadO o s = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans src
  have dst1 := dshift (postH.regs .x21 (by decide) (by decide)) dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_mergesO o (w+5) S T sa h 2 0 hs (by simpa using m30) (by omega)
    (by simpa [Nat.add_assoc] using pcH) src1 dst1 (by simpa using h31) (by omega) (by omega) (by omega)
  generalize hm : mergesRunO o 0 2 hs = m at runM pcM m31 postM
  have sfit : S+32 ≤ MEMORY_BYTES := by omega
  obtain ⟨runB, pcB, regB, postB⟩ := merge_bodyO o (w+15) 16 S T m e30 (by omega)
    (by simpa [Nat.add_assoc] using pcM) ((postM.regs .x7 (by decide) (by decide)).trans src1)
    (dshift (postM.regs .x21 (by decide) (by decide)) dst1) (by simpa using m31) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  generalize hb : mergeBodyO o 16 m = t at runB pcB regB postB
  have hm' : MergePost s m S T (6+16) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have all : MergePost s t S T (6+16+8) :=
    merge_join hm' (by simpa [Nat.add_assoc] using postB) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact ⟨by simpa using ((runH.next runM).next runB), by simpa [Nat.add_assoc] using pcB, by simpa using all⟩

theorem fix30_bodyO (o : Nat) (w : Nat) (s : MachineState) (S T : Nat) (fits : w+16 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T) (oSmall : o < 1984)
    (sa : S % 8 = 0) (h30 : FixHeadAtO o w) (f30 : FixesAtO o (w+3) 3)
    (w30 : Decodes (w+15) (.SW .x21 .x31 (BitVec.ofNat 12 (o+(24+2)))))
    (h6 : T % 8 = 6) (apart : S+30 ≤ T) (room : T+30 ≤ MEMORY_BYTES) :
    BodyDone s (fixWordO o 24 (fixesRunO o 0 3 (fixHeadO o s))) w S T 30 16 := by
  obtain ⟨runH, pcH, h31, postH⟩ := fix_headO o w S T s h30 (by omega) pc src dst oSmall sa h6 (by omega) (by omega)
  generalize hh : fixHeadO o s = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans src
  have dst1 := dshift (postH.regs .x21 (by decide) (by decide)) dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_fixesO o (w+3) S T sa h6 3 0 hs (by simpa using f30) (by omega)
    (by simpa [Nat.add_assoc] using pcH) src1 dst1 (by simpa using h31) (by omega) (by omega) (by omega) (by omega)
  generalize hm : fixesRunO o 0 3 hs = m at runM pcM m31 postM
  have dst2 := dshift (postM.regs .x21 (by decide) (by decide)) dst1
  obtain ⟨runW, pcW, w31, postW⟩ := fix_wordO o (w+15) 24 S T m w30 (by omega)
    (by simpa [Nat.add_assoc] using pcM) dst2 (by simpa using m31) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  generalize hw : fixWordO o 24 m = u at runW pcW w31 postW
  have a1 : MergePost s m S T (2+24) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have a2 : MergePost s u S T (2+24+4) :=
    merge_join a1 (by simpa [Nat.add_assoc] using postW) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact ⟨by simpa using ((runH.next runM).next runW), by simpa [Nat.add_assoc] using pcW, by simpa using a2⟩

/-- An inline body: whatever the destination's alignment, it copies `bodySize big` bytes in
`bodyCost big T` cycles and falls through. -/
theorem body_doneO (o : Nat) (big : Bool) (w : Nat) (s : MachineState) (S T : Nat) (fits : w+bodyCost big T ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T) (oSmall : o < 1984)
    (sa : S % 8 = 0) (te : T % 2 = 0) (fit : T < 2^64)
    (code : BodyAtO o w big (T % 8))
    (apart : S+bodySize big ≤ T) (room : T+bodySize big ≤ MEMORY_BYTES) :
    BodyDone s (bodyStateO o big s) w S T (bodySize big) (bodyCost big T) := by
  have t : ((s.getReg .x21).toNat + o) % 8 = T % 8 := by
    have e := congrArg BitVec.toNat dst
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt (show o < 2^64 by omega)] at e
    rw [← e, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  have cases : T % 8 = 0 ∨ T % 8 = 4 ∨ T % 8 = 2 ∨ T % 8 = 6 := by omega
  unfold bodyCost at fits
  cases big
  · simp only [bodySize, Bool.false_eq_true, if_false] at apart room ⊢
    unfold bodyStateO bodyCost
    simp only [t, Bool.false_eq_true, if_false]
    simp only [Bool.false_eq_true, if_false] at fits
    unfold BodyAtO at code
    simp only [Bool.false_eq_true, if_false] at code
    rcases cases with h | h | h | h <;> simp only [h] at code fits ⊢ <;> simp at code fits ⊢
    · exact dword30_bodyO o w s S T (by omega) pc src dst oSmall sa code.1 code.2.1 code.2.2 h apart room
    · exact word30_bodyO o w s S T (by omega) pc src dst oSmall sa code.1 code.2 h apart room
    · exact merge30_bodyO o w s S T (by omega) pc src dst oSmall sa code.1 code.2.1 code.2.2.1 code.2.2.2 h apart room
    · exact fix30_bodyO o w s S T (by omega) pc src dst oSmall sa code.1 code.2.1 code.2.2 h apart room
  · simp only [bodySize, if_true] at apart room ⊢
    unfold bodyStateO bodyCost
    simp only [t, if_true]
    simp only [if_true] at fits
    unfold BodyAtO at code
    simp only [if_true] at code
    rcases cases with h | h | h | h <;> simp only [h] at code fits ⊢ <;> simp at code fits ⊢
    · exact dword32_bodyO o w s S T (by omega) pc src dst oSmall sa code h apart room
    · exact word32_bodyO o w s S T (by omega) pc src dst oSmall sa code h apart room
    · exact merge32_bodyO o w s S T (by omega) pc src dst oSmall sa code.1 code.2.1 code.2.2.1 code.2.2.2 h apart room
    · exact fix32_bodyO o w s S T (by omega) pc src dst oSmall sa code.1 code.2.1 code.2.2.1 code.2.2.2 h apart room

/-! ### The 16-byte nonce body -/

def nonceState (s : MachineState) : MachineState :=
  let t := (s.getReg .x21).toNat % 8
  if t = 0 then pairsRun 8 0 0 2 s else if t = 4 then pairsRun 4 0 0 4 s
  else if t = 2 then mergeTail 8 (mergesRun 0 1 (mergeHead s))
  else fixHalf 8 (fixWord 8 (fixesRun 0 1 (fixHead s)))

def nonceCost (T : Nat) : Nat :=
  if T % 8 = 0 then 4 else if T % 8 = 4 then 8 else if T % 8 = 2 then 11 else 10

def NonceAt (w : Nat) (t : Nat) : Prop :=
  if t = 0 then PairsAt w 2 8 0 else if t = 4 then PairsAt w 4 4 0
  else if t = 2 then SplitAt w 0 false ∧ Decodes (w+4) (.LHU .x31 .x7 (BitVec.ofNat 12 6)) ∧
    MergesAt (w+5) 1 ∧ Decodes (w+10) (.SH .x21 .x31 (BitVec.ofNat 12 14))
  else FixHeadAt w ∧ FixesAt (w+3) 1 ∧ Decodes (w+7) (.SW .x21 .x31 (BitVec.ofNat 12 10)) ∧ FixHalfAt (w+8) 8

instance (w : Nat) (t : Nat) : Decidable (NonceAt w t) := by
  unfold NonceAt; (repeat' split) <;> infer_instance

theorem dword16_body (w : Nat) (s : MachineState) (S T : Nat) (fits : w+4 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (code : PairsAt w 2 8 0) (h : T % 8 = 0) (apart : S+16 ≤ T) (room : T+16 ≤ MEMORY_BYTES) :
    BodyDone s (pairsRun 8 0 0 2 s) w S T 16 4 := by
  obtain ⟨runP, pcP, postP⟩ := run_pairs 8 (by decide) w 0 S T (by simpa using sa)
    (by simpa using h) 2 0 s (by simpa using code) (by omega) (by simpa using pc) src dst
    (by norm_num) (by omega) (by omega)
  exact ⟨runP, by simpa using pcP, by simpa using postP.merge⟩

theorem word16_body (w : Nat) (s : MachineState) (S T : Nat) (fits : w+8 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (code : PairsAt w 4 4 0) (h : T % 8 = 4) (apart : S+16 ≤ T) (room : T+16 ≤ MEMORY_BYTES) :
    BodyDone s (pairsRun 4 0 0 4 s) w S T 16 8 := by
  obtain ⟨runP, pcP, postP⟩ := run_pairs 4 (by decide) w 0 S T (by omega)
    (by omega) 4 0 s (by simpa using code) (by omega) (by simpa using pc) src dst
    (by norm_num) (by omega) (by omega)
  exact ⟨runP, by simpa using pcP, by simpa using postP.merge⟩

theorem merge16_body (w : Nat) (s : MachineState) (S T : Nat) (fits : w+11 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (h16 : SplitAt w 0 false) (l16 : Decodes (w+4) (.LHU .x31 .x7 (BitVec.ofNat 12 6)))
    (m16 : MergesAt (w+5) 1) (t16 : Decodes (w+10) (.SH .x21 .x31 (BitVec.ofNat 12 14)))
    (h : T % 8 = 2) (apart : S+16 ≤ T) (room : T+16 ≤ MEMORY_BYTES) :
    BodyDone s (mergeTail 8 (mergesRun 0 1 (mergeHead s))) w S T 16 11 := by
  obtain ⟨runH, pcH, h31, postH⟩ := merge_head w S T s h16 l16 (by omega)
    pc src dst sa h (by omega) (by omega)
  generalize hh : mergeHead s = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans src
  have dst1 := (postH.regs .x21 (by decide) (by decide)).trans dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_merges (w+5) S T sa h 1 0 hs (by simpa using m16) (by omega)
    (by simpa using pcH) src1 dst1 (by simpa using h31) (by norm_num) (by omega) (by omega)
  generalize hm : mergesRun 0 1 hs = m at runM pcM m31 postM
  obtain ⟨runT, pcT, postT⟩ := merge_tail (w+10) 8 S T m (by simpa using t16) (by omega)
    (by simpa [Nat.add_assoc] using pcM) ((postM.regs .x21 (by decide) (by decide)).trans dst1)
    (by simpa using m31) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  generalize ht : mergeTail 8 m = t at runT pcT postT
  have hm' : MergePost s m S T (6+8) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have all : MergePost s t S T (6+8+2) :=
    merge_join hm' (by simpa [Nat.add_assoc] using postT) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact ⟨by simpa using ((runH.next runM).next runT), by simpa [Nat.add_assoc] using pcT, by simpa using all⟩

theorem fix16_body (w : Nat) (s : MachineState) (S T : Nat) (fits : w+10 ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (h16 : FixHeadAt w) (f16 : FixesAt (w+3) 1)
    (w16 : Decodes (w+7) (.SW .x21 .x31 (BitVec.ofNat 12 10))) (t16 : FixHalfAt (w+8) 8)
    (h6 : T % 8 = 6) (apart : S+16 ≤ T) (room : T+16 ≤ MEMORY_BYTES) :
    BodyDone s (fixHalf 8 (fixWord 8 (fixesRun 0 1 (fixHead s)))) w S T 16 10 := by
  obtain ⟨runH, pcH, h31, postH⟩ := fix_head w S T s h16 (by omega) pc src dst sa h6 (by omega) (by omega)
  generalize hh : fixHead s = hs at runH pcH h31 postH
  have src1 := (postH.regs .x7 (by decide) (by decide)).trans src
  have dst1 := (postH.regs .x21 (by decide) (by decide)).trans dst
  obtain ⟨runM, pcM, m31, postM⟩ := run_fixes (w+3) S T sa h6 1 0 hs (by simpa using f16) (by omega)
    (by simpa using pcH) src1 dst1 (by simpa using h31) (by norm_num) (by omega) (by omega) (by omega)
  generalize hm : fixesRun 0 1 hs = m at runM pcM m31 postM
  have dst2 := (postM.regs .x21 (by decide) (by decide)).trans dst1
  obtain ⟨runW, pcW, w31, postW⟩ := fix_word (w+7) 8 S T m w16 (by omega)
    (by simpa [Nat.add_assoc] using pcM) dst2 (by simpa using m31) (by norm_num) (by omega) (by omega) (by omega)
    (by omega)
  generalize hw : fixWord 8 m = u at runW pcW w31 postW
  obtain ⟨runT, pcT, postT⟩ := fix_half (w+8) 8 S T u t16 (by omega)
    (by simpa [Nat.add_assoc] using pcW) ((postW.regs .x21 (by decide) (by decide)).trans dst2) w31
    (by norm_num) (by omega) (by omega) (by omega) (by omega)
  generalize ht : fixHalf 8 u = t at runT pcT postT
  have a1 : MergePost s m S T (2+8) :=
    merge_join postH (by simpa using postM) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have a2 : MergePost s u S T (2+8+4) :=
    merge_join a1 (by simpa [Nat.add_assoc] using postW) (by omega) (by unfold MEMORY_BYTES at room; omega)
  have a3 : MergePost s t S T (2+8+4+2) :=
    merge_join a2 (by simpa [Nat.add_assoc] using postT) (by omega) (by unfold MEMORY_BYTES at room; omega)
  exact ⟨by simpa using (((runH.next runM).next runW).next runT), by simpa [Nat.add_assoc] using pcT,
    by simpa using a3⟩

theorem nonce_body_done (w : Nat) (s : MachineState) (S T : Nat) (fits : w+nonceCost T ≤ 3025)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*w))
    (src : s.getReg .x7 = BitVec.ofNat 64 S) (dst : s.getReg .x21 = BitVec.ofNat 64 T)
    (sa : S % 8 = 0) (te : T % 2 = 0) (fit : T < 2^64)
    (code : NonceAt w (T % 8)) (apart : S+16 ≤ T) (room : T+16 ≤ MEMORY_BYTES) :
    BodyDone s (nonceState s) w S T 16 (nonceCost T) := by
  have t : (s.getReg .x21).toNat % 8 = T % 8 := by
    rw [dst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have cases : T % 8 = 0 ∨ T % 8 = 4 ∨ T % 8 = 2 ∨ T % 8 = 6 := by omega
  unfold nonceCost at fits
  unfold nonceState nonceCost
  simp only [t]
  unfold NonceAt at code
  rcases cases with h | h | h | h <;> simp only [h] at code fits ⊢ <;> simp at code fits ⊢
  · exact dword16_body w s S T (by omega) pc src dst sa code h apart room
  · exact word16_body w s S T (by omega) pc src dst sa code h apart room
  · exact merge16_body w s S T (by omega) pc src dst sa code.1 code.2.1 code.2.2.1 code.2.2.2 h apart room
  · exact fix16_body w s S T (by omega) pc src dst sa code.1 code.2.1 code.2.2.1 code.2.2.2 h apart room

end TwoPermutationPrototype.QuadOpening
