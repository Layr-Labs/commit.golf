import CommitGolfCandidate.F64HashTypes
import CommitGolfCandidate.F64OpenAddresses
import CommitGolfCandidate.F64BRebuilt
import CommitGolfCandidate.WriteMemory

namespace CommitGolfCandidate.F64.Reconstruction
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 800000
attribute [local irreducible] readBuffer writeBits

def FrameOutside (ps : Positions) (pre cur : MachineState) : Prop :=
  ∀ a, a < 2 ^ 36 →
    (∀ h j, selected ps h j →
      a < tdBase + 32 * (LENGTH / 2 ^ h + j) ∨ tdBase + 32 * (LENGTH / 2 ^ h + j + 1) ≤ a) →
    cur.getByte (W a) = pre.getByte (W a)

def KeptRegs (pre cur : MachineState) : Prop :=
  ∀ q : Reg, q ∉ [Reg.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x17, .x28, .x29, .x30, .x31] →
    cur.getReg q = pre.getReg q

private theorem getByte_eq_readBuffer1 (s : MachineState) (a : Nat) :
    readBuffer s a 1 = s.getByte (W a) := by
  unfold readBuffer
  simp only [Finset.range_one, Finset.sum_singleton, Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
  apply BitVec.eq_of_toNat_eq
  exact Nat.mod_eq_of_lt (BitVec.isLt _)

theorem byte_of_same_memory {s t : MachineState} (mem : t.mem = s.mem) (a : Word) :
    t.getByte a = s.getByte a := by
  simp only [MachineState.getByte, MachineState.getMem, mem]

private theorem write_byte_outside {s t : MachineState} {dst : Nat} {v : BitVec 256}
    (mem : t.mem = (writeBits s (W dst) v).mem) (dstFit : dst + 32 ≤ 2 ^ 64)
    {a : Nat} (aFit : a + 1 ≤ 2 ^ 64) (apart : a + 1 ≤ dst ∨ dst + 32 ≤ a) :
    t.getByte (W a) = s.getByte (W a) := by
  have h := (read_buffer_memory_congr t (writeBits s (W dst) v) mem a 1).trans
    (write_bits_read_outside s v dst a 1 dstFit aFit apart)
  simpa only [getByte_eq_readBuffer1] using h

private theorem readBuffer_frame {s t : MachineState} {a n : Nat}
    (h : ∀ k < n, t.getByte (W (a + k)) = s.getByte (W (a + k))) :
    readBuffer t a n = readBuffer s a n := by
  unfold readBuffer
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem frameOutside_replies {ps : Positions} {pre cur : MachineState}
    (fr : FrameOutside ps pre cur) (p : Nat) (hp : p < 2 ^ 23) :
    readBuffer cur (pairSource p) 64 = readBuffer pre (pairSource p) 64 := by
  apply readBuffer_frame
  intro k hk
  apply fr (pairSource p + k) (by unfold pairSource tdBase replyOffset; omega)
  intro h j sel
  have jb := selectedBound ps sel
  obtain ⟨lo, hi, _⟩ := sel
  right
  interval_cases h <;> norm_num [pairSource, tdBase, replyOffset, LENGTH, LOG_LENGTH] at jb ⊢ <;> omega

theorem frameOutside_indices {ps : Positions} {pre cur : MachineState}
    (fr : FrameOutside ps pre cur) (iter : Nat) (hiter : iter < 2 ^ 24) :
    readBuffer cur (8187289632 + 8 * iter) 8 = readBuffer pre (8187289632 + 8 * iter) 8 := by
  apply readBuffer_frame
  intro k hk
  apply fr (8187289632 + 8 * iter + k) (by omega)
  intro h j sel
  have jb := selectedBound ps sel
  obtain ⟨lo, hi, _⟩ := sel
  right
  interval_cases h <;> norm_num [tdBase, LENGTH, LOG_LENGTH] at jb ⊢ <;> omega

private theorem selected_nodeTarget {ps : Positions} {g h j : Nat}
    (mem : ∃ i ∈ ps, i.val / 64 = g) (lo : 1 ≤ h) (hi : h ≤ 5) (hj : j < 2 ^ (6 - h)) :
    selected ps h (g * 2 ^ (6 - h) + j) := by
  obtain ⟨i, hi', eq⟩ := mem
  exact ⟨lo, hi, i, hi', (lowerOrdinal g h j hj).trans eq.symm⟩

theorem frameOutside_write_target {ps : Positions} {pre s t : MachineState}
    {g h j : Nat} {v : BitVec 256}
    (fr : FrameOutside ps pre s)
    (mem_i : ∃ i ∈ ps, i.val / 64 = g) (hg : g < 2 ^ 18) (lo : 1 ≤ h) (hi : h ≤ 5) (hj : j < 2 ^ (6 - h))
    (wmem : t.mem = (writeBits s (W (nodeTarget g h j)) v).mem) :
    FrameOutside ps pre t := by
  have bnd := openerRowBounds g h j hg lo hi hj
  have sel := selected_nodeTarget mem_i lo hi hj
  intro a ha out
  have apart := out h (g * 2 ^ (6 - h) + j) sel
  have dest := targetIndex g h j (by omega)
  have fit : nodeTarget g h j + 32 ≤ 2^64 := by
    have endBound := bnd.2.2.2.1
    unfold tdBase LENGTH LOG_LENGTH at endBound
    omega
  have sep : a + 1 ≤ nodeTarget g h j ∨ nodeTarget g h j + 32 ≤ a := by
    rw [dest]
    rcases apart with h1 | h2
    · left; omega
    · right; omega
  have eq := write_byte_outside (a := a) wmem fit (by omega) sep
  exact eq.trans (fr a ha out)

theorem nodeTarget_disjoint {g1 h1 j1 g2 h2 j2 : Nat}
    (hg1 : g1 < 2 ^ 18) (lo1 : 1 ≤ h1) (hi1 : h1 ≤ 5) (hj1 : j1 < 2 ^ (6 - h1))
    (hg2 : g2 < 2 ^ 18) (lo2 : 1 ≤ h2) (hi2 : h2 ≤ 5) (hj2 : j2 < 2 ^ (6 - h2))
    (ne : h1 ≠ h2 ∨ g1 ≠ g2 ∨ j1 ≠ j2) :
    nodeTarget g1 h1 j1 + 32 ≤ nodeTarget g2 h2 j2 ∨ nodeTarget g2 h2 j2 + 32 ≤ nodeTarget g1 h1 j1 := by
  rw [targetIndex g1 h1 j1 (by omega), targetIndex g2 h2 j2 (by omega)]
  suffices diff : LENGTH / 2 ^ h1 + (g1 * 2 ^ (6 - h1) + j1) ≠ LENGTH / 2 ^ h2 + (g2 * 2 ^ (6 - h2) + j2) by
    omega
  interval_cases h1 <;> interval_cases h2 <;> norm_num [LENGTH, LOG_LENGTH] at hj1 hj2 ⊢ <;> omega

end CommitGolfCandidate.F64.Reconstruction
