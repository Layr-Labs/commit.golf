import CommitGolfCandidate.TwoPermutationPackedZeroDecode
import CommitGolfCandidate.TwoPermutationLeafMask
import RiscvZkvm.Rv64.Logic.ByteOps

/-! After the leaf phase, commit keeps only the low 248 bits of every leaf digest.
Word 45128 jumps to the pass at word 22 (in the unreachable region of the old single leaf loop):
`sub t4,s5,s3; li t6,-2048; sub t4,t4,t6; lui t6,0xfffff` (words 22..25) sets the biased cursor (first leaf + 2048)
and the step register (-4096). The loop at word 26 runs 256 blocks of 129 words: block `b` clears byte 31 of 128
leaves (`sb zero,32u+31-2048(t4)`) and advances the cursor (`sub t4,t4,t6`). After the 256 blocks
(32,768 leaves) come `beq t4,t3,+8; jal zero,26` (word 33,050/33,051), where `t3` is the leaf phase's biased end.
The exit runs `addi a0,s5,-64` (word 33,052) and jumps back to word 45129 (word 33,053), where the remaining four
parent-setup instructions run as before. Same stores, same order, same memory as the 128-store loop. -/
namespace TwoPermutationPrototype.RV64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

theorem zero_fetch (index : Nat) (instruction : Instr)
    (decoded : Manifest.decodeBase (packed_wideCodeWord index) = some instruction)
    (inCode : index < 249908) (state : MachineState)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*index)) :
    fetch packedWideCommitImage state = some (.base instruction) :=
  packed_wide_fetch_decoded state index inCode pc instruction decoded

/-- Word address of the top doubleword of leaf `i`. -/
def zeroAddress (i : Nat) : Word := wordAddress (leafDest i + 3)

open Classical in
/-- Memory with the top doubleword of the first `count` leaf digests masked to 53 bits. -/
noncomputable def maskedMemory (m : Word → Word) (count : Nat) : Word → Word :=
  fun a => if ∃ i < count, a = zeroAddress i then m a &&& leafMask else m a

theorem masked_hit (m : Word → Word) (count : Nat) (a : Word) (h : ∃ i < count, a = zeroAddress i) :
    maskedMemory m count a = m a &&& leafMask := by
  unfold maskedMemory; exact if_pos h

theorem masked_miss (m : Word → Word) (count : Nat) (a : Word) (h : ¬ ∃ i < count, a = zeroAddress i) :
    maskedMemory m count a = m a := by
  unfold maskedMemory; exact if_neg h

theorem zero_address_injective {i j : Nat} (hi : i < 2^24) (hj : j < 2^24)
    (same : zeroAddress i = zeroAddress j) : i = j := by
  have n := congrArg BitVec.toNat same
  simp only [zeroAddress, wordAddress, leafDest, BitVec.toNat_ofNat] at n
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at n
  omega

theorem masked_memory_zero (m : Word → Word) : maskedMemory m 0 = m := by
  funext a
  simp [maskedMemory]

theorem set_pc_mem (t : MachineState) (v : Word) : (t.setPC v).mem = t.mem := rfl

private theorem get_reg_set_mem (t : MachineState) (a v : Word) (r : Reg) :
    (t.setMem a v).getReg r = t.getReg r := by cases r <;> rfl

private theorem offset_word : ∀ u : Fin 128,
    BitVec.ofNat 64 2048 + signExtend12 (BitVec.ofNat 12 (32*u.val+31+2048)) = BitVec.ofNat 64 (32*u.val+31) := by decide

private theorem byte_offset_aligned (word i : Nat) (small : i < 8) :
    byteOffset (BitVec.ofNat 64 (8*word+i)) = i := by
  unfold byteOffset
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change ((8*word+i)%2^64) &&& (2^3-1) = i
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem align_word (word i : Nat) (small : i < 8) :
    alignToDword (BitVec.ofNat 64 (8*word+i)) = BitVec.ofNat 64 (8*word) := by
  have split := alignToDword_add_byteOffset (BitVec.ofNat 64 (8*word+i))
  rw [byte_offset_aligned word i small] at split
  have joined : BitVec.ofNat 64 (8*word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8*word+i) := by
    rw [← BitVec.ofNat_add]
  have eq := congrArg (fun v : Word => v-BitVec.ofNat 64 i) (split.trans joined.symm)
  simpa only [BitVec.add_sub_cancel] using eq

private theorem replace_top_zero (w : Word) : replaceByte w 7 0#8 = w &&& leafMask := by
  have m : ~~~(0xFF#64 <<< (7*8)) = BitVec.ofNat 64 (2^56-1) := by decide
  have z : ((0#8).zeroExtend 64) <<< (7*8) = 0#64 := by decide
  simp only [replaceByte, m, z, BitVec.or_zero, leafMask]

/-- Inside an iteration whose cursor is leaf `j`, after `u` masked leaves. -/
structure InnerAt (s0 : MachineState) (j u : Nat) (st : MachineState) : Prop where
  cursor : st.getReg .x29 = wordAddress (leafDest j) + BitVec.ofNat 64 2048
  step : st.getReg .x31 = BitVec.ofNat 64 (2^64-4096)
  regs : ∀ r, r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → st.getReg r = s0.getReg r
  mem : st.mem = maskedMemory s0.mem (j+u)

def maskStep (u : Nat) (st : MachineState) : MachineState := execInstrBr st (maskStore u)

private theorem mask_address (st : MachineState) (j u : Nat) (hu : u < 128)
    (cursor : st.getReg .x29 = wordAddress (leafDest j) + BitVec.ofNat 64 2048) :
    st.getReg .x29 + signExtend12 (BitVec.ofNat 12 (32*u+31+2048)) = BitVec.ofNat 64 (8*(leafDest (j+u)+3)+7) := by
  rw [cursor, BitVec.add_assoc, show BitVec.ofNat 64 2048 + signExtend12 (BitVec.ofNat 12 (32*u+31+2048)) = BitVec.ofNat 64 (32*u+31) from offset_word ⟨u, hu⟩]
  unfold wordAddress leafDest
  rw [← BitVec.ofNat_add]
  congr 1
  omega

theorem mask_step_reg (st : MachineState) (u : Nat) (r : Reg) : (maskStep u st).getReg r = st.getReg r := by
  simp only [maskStep, maskStore, execInstrBr, MachineState.getReg_setPC, MachineState.setByte, get_reg_set_mem]

theorem mask_step_at (s0 st : MachineState) (j u : Nat) (hu : u < 128) (bound : j+u < 2^24)
    (at_ : InnerAt s0 j u st) : InnerAt s0 j (u+1) (maskStep u st) := by
  have addr := mask_address st j u hu at_.cursor
  have zero : (st.getReg .x0).truncate 8 = 0#8 := by
    rw [show st.getReg .x0 = 0#64 from rfl]; rfl
  refine ⟨(mask_step_reg _ _ _).trans at_.cursor, (mask_step_reg _ _ _).trans at_.step,
    fun r a b c => (mask_step_reg _ _ r).trans (at_.regs r a b c), ?_⟩
  have stored : (maskStep u st).mem =
      (st.setMem (zeroAddress (j+u)) (st.mem (zeroAddress (j+u)) &&& leafMask)).mem := by
    simp only [maskStep, maskStore, execInstrBr, MachineState.setByte, addr, align_word _ 7 (by decide),
      byte_offset_aligned _ 7 (by decide), zero, set_pc_mem]
    rw [replace_top_zero]
    rfl
  rw [stored]
  funext a
  simp only [MachineState.setMem, at_.mem]
  have old : maskedMemory s0.mem (j+u) (zeroAddress (j+u)) = s0.mem (zeroAddress (j+u)) := by
    apply masked_miss
    rintro ⟨i, lt, same⟩
    have := zero_address_injective (by omega) (by omega) same
    omega
  by_cases hit : a = zeroAddress (j+u)
  · subst hit
    simp only [beq_self_eq_true, ite_true]
    rw [old, masked_hit _ _ _ ⟨j+u, by omega, rfl⟩]
  · have neq : (a == zeroAddress (j+u)) = false := by simpa using hit
    have iff : (∃ i < j+(u+1), a = zeroAddress i) ↔ (∃ i < j+u, a = zeroAddress i) := by
      constructor
      · rintro ⟨i, lt, same⟩
        refine ⟨i, ?_, same⟩
        by_contra ge
        exact hit (by rw [same, show i = j+u by omega])
      · rintro ⟨i, lt, same⟩
        exact ⟨i, by omega, same⟩
    simp only [neq, Bool.false_eq_true, ite_false, maskedMemory, iff]

theorem mask_step_pc (st : MachineState) (u : Nat) : (maskStep u st).pc = st.pc + 4 := by
  simp only [maskStep, maskStore, execInstrBr, MachineState.setPC, MachineState.setByte, MachineState.setMem]

theorem jal_mem (t : MachineState) (off : BitVec 21) : (execInstrBr t (.JAL .x0 off)).mem = t.mem := rfl
theorem jal_reg (t : MachineState) (off : BitVec 21) (r : Reg) :
    (execInstrBr t (.JAL .x0 off)).getReg r = t.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC]; rfl
theorem jal_pc (t : MachineState) (off : BitVec 21) :
    (execInstrBr t (.JAL .x0 off)).pc = t.pc + signExtend21 off := rfl
theorem sub_mem (t : MachineState) (rd a b : Reg) : (execInstrBr t (.SUB rd a b)).mem = t.mem := by
  cases rd <;> rfl
theorem addi_mem (t : MachineState) (rd a : Reg) (i : BitVec 12) : (execInstrBr t (.ADDI rd a i)).mem = t.mem := by
  cases rd <;> rfl
theorem srli_mem (t : MachineState) (rd a : Reg) (i : BitVec 6) : (execInstrBr t (.SRLI rd a i)).mem = t.mem := by
  cases rd <;> rfl
theorem sub_pc (t : MachineState) (rd a b : Reg) : (execInstrBr t (.SUB rd a b)).pc = t.pc + 4 := by
  cases rd <;> rfl
theorem addi_pc (t : MachineState) (rd a : Reg) (i : BitVec 12) : (execInstrBr t (.ADDI rd a i)).pc = t.pc + 4 := by
  cases rd <;> rfl
theorem srli_pc (t : MachineState) (rd a : Reg) (i : BitVec 6) : (execInstrBr t (.SRLI rd a i)).pc = t.pc + 4 := by
  cases rd <;> rfl
theorem sub_reg (t : MachineState) (rd a b r : Reg) (ne : rd ≠ r) :
    (execInstrBr t (.SUB rd a b)).getReg r = t.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ ne]
theorem addi_reg (t : MachineState) (rd a r : Reg) (i : BitVec 12) (ne : rd ≠ r) :
    (execInstrBr t (.ADDI rd a i)).getReg r = t.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ ne]
theorem srli_reg (t : MachineState) (rd a r : Reg) (i : BitVec 6) (ne : rd ≠ r) :
    (execInstrBr t (.SRLI rd a i)).getReg r = t.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ ne]
theorem sub_dest (t : MachineState) (rd a b : Reg) (ne : rd ≠ .x0) :
    (execInstrBr t (.SUB rd a b)).getReg rd = t.getReg a - t.getReg b := by
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq ne]
theorem addi_dest (t : MachineState) (rd a : Reg) (i : BitVec 12) (ne : rd ≠ .x0) :
    (execInstrBr t (.ADDI rd a i)).getReg rd = t.getReg a + signExtend12 i := by
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq ne]
theorem srli_dest (t : MachineState) (rd a : Reg) (i : BitVec 6) (ne : rd ≠ .x0) :
    (execInstrBr t (.SRLI rd a i)).getReg rd = t.getReg a >>> i.toNat := by
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq ne]

theorem lui_mem (t : MachineState) (rd : Reg) (i : BitVec 20) : (execInstrBr t (.LUI rd i)).mem = t.mem := by
  cases rd <;> rfl
theorem lui_pc (t : MachineState) (rd : Reg) (i : BitVec 20) : (execInstrBr t (.LUI rd i)).pc = t.pc + 4 := by
  cases rd <;> rfl
theorem lui_reg (t : MachineState) (rd r : Reg) (i : BitVec 20) (ne : rd ≠ r) :
    (execInstrBr t (.LUI rd i)).getReg r = t.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ ne]

/-- Word `u` of block `b` of the unrolled loop. -/
def innerPC (b u : Nat) : Word := BitVec.ofNat 64 (4096+4*(26+129*b+u))

private theorem pc_word (base off : Nat) :
    BitVec.ofNat 64 (4096+4*base) + BitVec.ofNat 64 (4*off) = BitVec.ofNat 64 (4096+4*(base+off)) := by
  rw [← BitVec.ofNat_add]; congr 1; omega

private theorem inner_next (b u : Nat) : innerPC b u + 4 = innerPC b (u+1) := by
  unfold innerPC; rw [show (4 : Word) = BitVec.ofNat 64 (4*1) from rfl, pc_word]; congr 2

theorem mask_step_steps (s0 st : MachineState) (b j u : Nat) (hb : b < 256) (hu : u < 128) (bound : j+u < 2^24)
    (at_ : InnerAt s0 j u st) (pc : st.pc = innerPC b u) (fuel : Nat) :
    execute packedWideCommitImage (1+fuel) st true =
      (do let result ← execute packedWideCommitImage fuel (maskStep u st) true
          return result.charge 1 0) := by
  have addr := mask_address st j u hu at_.cursor
  let states : Nat → MachineState := fun i => if i = 0 then st else maskStep u st
  have valid : accessValid (st.getReg .x29 + signExtend12 (BitVec.ofNat 12 (32*u+31+2048))) 1 = true := by
    rw [addr]
    simp only [accessValid, rangeValid, leafDest, BitVec.toNat_ofNat,
      Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES]
    omega
  exact CommitGolfCandidate.execute_unit_steps packedWideCommitImage 1 fuel states true (by
    intro i inside
    interval_cases i
    refine ⟨.base (maskStore u), zero_fetch _ _ (zero_decode_store b u hb hu) (by omega) _ pc, ?_, rfl⟩
    show ordinaryStep st (.base (maskStore u)) = some (maskStep u st)
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, maskStore, valid, ite_true]
    rfl)

/-- Run sub-blocks `u, u+1, …, u+k-1` of one block. -/
def maskRun : Nat → Nat → MachineState → MachineState
  | _, 0, s => s
  | u, k+1, s => maskRun (u+1) k (maskStep u s)

theorem mask_run_post (s0 : MachineState) (b j : Nat) :
    ∀ (k u : Nat) (st : MachineState), InnerAt s0 j u st → st.pc = innerPC b u → u+k ≤ 128 → j+u+k ≤ 2^24 →
      InnerAt s0 j (u+k) (maskRun u k st) ∧ (maskRun u k st).pc = innerPC b (u+k) := by
  intro k
  induction k with
  | zero => intro u st at_ pc _ _; exact ⟨at_, pc⟩
  | succ k ih =>
    intro u st at_ pc room bound
    have next := mask_step_at s0 st j u (by omega) (by omega) at_
    have npc : (maskStep u st).pc = innerPC b (u+1) := by
      rw [mask_step_pc, pc, inner_next]
    have r := ih (u+1) _ next npc (by omega) (by omega)
    simp only [maskRun]
    rw [show u+(k+1) = u+1+k by omega]
    exact r

theorem mask_run_execute (s0 : MachineState) (b j : Nat) (hb : b < 256) :
    ∀ (k u : Nat) (st : MachineState), InnerAt s0 j u st → st.pc = innerPC b u → u+k ≤ 128 → j+u+k ≤ 2^24 →
      ∀ fuel, execute packedWideCommitImage (k+fuel) st true =
        (do let result ← execute packedWideCommitImage fuel (maskRun u k st) true
            return result.charge k 0) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ fuel; simp [maskRun, Execution.charge]
  | succ k ih =>
    intro u st at_ pc room bound fuel
    rw [show (k+1)+fuel = 1+(k+fuel) by omega, mask_step_steps s0 st b j u hb (by omega) (by omega) at_ pc]
    have next := mask_step_at s0 st j u (by omega) (by omega) at_
    have npc : (maskStep u st).pc = innerPC b (u+1) := by
      rw [mask_step_pc, pc, inner_next]
    rw [ih (u+1) _ next npc (by omega) (by omega) fuel]
    simp only [maskRun, bind_assoc, pure_bind, Execution.charge]
    simp only [show ∀ c, 1 + (k+c) = (k+1)+c from fun c => by omega, Nat.zero_add]

theorem zero_advance_reg (t : MachineState) (r : Reg) (ne : r ≠ .x29) :
    (execInstrBr t zeroAdvance).getReg r = t.getReg r := by
  simp only [zeroAdvance, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ne)]

theorem zero_advance_cursor (t : MachineState) :
    (execInstrBr t zeroAdvance).getReg .x29 = t.getReg .x29 - t.getReg .x31 := by
  simp only [zeroAdvance, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x29) (by decide)]

theorem zero_advance_mem (t : MachineState) : (execInstrBr t zeroAdvance).mem = t.mem := by
  simp only [zeroAdvance, execInstrBr, MachineState.setReg, MachineState.setPC]

theorem zero_advance_pc (t : MachineState) : (execInstrBr t zeroAdvance).pc = t.pc + 4 := by
  simp only [zeroAdvance, execInstrBr, MachineState.setReg, MachineState.setPC]

/-- One block: 128 cleared leaf bytes, then the cursor advance. -/
def zeroBlock (s : MachineState) : MachineState := execInstrBr (maskRun 0 128 s) zeroAdvance

theorem zero_block_at (s0 st : MachineState) (b j : Nat) (bound : j+128 ≤ 2^24) (at_ : InnerAt s0 j 0 st)
    (pc : st.pc = innerPC b 0) :
    InnerAt s0 (j+128) 0 (zeroBlock st) ∧ (zeroBlock st).pc = innerPC (b+1) 0 := by
  obtain ⟨inner, ipc⟩ := mask_run_post s0 b j 128 0 st at_ pc (by omega) (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold zeroBlock
    rw [zero_advance_cursor, inner.cursor, inner.step]
    unfold wordAddress leafDest
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · unfold zeroBlock
    rw [zero_advance_reg _ _ (by decide)]
    exact inner.step
  · intro r a c d
    unfold zeroBlock
    rw [zero_advance_reg _ _ a]
    exact inner.regs r a c d
  · unfold zeroBlock
    rw [zero_advance_mem, inner.mem]
  · unfold zeroBlock
    rw [zero_advance_pc, ipc]
    unfold innerPC
    rw [show (4 : Word) = BitVec.ofNat 64 (4*1) from rfl, pc_word]
    congr 2

attribute [local irreducible] execute packedWideCommitImage in
theorem zero_block_steps (s0 st : MachineState) (b j : Nat) (hb : b < 256) (bound : j+128 ≤ 2^24)
    (at_ : InnerAt s0 j 0 st) (pc : st.pc = innerPC b 0) (fuel : Nat) :
    execute packedWideCommitImage (129+fuel) st true =
      (do let result ← execute packedWideCommitImage fuel (zeroBlock st) true
          return result.charge 129 0) := by
  obtain ⟨_, ipc⟩ := mask_run_post s0 b j 128 0 st at_ pc (by omega) (by omega)
  have run := mask_run_execute s0 b j hb 128 0 st at_ pc (by omega) (by omega) (1+fuel)
  have fA := zero_fetch (26+129*b+128) _ (zero_decode_advance b hb) (by omega) (maskRun 0 128 st)
    (by rw [ipc]; rfl)
  have stepA : ordinaryStep (maskRun 0 128 st) (.base zeroAdvance) = some (zeroBlock st) := by
    unfold zeroBlock zeroAdvance; rfl
  rw [show 129+fuel = 128+(1+fuel) by omega, run]
  rw [show 1+fuel = fuel+1 by omega, CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ fA stepA]
  simp only [bind_assoc, pure_bind, Execution.charge, instructionCycles, zeroAdvance, Nat.zero_add,
    show ∀ c, 128+(1+c) = 129+c from fun c => by omega]

/-- `k` consecutive blocks. -/
def blocksRun : Nat → MachineState → MachineState
  | 0, s => s
  | k+1, s => blocksRun k (zeroBlock s)

theorem blocks_post (s0 : MachineState) :
    ∀ (k b j : Nat) (st : MachineState), InnerAt s0 j 0 st → st.pc = innerPC b 0 → j+128*k ≤ 2^24 →
      InnerAt s0 (j+128*k) 0 (blocksRun k st) ∧ (blocksRun k st).pc = innerPC (b+k) 0 := by
  intro k
  induction k with
  | zero => intro b j st at_ pc _; exact ⟨at_, pc⟩
  | succ k ih =>
    intro b j st at_ pc bound
    obtain ⟨next, npc⟩ := zero_block_at s0 st b j (by omega) at_ pc
    have r := ih (b+1) (j+128) _ next npc (by omega)
    simp only [blocksRun]
    rw [show j+128*(k+1) = j+128+128*k by omega, show b+(k+1) = b+1+k by omega]
    exact r

theorem blocks_execute (s0 : MachineState) :
    ∀ (k b j : Nat) (st : MachineState), InnerAt s0 j 0 st → st.pc = innerPC b 0 → b+k ≤ 256 → j+128*k ≤ 2^24 →
      ∀ fuel, execute packedWideCommitImage (129*k+fuel) st true =
        (do let result ← execute packedWideCommitImage fuel (blocksRun k st) true
            return result.charge (129*k) 0) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ fuel; simp [blocksRun, Execution.charge]
  | succ k ih =>
    intro b j st at_ pc room bound fuel
    rw [show 129*(k+1)+fuel = 129+(129*k+fuel) by omega,
      zero_block_steps s0 st b j (by omega) (by omega) at_ pc]
    obtain ⟨next, npc⟩ := zero_block_at s0 st b j (by omega) at_ pc
    rw [ih (b+1) (j+128) _ next npc (by omega) (by omega) fuel]
    simp only [blocksRun, bind_assoc, pure_bind, Execution.charge]
    simp only [show ∀ c, 129 + (129*k+c) = 129*(k+1)+c from fun c => by omega, Nat.zero_add]

def zeroLoopPC : Word := innerPC 0 0
def latchPC : Word := BitVec.ofNat 64 (4096+4*33050)
def loopJalPC : Word := BitVec.ofNat 64 (4096+4*33051)
def zeroExitPC : Word := BitVec.ofNat 64 (4096+4*33052)

/-- One loop iteration: 256 blocks, then the latch `beq`, and the back `jal` when the latch falls through. -/
def zeroBody (s : MachineState) : MachineState :=
  let t := execInstrBr (blocksRun 256 s) zeroLatch
  if t.pc = loopJalPC then execInstrBr t zeroLoopJal else t

def zeroLoop : Nat → MachineState → MachineState
  | 0, s => s
  | k+1, s => zeroLoop k (zeroBody s)

attribute [irreducible] zeroLoop

theorem latch_reg (t : MachineState) (r : Reg) : (execInstrBr t zeroLatch).getReg r = t.getReg r := by
  simp only [zeroLatch, execInstrBr]; split <;> exact MachineState.getReg_setPC
theorem latch_mem (t : MachineState) : (execInstrBr t zeroLatch).mem = t.mem := by
  simp only [zeroLatch, execInstrBr]; split <;> rfl
theorem loop_jal_reg (t : MachineState) (r : Reg) : (execInstrBr t zeroLoopJal).getReg r = t.getReg r :=
  jal_reg t _ r
theorem loop_jal_mem (t : MachineState) : (execInstrBr t zeroLoopJal).mem = t.mem := jal_mem t _
theorem loop_jal_pc (t : MachineState) (pc : t.pc = loopJalPC) : (execInstrBr t zeroLoopJal).pc = zeroLoopPC := by
  unfold zeroLoopJal
  rw [jal_pc, pc]
  rfl

private theorem latch_cases (s0 st : MachineState) (j : Nat) (bound : j+32768 ≤ 2^24) (at_ : InnerAt s0 j 0 st)
    (stop : s0.getReg .x28 = wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048) (pc : st.pc = zeroLoopPC) :
    InnerAt s0 (j+32768) 0 (blocksRun 256 st) ∧
    (execInstrBr (blocksRun 256 st) zeroLatch).pc = if j+32768 = 2^24 then zeroExitPC else loopJalPC := by
  obtain ⟨inner, ipc⟩ := blocks_post s0 256 0 j st at_ pc (by omega)
  refine ⟨inner, ?_⟩
  have cur : (blocksRun 256 st).getReg .x29 = wordAddress (leafDest (j+32768)) + BitVec.ofNat 64 2048 := inner.cursor
  have end_ : (blocksRun 256 st).getReg .x28 = wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048 :=
    (inner.regs .x28 (by decide) (by decide) (by decide)).trans stop
  have tpc : (blocksRun 256 st).pc = latchPC := by rw [ipc]; rfl
  simp only [zeroLatch, execInstrBr, cur, end_, tpc]
  by_cases last : j+32768 = 2^24
  · rw [if_pos last, last]
    simp only [beq_self_eq_true, if_true, MachineState.setPC]
    rfl
  · have differ : wordAddress (leafDest (j+32768)) + BitVec.ofNat 64 2048 ≠ wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048 := by
      intro same
      have n := congrArg BitVec.toNat same
      simp only [wordAddress, leafDest, BitVec.toNat_add, BitVec.toNat_ofNat] at n
      omega
    have nb : (wordAddress (leafDest (j+32768)) + BitVec.ofNat 64 2048 == wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048) = false := by
      simpa using differ
    rw [if_neg last]
    simp only [nb, Bool.false_eq_true, if_false, MachineState.setPC]
    rfl

private theorem exit_ne_jal : zeroExitPC ≠ loopJalPC := by decide

theorem zero_body_at (s0 st : MachineState) (j : Nat) (bound : j+32768 ≤ 2^24) (at_ : InnerAt s0 j 0 st)
    (stop : s0.getReg .x28 = wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048) (pc : st.pc = zeroLoopPC) :
    InnerAt s0 (j+32768) 0 (zeroBody st) ∧
      (zeroBody st).pc = if j+32768 = 2^24 then zeroExitPC else zeroLoopPC := by
  obtain ⟨inner, lpc⟩ := latch_cases s0 st j bound at_ stop pc
  have latched : InnerAt s0 (j+32768) 0 (execInstrBr (blocksRun 256 st) zeroLatch) :=
    ⟨(latch_reg _ _).trans inner.cursor, (latch_reg _ _).trans inner.step,
     fun r a c d => (latch_reg _ r).trans (inner.regs r a c d), (latch_mem _).trans inner.mem⟩
  by_cases last : j+32768 = 2^24
  · rw [if_pos last] at lpc ⊢
    have nj : ¬ (execInstrBr (blocksRun 256 st) zeroLatch).pc = loopJalPC := by rw [lpc]; exact exit_ne_jal
    unfold zeroBody
    simp only [if_neg nj]
    exact ⟨latched, lpc⟩
  · rw [if_neg last] at lpc ⊢
    unfold zeroBody
    simp only [if_pos lpc]
    exact ⟨⟨(loop_jal_reg _ _).trans latched.cursor, (loop_jal_reg _ _).trans latched.step,
      fun r a c d => (loop_jal_reg _ r).trans (latched.regs r a c d), (loop_jal_mem _).trans latched.mem⟩,
      loop_jal_pc _ lpc⟩

attribute [local irreducible] execute packedWideCommitImage in
theorem zero_body_steps (s0 st : MachineState) (j : Nat) (bound : j+32768 ≤ 2^24) (at_ : InnerAt s0 j 0 st)
    (stop : s0.getReg .x28 = wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048) (pc : st.pc = zeroLoopPC) (fuel : Nat) :
    execute packedWideCommitImage ((if j+32768 = 2^24 then 33025 else 33026)+fuel) st true =
      (do let result ← execute packedWideCommitImage fuel (zeroBody st) true
          return result.charge (if j+32768 = 2^24 then 33025 else 33026) 0) := by
  obtain ⟨inner, ipc⟩ := blocks_post s0 256 0 j st at_ pc (by omega)
  obtain ⟨_, lpc⟩ := latch_cases s0 st j bound at_ stop pc
  have tpc : (blocksRun 256 st).pc = BitVec.ofNat 64 (4096+4*33050) := by rw [ipc]; rfl
  have fL := zero_fetch 33050 _ zero_decode_latch (by decide) (blocksRun 256 st) tpc
  have stepL : ordinaryStep (blocksRun 256 st) (.base zeroLatch) = some (execInstrBr (blocksRun 256 st) zeroLatch) := by
    unfold zeroLatch; rfl
  by_cases last : j+32768 = 2^24
  · rw [if_pos last] at lpc ⊢
    have nj : ¬ (execInstrBr (blocksRun 256 st) zeroLatch).pc = loopJalPC := by rw [lpc]; exact exit_ne_jal
    have run := blocks_execute s0 256 0 j st at_ pc (by omega) (by omega) (1+fuel)
    rw [show 33025+fuel = 129*256+(1+fuel) by omega, run]
    rw [show 1+fuel = fuel+1 by omega, CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ fL stepL]
    have eq : zeroBody st = execInstrBr (blocksRun 256 st) zeroLatch := by
      unfold zeroBody; simp only [if_neg nj]
    rw [eq]
    simp only [bind_assoc, pure_bind, Execution.charge, instructionCycles, zeroLatch, Nat.zero_add,
      show ∀ c, 129*256+(1+c) = 33025+c from fun c => by omega]
  · rw [if_neg last] at lpc ⊢
    have run := blocks_execute s0 256 0 j st at_ pc (by omega) (by omega) (2+fuel)
    have fJ := zero_fetch 33051 _ zero_decode_loop_jal (by decide) (execInstrBr (blocksRun 256 st) zeroLatch) lpc
    have stepJ : ordinaryStep (execInstrBr (blocksRun 256 st) zeroLatch) (.base zeroLoopJal) =
        some (zeroBody st) := by
      unfold zeroBody; simp only [if_pos lpc]; unfold zeroLoopJal; rfl
    rw [show 33026+fuel = 129*256+(2+fuel) by omega, run]
    rw [show 2+fuel = (fuel+1)+1 by omega, CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ fL stepL,
      CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ fJ stepJ]
    simp only [bind_assoc, pure_bind, Execution.charge, instructionCycles, zeroLatch, zeroLoopJal, Nat.zero_add,
      show ∀ c, 129*256+(1+(1+c)) = 33026+c from fun c => by omega]

set_option maxRecDepth 1000000 in
theorem iter_last (j : Nat) (sum : j + 32768*(0+1) = 2^24) : j+32768 = 2^24 := by omega
set_option maxRecDepth 1000000 in
theorem iter_next (j k : Nat) (sum : j + 32768*(k+1+1) = 2^24) :
    j + 32768 + 32768*(k+1) = 2^24 ∧ ¬ j+32768 = 2^24 ∧ j+32768 ≤ 2^24 := by omega
theorem zero_loop_one (s : MachineState) : zeroLoop (0+1) s = zeroBody s := by unfold zeroLoop; unfold zeroLoop; rfl
theorem zero_loop_succ (k : Nat) (s : MachineState) : zeroLoop (k+1+1) s = zeroLoop (k+1) (zeroBody s) := by
  conv => lhs; unfold zeroLoop

attribute [local irreducible] execute packedWideCommitImage in
theorem zero_loop_execute (s0 : MachineState) (stop : s0.getReg .x28 = wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048) :
    ∀ (k j : Nat) (st : MachineState), InnerAt s0 j 0 st → st.pc = zeroLoopPC → j + 32768*(k+1) = 2^24 →
      ∀ fuel, execute packedWideCommitImage (33026*k+33025+fuel) st true =
        (do let result ← execute packedWideCommitImage fuel (zeroLoop (k+1) st) true
            return result.charge (33026*k+33025) 0) := by
  intro k
  induction k with
  | zero =>
    intro j st at_ pc sum fuel
    have last := iter_last j sum
    have r := zero_body_steps s0 st j (by rw [last]) at_ stop pc fuel
    rw [if_pos last] at r
    rw [show 33026*0+33025+fuel = 33025+fuel by omega, r, zero_loop_one]
  | succ k ih =>
    intro j st at_ pc sum fuel
    obtain ⟨sum, notLast, bnd⟩ := iter_next j k sum
    have r := zero_body_steps s0 st j bnd at_ stop pc (33026*k+33025+fuel)
    rw [if_neg notLast] at r
    obtain ⟨next, npc⟩ := zero_body_at s0 st j bnd at_ stop pc
    rw [if_neg notLast] at npc
    rw [show 33026*(k+1)+33025+fuel = 33026+(33026*k+33025+fuel) by omega, r,
      ih (j+32768) (zeroBody st) next npc sum fuel, zero_loop_succ]
    simp only [bind_assoc, pure_bind, Execution.charge]
    simp only [show ∀ c, 33026 + (33026*k+33025+c) = 33026*(k+1)+33025+c from fun c => by omega, Nat.zero_add]

theorem zero_loop_post (s0 : MachineState) (stop : s0.getReg .x28 = wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048) :
    ∀ (k j : Nat) (st : MachineState), InnerAt s0 j 0 st → st.pc = zeroLoopPC → j + 32768*(k+1) = 2^24 →
      InnerAt s0 (2^24) 0 (zeroLoop (k+1) st) ∧ (zeroLoop (k+1) st).pc = zeroExitPC := by
  intro k
  induction k with
  | zero =>
    intro j st at_ pc sum
    have last := iter_last j sum
    obtain ⟨next, npc⟩ := zero_body_at s0 st j (by rw [last]) at_ stop pc
    rw [if_pos last] at npc
    rw [last] at next
    rw [zero_loop_one]
    exact ⟨next, npc⟩
  | succ k ih =>
    intro j st at_ pc sum
    obtain ⟨sum, notLast, bnd⟩ := iter_next j k sum
    obtain ⟨next, npc⟩ := zero_body_at s0 st j bnd at_ stop pc
    rw [if_neg notLast] at npc
    rw [zero_loop_succ]
    exact ih (j+32768) (zeroBody st) next npc sum
def zeroLoopEntry (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr s zeroJump) zeroStart) stepSet) zeroBias) zeroWide
def zeroTail (t : MachineState) : MachineState := (parentSetupOps.drop 1).foldl execInstrBr t
def zeroLoopExit (s : MachineState) : MachineState := zeroLoop 512 (zeroLoopEntry s)
def zeroA (s : MachineState) : MachineState := execInstrBr (zeroLoopExit s) zeroSource
def zeroB (s : MachineState) : MachineState := execInstrBr (zeroA s) zeroBack
def zeroTailAt (s : MachineState) (i : Nat) : MachineState := ((parentSetupOps.drop 1).take i).foldl execInstrBr (zeroB s)
/-- The state after the truncation pass and the rest of the parent setup. -/
def zeroEntry (s : MachineState) : MachineState := zeroTail (zeroB s)

/-- Jump, four setup instructions, 511 iterations of 33,026 and a last one of 33,025, exit pair, four setup instructions. -/
def zeroEntryCost : Nat := 16909322

attribute [irreducible] zeroLoopExit

theorem zero_tail_mem (t : MachineState) : (zeroTail t).mem = t.mem := by
  simp only [zeroTail, parentSetupOps, List.drop, List.foldl, sub_mem, addi_mem]

section
variable (s : MachineState) (atLeaves : s.pc = 184608)
  (stride : s.getReg .x19 = 536870912) (stop : s.getReg .x21 = wordAddress (leafDest (2^24)))
  (stop28 : s.getReg .x28 = wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048)
include atLeaves stride stop stop28

/-- The two entry states before the bias and the wide step. -/
def zeroPre (s : MachineState) : MachineState := execInstrBr (execInstrBr (execInstrBr s zeroJump) zeroStart) stepSet
def zeroBiased (s : MachineState) : MachineState := execInstrBr (zeroPre s) zeroBias

theorem zero_loop_entry_reg (r : Reg) (h29 : r ≠ .x29) (h31 : r ≠ .x31) :
    (zeroLoopEntry s).getReg r = s.getReg r := by
  unfold zeroLoopEntry zeroWide zeroBias stepSet zeroStart zeroJump
  rw [lui_reg _ _ _ _ (Ne.symm h31), sub_reg _ _ _ _ _ (Ne.symm h29), addi_reg _ _ _ _ _ (Ne.symm h31),
    sub_reg _ _ _ _ _ (Ne.symm h29), jal_reg]

theorem zero_loop_entry_at :
    InnerAt (zeroLoopEntry s) 0 0 (zeroLoopEntry s) ∧ (zeroLoopEntry s).pc = zeroLoopPC := by
  have pre31 : (zeroPre s).getReg .x31 = BitVec.ofNat 64 (2^64-2048) := by
    unfold zeroPre stepSet
    rw [addi_dest _ _ _ _ (by decide)]
    rw [show (execInstrBr (execInstrBr s zeroJump) zeroStart).getReg .x0 = 0#64 from rfl]
    decide
  have pre29 : (zeroPre s).getReg .x29 = wordAddress (leafDest 0) := by
    unfold zeroPre stepSet zeroStart zeroJump
    rw [addi_reg _ _ _ _ _ (by decide), sub_dest _ _ _ _ (by decide),
      jal_reg, jal_reg, stop, stride]
    unfold wordAddress leafDest
    rw [show (536870912 : Word) = BitVec.ofNat 64 536870912 from rfl, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
    congr 1
  refine ⟨⟨?_, ?_, fun _ _ _ _ => rfl, (masked_memory_zero _).symm⟩, ?_⟩
  · change (execInstrBr (zeroBiased s) zeroWide).getReg .x29 = _
    unfold zeroWide
    rw [lui_reg _ _ _ _ (by decide)]
    unfold zeroBiased zeroBias
    rw [sub_dest _ _ _ _ (by decide), pre29, pre31]
    decide
  · unfold zeroLoopEntry zeroWide
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x31) (by decide)]
    decide
  · unfold zeroLoopEntry zeroWide zeroBias stepSet zeroStart zeroJump
    rw [lui_pc, sub_pc, addi_pc, sub_pc, jal_pc, atLeaves]; decide

theorem zero_loop_exit_post :
    InnerAt (zeroLoopEntry s) (2^24) 0 (zeroLoopExit s) ∧ (zeroLoopExit s).pc = zeroExitPC := by
  have entry := zero_loop_entry_at s atLeaves stride stop stop28
  have stop' : (zeroLoopEntry s).getReg .x28 = wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048 := by
    rw [zero_loop_entry_reg s atLeaves stride stop stop28 .x28 (by decide) (by decide), stop28]
  unfold zeroLoopExit
  exact zero_loop_post _ stop' 511 0 _ entry.1 entry.2 (by omega)

theorem zero_entry_mem : (zeroEntry s).mem = maskedMemory s.mem (2^24) := by
  have post := zero_loop_exit_post s atLeaves stride stop stop28
  unfold zeroEntry zeroB zeroA zeroBack zeroSource
  rw [zero_tail_mem, jal_mem, addi_mem, post.1.mem, Nat.add_zero]
  unfold zeroLoopEntry zeroWide zeroBias stepSet zeroStart zeroJump
  rw [lui_mem, sub_mem, addi_mem, sub_mem, jal_mem]

theorem zero_exit_reg (r : Reg) (h29 : r ≠ .x29) (h30 : r ≠ .x30) (h31 : r ≠ .x31) :
    (zeroLoopExit s).getReg r = s.getReg r := by
  have post := zero_loop_exit_post s atLeaves stride stop stop28
  rw [post.1.regs r h29 h30 h31]
  exact zero_loop_entry_reg s atLeaves stride stop stop28 r h29 h31

end

private theorem set_reg_get (t : MachineState) (rd rs : Reg) (value : Word) :
    (t.setReg rd value).getReg rs = if rd = rs ∧ rd ≠ .x0 then value else t.getReg rs := by
  by_cases same : rd = rs
  · subst rs
    by_cases zero : rd = .x0
    · subst rd; rfl
    · simp [zero, MachineState.getReg_setReg_eq]
  · simp [same, MachineState.getReg_setReg_ne]

/-- Registers other than the pass's scratch registers `x29..x31` agree. -/
def AgreeOffScratch (t u : MachineState) : Prop :=
  ∀ r, r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → t.getReg r = u.getReg r

theorem agree_addi {t u : MachineState} (h : AgreeOffScratch t u) (rd a : Reg) (i : BitVec 12)
    (ha29 : a ≠ .x29) (ha30 : a ≠ .x30) (ha31 : a ≠ .x31) :
    AgreeOffScratch (execInstrBr t (.ADDI rd a i)) (execInstrBr u (.ADDI rd a i)) := by
  intro r h29 h30 h31
  simp only [execInstrBr, MachineState.getReg_setPC, set_reg_get, h a ha29 ha30 ha31, h r h29 h30 h31]

theorem agree_sub {t u : MachineState} (h : AgreeOffScratch t u) (rd a b : Reg)
    (ha29 : a ≠ .x29) (ha30 : a ≠ .x30) (ha31 : a ≠ .x31)
    (hb29 : b ≠ .x29) (hb30 : b ≠ .x30) (hb31 : b ≠ .x31) :
    AgreeOffScratch (execInstrBr t (.SUB rd a b)) (execInstrBr u (.SUB rd a b)) := by
  intro r h29 h30 h31
  simp only [execInstrBr, MachineState.getReg_setPC, set_reg_get, h a ha29 ha30 ha31, h b hb29 hb30 hb31,
    h r h29 h30 h31]

theorem zero_entry_agree (s : MachineState) (atLeaves : s.pc = 184608)
    (stride : s.getReg .x19 = 536870912) (stop : s.getReg .x21 = wordAddress (leafDest (2^24)))
    (stop28 : s.getReg .x28 = wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048) :
    AgreeOffScratch (zeroEntry s) (parentSetup s 5) := by
  have exit_ : AgreeOffScratch (zeroLoopExit s) s := zero_exit_reg s atLeaves stride stop stop28
  have a := agree_addi exit_ .x10 .x21 4032 (by decide) (by decide) (by decide)
  have b : AgreeOffScratch (execInstrBr (execInstrBr (zeroLoopExit s) zeroSource) zeroBack)
      (execInstrBr s (.ADDI .x10 .x21 4032)) := by
    intro r h29 h30 h31
    unfold zeroBack zeroSource
    rw [jal_reg]
    exact a r h29 h30 h31
  unfold zeroEntry zeroB zeroA zeroTail parentSetup parentSetupOps
  simp only [List.drop, List.take, List.foldl]
  exact agree_addi (agree_addi (agree_addi (agree_sub b .x12 .x21 .x19 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide))
    .x12 .x12 4064 (by decide) (by decide) (by decide)) .x11 .x0 64 (by decide) (by decide) (by decide))
    .x13 .x0 0 (by decide) (by decide) (by decide)

theorem zero_entry_pc (s : MachineState) (atLeaves : s.pc = 184608)
    (stride : s.getReg .x19 = 536870912) (stop : s.getReg .x21 = wordAddress (leafDest (2^24)))
    (stop28 : s.getReg .x28 = wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048) :
    (zeroEntry s).pc = 184628 := by
  have post := zero_loop_exit_post s atLeaves stride stop stop28
  unfold zeroEntry zeroB zeroA zeroTail parentSetupOps zeroBack zeroSource
  simp only [List.drop, List.foldl, addi_pc, sub_pc, jal_pc, post.2]
  rfl

attribute [local irreducible] execute packedWideCommitImage in
theorem zero_exit_steps (s : MachineState) (exitPC : (zeroLoopExit s).pc = zeroExitPC) (fuel : Nat) :
    execute packedWideCommitImage (2+fuel) (zeroLoopExit s) true =
      (do let result ← execute packedWideCommitImage fuel (zeroB s) true
          return result.charge 2 0) := by
  have apc : (zeroA s).pc = BitVec.ofNat 64 (4096+4*33053) := by
    unfold zeroA zeroSource; rw [addi_pc, exitPC]; rfl
  have stepA : ordinaryStep (zeroLoopExit s) (.base zeroSource) = some (zeroA s) := by
    unfold zeroA zeroSource; rfl
  have stepB : ordinaryStep (zeroA s) (.base zeroBack) = some (zeroB s) := by
    unfold zeroB zeroBack; rfl
  have fA := zero_fetch 33052 _ zero_decode_source (by decide) _ exitPC
  have fB := zero_fetch 33053 _ zero_decode_back (by decide) _ apc
  rw [Nat.add_comm 2 fuel, show fuel + 2 = (fuel+1)+1 by omega,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ fA stepA,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ fB stepB]
  simp only [bind_assoc, pure_bind, Execution.charge, instructionCycles, zeroSource, zeroBack, Nat.zero_add,
    show ∀ c, 1+(1+c) = 2+c from fun c => by omega]

attribute [local irreducible] execute packedWideCommitImage in
theorem zero_tail_steps (s : MachineState) (bpc : (zeroB s).pc = BitVec.ofNat 64 (4096+4*45129)) (fuel : Nat) :
    execute packedWideCommitImage (4+fuel) (zeroB s) true =
      (do let result ← execute packedWideCommitImage fuel (zeroEntry s) true
          return result.charge 4 0) := by
  have tailPC (i : Nat) (h : i < 4) : (zeroTailAt s i).pc = BitVec.ofNat 64 (4096+4*(45129+i)) := by
    interval_cases i <;> simp only [zeroTailAt, parentSetupOps, List.drop, List.take, List.foldl, addi_pc, sub_pc, bpc] <;> rfl
  have tailStep (i : Nat) (h : i < 4) : ordinaryStep (zeroTailAt s i) (.base ((parentSetupOps[i+1]?).getD .EBREAK)) =
      some (zeroTailAt s (i+1)) := by
    interval_cases i <;>
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, parentSetupOps, zeroTailAt, List.drop, List.take,
        List.foldl, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ite_true]
  have run := CommitGolfCandidate.execute_unit_steps packedWideCommitImage 4 fuel (zeroTailAt s) true (by
    intro i inside
    refine ⟨_, packed_wide_fetch_parent_setup ⟨i, inside⟩ _ (tailPC i inside), tailStep i inside, ?_⟩
    interval_cases i <;> rfl)
  have done : zeroTailAt s 4 = zeroEntry s := by
    simp only [zeroTailAt, zeroEntry, zeroTail, parentSetupOps, List.drop, List.take]
  rw [← done]
  exact run

attribute [local irreducible] execute packedWideCommitImage in
theorem zero_entry_execute (s : MachineState) (atLeaves : s.pc = 184608)
    (stride : s.getReg .x19 = 536870912) (stop : s.getReg .x21 = wordAddress (leafDest (2^24)))
    (stop28 : s.getReg .x28 = wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048) (fuel : Nat) :
    execute packedWideCommitImage (zeroEntryCost+fuel) s true =
      (do let result ← execute packedWideCommitImage fuel (zeroEntry s) true
          return result.charge zeroEntryCost 0) := by
  have entry := zero_loop_entry_at s atLeaves stride stop stop28
  have post := zero_loop_exit_post s atLeaves stride stop stop28
  have stop' : (zeroLoopEntry s).getReg .x28 = wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048 := by
    rw [zero_loop_entry_reg s atLeaves stride stop stop28 .x28 (by decide) (by decide), stop28]
  let s1 := execInstrBr s zeroJump
  let s2 := execInstrBr s1 zeroStart
  have pc1 : s1.pc = BitVec.ofNat 64 (4096+4*22) := by
    unfold s1 zeroJump; rw [jal_pc, atLeaves]; rfl
  have pc2 : s2.pc = BitVec.ofNat 64 (4096+4*23) := by
    unfold s2 zeroStart; rw [sub_pc, pc1]; rfl
  have pc3 : (zeroPre s).pc = BitVec.ofNat 64 (4096+4*24) := by
    unfold zeroPre stepSet; rw [addi_pc]; change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : (zeroBiased s).pc = BitVec.ofNat 64 (4096+4*25) := by
    unfold zeroBiased zeroBias; rw [sub_pc, pc3]; rfl
  have fJ := zero_fetch 45128 _ zero_decode_jump (by decide) s (by rw [atLeaves]; rfl)
  have fS := zero_fetch 22 _ zero_decode_start (by decide) _ pc1
  have fO := zero_fetch 23 _ zero_decode_ones (by decide) _ pc2
  have fBi := zero_fetch 24 _ zero_decode_bias (by decide) _ pc3
  have fW := zero_fetch 25 _ zero_decode_wide (by decide) _ pc4
  have stepJ : ordinaryStep s (.base zeroJump) = some s1 := by unfold s1 zeroJump; rfl
  have stepS : ordinaryStep s1 (.base zeroStart) = some s2 := by unfold s2 zeroStart; rfl
  have stepO : ordinaryStep s2 (.base stepSet) = some (zeroPre s) := by
    unfold zeroPre stepSet; rfl
  have stepBi : ordinaryStep (zeroPre s) (.base zeroBias) = some (zeroBiased s) := by
    unfold zeroBiased zeroBias; rfl
  have stepW : ordinaryStep (zeroBiased s) (.base zeroWide) = some (zeroLoopEntry s) := by
    unfold zeroWide; rfl
  have loopRun := zero_loop_execute _ stop' 511 0 (zeroLoopEntry s) entry.1 entry.2 (by omega) (2+(4+fuel))
  have exitEq : zeroLoop (511+1) (zeroLoopEntry s) = zeroLoopExit s := by unfold zeroLoopExit; rfl
  have apc : (zeroA s).pc = BitVec.ofNat 64 (4096+4*33053) := by
    unfold zeroA zeroSource; rw [addi_pc, post.2]; rfl
  have bpc : (zeroB s).pc = BitVec.ofNat 64 (4096+4*45129) := by
    unfold zeroB zeroBack; rw [jal_pc, apc]; rfl
  rw [show zeroEntryCost+fuel = (((((33026*511+33025+(2+(4+fuel)))+1)+1)+1)+1)+1 by unfold zeroEntryCost; omega,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ fJ stepJ,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ fS stepS,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ fO stepO,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ fBi stepBi,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ fW stepW, loopRun, exitEq]
  simp only [bind_assoc, pure_bind]
  rw [zero_exit_steps s post.2]
  simp only [bind_assoc, pure_bind]
  rw [zero_tail_steps s bpc]
  simp only [bind_assoc, pure_bind, Execution.charge, instructionCycles, zeroJump, zeroStart, stepSet, zeroBias,
    zeroWide, zeroEntryCost, Nat.zero_add]
  have arith : ∀ c : Nat, 1 + (1 + (1 + (1 + (1 + (33026 * 511 + 33025 + (2 + (4 + c))))))) = 16909322 + c := fun c => by omega
  simp only [arith]

theorem zero_entry_ready (state : MachineState) (atSetup : state.pc=184608)
    (selector : state.getReg .x5=0) (heap : state.getReg .x9=4294971424)
    (stride : state.getReg .x19=536870912)
    (stop : state.getReg .x21=wordAddress (leafDest (2^24)))
    (stop28 : state.getReg .x28 = wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048) :
    ParentRegs (zeroEntry state) (2^24-1) ∧ (zeroEntry state).pc=184628 ∧
      (zeroEntry state).getReg .x8=state.getReg .x8 := by
  have old := packed_wide_parent_setup_ready state atSetup selector heap stride stop
  have agree := zero_entry_agree state atSetup stride stop stop28
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩, zero_entry_pc state atSetup stride stop stop28, ?_⟩
  · rw [agree _ (by decide) (by decide) (by decide)]; exact old.1.source
  · rw [agree _ (by decide) (by decide) (by decide)]; exact old.1.target
  · rw [agree _ (by decide) (by decide) (by decide)]; exact old.1.selector
  · rw [agree _ (by decide) (by decide) (by decide)]; exact old.1.size
  · rw [agree _ (by decide) (by decide) (by decide)]; exact old.1.primitive
  · rw [agree _ (by decide) (by decide) (by decide)]; exact old.1.heap
  · rw [agree _ (by decide) (by decide) (by decide)]; exact old.2.2

end TwoPermutationPrototype.RV64
