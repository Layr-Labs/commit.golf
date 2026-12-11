import CommitGolfCandidate.QuadOpeningCapMoves
import CommitGolfCandidate.QuadByteMarks

/-! # The unrolled byte-mark sweep (opening words 2877..3520)

After the last record the cap marks of the 256 cap groups are bytes at `markBase + 256 .. 511`.
The sweep builds every internal mark, parents `255` down to `1`, before the cap cursor starts at the
root. Marks are bytes, so a parent quadruple `N .. N+3` (`N ≡ 0 mod 4`) has its eight children in
the single aligned dword at `markBase + 2N`:

```
ld   x28, 2N(x26)        ; children 2N .. 2N+7
srli x29, x28, 8
or   x28, x28, x29       ; byte 2k is now child 2(N+k) | child 2(N+k)+1
sb   x28, N(x26)
srli x28, x28, 16 ; sb x28, N+1(x26)
srli x28, x28, 16 ; sb x28, N+2(x26)
srli x28, x28, 16 ; sb x28, N+3(x26)
```

Sixty-three such groups (`N = 252, 248, .., 4`, ten words each) are followed by three
single-parent blocks for `N = 3, 2, 1` (`lbu, lbu, or, sb`), then `addi x6,x0,1; jal C₀`. -/

namespace TwoPermutationPrototype.QuadOpening
set_option maxRecDepth 8192
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp
open QOpening (markBase markWord mark_word_parent trapdoorBase proofBase nat_address_injective)

attribute [local simp] QOpening.getReg_setReg QOpening.getReg_setMem

def sweepWord : Nat := 2877

/-- The ten instructions building parents `N .. N+3`. -/
def sweepGroupCode (N : Nat) : List Instr :=
  [.LD .x28 .x26 (BitVec.ofNat 12 (2*N)), .SRLI .x29 .x28 8, .OR .x28 .x28 .x29,
   .SB .x26 .x28 (BitVec.ofNat 12 N),
   .SRLI .x28 .x28 16, .SB .x26 .x28 (BitVec.ofNat 12 (N+1)),
   .SRLI .x28 .x28 16, .SB .x26 .x28 (BitVec.ofNat 12 (N+2)),
   .SRLI .x28 .x28 16, .SB .x26 .x28 (BitVec.ofNat 12 (N+3))]

/-- The four instructions building the single parent `N`. -/
def singleCode (N : Nat) : List Instr :=
  [.LBU .x28 .x26 (BitVec.ofNat 12 (2*N)), .LBU .x29 .x26 (BitVec.ofNat 12 (2*N+1)),
   .OR .x28 .x28 .x29, .SB .x26 .x28 (BitVec.ofNat 12 N)]

/-- Group `g` builds parents `252 - 4g .. 255 - 4g`. -/
def groupParent (g : Nat) : Nat := 252 - 4*g

def sweepGroupWord (g : Nat) : Nat := sweepWord + 10*g

/-- Single block `j` builds parent `3 - j`. -/
def singleWord (j : Nat) : Nat := sweepWord + 630 + 4*j

def sweepJump : BitVec 21 := BitVec.ofNat 21 (2^21 + 4*1339 - 4*3523)

/-- Leave the sweep: point `x14` at the emission block of the destination's class, enter `C₀` at the root. -/
def endCode : List Instr :=
  [.ANDI .x14 .x21 7, .SLLI .x14 .x14 7, .ADD .x14 .x14 .x17, .ADDI .x6 .x0 1, .JAL .x0 sweepJump]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem sweep_group_decode : ∀ g : Fin 63, ∀ i : Fin 10,
    (openingImage.code[sweepGroupWord g.val + i.val]?).bind QOpening.decodeBase =
      some ((sweepGroupCode (groupParent g.val))[i.val]?.getD .EBREAK) := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem single_decode : ∀ j : Fin 3, ∀ i : Fin 4,
    (openingImage.code[singleWord j.val + i.val]?).bind QOpening.decodeBase =
      some ((singleCode (3 - j.val))[i.val]?.getD .EBREAK) := by
  decide

theorem end_decode : ∀ i : Fin 5,
    (openingImage.code[3519 + i.val]?).bind QOpening.decodeBase = some (endCode[i.val]?.getD .EBREAK) := by
  decide

/-! ### Memory-level view of byte stores -/

theorem sext12_small (x : Nat) (h : x < 2048) : signExtend12 (BitVec.ofNat 12 x) = BitVec.ofNat 64 x := by
  unfold signExtend12
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
    omega
  · simp [BitVec.msb_eq_decide]
    omega

/-- A machine state carrying only a memory. -/
def memState (m : Word → Word) : MachineState := { regs := fun _ => 0, mem := m, pc := 0 }

/-- The memory after one byte store. -/
def byteWrite (m : Word → Word) (a : Word) (b : BitVec 8) : Word → Word := ((memState m).setByte a b).mem

@[simp] theorem setByte_mem_write (s : MachineState) (a : Word) (b : BitVec 8) :
    (s.setByte a b).mem = byteWrite s.mem a b := rfl

@[simp] theorem getReg_setByte' (s : MachineState) (r : Reg) (a : Word) (b : BitVec 8) :
    (s.setByte a b).getReg r = s.getReg r := by
  cases r <;> rfl

@[simp] theorem pc_setByte' (s : MachineState) (a : Word) (b : BitVec 8) :
    (s.setByte a b).pc = s.pc := by
  simp [MachineState.setByte]

@[simp] theorem sweep_mem_setReg (s : MachineState) (r : Reg) (w : Word) :
    (s.setReg r w).mem = s.mem := by cases r <;> rfl

@[simp] theorem sweep_mem_setPC (s : MachineState) (w : Word) :
    (s.setPC w).mem = s.mem := rfl

@[simp] theorem sweep_pc_setPC (s : MachineState) (w : Word) :
    (s.setPC w).pc = w := rfl

@[simp] theorem sweep_getByte_setReg (s : MachineState) (r : Reg) (w : Word) (a : Word) :
    (s.setReg r w).getByte a = s.getByte a := by cases r <;> rfl

@[simp] theorem sweep_getByte_setPC (s : MachineState) (w : Word) (a : Word) :
    (s.setPC w).getByte a = s.getByte a := rfl

@[simp] theorem sweep_zero (s : MachineState) : s.getReg .x0 = 0#64 := rfl

/-- The mark of `node` in a bare memory. -/
def memMark (m : Word → Word) (node : Nat) : Word := machineMarks (memState m) node

theorem machine_marks_mem (s : MachineState) (node : Nat) : machineMarks s node = memMark s.mem node := rfl

theorem mem_mark_write (m : Word → Word) (n other : Nat) (b : BitVec 8) (small : n < 2^32) (otherSmall : other < 2^32) :
    memMark (byteWrite m (BitVec.ofNat 64 (markBase + n)) b) other =
      if other = n then b.zeroExtend 64 else memMark m other :=
  machine_marks_setByte (memState m) n other b small otherSmall

theorem mem_get_write (m : Word → Word) (n : Nat) (b : BitVec 8) (a : Word) (small : n < 2^32)
    (far : a ≠ BitVec.ofNat 64 (markDword n)) :
    byteWrite m (BitVec.ofNat 64 (markBase + n)) b a = m a := by
  have := bm_getMem_setByte (memState m) (BitVec.ofNat 64 (markBase + n)) a b (by rw [mark_align n small]; exact far)
  exact this

/-! ### One parent group -/

def groupPrefix (N : Nat) (state : MachineState) (count : Nat) : MachineState :=
  ((sweepGroupCode N).take count).foldl execInstrBr state

def groupState (N : Nat) (state : MachineState) : MachineState := groupPrefix N state 10

/-- The combined dword: byte `2k` is the OR of the two children of parent `N + k`. -/
def groupPairs (N : Nat) (state : MachineState) : Word :=
  state.getMem (BitVec.ofNat 64 (markBase + 2*N)) ||| (state.getMem (BitVec.ofNat 64 (markBase + 2*N)) >>> 8)

theorem group_mem (N : Nat) (state : MachineState) (small : N < 256)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) :
    (groupState N state).mem =
      byteWrite (byteWrite (byteWrite (byteWrite state.mem
        (BitVec.ofNat 64 (markBase + N)) ((groupPairs N state).setWidth 8))
        (BitVec.ofNat 64 (markBase + (N+1))) ((groupPairs N state >>> 16).setWidth 8))
        (BitVec.ofNat 64 (markBase + (N+2))) ((groupPairs N state >>> 16 >>> 16).setWidth 8))
        (BitVec.ofNat 64 (markBase + (N+3))) ((groupPairs N state >>> 16 >>> 16 >>> 16).setWidth 8) := by
  simp [groupState, groupPrefix, sweepGroupCode, execInstrBr, base, sext12_small, groupPairs,
    sext12_small (2*N) (by omega), sext12_small N (by omega), sext12_small (N+1) (by omega),
    sext12_small (N+2) (by omega), sext12_small (N+3) (by omega), BitVec.ofNat_add_ofNat]

theorem pair_byte0 (w : Word) :
    ((w ||| w >>> 8).setWidth 8).zeroExtend 64 =
      (extractByte w 0).zeroExtend 64 ||| (extractByte w 1).zeroExtend 64 := by
  ext i hi
  simp [extractByte]

theorem pair_byte1 (w : Word) :
    (((w ||| w >>> 8) >>> 16).setWidth 8).zeroExtend 64 =
      (extractByte w 2).zeroExtend 64 ||| (extractByte w 3).zeroExtend 64 := by
  ext i hi
  simp [extractByte, ← Nat.add_assoc, Bool.and_or_distrib_left]

theorem pair_byte2 (w : Word) :
    (((w ||| w >>> 8) >>> 16 >>> 16).setWidth 8).zeroExtend 64 =
      (extractByte w 4).zeroExtend 64 ||| (extractByte w 5).zeroExtend 64 := by
  ext i hi
  simp [extractByte, ← Nat.add_assoc, Bool.and_or_distrib_left]

theorem pair_byte3 (w : Word) :
    (((w ||| w >>> 8) >>> 16 >>> 16 >>> 16).setWidth 8).zeroExtend 64 =
      (extractByte w 6).zeroExtend 64 ||| (extractByte w 7).zeroExtend 64 := by
  ext i hi
  simp [extractByte, ← Nat.add_assoc, Bool.and_or_distrib_left]

theorem child_mark (s : MachineState) (N j : Nat) (aligned : N % 4 = 0) (small : N < 256) (hj : j < 8) :
    machineMarks s (2*N + j) = (extractByte (s.getMem (BitVec.ofNat 64 (markBase + 2*N))) j).zeroExtend 64 := by
  rw [machine_marks_dword s (2*N+j) (by omega)]
  have d : markDword (2*N+j) = markBase + 2*N := by unfold markDword markBase; omega
  rw [d, show (2*N+j) % 8 = j by omega]

theorem group_marks (N : Nat) (state : MachineState) (aligned : N % 4 = 0) (small : N < 256)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) (node : Nat) (inside : node < 512) :
    machineMarks (groupState N state) node =
      if N ≤ node ∧ node < N+4 then machineMarks state (2*node) ||| machineMarks state (2*node+1)
      else machineMarks state node := by
  rw [machine_marks_mem, group_mem N state small base]
  rw [mem_mark_write _ _ _ _ (by omega) (by omega), mem_mark_write _ _ _ _ (by omega) (by omega),
      mem_mark_write _ _ _ _ (by omega) (by omega), mem_mark_write _ _ _ _ (by omega) (by omega)]
  have back : memMark state.mem node = machineMarks state node := rfl
  rcases (show node = N ∨ node = N+1 ∨ node = N+2 ∨ node = N+3 ∨ ¬(N ≤ node ∧ node < N+4) by omega)
    with h | h | h | h | h
  · subst h
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos ⟨by omega, by omega⟩,
      show 2*node = 2*node+0 by omega, child_mark state node 0 aligned small (by omega),
      child_mark state node 1 aligned small (by omega)]
    exact pair_byte0 _
  · subst h
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos ⟨by omega, by omega⟩,
      show 2*(N+1) = 2*N+2 by omega, show 2*N+2+1 = 2*N+3 by omega,
      child_mark state N 2 aligned small (by omega), child_mark state N 3 aligned small (by omega)]
    exact pair_byte1 _
  · subst h
    rw [if_neg (by omega), if_pos rfl, if_pos ⟨by omega, by omega⟩,
      show 2*(N+2) = 2*N+4 by omega, show 2*N+4+1 = 2*N+5 by omega,
      child_mark state N 4 aligned small (by omega), child_mark state N 5 aligned small (by omega)]
    exact pair_byte2 _
  · subst h
    rw [if_pos rfl, if_pos ⟨by omega, by omega⟩,
      show 2*(N+3) = 2*N+6 by omega, show 2*N+6+1 = 2*N+7 by omega,
      child_mark state N 6 aligned small (by omega), child_mark state N 7 aligned small (by omega)]
    exact pair_byte3 _
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h, back]

theorem group_frame (N : Nat) (state : MachineState) (aligned : N % 4 = 0) (small : N < 256)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) (a : Word)
    (far : a ≠ BitVec.ofNat 64 (markDword N)) :
    (groupState N state).getMem a = state.getMem a := by
  have same (k : Nat) (hk : k < 4) : markDword (N+k) = markDword N := by unfold markDword; omega
  change (groupState N state).mem a = state.mem a
  rw [group_mem N state small base,
    mem_get_write _ _ _ _ (by omega) (by rw [same 3 (by omega)]; exact far),
    mem_get_write _ _ _ _ (by omega) (by rw [same 2 (by omega)]; exact far),
    mem_get_write _ _ _ _ (by omega) (by rw [same 1 (by omega)]; exact far),
    mem_get_write _ _ _ _ (by omega) far]

theorem group_register (N : Nat) (state : MachineState) (r : Reg) (a : r ≠ .x28) (b : r ≠ .x29) :
    (groupState N state).getReg r = state.getReg r := by
  simp [groupState, groupPrefix, sweepGroupCode, execInstrBr, Ne.symm a, Ne.symm b]

theorem group_pc (N : Nat) (state : MachineState) :
    (groupState N state).pc = state.pc + 40#64 := by
  simp [groupState, groupPrefix, sweepGroupCode, execInstrBr, BitVec.add_assoc]

/-! ### One single-parent block -/

def singlePrefix (N : Nat) (state : MachineState) (count : Nat) : MachineState :=
  ((singleCode N).take count).foldl execInstrBr state

def singleState (N : Nat) (state : MachineState) : MachineState := singlePrefix N state 4

theorem single_mem (N : Nat) (state : MachineState) (small : N < 256)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) :
    (singleState N state).mem =
      byteWrite state.mem (BitVec.ofNat 64 (markBase + N))
        (((state.getByte (BitVec.ofNat 64 (markBase + 2*N))).zeroExtend 64 |||
          (state.getByte (BitVec.ofNat 64 (markBase + (2*N+1)))).zeroExtend 64).setWidth 8) := by
  simp [singleState, singlePrefix, singleCode, execInstrBr, base,
    sext12_small (2*N) (by omega), sext12_small (2*N+1) (by omega), sext12_small N (by omega),
    BitVec.ofNat_add_ofNat]

theorem byte_or_round (a b : BitVec 8) :
    ((a.zeroExtend 64 ||| b.zeroExtend 64).setWidth 8).zeroExtend 64 = a.zeroExtend 64 ||| b.zeroExtend 64 := by
  ext i hi
  simp

theorem single_marks (N : Nat) (state : MachineState) (small : N < 256)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) (node : Nat) (inside : node < 512) :
    machineMarks (singleState N state) node =
      if node = N then machineMarks state (2*N) ||| machineMarks state (2*N+1) else machineMarks state node := by
  rw [machine_marks_mem, single_mem N state small base, mem_mark_write _ _ _ _ (by omega) (by omega)]
  by_cases h : node = N
  · rw [if_pos h, if_pos h, byte_or_round]
    rfl
  · rw [if_neg h, if_neg h]
    rfl

theorem single_frame (N : Nat) (state : MachineState) (small : N < 256)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) (a : Word)
    (far : a ≠ BitVec.ofNat 64 (markDword N)) :
    (singleState N state).getMem a = state.getMem a := by
  change (singleState N state).mem a = state.mem a
  rw [single_mem N state small base, mem_get_write _ _ _ _ (by omega) far]

theorem single_register (N : Nat) (state : MachineState) (r : Reg) (a : r ≠ .x28) (b : r ≠ .x29) :
    (singleState N state).getReg r = state.getReg r := by
  simp [singleState, singlePrefix, singleCode, execInstrBr, Ne.symm a, Ne.symm b]

theorem single_pc (N : Nat) (state : MachineState) :
    (singleState N state).pc = state.pc + 16#64 := by
  simp [singleState, singlePrefix, singleCode, execInstrBr, BitVec.add_assoc]

/-! ### Execution -/

private theorem sweep_group_prefix_succ (N : Nat) (state : MachineState) (i : Nat) (bounded : i < 10) :
    groupPrefix N state (i+1) = execInstrBr (groupPrefix N state i) ((sweepGroupCode N)[i]?.getD .EBREAK) := by
  have inside : i < (sweepGroupCode N).length := by change i < 10; omega
  rw [groupPrefix, groupPrefix, List.take_succ_eq_append_getElem inside, List.foldl_append,
    List.getElem?_eq_getElem inside]
  rfl

private theorem group_prefix_pc (N : Nat) (state : MachineState) (i : Nat) (bounded : i < 10) :
    (groupPrefix N state i).pc = state.pc + BitVec.ofNat 64 (4*i) := by
  interval_cases i <;> simp [groupPrefix, sweepGroupCode, execInstrBr, BitVec.add_assoc]

private theorem group_prefix_base (N : Nat) (state : MachineState) (i : Nat) (bounded : i < 10) :
    (groupPrefix N state i).getReg .x26 = state.getReg .x26 := by
  interval_cases i <;> simp [groupPrefix, sweepGroupCode, execInstrBr]

private theorem group_step (N : Nat) (s : MachineState) (i : Nat) (bounded : i < 10)
    (aligned : N % 4 = 0) (small : N < 256) (base : s.getReg .x26 = BitVec.ofNat 64 markBase) :
    ordinaryStep s (.base ((sweepGroupCode N)[i]?.getD .EBREAK)) =
      some (execInstrBr s ((sweepGroupCode N)[i]?.getD .EBREAK)) := by
  have v8 : accessValid (BitVec.ofNat 64 (markBase + 2*N)) 8 = true :=
    QOpening.aligned_access _ (by unfold markBase; omega) (by unfold markBase MEMORY_BYTES; omega)
  have v0 : accessValid (BitVec.ofNat 64 (markBase + N)) 1 = true := mark_access_valid _ (by omega)
  have v1 : accessValid (BitVec.ofNat 64 (markBase + (N+1))) 1 = true := mark_access_valid _ (by omega)
  have v2 : accessValid (BitVec.ofNat 64 (markBase + (N+2))) 1 = true := mark_access_valid _ (by omega)
  have v3 : accessValid (BitVec.ofNat 64 (markBase + (N+3))) 1 = true := mark_access_valid _ (by omega)
  interval_cases i <;>
    simp [ordinaryStep, memoryArgumentsValid, memAccess, sweepGroupCode, base, BitVec.ofNat_add_ofNat,
      sext12_small (2*N) (by omega), sext12_small N (by omega), sext12_small (N+1) (by omega),
      sext12_small (N+2) (by omega), sext12_small (N+3) (by omega), v8, v0, v1, v2, v3]

theorem execute_sweep_group (g : Nat) (hg : g < 63) (state : MachineState)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*sweepGroupWord g))
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) :
    RunsOpeningBlock state (groupState (groupParent g) state) 10 := by
  intro fuel allowCoins
  have aligned : groupParent g % 4 = 0 := by unfold groupParent; omega
  have small : groupParent g < 256 := by unfold groupParent; omega
  apply execute_unit_steps (states := groupPrefix (groupParent g) state)
  intro i bounded
  refine ⟨.base ((sweepGroupCode (groupParent g))[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (sweepGroupWord g + i) _ (by unfold sweepGroupWord sweepWord; omega) _
      (sweep_group_decode ⟨g, hg⟩ ⟨i, bounded⟩)
    rw [group_prefix_pc _ _ i bounded, pc, ← BitVec.ofNat_add]
    congr 1
    omega
  · rw [sweep_group_prefix_succ _ _ i bounded]
    exact group_step _ _ i bounded aligned small ((group_prefix_base _ state i bounded).trans base)
  · interval_cases i <;> rfl

private theorem single_prefix_succ (N : Nat) (state : MachineState) (i : Nat) (bounded : i < 4) :
    singlePrefix N state (i+1) = execInstrBr (singlePrefix N state i) ((singleCode N)[i]?.getD .EBREAK) := by
  have inside : i < (singleCode N).length := by change i < 4; omega
  rw [singlePrefix, singlePrefix, List.take_succ_eq_append_getElem inside, List.foldl_append,
    List.getElem?_eq_getElem inside]
  rfl

private theorem single_prefix_pc (N : Nat) (state : MachineState) (i : Nat) (bounded : i < 4) :
    (singlePrefix N state i).pc = state.pc + BitVec.ofNat 64 (4*i) := by
  interval_cases i <;> simp [singlePrefix, singleCode, execInstrBr, BitVec.add_assoc]

private theorem single_prefix_base (N : Nat) (state : MachineState) (i : Nat) (bounded : i < 4) :
    (singlePrefix N state i).getReg .x26 = state.getReg .x26 := by
  interval_cases i <;> simp [singlePrefix, singleCode, execInstrBr]

private theorem single_step (N : Nat) (s : MachineState) (i : Nat) (bounded : i < 4)
    (small : N < 256) (base : s.getReg .x26 = BitVec.ofNat 64 markBase) :
    ordinaryStep s (.base ((singleCode N)[i]?.getD .EBREAK)) =
      some (execInstrBr s ((singleCode N)[i]?.getD .EBREAK)) := by
  have a0 : accessValid (BitVec.ofNat 64 (markBase + 2*N)) 1 = true := mark_access_valid _ (by omega)
  have a1 : accessValid (BitVec.ofNat 64 (markBase + (2*N+1))) 1 = true := mark_access_valid _ (by omega)
  have a2 : accessValid (BitVec.ofNat 64 (markBase + N)) 1 = true := mark_access_valid _ (by omega)
  interval_cases i <;>
    simp [ordinaryStep, memoryArgumentsValid, memAccess, singleCode, base, BitVec.ofNat_add_ofNat,
      sext12_small (2*N) (by omega), sext12_small (2*N+1) (by omega), sext12_small N (by omega), a0, a1, a2]

theorem execute_single (j : Nat) (hj : j < 3) (state : MachineState)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*singleWord j))
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) :
    RunsOpeningBlock state (singleState (3-j) state) 4 := by
  intro fuel allowCoins
  apply execute_unit_steps (states := singlePrefix (3-j) state)
  intro i bounded
  refine ⟨.base ((singleCode (3-j))[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (singleWord j + i) _ (by unfold singleWord sweepWord; omega) _
      (single_decode ⟨j, hj⟩ ⟨i, bounded⟩)
    rw [single_prefix_pc _ _ i bounded, pc, ← BitVec.ofNat_add]
    congr 1
    omega
  · rw [single_prefix_succ _ _ i bounded]
    exact single_step _ _ i bounded (by omega) ((single_prefix_base _ state i bounded).trans base)
  · interval_cases i <;> rfl

def endPrefix (state : MachineState) (count : Nat) : MachineState :=
  (endCode.take count).foldl execInstrBr state

def cursorEntry (state : MachineState) : MachineState := endPrefix state 5

theorem cursor_entry_pc (state : MachineState) (pc : state.pc = BitVec.ofNat 64 (4096+4*3519)) :
    (cursorEntry state).pc = chainPC 0 := by
  simp [cursorEntry, endPrefix, endCode, execInstrBr, pc]
  rfl

theorem cursor_entry_node (state : MachineState) : (cursorEntry state).getReg .x6 = 1#64 := by
  simp [cursorEntry, endPrefix, endCode, execInstrBr]
  rfl

theorem cursor_entry_path (state : MachineState) :
    (cursorEntry state).getReg .x14 =
      ((state.getReg .x21 &&& signExtend12 7) <<< (7 : BitVec 6).toNat) + state.getReg .x17 := by
  simp [cursorEntry, endPrefix, endCode, execInstrBr]

theorem cursor_entry_register (state : MachineState) (r : Reg) (a : r ≠ .x6) (b : r ≠ .x14) :
    (cursorEntry state).getReg r = state.getReg r := by
  simp [cursorEntry, endPrefix, endCode, execInstrBr, Ne.symm a, Ne.symm b]


private theorem end_prefix_succ (state : MachineState) (i : Nat) (bounded : i < 5) :
    endPrefix state (i+1) = execInstrBr (endPrefix state i) (endCode[i]?.getD .EBREAK) := by
  have inside : i < endCode.length := by change i < 5; omega
  rw [endPrefix, endPrefix, List.take_succ_eq_append_getElem inside, List.foldl_append,
    List.getElem?_eq_getElem inside]
  rfl

private theorem jal_mem (s : MachineState) (v : BitVec 21) : (execInstrBr s (.JAL .x0 v)).mem = s.mem := by
  simp [execInstrBr, MachineState.setPC, MachineState.setReg]

private theorem end_step_mem (s : MachineState) (i : Nat) (bounded : i < 5) :
    (execInstrBr s (endCode[i]?.getD .EBREAK)).mem = s.mem := by
  interval_cases i
  · simp [endCode, execInstrBr]
  · simp [endCode, execInstrBr]
  · simp [endCode, execInstrBr]
  · simp [endCode, execInstrBr]
  · exact jal_mem s sweepJump

theorem cursor_entry_mem (state : MachineState) : (cursorEntry state).mem = state.mem := by
  have all : ∀ n, n ≤ 5 → (endPrefix state n).mem = state.mem := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      rw [end_prefix_succ _ n (by omega), end_step_mem _ n (by omega), ih (by omega)]
  exact all 5 (Nat.le_refl 5)

theorem execute_sweep_end (state : MachineState) (pc : state.pc = BitVec.ofNat 64 (4096+4*3519)) :
    RunsOpeningBlock state (cursorEntry state) 5 := by
  intro fuel allowCoins
  apply execute_unit_steps (states := endPrefix state)
  intro i bounded
  refine ⟨.base (endCode[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply packed_fetch_base _ (3519 + i) _ (by omega) _ (end_decode ⟨i, bounded⟩)
    interval_cases i <;> simp [endPrefix, endCode, execInstrBr, pc, BitVec.add_assoc] <;> rfl
  · rw [end_prefix_succ _ i bounded]
    interval_cases i <;> simp [ordinaryStep, memoryArgumentsValid, memAccess, endCode]
  · interval_cases i <;> rfl

/-! ### The whole sweep -/

def groupsMachine (state : MachineState) : Nat → MachineState
  | 0 => state
  | k+1 => groupState (groupParent k) (groupsMachine state k)

theorem groups_register (state : MachineState) (r : Reg) (a : r ≠ .x28) (b : r ≠ .x29) :
    ∀ k, (groupsMachine state k).getReg r = state.getReg r
  | 0 => rfl
  | k+1 => (group_register _ _ r a b).trans (groups_register state r a b k)

theorem groups_pc (state : MachineState) (pc : state.pc = BitVec.ofNat 64 (4096+4*sweepWord)) :
    ∀ k, (groupsMachine state k).pc = BitVec.ofNat 64 (4096+4*sweepGroupWord k)
  | 0 => by rw [groupsMachine, pc]; rfl
  | k+1 => by
    rw [groupsMachine, group_pc, groups_pc state pc k, show (40#64 : Word) = BitVec.ofNat 64 40 from rfl,
      ← BitVec.ofNat_add]
    unfold sweepGroupWord
    congr 1

theorem execute_groups (state : MachineState) (pc : state.pc = BitVec.ofNat 64 (4096+4*sweepWord))
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) :
    ∀ k, k ≤ 63 → RunsOpeningBlock state (groupsMachine state k) (10*k)
  | 0, _ => by
    intro fuel coins
    simp [groupsMachine, Execution.charge]
  | k+1, bounded =>
    (execute_groups state pc base k (by omega)).next
      (execute_sweep_group k (by omega) _ (groups_pc state pc k)
        ((groups_register state .x26 (by decide) (by decide) k).trans base))

theorem groups_frame (state : MachineState) (base : state.getReg .x26 = BitVec.ofNat 64 markBase)
    (a : Word) (far : ∀ n, n < 256 → a ≠ BitVec.ofNat 64 (markDword n)) :
    ∀ k, k ≤ 63 → (groupsMachine state k).getMem a = state.getMem a
  | 0, _ => rfl
  | k+1, bounded => by
    rw [groupsMachine, group_frame _ _ (by unfold groupParent; omega) (by unfold groupParent; omega)
      ((groups_register state .x26 (by decide) (by decide) k).trans base) a
      (far _ (by unfold groupParent; omega))]
    exact groups_frame state base a far k (by omega)

theorem groups_marks (state : MachineState) (groups : List Nat)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase)
    (leaves : ∀ node, 255 < node → node < 512 → machineMarks state node = markWord groups node) :
    ∀ k, k ≤ 63 → ∀ node, 256 - 4*k ≤ node → node < 512 →
      machineMarks (groupsMachine state k) node = markWord groups node
  | 0, _ => fun node low high => leaves node (by omega) high
  | k+1, bounded => by
    intro node low high
    have ih := groups_marks state groups base leaves k (by omega)
    rw [groupsMachine, group_marks _ _ (by unfold groupParent; omega) (by unfold groupParent; omega)
      ((groups_register state .x26 (by decide) (by decide) k).trans base) node high]
    unfold groupParent
    split_ifs with h
    · rw [ih (2*node) (by omega) (by omega), ih (2*node+1) (by omega) (by omega)]
      exact (mark_word_parent groups ⟨node, by omega⟩ (by simp; omega)).symm
    · exact ih node (by omega) high

theorem single_step_marks (state : MachineState) (groups : List Nat) (N : Nat) (positive : 0 < N)
    (small : N < 256) (base : state.getReg .x26 = BitVec.ofNat 64 markBase)
    (before : ∀ node, N+1 ≤ node → node < 512 → machineMarks state node = markWord groups node) :
    ∀ node, N ≤ node → node < 512 → machineMarks (singleState N state) node = markWord groups node := by
  intro node low high
  rw [single_marks N state small base node high]
  split_ifs with h
  · subst h
    rw [before (2*node) (by omega) (by omega), before (2*node+1) (by omega) (by omega)]
    exact (mark_word_parent groups ⟨node, by omega⟩ (by simp; omega)).symm
  · exact before node (by omega) high

def sweepMachine (state : MachineState) : MachineState :=
  singleState 1 (singleState 2 (singleState 3 (groupsMachine state 63)))

theorem sweep_register (state : MachineState) (r : Reg) (a : r ≠ .x28) (b : r ≠ .x29) :
    (sweepMachine state).getReg r = state.getReg r := by
  unfold sweepMachine
  rw [single_register _ _ r a b, single_register _ _ r a b, single_register _ _ r a b,
    groups_register state r a b]

theorem sweep_pc (state : MachineState) (pc : state.pc = BitVec.ofNat 64 (4096+4*sweepWord)) :
    (sweepMachine state).pc = BitVec.ofNat 64 (4096+4*3519) := by
  have p0 : (groupsMachine state 63).pc = BitVec.ofNat 64 (4096+4*singleWord 0) := by
    rw [groups_pc state pc 63]; rfl
  have p1 : (singleState 3 (groupsMachine state 63)).pc = BitVec.ofNat 64 (4096+4*singleWord 1) := by
    rw [single_pc, p0]; rfl
  have p2 : (singleState 2 (singleState 3 (groupsMachine state 63))).pc =
      BitVec.ofNat 64 (4096+4*singleWord 2) := by
    rw [single_pc, p1]; rfl
  unfold sweepMachine; rw [single_pc, p2]; rfl

theorem execute_sweep (state : MachineState) (pc : state.pc = BitVec.ofNat 64 (4096+4*sweepWord))
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase) :
    RunsOpeningBlock state (cursorEntry (sweepMachine state)) 647 := by
  have g := execute_groups state pc base 63 (le_refl _)
  have b0 : (groupsMachine state 63).getReg .x26 = BitVec.ofNat 64 markBase :=
    (groups_register state .x26 (by decide) (by decide) 63).trans base
  have p0 : (groupsMachine state 63).pc = BitVec.ofNat 64 (4096+4*singleWord 0) := by
    rw [groups_pc state pc 63]; rfl
  have s0 := execute_single 0 (by decide) _ p0 b0
  have b1 := (single_register 3 (groupsMachine state 63) .x26 (by decide) (by decide)).trans b0
  have p1 : (singleState 3 (groupsMachine state 63)).pc = BitVec.ofNat 64 (4096+4*singleWord 1) := by
    rw [single_pc, p0]; rfl
  have s1 := execute_single 1 (by decide) _ p1 b1
  have b2 := (single_register 2 (singleState 3 (groupsMachine state 63)) .x26 (by decide) (by decide)).trans b1
  have p2 : (singleState 2 (singleState 3 (groupsMachine state 63))).pc =
      BitVec.ofNat 64 (4096+4*singleWord 2) := by
    rw [single_pc, p1]; rfl
  have s2 := execute_single 2 (by decide) _ p2 b2
  have p3 : (sweepMachine state).pc = BitVec.ofNat 64 (4096+4*3519) := by
    unfold sweepMachine; rw [single_pc, p2]; rfl
  exact (((g.next s0).next s1).next s2).next (execute_sweep_end _ p3)

theorem sweep_marks (state : MachineState) (groups : List Nat)
    (base : state.getReg .x26 = BitVec.ofNat 64 markBase)
    (leaves : ∀ node, 255 < node → node < 512 → machineMarks state node = markWord groups node) :
    ∀ node, 0 < node → node < 512 → machineMarks (cursorEntry (sweepMachine state)) node = markWord groups node := by
  have b0 : (groupsMachine state 63).getReg .x26 = BitVec.ofNat 64 markBase :=
    (groups_register state .x26 (by decide) (by decide) 63).trans base
  have b1 := (single_register 3 (groupsMachine state 63) .x26 (by decide) (by decide)).trans b0
  have b2 := (single_register 2 (singleState 3 (groupsMachine state 63)) .x26 (by decide) (by decide)).trans b1
  have m0 := groups_marks state groups base leaves 63 (le_refl _)
  have m1 := single_step_marks _ groups 3 (by decide) (by decide) b0 (fun n l h => m0 n (by omega) h)
  have m2 := single_step_marks _ groups 2 (by decide) (by decide) b1 (fun n l h => m1 n (by omega) h)
  have m3 := single_step_marks _ groups 1 (by decide) (by decide) b2 (fun n l h => m2 n (by omega) h)
  intro node positive high
  rw [marks_of_mem (cursor_entry_mem _)]
  exact m3 node positive high

theorem sweep_frame (state : MachineState) (base : state.getReg .x26 = BitVec.ofNat 64 markBase)
    (a : Word) (far : ∀ n, n < 256 → a ≠ BitVec.ofNat 64 (markDword n)) :
    (cursorEntry (sweepMachine state)).getMem a = state.getMem a := by
  have b0 : (groupsMachine state 63).getReg .x26 = BitVec.ofNat 64 markBase :=
    (groups_register state .x26 (by decide) (by decide) 63).trans base
  have b1 := (single_register 3 (groupsMachine state 63) .x26 (by decide) (by decide)).trans b0
  have b2 := (single_register 2 (singleState 3 (groupsMachine state 63)) .x26 (by decide) (by decide)).trans b1
  change (cursorEntry (sweepMachine state)).mem a = state.mem a
  rw [cursor_entry_mem]
  change (sweepMachine state).getMem a = state.getMem a
  unfold sweepMachine
  rw [single_frame 1 _ (by decide) b2 a (far 1 (by decide)), single_frame 2 _ (by decide) b1 a (far 2 (by decide)),
    single_frame 3 _ (by decide) b0 a (far 3 (by decide))]
  exact groups_frame state base a far 63 (le_refl _)

end TwoPermutationPrototype.QuadOpening
