import CommitGolfCandidate.K1CheckDispatch
import CommitGolfCandidate.K1CheckACopy
import CommitGolfCandidate.QuadCheckPentaRecordCode

/-! # The K1 A-leaf routine (check words 3426–3492) -/
namespace TwoPermutationPrototype.Quad.RecordLeaf
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Quad.Checker TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.Packed (CopyCode CopyReady copyField copy_field_memory copy_field_pc copy_field_register)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local simp] Opening.getReg_setMem Opening.getReg_setReg MachineState.getReg_setPC
@[local simp] private theorem a_mem_set_reg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).mem = s.mem := by cases r <;> rfl
@[local simp] private theorem a_mem_set_pc (s : MachineState) (v : Word) : (s.setPC v).mem = s.mem := rfl
@[local simp] private theorem a_pc_set_pc (s : MachineState) (pc : Word) : (s.setPC pc).pc = pc := rfl
private theorem a_mem_set_mem (s : MachineState) (a v : Word) :
    (s.setMem a v).mem = fun a' => if a' == a then v else s.mem a' := rfl

/-! ### Words 3426–3430 -/

def aSetupCode : List Instr :=
  [.SLLI .x28 .x6 8, .ADD .x28 .x3 .x28, .ADDI .x10 .x19 96, .ADDI .x11 .x0 200, .ADDI .x13 .x0 1]

def aSetupPrefix (e : MachineState) (n : Nat) : MachineState := (aSetupCode.take n).foldl execInstrBr e

def aSetup (e : MachineState) : MachineState := aSetupPrefix e 5

theorem execute_a_setup (e : MachineState) (pc : e.pc = BitVec.ofNat 64 (4096+4*3426)) :
    GroupHop e (aSetup e) 5 := by
  intro fuel
  apply execute_unit_steps (states := aSetupPrefix e)
  intro i bounded
  refine ⟨.base (aSetupCode[i]?.getD .EBREAK), fetch_at _ (3426+i) _ (by omega) ?_ ?_, ?_, ?_⟩
  · interval_cases i <;> (simp [aSetupPrefix, aSetupCode, execInstrBr, pc]) <;> (try rfl)
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

theorem a_setup_post (e : MachineState) :
    let t := aSetup e
    t.pc = e.pc + 20 ∧ t.mem = e.mem ∧ t.getReg .x28 = e.getReg .x3 + (e.getReg .x6 <<< 8) ∧
      t.getReg .x10 = e.getReg .x19 + 96 ∧ t.getReg .x11 = 200 ∧ t.getReg .x13 = 1 ∧
      ∀ r, r ≠ .x28 → r ≠ .x10 → r ≠ .x11 → r ≠ .x13 → t.getReg r = e.getReg r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [aSetup, aSetupPrefix, aSetupCode, execInstrBr, BitVec.add_assoc] <;> rfl
  · simp [aSetup, aSetupPrefix, aSetupCode, execInstrBr]
  · simp [aSetup, aSetupPrefix, aSetupCode, execInstrBr] <;> rfl
  · simp [aSetup, aSetupPrefix, aSetupCode, execInstrBr, signExtend12] <;> rfl
  · simp [aSetup, aSetupPrefix, aSetupCode, execInstrBr, signExtend12] <;> rfl
  · simp [aSetup, aSetupPrefix, aSetupCode, execInstrBr, signExtend12] <;> rfl
  · intro r a b c d
    simp [aSetup, aSetupPrefix, aSetupCode, execInstrBr, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

/-! ### Words 3431–3446: the salt -/

def aNonceCode : CopyCode :=
  ⟨packedImage, 3431, 8, .x21, .x4, 0, by decide, by decide, by decide,
   fun j bounded s pc => by
     apply fetch_at s (3431+2*j) _ (by omega) pc
     interval_cases j <;> rfl,
   fun j bounded s pc => by
     apply fetch_at s (3431+2*j+1) _ (by omega) pc
     interval_cases j <;> rfl⟩

def aStaged (e : MachineState) : MachineState := copyField aNonceCode (aSetup e)

theorem code_bytes (c : CopyCode) (s : MachineState) (source target : Nat)
    (ready : CopyReady c s source target 0) (order : target ≤ source) :
    let t := copyField c s
    (∀ i<2*c.count, t.getByte (BitVec.ofNat 64 (target+i))=s.getByte (BitVec.ofNat 64 (source+i))) ∧
    (∀ q : Word, (∀ i<2*c.count, q≠BitVec.ofNat 64 (target+i)) → t.getByte q=s.getByte q) := by
  have sb : source+2*c.count≤MEMORY_BYTES := ready.srcBound
  have tb : target+2*c.count≤MEMORY_BYTES := ready.dstBound
  have lim : MEMORY_BYTES<2^64 := by decide
  have mem := copy_field_memory _ _ _ _ ready
  have bytes := ProjectedHalfword.forward_memory c.count s source target order (by omega) (by omega)
        ready.srcAligned ready.dstAligned
  simpa only [MachineState.getByte, MachineState.getMem, mem] using bytes

/-! ### Words 3447–3448: the scratch pointer -/

def aScratchCode : List Instr := [.LUI .x12 2, .ADDI .x12 .x12 1024]

def aScratchPrefix (t : MachineState) (n : Nat) : MachineState := (aScratchCode.take n).foldl execInstrBr t

def aCallOne (e : MachineState) : MachineState := aScratchPrefix (aStaged e) 2

theorem execute_a_scratch (t : MachineState) (pc : t.pc = BitVec.ofNat 64 (4096+4*3447)) :
    GroupHop t (aScratchPrefix t 2) 2 := by
  intro fuel
  apply execute_unit_steps (states := aScratchPrefix t)
  intro i bounded
  refine ⟨.base (aScratchCode[i]?.getD .EBREAK), fetch_at _ (3447+i) _ (by omega) ?_ ?_, ?_, ?_⟩
  · interval_cases i <;> (simp [aScratchPrefix, aScratchCode, execInstrBr, pc]) <;> (try rfl)
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl
  · interval_cases i <;> rfl

theorem a_scratch_post (t : MachineState) :
    let u := aScratchPrefix t 2
    u.pc = t.pc + 8 ∧ u.mem = t.mem ∧ u.getReg .x12 = wordAddress 1152 ∧
      ∀ r, r ≠ .x12 → u.getReg r = t.getReg r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [aScratchPrefix, aScratchCode, execInstrBr, BitVec.add_assoc] <;> rfl
  · simp [aScratchPrefix, aScratchCode, execInstrBr]
  · simp [aScratchPrefix, aScratchCode, execInstrBr, signExtend12, wordAddress] <;> decide
  · intro r a
    simp [aScratchPrefix, aScratchCode, execInstrBr, Ne.symm a]

/-! ### First reply and copies (words 3450–3485) -/

def aFirstReply (e : MachineState) (a : Block) : MachineState := writeBits (aCallOne e) (wordAddress 1152) a

def aMsgCopy : DCopy where
  start := 3450
  count := 16
  source := .x10
  dest := .x12
  srcImm k := BitVec.ofNat 12 (4040+8*k)
  dstImm k := BitVec.ofNat 12 (200+8*k)
  sourceTemp := by decide
  destTemp := by decide
  load j bounded s pc := by
    apply fetch_at s (3450+2*j) _ (by omega) pc
    interval_cases j <;> rfl
  store j bounded s pc := by
    apply fetch_at s (3450+2*j+1) _ (by omega) pc
    interval_cases j <;> rfl

def aSaltCopy : DCopy where
  start := 3482
  count := 2
  source := .x4
  dest := .x12
  srcImm k := BitVec.ofNat 12 (8*k)
  dstImm k := BitVec.ofNat 12 (328+8*k)
  sourceTemp := by decide
  destTemp := by decide
  load j bounded s pc := by
    apply fetch_at s (3482+2*j) _ (by omega) pc
    interval_cases j <;> rfl
  store j bounded s pc := by
    apply fetch_at s (3482+2*j+1) _ (by omega) pc
    interval_cases j <;> rfl

def aCopied (e : MachineState) (a : Block) : MachineState := dcopy aSaltCopy (dcopy aMsgCopy (aFirstReply e a))

/-! ### Words 3486–3489: tag and second-call registers -/

def aTailCode : List Instr := [.ADDI .x31 .x28 4080, .SD .x12 .x31 160, .ADDI .x10 .x12 144, .ADDI .x12 .x23 0]

def aTailPrefix (t : MachineState) (n : Nat) : MachineState := (aTailCode.take n).foldl execInstrBr t

def aCallTwo (e : MachineState) (a : Block) : MachineState := aTailPrefix (aCopied e a) 4

def aSecondReply (e : MachineState) (a b : Block) : MachineState := writeBits (aCallTwo e a) (wordAddress 1536) b

theorem execute_a_tail (t : MachineState) (pc : t.pc = BitVec.ofNat 64 (4096+4*3486))
    (store : accessValid (t.getReg .x12 + signExtend12 160) 8 = true) :
    GroupHop t (aTailPrefix t 4) 4 := by
  intro fuel
  apply execute_unit_steps (states := aTailPrefix t)
  intro i bounded
  refine ⟨.base (aTailCode[i]?.getD .EBREAK), fetch_at _ (3486+i) _ (by omega) ?_ ?_, ?_, ?_⟩
  · interval_cases i <;> (simp [aTailPrefix, aTailCode, execInstrBr, pc]) <;> (try rfl)
  · interval_cases i <;> rfl
  · interval_cases i <;> simp [ordinaryStep, memoryArgumentsValid, memAccess, aTailPrefix, aTailCode,
      execInstrBr] <;> simpa using store
  · interval_cases i <;> rfl

theorem a_tail_post (t : MachineState) :
    let u := aTailPrefix t 4
    u.pc = t.pc + 16 ∧ u.getReg .x10 = t.getReg .x12 + 144 ∧ u.getReg .x12 = t.getReg .x23 ∧
      u.mem = (t.setMem (t.getReg .x12 + signExtend12 160) (t.getReg .x28 + signExtend12 4080)).mem ∧
      ∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x31 → u.getReg r = t.getReg r := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [aTailPrefix, aTailCode, execInstrBr, BitVec.add_assoc] <;> rfl
  · simp [aTailPrefix, aTailCode, execInstrBr, signExtend12] <;> rfl
  · simp [aTailPrefix, aTailCode, execInstrBr, signExtend12]
  · simp [aTailPrefix, aTailCode, execInstrBr, a_mem_set_mem]
  · intro r a b c
    simp [aTailPrefix, aTailCode, execInstrBr, Ne.symm a, Ne.symm b, Ne.symm c]

/-! ### Words 3491–3492 + 367–368 + 460–463: entry into penta block -/

private theorem sx21_1fcf2c : signExtend21 0x1fcf2c = -(12500#64) := by
  apply BitVec.eq_of_toInt_eq; rw [signExtend21, BitVec.toInt_signExtend]; decide

private theorem sx21_2096776 : signExtend21 2096776 = -(376#64) := by
  apply BitVec.eq_of_toInt_eq; rw [signExtend21, BitVec.toInt_signExtend]; decide

def aEnterCode : List Instr :=
  [.ADDI .x21 .x21 16, .JAL .x0 0x1fcf2c, .ADDI .x10 .x24 256, .JAL .x0 368,
   .LD .x6 .x21 0, .ADDI .x21 .x21 8, .ADDI .x29 .x0 18, .JAL .x0 2096776]

def aEnterPrefix (w : MachineState) (n : Nat) : MachineState := (aEnterCode.take n).foldl execInstrBr w

private def aEnterWord (i : Nat) : Nat := if i < 2 then 3491 + i else if i < 4 then 365 + i else 456 + i

theorem a_enter_prefix_x21 (w : MachineState) (n : Nat) (hn : n ≤ 4) :
    (aEnterPrefix w n).getReg .x21 = (if n = 0 then w.getReg .x21 else w.getReg .x21 + 16) := by
  interval_cases n <;> simp [aEnterPrefix, aEnterCode, execInstrBr, signExtend12, MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq] <;> rfl

theorem a_enter_eq (w : MachineState) (pc : w.pc = BitVec.ofNat 64 (4096+4*3491)) :
    aEnterPrefix w 8 = entryState (w.setPC 0x10e8) := by
  have target : w.pc + 4 + signExtend21 0x1fcf2c = (0x10e8 : Word) + 4 + signExtend21 1232 := by
    rw [pc, sx21_1fcf2c]; decide
  have mid : aEnterPrefix w 2 = entryPrefix (w.setPC 0x10e8) 2 := by
    change ((w.setReg .x21 (w.getReg .x21 + signExtend12 16)).setPC (w.pc + 4 + signExtend21 0x1fcf2c)) =
      ((w.setReg .x21 (w.getReg .x21 + signExtend12 16)).setPC ((0x10e8 : Word) + 4 + signExtend21 1232))
    rw [target]
  change (aEnterCode.drop 2).foldl execInstrBr (aEnterPrefix w 2) =
    (entryCode.drop 2).foldl execInstrBr (entryPrefix (w.setPC 0x10e8) 2)
  rw [mid]; rfl

theorem execute_a_enter (w : MachineState) (pc : w.pc = BitVec.ofNat 64 (4096+4*3491))
    (W : Nat) (rec : w.getReg .x21 = wordAddress W) (room : W + 3 < 2 ^ 33) :
    GroupHop w (entryState (w.setPC 0x10e8)) 8 := by
  intro fuel
  rw [← a_enter_eq w pc]
  apply execute_unit_steps (states := aEnterPrefix w)
  intro i bounded
  refine ⟨.base (aEnterCode[i]?.getD .EBREAK), ?_, ?_, ?_⟩
  · apply fetch_at _ (aEnterWord i) _ (by unfold aEnterWord; split <;> (try split) <;> omega)
    · interval_cases i <;>
        simp [aEnterPrefix, aEnterCode, aEnterWord, execInstrBr, sx21_1fcf2c, sx21_2096776,
          show signExtend21 368 = 368#64 by decide, pc] <;> rfl
    · interval_cases i <;> rfl
  · interval_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · have x21 := a_enter_prefix_x21 w 4 le_rfl
      simp only [show (4 = 0) = False by decide, ite_false] at x21
      have next : aEnterPrefix w (4+1) = execInstrBr (aEnterPrefix w 4) (.LD .x6 .x21 0) := by rfl
      rw [next]
      apply TwoPermutationPrototype.Quad.Checker.step_ld
      rw [x21, rec, show signExtend12 0 = 0#64 by decide, show (16 : Word) = BitVec.ofNat 64 (8*2) from rfl,
        word_offset_add, BitVec.add_zero]
      exact word_access _ (by omega)
    · rfl
    · rfl
    · rfl
  · interval_cases i <;> rfl

end TwoPermutationPrototype.Quad.RecordLeaf
