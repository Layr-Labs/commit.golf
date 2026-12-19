import CommitGolfCandidate.QuadRecordLeafPrelude
import CommitGolfCandidate.TaggedPinnedModel

/-! # The K1 rank dispatcher (check words 22 and 3421–3425)

Word 22 jumps to word 3421, which loads position `i` into `x6`, computes `i mod 11` (= `(i % 3740) % 11`
since `11 | 3740`) into `x7` (with `x29 = 11`) and branches: rank 0 continues at word 3426 (the A leaf),
any other rank jumps back to word 23, where the salt-first record leaf continues. -/
namespace TwoPermutationPrototype.Quad.RecordLeaf
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Quad.Checker TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.Checker (beginRecordCode beginRecord record_setup_post record_setup_register
  record_setup_mem)
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
attribute [local simp] Opening.getReg_setMem Opening.getReg_setReg MachineState.getReg_setPC
@[local simp] private theorem sx0 : signExtend12 0 = 0 := by decide
@[local simp] private theorem sx11 : signExtend12 11 = 11 := by decide
@[local simp] private theorem sx21_back : signExtend21 0x1fcad8 = BitVec.ofInt 64 (-13608) := by
  apply BitVec.eq_of_toInt_eq
  rw [signExtend21, BitVec.toInt_signExtend]
  decide
@[local simp] private theorem get_mem_set_pc (s : MachineState) (v a : Word) :
    (s.setPC v).getMem a = s.getMem a := rfl
@[local simp] private theorem pc_set_pc (s : MachineState) (v : Word) : (s.setPC v).pc = v := rfl
@[local simp] private theorem mem_set_pc (s : MachineState) (v : Word) : (s.setPC v).mem = s.mem := rfl
@[local simp] private theorem mem_set_reg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).mem = s.mem := by cases r <;> rfl

theorem execute_costed_steps (image : Image) (count fuel : Nat)
    (states : Nat → MachineState) (cost : Nat → Nat) (allowCoins : Bool)
    (trace : ∀ i < count, ∃ instruction,
      fetch image (states i) = some instruction ∧
      ordinaryStep (states i) instruction = some (states (i + 1)) ∧
      instructionCycles instruction = cost i) :
    execute image (count + fuel) (states 0) allowCoins =
      (do let result ← execute image fuel (states count) allowCoins
          return result.charge (∑ i ∈ Finset.range count, cost i) 0) := by
  induction count generalizing states cost with
  | zero => simp [Execution.charge]
  | succ count ih =>
    obtain ⟨instruction, fetched, stepped, priced⟩ := trace 0 (by omega)
    rw [Nat.succ_add, execute_ordinary_step image instruction _ _ _ _ fetched stepped, priced]
    have tail := ih (fun i => states (i + 1)) (fun i => cost (i + 1)) (by
      intro i hi
      exact trace (i + 1) (by omega))
    simp only [tail, bind_assoc, pure_bind]
    simp [Execution.charge, Finset.sum_range_succ', Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- Word 22 and words 3421–3423. -/
def dispatchCode : List Instr :=
  [.JAL .x0 13596, .LD .x6 .x8 0, .ADDI .x29 .x0 11, .REMU .x7 .x6 .x29]

def dispatchCost (i : Nat) : Nat := if i = 3 then 4 else 1

def dispatchPrefix (s : MachineState) (count : Nat) : MachineState :=
  (dispatchCode.take count).foldl execInstrBr s

/-- The state at word 3424, before the branch. -/
def dispatched (s : MachineState) : MachineState := dispatchPrefix s 4

def machineRank (i : Nat) : Nat := i % 11

theorem machine_rank_ahead (index : Index) : (machineRank index.val = 0) ↔ isAHead index = true := by
  unfold machineRank isAHead
  have : (index.val % 3740) % 11 = index.val % 11 := by omega
  simp [this]

theorem execute_dispatch (s : MachineState) (pc : s.pc = 0x1058)
    (access : accessValid (s.getReg .x8) 8 = true) (fuel : Nat) :
    execute packedImage (4+fuel) s false =
      (do let result ← execute packedImage fuel (dispatched s) false
          return result.charge 7 0) := by
  have run := execute_costed_steps packedImage 4 fuel (dispatchPrefix s) dispatchCost false (by
    intro i bounded
    refine ⟨.base (dispatchCode[i]?.getD .EBREAK), ?_, ?_, ?_⟩
    · apply fetch_at _ (if i = 0 then 22 else 3420+i) _ (by split <;> omega)
      · interval_cases i <;> simp [dispatchPrefix, dispatchCode, execInstrBr, MachineState.setPC, pc,
          signExtend21] <;> rfl
      · interval_cases i <;> rfl
    · interval_cases i
      · rfl
      · simp [ordinaryStep, memoryArgumentsValid, memAccess, dispatchPrefix, dispatchCode,
          execInstrBr, signExtend12, access]
      · rfl
      · rfl
    · interval_cases i <;> rfl)
  simpa [dispatched, dispatchPrefix, dispatchCost, Finset.sum_range_succ] using run

theorem dispatched_post (s : MachineState) :
    let d := dispatched s
    d.getReg .x6 = s.getMem (s.getReg .x8) ∧
    d.getReg .x7 = rv64_remu (s.getMem (s.getReg .x8)) 11 ∧
    d.getReg .x29 = 11 ∧ d.mem = s.mem ∧ d.pc = s.pc + 13596 + 12 ∧
    ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x29 → d.getReg r = s.getReg r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dispatched, dispatchPrefix, dispatchCode, execInstrBr, signExtend12]
  · simp [dispatched, dispatchPrefix, dispatchCode, execInstrBr, signExtend12] <;> rfl
  · simp [dispatched, dispatchPrefix, dispatchCode, execInstrBr, signExtend12] <;> rfl
  · simp [dispatched, dispatchPrefix, dispatchCode, execInstrBr]
  · simp [dispatched, dispatchPrefix, dispatchCode, execInstrBr, signExtend21, BitVec.add_assoc] <;> rfl
  · intro r a b c
    simp [dispatched, dispatchPrefix, dispatchCode, execInstrBr, Ne.symm a, Ne.symm b, Ne.symm c]

theorem dispatched_rank (s : MachineState) (i : Nat) (bound : i < 2^24)
    (loaded : s.getMem (s.getReg .x8) = BitVec.ofNat 64 i) :
    (dispatched s).getReg .x7 = BitVec.ofNat 64 (machineRank i) := by
  rw [(dispatched_post s).2.1, loaded]
  have h2 : ((11 : Word) == 0#64) = false := by decide
  unfold rv64_remu machineRank
  simp only [h2, Bool.false_eq_true, ite_false]
  apply BitVec.eq_of_toNat_eq
  have t2 : (11 : Word).toNat = 11 := rfl
  simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, t2]
  omega

/-! ### The salt-first path -/

def sfPre (s : MachineState) : MachineState := (dispatched s).setPC s.pc

def sfReturnCode : List Instr := [.BEQ .x7 .x0 8, .JAL .x0 0x1fcad8]

def sfReturned (s : MachineState) : MachineState := sfReturnCode.foldl execInstrBr (dispatched s)

def sfSetup (s : MachineState) : MachineState :=
  (beginRecordCode.drop 1).foldl execInstrBr (sfReturned s)

private theorem set_reg_self_x6 (s : MachineState) : s.setReg .x6 (s.getReg .x6) = s := by
  cases s with
  | mk regs mem code pc committed publicValues privateInput inputBufBase =>
    simp only [MachineState.setReg, MachineState.getReg]
    congr 1
    funext r
    cases r <;> rfl

theorem return_eq (d : MachineState) (p : Word) (rank : d.getReg .x7 ≠ 0)
    (back : d.pc + 4 + signExtend21 0x1fcad8 = p + 4)
    (loaded : d.getMem (d.getReg .x8 + signExtend12 0) = d.getReg .x6) :
    execInstrBr (execInstrBr d (.BEQ .x7 .x0 8)) (.JAL .x0 0x1fcad8) = execInstrBr (d.setPC p) (.LD .x6 .x8 0) := by
  have miss : (d.getReg .x7 == d.getReg .x0) = false := by
    rw [show d.getReg .x0 = 0 from rfl]
    simpa using rank
  have beq : execInstrBr d (.BEQ .x7 .x0 8) = d.setPC (d.pc + 4) := by
    simp only [execInstrBr, miss]; rfl
  rw [beq]
  change d.setPC (d.pc + 4 + signExtend21 0x1fcad8) =
    ((d.setPC p).setReg .x6 (d.getMem (d.getReg .x8 + signExtend12 0))).setPC (p + 4)
  rw [back, loaded]
  change d.setPC (p + 4) = ((d.setReg .x6 (d.getReg .x6)).setPC p).setPC (p + 4)
  rw [set_reg_self_x6]
  rfl

theorem sf_returned_eq (s : MachineState) (pc : s.pc = 0x1058)
    (rank : (dispatched s).getReg .x7 ≠ 0) :
    sfReturned s = execInstrBr (sfPre s) (.LD .x6 .x8 0) := by
  obtain ⟨x6, _, _, mem, dpc, kept⟩ := dispatched_post s
  have back : (dispatched s).pc + 4 + signExtend21 0x1fcad8 = s.pc + 4 := by
    rw [dpc, pc, sx21_back]; decide
  have loaded : (dispatched s).getMem ((dispatched s).getReg .x8 + signExtend12 0) = (dispatched s).getReg .x6 := by
    rw [kept .x8 (by decide) (by decide) (by decide), x6, sx0]
    simp [MachineState.getMem, mem]
  rw [show sfPre s = (dispatched s).setPC s.pc from rfl]
  exact return_eq (dispatched s) s.pc rank back loaded

theorem sf_setup_eq (s : MachineState) (pc : s.pc = 0x1058)
    (rank : (dispatched s).getReg .x7 ≠ 0) :
    sfSetup s = beginRecord (sfPre s) 6 := by
  unfold sfSetup beginRecord
  rw [sf_returned_eq s pc rank]
  simp only [beginRecordCode, List.drop, List.take, List.foldl]

theorem execute_sf_setup (s : MachineState) (pc : s.pc = 0x1058)
    (access : accessValid (s.getReg .x8) 8 = true) (rank : (dispatched s).getReg .x7 ≠ 0) (fuel : Nat) :
    execute packedImage (11+fuel) s false =
      (do let result ← execute packedImage fuel (beginRecord (sfPre s) 6) false
          return result.charge 14 0) := by
  obtain ⟨_, _, _, _, dpc, _⟩ := dispatched_post s
  have miss : ((dispatched s).getReg .x7 == (dispatched s).getReg .x0) = false := by
    rw [show (dispatched s).getReg .x0 = 0 from rfl]
    simpa using rank
  let states : Nat → MachineState := fun i =>
    ((sfReturnCode ++ beginRecordCode.drop 1).take i).foldl execInstrBr (dispatched s)
  have tail := execute_unit_steps packedImage 7 fuel states false (by
    intro i bounded
    refine ⟨.base ((sfReturnCode ++ beginRecordCode.drop 1)[i]?.getD .EBREAK), ?_, ?_, ?_⟩
    · apply fetch_at _ (if i < 2 then 3424+i else 21+i) _ (by split <;> omega)
      · interval_cases i <;> simp [states, sfReturnCode, beginRecordCode, execInstrBr, MachineState.setPC,
          dpc, pc, miss, signExtend13] <;> rfl
      · interval_cases i <;> rfl
    · interval_cases i <;> rfl
    · interval_cases i <;> rfl)
  have last : states 7 = sfSetup s := by
    simp only [states, sfSetup, sfReturned, sfReturnCode, beginRecordCode, List.drop, List.take,
      List.cons_append, List.nil_append, List.foldl]
  rw [show 11+fuel = 4+(7+fuel) by omega, execute_dispatch s pc access, show dispatched s = states 0 from rfl,
    tail, last, sf_setup_eq s pc rank]
  simp [Execution.charge, ← Nat.add_assoc]

theorem sf_pre_register (s : MachineState) (r : Reg) (h7 : r ≠ .x7) (h29 : r ≠ .x29) (h6 : r ≠ .x6) :
    (sfPre s).getReg r = s.getReg r := by
  simp only [sfPre, MachineState.getReg_setPC]
  exact (dispatched_post s).2.2.2.2.2 r h6 h7 h29

theorem sf_pre_mem (s : MachineState) : (sfPre s).mem = s.mem := (dispatched_post s).2.2.2.1

theorem sf_pre_pc (s : MachineState) : (sfPre s).pc = s.pc := rfl

theorem sf_pre_x6 (s : MachineState) : (sfPre s).getReg .x6 = s.getMem (s.getReg .x8) := by
  simp only [sfPre, MachineState.getReg_setPC]
  exact (dispatched_post s).1

/-! ### The A path: the branch to word 3426 -/

def aEntry (s : MachineState) : MachineState := execInstrBr (dispatched s) (.BEQ .x7 .x0 8)

theorem execute_a_dispatch (s : MachineState) (pc : s.pc = 0x1058)
    (access : accessValid (s.getReg .x8) 8 = true) (rank : (dispatched s).getReg .x7 = 0) (fuel : Nat) :
    execute packedImage (5+fuel) s false =
      (do let result ← execute packedImage fuel (aEntry s) false
          return result.charge 8 0) := by
  obtain ⟨_, _, _, _, dpc, _⟩ := dispatched_post s
  have fetched : fetch packedImage (dispatched s) = some (.base (.BEQ .x7 .x0 8)) := by
    apply fetch_at _ 3424 _ (by omega)
    · rw [dpc, pc]; rfl
    · rfl
  have step := execute_ordinary_step packedImage (.base (.BEQ .x7 .x0 8)) (dispatched s) (aEntry s) fuel false
    fetched rfl
  rw [show 5+fuel = 4+(fuel+1) by omega, execute_dispatch s pc access, step]
  simp [Execution.charge, instructionCycles, ← Nat.add_assoc]

theorem a_entry_post (s : MachineState) (pc : s.pc = 0x1058) (rank : (dispatched s).getReg .x7 = 0) :
    let e := aEntry s
    e.pc = BitVec.ofNat 64 (4096+4*3426) ∧ e.mem = s.mem ∧
    e.getReg .x6 = s.getMem (s.getReg .x8) ∧
    ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x29 → e.getReg r = s.getReg r := by
  obtain ⟨x6, _, _, mem, dpc, kept⟩ := dispatched_post s
  have hit : ((dispatched s).getReg .x7 == (dispatched s).getReg .x0) = true := by
    rw [rank]; rfl
  have shape : aEntry s = (dispatched s).setPC ((dispatched s).pc + signExtend13 8) := by
    simp only [aEntry, execInstrBr, hit]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shape]; change (dispatched s).pc + signExtend13 8 = _; rw [dpc, pc]; decide
  · rw [shape]; exact mem
  · rw [shape, MachineState.getReg_setPC]; exact x6
  · intro r a b c
    rw [shape, MachineState.getReg_setPC]; exact kept r a b c

end TwoPermutationPrototype.Quad.RecordLeaf
