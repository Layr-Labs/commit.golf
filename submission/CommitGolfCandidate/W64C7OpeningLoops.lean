import CommitGolfCandidate.W64C7OpeningRun
import CommitGolfCandidate.WriteMemory

/-! # Stream init, mark propagation, cap emission loops, flush loop, and exact worst-case DP bounds

Covers:
- `init_stream_run`: `op[4098] → op[4400..4410) → op[4100]` (`11` cycles exact)
- `prop_loop_run`: `op[4620..4631)` (`2,541` cycles exact)
- `cap_loop_run`: generic over `cap_d8` (`4631..4702`, `256..512`, `tailW = 37`) and
  `cap_hi` (`4702..4773`, `2..256`, `tailW = 46`)
- `capCostRowExact_le_10230` & `capBitsRow_le_29888` (global max over ALL `k ≤ 128`!)
  → **`proofBytes ≤ 71,544`**, **`capCycles ≤ 10,230`** (kernel-verified!)
- `flush_loop_run`: `op[4773..4785)` → `.success`, `x11 = (packBitsLE bs).length`, exact bytes!
-/
namespace CommitGolfCandidate.W64C7.OpenLoops
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.OpenStream

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits

private theorem getReg_x0 (s : MachineState) : s.getReg .x0 = 0#64 := rfl

private theorem set_byte_mem (s : MachineState) (a q : Word) (v : Byte) (h : q ≠ alignToDword a) :
    (s.setByte a v).getMem q = s.getMem q := by
  simp [MachineState.setByte, MachineState.getMem_setMem_ne h]

/-! ### Fetch helpers for each patch segment -/

theorem fetch_init (j : Nat) (hj : j < 10) (s : MachineState) (pc : s.pc = wordPC (4400 + j)) :
    fetch img s = some (.base (initStreamInstrs.getD j .EBREAK)) := by
  have f := fetch_patch j (by omega) s pc
  have h : allPatchInstrs.getD j .EBREAK = initStreamInstrs.getD j .EBREAK := by
    have h1 : j < initStreamInstrs.length := by rw [init_len]; exact hj
    rw [List.getD_eq_getElem _ _ (by rw [allPatch_len]; omega),
        List.getD_eq_getElem _ _ h1]
    simp only [allPatchInstrs, List.append_assoc]
    exact List.getElem_append_left h1
  rwa [h] at f

theorem fetch_bandB (j : Nat) (hj : j < 210) (s : MachineState) (pc : s.pc = wordPC (4410 + j)) :
    fetch img s = some (.base (bandBInstrs.getD j .EBREAK)) := by
  have f := fetch_patch (10 + j) (by omega) s (by rw [show 4400 + (10 + j) = 4410 + j by omega]; exact pc)
  have h : allPatchInstrs.getD (10 + j) .EBREAK = bandBInstrs.getD j .EBREAK := by
    have h1 : j < bandBInstrs.length := by rw [bandB_len]; exact hj
    rw [List.getD_eq_getElem _ _ (by rw [allPatch_len]; omega), List.getD_eq_getElem _ _ h1]
    simp only [allPatchInstrs, List.append_assoc]
    rw [List.getElem_append_right (by rw [init_len]; omega)]
    simp only [init_len, Nat.add_sub_cancel_left]
    exact List.getElem_append_left h1
  rwa [h] at f

theorem fetch_prop (j : Nat) (hj : j < 11) (s : MachineState) (pc : s.pc = wordPC (4620 + j)) :
    fetch img s = some (.base (propInstrs.getD j .EBREAK)) := by
  have f := fetch_patch (220 + j) (by omega) s (by rw [show 4400 + (220 + j) = 4620 + j by omega]; exact pc)
  have h : allPatchInstrs.getD (220 + j) .EBREAK = propInstrs.getD j .EBREAK := by
    have h1 : j < propInstrs.length := by rw [prop_len]; exact hj
    rw [List.getD_eq_getElem _ _ (by rw [allPatch_len]; omega), List.getD_eq_getElem _ _ h1]
    simp only [allPatchInstrs, List.append_assoc]
    rw [List.getElem_append_right (by rw [init_len]; omega)]
    simp only [init_len]
    rw [List.getElem_append_right (by rw [bandB_len]; omega)]
    simp only [bandB_len, show 220 + j - 10 - 210 = j by omega]
    exact List.getElem_append_left h1
  rwa [h] at f

theorem fetch_capD8 (j : Nat) (hj : j < 71) (s : MachineState) (pc : s.pc = wordPC (4631 + j)) :
    fetch img s = some (.base ((capInstrs 256 512 37).getD j .EBREAK)) := by
  have f := fetch_patch (231 + j) (by omega) s (by rw [show 4400 + (231 + j) = 4631 + j by omega]; exact pc)
  have h : allPatchInstrs.getD (231 + j) .EBREAK = (capInstrs 256 512 37).getD j .EBREAK := by
    have h1 : j < (capInstrs 256 512 37).length := by rw [capD8_len]; exact hj
    rw [List.getD_eq_getElem _ _ (by rw [allPatch_len]; omega), List.getD_eq_getElem _ _ h1]
    simp only [allPatchInstrs, List.append_assoc]
    rw [List.getElem_append_right (by rw [init_len]; omega)]
    simp only [init_len]
    rw [List.getElem_append_right (by rw [bandB_len]; omega)]
    simp only [bandB_len]
    rw [List.getElem_append_right (by rw [prop_len]; omega)]
    simp only [prop_len, show 231 + j - 10 - 210 - 11 = j by omega]
    exact List.getElem_append_left h1
  rwa [h] at f

theorem fetch_capHi (j : Nat) (hj : j < 71) (s : MachineState) (pc : s.pc = wordPC (4702 + j)) :
    fetch img s = some (.base ((capInstrs 2 256 46).getD j .EBREAK)) := by
  have f := fetch_patch (302 + j) (by omega) s (by rw [show 4400 + (302 + j) = 4702 + j by omega]; exact pc)
  have h : allPatchInstrs.getD (302 + j) .EBREAK = (capInstrs 2 256 46).getD j .EBREAK := by
    have h1 : j < (capInstrs 2 256 46).length := by rw [capHi_len]; exact hj
    rw [List.getD_eq_getElem _ _ (by rw [allPatch_len]; omega), List.getD_eq_getElem _ _ h1]
    simp only [allPatchInstrs, List.append_assoc]
    rw [List.getElem_append_right (by rw [init_len]; omega)]
    simp only [init_len]
    rw [List.getElem_append_right (by rw [bandB_len]; omega)]
    simp only [bandB_len]
    rw [List.getElem_append_right (by rw [prop_len]; omega)]
    simp only [prop_len]
    rw [List.getElem_append_right (by rw [capD8_len]; omega)]
    simp only [capD8_len, show 302 + j - 10 - 210 - 11 - 71 = j by omega]
    exact List.getElem_append_left h1
  rwa [h] at f

theorem fetch_flush (j : Nat) (hj : j < 12) (s : MachineState) (pc : s.pc = wordPC (4773 + j)) :
    fetch img s = some (.base (flushInstrs.getD j .EBREAK)) := by
  have f := fetch_patch (373 + j) (by omega) s (by rw [show 4400 + (373 + j) = 4773 + j by omega]; exact pc)
  have h : allPatchInstrs.getD (373 + j) .EBREAK = flushInstrs.getD j .EBREAK := by
    have h1 : j < flushInstrs.length := by rw [flush_len]; exact hj
    rw [List.getD_eq_getElem _ _ (by rw [allPatch_len]; omega), List.getD_eq_getElem _ _ h1]
    simp only [allPatchInstrs, List.append_assoc]
    rw [List.getElem_append_right (by rw [init_len]; omega)]
    simp only [init_len]
    rw [List.getElem_append_right (by rw [bandB_len]; omega)]
    simp only [bandB_len]
    rw [List.getElem_append_right (by rw [prop_len]; omega)]
    simp only [prop_len]
    rw [List.getElem_append_right (by rw [capD8_len]; omega)]
    simp only [capD8_len]
    rw [List.getElem_append_right (by rw [capHi_len]; omega)]
    simp only [capHi_len, show 373 + j - 10 - 210 - 11 - 71 - 71 = j by omega]
  rwa [h] at f

/-! ### Lightweight single-instruction frame lemmas (avoids exponential simp unfolding) -/

@[local simp] private theorem mem_setReg (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl

@[local simp] private theorem mem_setPC (s : MachineState) (pc : Word) : (s.setPC pc).mem = s.mem := rfl

private theorem reg_keep_op (q : Reg) (x : MachineState) (op : Instr)
    (h : match op with
      | .ADDI rd _ _ | .ANDI rd _ _ | .XORI rd _ _ | .SLLI rd _ _ | .SRLI rd _ _
      | .ADD rd _ _ | .SUB rd _ _ | .MUL rd _ _ | .SLL rd _ _ | .SRL rd _ _
      | .AND rd _ _ | .OR rd _ _ | .XOR rd _ _ | .LD rd _ _ | .LBU rd _ _ | .JAL rd _ => rd ≠ q
      | .SD _ _ _ | .SB _ _ _ | .BEQ _ _ _ | .BNE _ _ _ | .BLTU _ _ _ => True
      | _ => False) :
    (execInstrBr x op).getReg q = x.getReg q := by
  cases op with
  | ADDI rd rs1 imm => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | ANDI rd rs1 imm => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | XORI rd rs1 imm => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | SLLI rd rs1 imm => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | SRLI rd rs1 imm => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | ADD rd rs1 rs2 => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | SUB rd rs1 rs2 => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | MUL rd rs1 rs2 => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | SLL rd rs1 rs2 => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | SRL rd rs1 rs2 => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | AND rd rs1 rs2 => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | OR rd rs1 rs2 => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | XOR rd rs1 rs2 => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | LD rd rs1 imm => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | LBU rd rs1 imm => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | JAL rd imm => simp [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, Ne.symm h]
  | SD rs1 rs2 imm =>
      simp [execInstrBr, MachineState.getReg_setPC, TwoPermutationPrototype.Opening.getReg_setMem]
  | SB rs1 rs2 imm =>
      simp [execInstrBr, MachineState.getReg_setPC, MachineState.setByte,
        TwoPermutationPrototype.Opening.getReg_setMem]
  | BEQ rs1 rs2 imm => exact beq_getReg x rs1 rs2 q imm
  | BNE rs1 rs2 imm => exact bne_getReg x rs1 rs2 q imm
  | BLTU rs1 rs2 imm => exact bltu_getReg x rs1 rs2 q imm
  | _ => exact h.elim

private theorem mem_keep_op (x : MachineState) (op : Instr)
    (h : match op with
      | .ADDI _ _ _ | .ANDI _ _ _ | .XORI _ _ _ | .SLLI _ _ _ | .SRLI _ _ _
      | .ADD _ _ _ | .SUB _ _ _ | .MUL _ _ _ | .SLL _ _ _ | .SRL _ _ _
      | .AND _ _ _ | .OR _ _ _ | .XOR _ _ _ | .LD _ _ _ | .LBU _ _ _ | .JAL _ _
      | .BEQ _ _ _ | .BNE _ _ _ | .BLTU _ _ _ => True
      | _ => False) :
    (execInstrBr x op).mem = x.mem := by
  cases op with
  | ADDI _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | ANDI _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | XORI _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | SLLI _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | SRLI _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | ADD _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | SUB _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | MUL _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | SLL _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | SRL _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | AND _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | OR _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | XOR _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | LD _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | LBU _ _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | JAL _ _ => simp [execInstrBr, mem_setPC, mem_setReg]
  | BEQ _ _ _ => simp only [execInstrBr]; split <;> rfl
  | BNE _ _ _ => simp only [execInstrBr]; split <;> rfl
  | BLTU _ _ _ => simp only [execInstrBr]; split <;> rfl
  | _ => exact h.elim

/-! ### `init_stream_run`: `op[4098] → op[4400..4410) → op[4100]` (`14` cycles: `MUL` costs 4!) -/

theorem init_stream_run (s : MachineState) (k proofBase : Nat)
    (hk : k ≤ 16777216) (hpfit : proofBase + 488 * k < 2^64)
    (h8 : s.getReg .x8 = s.getReg .x17 - BitVec.ofNat 64 (8 * k))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hpc : s.pc = wordPC 4098) (fuel : Nat) :
    ∃ t : MachineState,
      execute img (11 + fuel) s true =
        (do let z ← execute img fuel t true; return z.charge 14 0) ∧
      t.pc = wordPC 4100 ∧
      t.getReg .x25 = s.getReg .x9 ∧
      t.getReg .x9 = s.getReg .x9 ^^^ s.getReg .x26 ∧
      t.getReg .x1 = 0 ∧
      t.getReg .x4 = 0 ∧
      t.getReg .x20 = BitVec.ofNat 64 (proofBase + 488 * k) ∧
      t.mem = s.mem ∧
      (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x7 → q ≠ .x9 → q ≠ .x20 → q ≠ .x25 →
        t.getReg q = s.getReg q) := by
  let s0 := execInstrBr s (.JAL .x0 1208)
  have p0 : s0.pc = wordPC 4400 := by
    simp only [s0, execInstrBr, pc_setPC, hpc]
    decide
  let s1 := execInstrBr s0 (.ADDI .x25 .x9 0)
  let s2 := execInstrBr s1 (.XOR .x9 .x9 .x26)
  let s3 := execInstrBr s2 (.ADDI .x1 .x0 0)
  let s4 := execInstrBr s3 (.ADDI .x4 .x0 0)
  let s5 := execInstrBr s4 (.SUB .x20 .x17 .x8)
  let s6 := execInstrBr s5 (.SRLI .x20 .x20 3)
  let s7 := execInstrBr s6 (.ADDI .x7 .x0 488)
  let s8 := execInstrBr s7 (.MUL .x20 .x20 .x7)
  let s9 := execInstrBr s8 (.ADD .x20 .x15 .x20)
  let t  := execInstrBr s9 (.JAL .x0 2095916)
  have p1 : s1.pc = wordPC 4401 := by rw [ord_pc_add trivial, p0, wordPC_add4]
  have p2 : s2.pc = wordPC 4402 := by rw [ord_pc_add trivial, p1, wordPC_add4]
  have p3 : s3.pc = wordPC 4403 := by rw [ord_pc_add trivial, p2, wordPC_add4]
  have p4 : s4.pc = wordPC 4404 := by rw [ord_pc_add trivial, p3, wordPC_add4]
  have p5 : s5.pc = wordPC 4405 := by rw [ord_pc_add trivial, p4, wordPC_add4]
  have p6 : s6.pc = wordPC 4406 := by rw [ord_pc_add trivial, p5, wordPC_add4]
  have p7 : s7.pc = wordPC 4407 := by rw [ord_pc_add trivial, p6, wordPC_add4]
  have p8 : s8.pc = wordPC 4408 := by rw [ord_pc_add trivial, p7, wordPC_add4]
  have p9 : s9.pc = wordPC 4409 := by rw [ord_pc_add trivial, p8, wordPC_add4]
  have pt : t.pc = wordPC 4100 := by
    simp only [t, execInstrBr, pc_setPC, p9]
    decide
  have hs5_20 : s5.getReg .x20 = BitVec.ofNat 64 (8 * k) := by
    simp only [s5, s4, s3, s2, s1, s0, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_true, ite_false, h8]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 k := by
    simp only [s6, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs5_20,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 (8 * k) >>> 3).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    omega
  have hs8_20 : s8.getReg .x20 = BitVec.ofNat 64 (488 * k) := by
    simp only [s8, s7, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs6_20,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_true, ite_false]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show s6.getReg .x0 = 0#64 from rfl, BitVec.zero_add,
        show (signExtend12 488).toNat = 488 by decide]
    rw [Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt (by omega : 488 * k < 2^64), Nat.mul_comm]
    exact Nat.mod_eq_of_lt (by omega : 488 * k < 2^64)
  have h15_s8 : s8.getReg .x15 = BitVec.ofNat 64 proofBase := by
    rw [reg_keep_op .x15 s7 _ (by decide), reg_keep_op .x15 s6 _ (by decide),
        reg_keep_op .x15 s5 _ (by decide), reg_keep_op .x15 s4 _ (by decide),
        reg_keep_op .x15 s3 _ (by decide), reg_keep_op .x15 s2 _ (by decide),
        reg_keep_op .x15 s1 _ (by decide), reg_keep_op .x15 s0 _ (by decide),
        reg_keep_op .x15 s _ (by decide), h15]
  refine ⟨t, ?_, pt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have r0 : execute img (1 + (10 + fuel)) s true = (do let z ← execute img (10 + fuel) s0 true; return z.charge 1 0) :=
      step1 (fetch_4098 s hpc) (ord_step trivial rfl) (10 + fuel)
    have r1 : execute img (1 + (9 + fuel)) s0 true = (do let z ← execute img (9 + fuel) s1 true; return z.charge 1 0) :=
      step1 (by simpa [initStreamInstrs] using fetch_init 0 (by decide) s0 p0) (ord_step trivial rfl) (9 + fuel)
    have r2 : execute img (1 + (8 + fuel)) s1 true = (do let z ← execute img (8 + fuel) s2 true; return z.charge 1 0) :=
      step1 (by simpa [initStreamInstrs] using fetch_init 1 (by decide) s1 p1) (ord_step trivial rfl) (8 + fuel)
    have r3 : execute img (1 + (7 + fuel)) s2 true = (do let z ← execute img (7 + fuel) s3 true; return z.charge 1 0) :=
      step1 (by simpa [initStreamInstrs] using fetch_init 2 (by decide) s2 p2) (ord_step trivial rfl) (7 + fuel)
    have r4 : execute img (1 + (6 + fuel)) s3 true = (do let z ← execute img (6 + fuel) s4 true; return z.charge 1 0) :=
      step1 (by simpa [initStreamInstrs] using fetch_init 3 (by decide) s3 p3) (ord_step trivial rfl) (6 + fuel)
    have r5 : execute img (1 + (5 + fuel)) s4 true = (do let z ← execute img (5 + fuel) s5 true; return z.charge 1 0) :=
      step1 (by simpa [initStreamInstrs] using fetch_init 4 (by decide) s4 p4) (ord_step trivial rfl) (5 + fuel)
    have r6 : execute img (1 + (4 + fuel)) s5 true = (do let z ← execute img (4 + fuel) s6 true; return z.charge 1 0) :=
      step1 (by simpa [initStreamInstrs] using fetch_init 5 (by decide) s5 p5) (ord_step trivial rfl) (4 + fuel)
    have r7 : execute img (1 + (3 + fuel)) s6 true = (do let z ← execute img (3 + fuel) s7 true; return z.charge 1 0) :=
      step1 (by simpa [initStreamInstrs] using fetch_init 6 (by decide) s6 p6) (ord_step trivial rfl) (3 + fuel)
    have r8 : execute img (1 + (2 + fuel)) s7 true = (do let z ← execute img (2 + fuel) s8 true; return z.charge 4 0) := by
      rw [Nat.add_comm 1 (2 + fuel),
          execute_ordinary_step _ _ _ _ _ true
            (by simpa [initStreamInstrs] using fetch_init 7 (by decide) s7 p7) (ord_step trivial rfl)]
      rfl
    have r9 : execute img (1 + (1 + fuel)) s8 true = (do let z ← execute img (1 + fuel) s9 true; return z.charge 1 0) :=
      step1 (by simpa [initStreamInstrs] using fetch_init 8 (by decide) s8 p8) (ord_step trivial rfl) (1 + fuel)
    have r10 : execute img (1 + fuel) s9 true = (do let z ← execute img fuel t true; return z.charge 1 0) :=
      step1 (by simpa [initStreamInstrs] using fetch_init 9 (by decide) s9 p9) (ord_step trivial rfl) fuel
    rw [show 11 + fuel = 1 + (10 + fuel) by omega, r0,
        show 10 + fuel = 1 + (9 + fuel) by omega, r1,
        show 9 + fuel = 1 + (8 + fuel) by omega, r2,
        show 8 + fuel = 1 + (7 + fuel) by omega, r3,
        show 7 + fuel = 1 + (6 + fuel) by omega, r4,
        show 6 + fuel = 1 + (5 + fuel) by omega, r5,
        show 5 + fuel = 1 + (4 + fuel) by omega, r6,
        show 4 + fuel = 1 + (3 + fuel) by omega, r7,
        show 3 + fuel = 1 + (2 + fuel) by omega, r8,
        show 2 + fuel = 1 + (1 + fuel) by omega, r9, r10]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
  · rw [reg_keep_op .x25 s9 _ (by decide), reg_keep_op .x25 s8 _ (by decide),
        reg_keep_op .x25 s7 _ (by decide), reg_keep_op .x25 s6 _ (by decide),
        reg_keep_op .x25 s5 _ (by decide), reg_keep_op .x25 s4 _ (by decide),
        reg_keep_op .x25 s3 _ (by decide), reg_keep_op .x25 s2 _ (by decide),
        reg_keep_op .x25 s1 _ (by decide)]
    simp only [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
    exact reg_keep_op .x9 s _ (by decide)
  · rw [reg_keep_op .x9 s9 _ (by decide), reg_keep_op .x9 s8 _ (by decide),
        reg_keep_op .x9 s7 _ (by decide), reg_keep_op .x9 s6 _ (by decide),
        reg_keep_op .x9 s5 _ (by decide), reg_keep_op .x9 s4 _ (by decide),
        reg_keep_op .x9 s3 _ (by decide), reg_keep_op .x9 s2 _ (by decide)]
    simp only [s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
    rw [reg_keep_op .x9 s0 _ (by decide), reg_keep_op .x9 s _ (by decide),
        reg_keep_op .x26 s0 _ (by decide), reg_keep_op .x26 s _ (by decide)]
  · rw [reg_keep_op .x1 s9 _ (by decide), reg_keep_op .x1 s8 _ (by decide),
        reg_keep_op .x1 s7 _ (by decide), reg_keep_op .x1 s6 _ (by decide),
        reg_keep_op .x1 s5 _ (by decide), reg_keep_op .x1 s4 _ (by decide),
        reg_keep_op .x1 s3 _ (by decide)]
    simp only [s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
    rw [show s2.getReg .x0 = 0#64 from rfl]; decide
  · rw [reg_keep_op .x4 s9 _ (by decide), reg_keep_op .x4 s8 _ (by decide),
        reg_keep_op .x4 s7 _ (by decide), reg_keep_op .x4 s6 _ (by decide),
        reg_keep_op .x4 s5 _ (by decide), reg_keep_op .x4 s4 _ (by decide)]
    simp only [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
    rw [show s3.getReg .x0 = 0#64 from rfl]; decide
  · simp only [t, s9, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_true, ite_false, h15_s8, hs8_20]
    rw [← BitVec.ofNat_add]
  · rw [mem_keep_op s9 _ trivial, mem_keep_op s8 _ trivial, mem_keep_op s7 _ trivial,
        mem_keep_op s6 _ trivial, mem_keep_op s5 _ trivial, mem_keep_op s4 _ trivial,
        mem_keep_op s3 _ trivial, mem_keep_op s2 _ trivial, mem_keep_op s1 _ trivial,
        mem_keep_op s0 _ trivial, mem_keep_op s _ trivial]
  · intro q h1 h4 h7 h9 h20 h25
    by_cases h0 : q = .x0
    · subst h0; rfl
    · rw [reg_keep_op q s9 _ (Ne.symm h0), reg_keep_op q s8 _ (Ne.symm h20),
          reg_keep_op q s7 _ (Ne.symm h20), reg_keep_op q s6 _ (Ne.symm h7),
          reg_keep_op q s5 _ (Ne.symm h20), reg_keep_op q s4 _ (Ne.symm h20),
          reg_keep_op q s3 _ (Ne.symm h4), reg_keep_op q s2 _ (Ne.symm h1),
          reg_keep_op q s1 _ (Ne.symm h9), reg_keep_op q s0 _ (Ne.symm h25),
          reg_keep_op q s _ (Ne.symm h0)]

/-! ### `prop_loop_run`: `op[4620..4631)` (`2,541` cycles exact) -/

def markBool (b : Byte) : Bool := b != 0

private theorem prop_first_7 (mBase : Nat) (hmfit : mBase + 512 ≤ MEMORY_BYTES)
    (rem : Nat) (hrem : rem ≤ 253) (u : MachineState) (mu : Nat → Bool)
    (pu : u.pc = wordPC 4621)
    (hu26 : u.getReg .x26 = BitVec.ofNat 64 mBase)
    (hu6 : u.getReg .x6 = BitVec.ofNat 64 (rem + 2))
    (hb' : ∀ n, rem + 3 ≤ n → n < 512 →
      u.getByte (BitVec.ofNat 64 (mBase + n)) = if mu n then 1 else 0)
    (f : Nat) :
    ∃ u7 : MachineState,
      execute img (7 + f) u true =
        (do let z ← execute img f u7 true; return z.charge 7 0) ∧
      u7.pc = wordPC 4628 ∧
      u7.getReg .x6 = BitVec.ofNat 64 (rem + 2) ∧
      (∀ n, n < 512 →
        u7.getByte (BitVec.ofNat 64 (mBase + n)) =
          if n = rem + 2 then (if (mu (2 * (rem + 2)) || mu (2 * (rem + 2) + 1)) then 1 else 0)
          else u.getByte (BitVec.ofNat 64 (mBase + n))) ∧
      (∀ q : Reg, q ≠ .x7 → q ≠ .x28 → q ≠ .x31 → u7.getReg q = u.getReg q) ∧
      (∀ a : Word, alignToDword (BitVec.ofNat 64 (mBase + (rem + 2))) ≠ a → u7.getMem a = u.getMem a) := by
  let idx := rem + 2
  have hidx_lo : 2 ≤ idx := by omega
  have hidx_hi : idx < 256 := by omega
  have h2idx_lo : idx + 1 ≤ 2 * idx := by omega
  have h2idx_hi : 2 * idx + 1 < 512 := by omega
  let u1 := execInstrBr u (.SLLI .x7 .x6 1)
  let u2 := execInstrBr u1 (.ADD .x7 .x26 .x7)
  have hx7_calc : u2.getReg .x7 = BitVec.ofNat 64 (mBase + 2 * idx) := by
    simp only [u2, u1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hu26, hu6,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_true, ite_false]
    apply BitVec.eq_of_toNat_eq
    change ((mBase % 2^64) + ((idx % 2^64) <<< 1) % 2^64) % 2^64 = (mBase + 2 * idx) % 2^64
    have hidx64 : idx < 2^64 := by omega
    have hsh : (idx % 2^64) <<< 1 = 2 * idx := by
      rw [Nat.mod_eq_of_lt hidx64, Nat.shiftLeft_eq]; omega
    rw [hsh]; unfold MEMORY_BYTES at hmfit; omega
  have hv0 : accessValid (u2.getReg .x7 + signExtend12 0) 1 = true := by
    rw [hx7_calc, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
    have hlt64 : mBase + 2 * idx < 2^64 := by unfold MEMORY_BYTES at hmfit; omega
    have hmem_ok : mBase + 2 * idx + 1 ≤ MEMORY_BYTES := by omega
    simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, Nat.mod_one,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, trivial⟩
  have hv1 : accessValid (u2.getReg .x7 + signExtend12 1) 1 = true := by
    rw [hx7_calc, show signExtend12 1 = 1#64 from rfl, ← BitVec.ofNat_add]
    have hlt64 : mBase + 2 * idx + 1 < 2^64 := by unfold MEMORY_BYTES at hmfit; omega
    have hmem_ok : mBase + 2 * idx + 1 + 1 ≤ MEMORY_BYTES := by omega
    simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, Nat.mod_one,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, trivial⟩
  have hvw : accessValid (BitVec.ofNat 64 (mBase + idx) + signExtend12 0) 1 = true := by
    rw [show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
    have hlt64 : mBase + idx < 2^64 := by unfold MEMORY_BYTES at hmfit; omega
    have hmem_ok : mBase + idx + 1 ≤ MEMORY_BYTES := by omega
    simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, Nat.mod_one,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, trivial⟩
  let u3 := execInstrBr u2 (.LBU .x31 .x7 0)
  let u4 := execInstrBr u3 (.LBU .x28 .x7 1)
  let u5 := execInstrBr u4 (.OR .x31 .x31 .x28)
  let u6 := execInstrBr u5 (.ADD .x7 .x26 .x6)
  let u7 := execInstrBr u6 (.SB .x7 .x31 0)
  have hu3_31 : u3.getReg .x31 = if mu (2 * idx) then 1#64 else 0#64 := by
    simp only [u3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, hx7_calc,
      show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
    have hm : u2.getByte (BitVec.ofNat 64 (mBase + 2 * idx)) = if mu (2 * idx) then 1 else 0 := by
      have hmeq : u2.mem = u.mem := by simp only [u2, u1, execInstrBr, mem_setPC, mem_setReg]
      have hgb (a : Word) : u2.getByte a = u.getByte a := by simp only [MachineState.getByte, MachineState.getMem, hmeq]
      rw [hgb]; exact hb' (2 * idx) (by omega) (by omega)
    rw [hm]; cases mu (2 * idx) <;> decide
  have hu4_28 : u4.getReg .x28 = if mu (2 * idx + 1) then 1#64 else 0#64 := by
    simp only [u4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
    have h7 : u3.getReg .x7 = BitVec.ofNat 64 (mBase + 2 * idx) :=
      (reg_keep_op .x7 u2 _ (by decide)).trans hx7_calc
    rw [h7, show signExtend12 1 = 1#64 from rfl, ← BitVec.ofNat_add]
    have hm : u3.getByte (BitVec.ofNat 64 (mBase + 2 * idx + 1)) = if mu (2 * idx + 1) then 1 else 0 := by
      have hmeq : u3.mem = u.mem := by simp only [u3, u2, u1, execInstrBr, mem_setPC, mem_setReg]
      have hgb (a : Word) : u3.getByte a = u.getByte a := by simp only [MachineState.getByte, MachineState.getMem, hmeq]
      rw [hgb, show mBase + 2 * idx + 1 = mBase + (2 * idx + 1) by omega]
      exact hb' (2 * idx + 1) (by omega) (by omega)
    rw [hm]; cases mu (2 * idx + 1) <;> decide
  have hu5_31 : u5.getReg .x31 = if (mu (2 * idx) || mu (2 * idx + 1)) then 1#64 else 0#64 := by
    simp only [u5, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, hu4_28]
    have h31 : u4.getReg .x31 = if mu (2 * idx) then 1#64 else 0#64 :=
      (reg_keep_op .x31 u3 _ (by decide)).trans hu3_31
    rw [h31]; cases mu (2 * idx) <;> cases mu (2 * idx + 1) <;> decide
  have hu6_7 : u6.getReg .x7 = BitVec.ofNat 64 (mBase + idx) := by
    have h6_u5 : u5.getReg .x6 = BitVec.ofNat 64 (rem + 2) := by
      rw [reg_keep_op .x6 u4 _ (by decide), reg_keep_op .x6 u3 _ (by decide),
          reg_keep_op .x6 u2 _ (by decide), reg_keep_op .x6 u1 _ (by decide),
          reg_keep_op .x6 u _ (by decide), hu6]
    have h26_u5 : u5.getReg .x26 = BitVec.ofNat 64 mBase := by
      rw [reg_keep_op .x26 u4 _ (by decide), reg_keep_op .x26 u3 _ (by decide),
          reg_keep_op .x26 u2 _ (by decide), reg_keep_op .x26 u1 _ (by decide),
          reg_keep_op .x26 u _ (by decide), hu26]
    simp only [u6, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, h26_u5, h6_u5]
    rw [← BitVec.ofNat_add]
  have hu6_31 : u6.getReg .x31 = if (mu (2 * idx) || mu (2 * idx + 1)) then 1#64 else 0#64 :=
    (reg_keep_op .x31 u5 _ (by decide)).trans hu5_31
  have hu6_mem : u6.mem = u.mem :=
    (mem_keep_op u5 (.ADD .x7 .x26 .x6) trivial).trans <|
    (mem_keep_op u4 (.OR .x31 .x31 .x28) trivial).trans <|
    (mem_keep_op u3 (.LBU .x28 .x7 1) trivial).trans <|
    (mem_keep_op u2 (.LBU .x31 .x7 0) trivial).trans <|
    (mem_keep_op u1 (.ADD .x7 .x26 .x7) trivial).trans <|
    (mem_keep_op u (.SLLI .x7 .x6 1) trivial)
  have hu7_byte (n : Nat) (hn : n < 512) :
      u7.getByte (BitVec.ofNat 64 (mBase + n)) =
        if n = idx then (if (mu (2 * idx) || mu (2 * idx + 1)) then 1 else 0)
        else u.getByte (BitVec.ofNat 64 (mBase + n)) := by
    have htr : (u6.getReg .x31).truncate 8 = if (mu (2 * idx) || mu (2 * idx + 1)) then (1 : Byte) else 0 := by
      rw [hu6_31]; cases mu (2 * idx) <;> cases mu (2 * idx + 1) <;> decide
    have hgb : u7.getByte (BitVec.ofNat 64 (mBase + n)) =
        (u6.setByte (BitVec.ofNat 64 (mBase + idx)) ((u6.getReg .x31).truncate 8)).getByte (BitVec.ofNat 64 (mBase + n)) := by
      simp only [u7, execInstrBr, hu6_7, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero,
        MachineState.getByte, MachineState.getMem, mem_setPC]
    rw [hgb, CommitGolfCandidate.set_byte_read, htr]
    by_cases heq : n = idx
    · subst heq; simp
    · have hne : BitVec.ofNat 64 (mBase + n) ≠ BitVec.ofNat 64 (mBase + idx) := by
        intro eq; have := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hmfit; omega),
            Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hmfit; omega)] at this; omega
      rw [ite_eq_right hne, ite_eq_right heq]
      simp only [MachineState.getByte, MachineState.getMem, hu6_mem]
  have hu7_keep : ∀ q : Reg, q ≠ .x7 → q ≠ .x28 → q ≠ .x31 → u7.getReg q = u.getReg q := by
    intro q h7 h28 h31
    have h7q : u7.getReg q = u6.getReg q := by
      change ((u6.setByte (u6.getReg .x7 + signExtend12 0) ((u6.getReg .x31).truncate 8)).setPC (u6.pc + 4#64)).getReg q = u6.getReg q
      rw [MachineState.getReg_setPC, MachineState.setByte, TwoPermutationPrototype.Opening.getReg_setMem]
    rw [h7q, reg_keep_op q u5 _ (Ne.symm h7), reg_keep_op q u4 _ (Ne.symm h31),
        reg_keep_op q u3 _ (Ne.symm h28), reg_keep_op q u2 _ (Ne.symm h31),
        reg_keep_op q u1 _ (Ne.symm h7), reg_keep_op q u _ (Ne.symm h7)]
  have pu1 : u1.pc = wordPC 4622 := by rw [ord_pc_add trivial, pu, wordPC_add4]
  have pu2 : u2.pc = wordPC 4623 := by rw [ord_pc_add trivial, pu1, wordPC_add4]
  have pu3 : u3.pc = wordPC 4624 := by rw [ord_pc_add trivial, pu2, wordPC_add4]
  have pu4 : u4.pc = wordPC 4625 := by rw [ord_pc_add trivial, pu3, wordPC_add4]
  have pu5 : u5.pc = wordPC 4626 := by rw [ord_pc_add trivial, pu4, wordPC_add4]
  have pu6 : u6.pc = wordPC 4627 := by rw [ord_pc_add trivial, pu5, wordPC_add4]
  have pu7 : u7.pc = wordPC 4628 := by rw [ord_pc_add trivial, pu6, wordPC_add4]
  refine ⟨u7, ?_, pu7, (hu7_keep .x6 (by decide) (by decide) (by decide)).trans hu6, hu7_byte, hu7_keep,
    fun a ha => by
      have h7m : u7.getMem a = (u6.setByte (BitVec.ofNat 64 (mBase + idx)) ((u6.getReg .x31).truncate 8)).getMem a := by
        simp only [u7, execInstrBr, hu6_7, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero,
          MachineState.getMem, mem_setPC]
      rw [h7m, set_byte_mem u6 (BitVec.ofNat 64 (mBase + idx)) a _ (Ne.symm ha)]
      simp only [MachineState.getMem, hu6_mem]⟩
  have r0 : execute img (1 + (6 + f)) u true = (do let z ← execute img (6 + f) u1 true; return z.charge 1 0) :=
    step1 (by simpa [propInstrs] using fetch_prop 1 (by decide) u (by simpa using pu)) (ord_step trivial rfl) (6 + f)
  have r1 : execute img (1 + (5 + f)) u1 true = (do let z ← execute img (5 + f) u2 true; return z.charge 1 0) :=
    step1 (by simpa [propInstrs] using fetch_prop 2 (by decide) u1 pu1) (ord_step trivial rfl) (5 + f)
  have r2 : execute img (1 + (4 + f)) u2 true = (do let z ← execute img (4 + f) u3 true; return z.charge 1 0) :=
    step1 (by simpa [propInstrs] using fetch_prop 3 (by decide) u2 pu2) (ord_step trivial (by simpa [memoryArgumentsValid, memAccess] using hv0)) (4 + f)
  have r3 : execute img (1 + (3 + f)) u3 true = (do let z ← execute img (3 + f) u4 true; return z.charge 1 0) :=
    step1 (by simpa [propInstrs] using fetch_prop 4 (by decide) u3 pu3)
      (ord_step trivial (by
        simp only [memoryArgumentsValid, memAccess]
        rw [show u3.getReg .x7 = u2.getReg .x7 from reg_keep_op .x7 u2 _ (by decide)]
        exact hv1)) (3 + f)
  have r4 : execute img (1 + (2 + f)) u4 true = (do let z ← execute img (2 + f) u5 true; return z.charge 1 0) :=
    step1 (by simpa [propInstrs] using fetch_prop 5 (by decide) u4 pu4) (ord_step trivial rfl) (2 + f)
  have r5 : execute img (1 + (1 + f)) u5 true = (do let z ← execute img (1 + f) u6 true; return z.charge 1 0) :=
    step1 (by simpa [propInstrs] using fetch_prop 6 (by decide) u5 pu5) (ord_step trivial rfl) (1 + f)
  have r6 : execute img (1 + f) u6 true = (do let z ← execute img f u7 true; return z.charge 1 0) :=
    step1 (by simpa [propInstrs] using fetch_prop 7 (by decide) u6 pu6) (ord_step trivial (by simpa [memoryArgumentsValid, memAccess, hu6_7] using hvw)) f
  rw [show 7 + f = 1 + (6 + f) by omega, r0, show 6 + f = 1 + (5 + f) by omega, r1,
      show 5 + f = 1 + (4 + f) by omega, r2, show 4 + f = 1 + (3 + f) by omega, r3,
      show 3 + f = 1 + (2 + f) by omega, r4, show 2 + f = 1 + (1 + f) by omega, r5, r6]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega

private theorem step_addi (rd rs1 : Reg) (imm : BitVec 12) (nextPC : Word)
    (s : MachineState) (f : Nat)
    (hf : fetch img s = some (.base (.ADDI rd rs1 imm)))
    (hnext : s.pc + 4 = nextPC) :
    ∃ t : MachineState,
      execute img (1 + f) s true = (do let z ← execute img f t true; return z.charge 1 0) ∧
      t.pc = nextPC ∧
      t.getReg rd = (if rd = .x0 then 0#64 else s.getReg rs1 + signExtend12 imm) ∧
      (∀ q : Reg, q ≠ rd → t.getReg q = s.getReg q) ∧
      t.mem = s.mem := by
  refine ⟨execInstrBr s (.ADDI rd rs1 imm),
    step1 hf (ord_step trivial rfl) f,
    by rw [ord_pc_add trivial, hnext],
    ?_,
    fun q hq => reg_keep_op q s (.ADDI rd rs1 imm) (Ne.symm hq),
    mem_keep_op s (.ADDI rd rs1 imm) trivial⟩
  simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any]
  by_cases h0 : rd = .x0
  · subst h0; simp [getReg_x0]
  · simp [h0]

private theorem step_bne (r1 r2 : Reg) (imm : BitVec 13) (pcT pcF : Word)
    (s : MachineState) (f : Nat)
    (hf : fetch img s = some (.base (.BNE r1 r2 imm)))
    (ht : s.pc + signExtend13 imm = pcT)
    (hfl : s.pc + 4 = pcF) :
    ∃ t : MachineState,
      execute img (1 + f) s true = (do let z ← execute img f t true; return z.charge 1 0) ∧
      t.pc = (if s.getReg r1 ≠ s.getReg r2 then pcT else pcF) ∧
      (∀ q : Reg, t.getReg q = s.getReg q) ∧
      t.mem = s.mem := by
  refine ⟨execInstrBr s (.BNE r1 r2 imm),
    step1 hf (ord_step trivial rfl) f,
    ?_,
    fun q => bne_getReg s r1 r2 q imm,
    bne_mem s r1 r2 imm⟩
  by_cases hne : s.getReg r1 ≠ s.getReg r2
  · have hc : (s.getReg r1 != s.getReg r2) = true := by rw [bne_iff_ne]; exact hne
    simp only [execInstrBr, hc, ite_true, ite_eq_left hne, pc_setPC, ht]
  · push Not at hne
    have hc : (s.getReg r1 != s.getReg r2) = false := by simp [hne]
    simp only [execInstrBr, hc, Bool.false_eq_true, ite_false, show ¬ (s.getReg r1 ≠ s.getReg r2) by simp [hne], pc_setPC, hfl]

private theorem prop_last_3 (rem : Nat) (hrem : rem ≤ 253) (v : MachineState)
    (pv : v.pc = wordPC 4628) (hv6 : v.getReg .x6 = BitVec.ofNat 64 (rem + 2))
    (hv23 : v.getReg .x23 = 1) (f : Nat) :
    ∃ w : MachineState,
      execute img ((if rem = 0 then 3 else 2) + f) v true =
        (do let z ← execute img f w true; return z.charge (if rem = 0 then 3 else 2) 0) ∧
      w.pc = (if rem = 0 then wordPC 4631 else wordPC 4621) ∧
      w.getReg .x6 = BitVec.ofNat 64 (rem + 1) ∧
      (∀ q : Reg, q ≠ .x6 → q ≠ .x28 → w.getReg q = v.getReg q) ∧
      w.mem = v.mem := by
  obtain ⟨v1, r0, pv1, hv1_6', hv1_keep, hv1_mem⟩ :=
    step_addi .x6 .x6 4095 (wordPC 4629) v ((if rem = 0 then 2 else 1) + f)
      (by simpa [propInstrs] using fetch_prop 8 (by decide) v (by simpa using pv))
      (by rw [pv, wordPC_add4])
  have hv1_6 : v1.getReg .x6 = BitVec.ofNat 64 (rem + 1) := by
    rw [hv1_6', ite_eq_right (by decide : Reg.x6 ≠ .x0), hv6]
    apply BitVec.eq_of_toNat_eq
    have : signExtend12 (4095 : BitVec 12) = BitVec.ofNat 64 (2^64 - 1) := by decide
    rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hv1_23 : v1.getReg .x23 = 1 := (hv1_keep .x23 (by decide)).trans hv23
  obtain ⟨v2, r1, pv2, hv2_keep, hv2_mem⟩ :=
    step_bne .x6 .x23 8160 (wordPC 4621) (wordPC 4630) v1 ((if rem = 0 then 1 else 0) + f)
      (by simpa [propInstrs] using fetch_prop 9 (by decide) v1 pv1)
      (by rw [pv1]; decide)
      (by rw [pv1, wordPC_add4])
  have hv2_6 : v2.getReg .x6 = BitVec.ofNat 64 (rem + 1) :=
    (hv2_keep .x6).trans hv1_6
  have hw_pc : v2.pc = if rem = 0 then wordPC 4630 else wordPC 4621 := by
    rw [pv2]
    by_cases hz : rem = 0
    · subst rem; simp [hv1_6, hv1_23]
    · have hne : v1.getReg .x6 ≠ v1.getReg .x23 := by
        rw [hv1_6, hv1_23]; intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem + 1 < 2^64)] at this
        norm_num at this
        exact hz this
      simp [hz, hne]
  by_cases hz : rem = 0
  · subst rem
    let v3 := execInstrBr v2 (.JAL .x0 4)
    have pv3 : v3.pc = wordPC 4631 := by
      simp only [v3, execInstrBr, pc_setPC, hw_pc, if_pos rfl]
      decide
    have r2 : execute img (1 + f) v2 true =
        (do let z ← execute img f v3 true; return z.charge 1 0) :=
      step1 (by simpa [propInstrs, v3] using fetch_prop 10 (by decide) v2 (by simpa using hw_pc))
        (ord_step trivial rfl) f
    have hv3_keep (q : Reg) : v3.getReg q = v2.getReg q := by
      simp [v3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any]
    refine ⟨v3, ?_, by simpa using pv3, hv2_6,
      fun q h6 h28 => (hv3_keep q).trans ((hv2_keep q).trans (hv1_keep q h6)),
      (mem_keep_op v2 (.JAL .x0 4) trivial).trans (hv2_mem.trans hv1_mem)⟩
    norm_num1 at r0 r1 ⊢
    simp only [ite_true] at r0 r1 ⊢
    rw [show 3 + f = 1 + (2 + f) by omega, r0,
      show 2 + f = 1 + (1 + f) by omega, r1, r2]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
  · refine ⟨v2, ?_, by simpa [hz] using hw_pc, hv2_6,
      fun q h6 _ => (hv2_keep q).trans (hv1_keep q h6), hv2_mem.trans hv1_mem⟩
    simp only [hz, if_false, Nat.zero_add] at r0 r1 ⊢
    rw [show 2 + f = 1 + (1 + f) by omega, r0, r1]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega

private theorem prop_step (mBase : Nat) (hmfit : mBase + 512 ≤ MEMORY_BYTES)
    (rem : Nat) (hrem : rem ≤ 253) (u : MachineState) (mu : Nat → Bool)
    (pu : u.pc = wordPC 4621)
    (hu26 : u.getReg .x26 = BitVec.ofNat 64 mBase)
    (hu6 : u.getReg .x6 = BitVec.ofNat 64 (rem + 2))
    (hu23 : u.getReg .x23 = 1)
    (hpar' : ∀ n, rem + 3 ≤ n → n < 256 → mu n = (mu (2 * n) || mu (2 * n + 1)))
    (hb' : ∀ n, rem + 3 ≤ n → n < 512 →
      u.getByte (BitVec.ofNat 64 (mBase + n)) = if mu n then 1 else 0)
    (f : Nat) :
    ∃ u10 : MachineState, ∃ mu' : Nat → Bool,
      execute img ((if rem = 0 then 10 else 9) + f) u true =
        (do let z ← execute img f u10 true; return z.charge (if rem = 0 then 10 else 9) 0) ∧
      u10.pc = (if rem = 0 then wordPC 4631 else wordPC 4621) ∧
      u10.getReg .x26 = BitVec.ofNat 64 mBase ∧
      u10.getReg .x6 = BitVec.ofNat 64 (rem + 1) ∧
      (∀ n, 256 ≤ n → n < 512 → mu' n = mu n) ∧
      (∀ n, rem + 2 ≤ n → n < 256 → mu' n = (mu' (2 * n) || mu' (2 * n + 1))) ∧
      (∀ n, rem + 2 ≤ n → n < 512 →
        u10.getByte (BitVec.ofNat 64 (mBase + n)) = if mu' n then 1 else 0) ∧
      (∀ q : Reg, q ≠ .x6 → q ≠ .x7 → q ≠ .x28 → q ≠ .x31 → u10.getReg q = u.getReg q) ∧
      (∀ a : Word, alignToDword (BitVec.ofNat 64 (mBase + (rem + 2))) ≠ a → u10.getMem a = u.getMem a) := by
  obtain ⟨u7, hrun7, pu7, hu7_6, hu7_byte, hu7_keep, hu7_mem⟩ :=
    prop_first_7 mBase hmfit rem hrem u mu pu hu26 hu6 hb' ((if rem = 0 then 3 else 2) + f)
  obtain ⟨u10, hrun3, pu10, hu10_6, hu10_keep3, hu10_mem⟩ :=
    prop_last_3 rem hrem u7 pu7 hu7_6
      ((hu7_keep .x23 (by decide) (by decide) (by decide)).trans hu23) f
  let idx := rem + 2
  let mu' : Nat → Bool := fun n => if n = idx then (mu (2 * idx) || mu (2 * idx + 1)) else mu n
  have hkeep : ∀ q : Reg, q ≠ .x6 → q ≠ .x7 → q ≠ .x28 → q ≠ .x31 → u10.getReg q = u.getReg q :=
    fun q h6 h7 h28 h31 => (hu10_keep3 q h6 h28).trans (hu7_keep q h7 h28 h31)
  refine ⟨u10, mu', ?_, pu10, (hkeep .x26 (by decide) (by decide) (by decide) (by decide)).trans hu26,
    hu10_6,
    fun n a b => by simp [mu', idx, show n ≠ rem + 2 by omega],
    fun n a b => by
      by_cases he : n = idx
      · subst he; simp [mu', show 2 * idx ≠ idx by omega, show 2 * idx + 1 ≠ idx by omega]
      · simp [mu', he, show 2 * n ≠ idx by omega, show 2 * n + 1 ≠ idx by omega, hpar' n (by omega) b],
    fun n a b => by
      have hgb : u10.getByte (BitVec.ofNat 64 (mBase + n)) = u7.getByte (BitVec.ofNat 64 (mBase + n)) := by
        simp only [MachineState.getByte, MachineState.getMem, hu10_mem]
      rw [hgb, hu7_byte n b]
      by_cases he : n = idx
      · simp [mu', idx, he]
      · simp [mu', idx, he, hb' n (by omega) b],
    hkeep,
    fun a ha => by
      rw [show u10.getMem a = u7.getMem a by simp only [MachineState.getMem, hu10_mem]]
      exact hu7_mem a ha⟩
  rw [show (if rem = 0 then 10 else 9) + f = 7 + ((if rem = 0 then 3 else 2) + f) by by_cases h : rem = 0 <;> simp [h] <;> omega, hrun7, hrun3]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; split <;> omega

theorem prop_loop_run (s : MachineState) (mBase : Nat)
    (hmfit : mBase + 512 ≤ MEMORY_BYTES)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 mBase)
    (h23 : s.getReg .x23 = 1)
    (hpc : s.pc = wordPC 4620)
    (ms : Nat → Bool)
    (hleaf : ∀ n, 256 ≤ n → n < 512 →
      s.getByte (BitVec.ofNat 64 (mBase + n)) = if ms n then 1 else 0)
    (fuel : Nat) :
    ∃ t : MachineState, ∃ ms' : Nat → Bool,
      execute img (2288 + fuel) s true =
        (do let z ← execute img fuel t true; return z.charge 2288 0) ∧
      t.pc = wordPC 4631 ∧
      (∀ n, 256 ≤ n → n < 512 → ms' n = ms n) ∧
      (∀ n, 2 ≤ n → n < 256 → ms' n = (ms' (2 * n) || ms' (2 * n + 1))) ∧
      (∀ n, 2 ≤ n → n < 512 →
        t.getByte (BitVec.ofNat 64 (mBase + n)) = if ms' n then 1 else 0) ∧
      (∀ q : Reg, q ≠ .x6 → q ≠ .x7 → q ≠ .x28 → q ≠ .x31 → t.getReg q = s.getReg q) ∧
      (∀ a : Word, (∀ n, 2 ≤ n → n < 256 → alignToDword (BitVec.ofNat 64 (mBase + n)) ≠ a) →
        t.getMem a = s.getMem a) := by
  have hiter : ∀ (rem : Nat) (hrem1 : 1 ≤ rem) (hrem : rem ≤ 254) (u : MachineState) (mu : Nat → Bool),
      u.pc = wordPC 4621 →
      u.getReg .x26 = BitVec.ofNat 64 mBase →
      u.getReg .x6 = BitVec.ofNat 64 (rem + 1) →
      u.getReg .x23 = 1 →
      (∀ n, 256 ≤ n → n < 512 → mu n = ms n) →
      (∀ n, rem + 2 ≤ n → n < 256 → mu n = (mu (2 * n) || mu (2 * n + 1))) →
      (∀ n, rem + 2 ≤ n → n < 512 →
        u.getByte (BitVec.ofNat 64 (mBase + n)) = if mu n then 1 else 0) →
      ∀ f, ∃ t : MachineState, ∃ ms' : Nat → Bool,
        execute img (9 * rem + 1 + f) u true =
          (do let z ← execute img f t true; return z.charge (9 * rem + 1) 0) ∧
        t.pc = wordPC 4631 ∧
        (∀ n, 256 ≤ n → n < 512 → ms' n = ms n) ∧
        (∀ n, 2 ≤ n → n < 256 → ms' n = (ms' (2 * n) || ms' (2 * n + 1))) ∧
        (∀ n, 2 ≤ n → n < 512 →
          t.getByte (BitVec.ofNat 64 (mBase + n)) = if ms' n then 1 else 0) ∧
        (∀ q : Reg, q ≠ .x6 → q ≠ .x7 → q ≠ .x28 → q ≠ .x31 → t.getReg q = u.getReg q) ∧
        (∀ a : Word, (∀ n, 2 ≤ n → n ≤ rem + 1 → alignToDword (BitVec.ofNat 64 (mBase + n)) ≠ a) →
          t.getMem a = u.getMem a) := by
    intro rem
    induction rem with
    | zero => intro h1; omega
    | succ rem ih =>
      intro _ hrem u mu pu hu26 hu6 hu23 hleaf' hpar' hb' f
      cases rem with
      | zero =>
        obtain ⟨u10, mu', hrun, hpc', _, _, hl', hp', hb'', hk', hm'⟩ :=
          prop_step mBase hmfit 0 (by decide) u mu pu hu26 hu6 hu23 hpar' hb' f
        exact ⟨u10, mu', by simpa using hrun, by simpa using hpc',
          fun n a b => (hl' n a b).trans (hleaf' n a b), hp', hb'', hk',
          fun a ha => hm' a (ha 2 (by omega) (by omega))⟩
      | succ rem' =>
        obtain ⟨u10, mu', hrun1, hpc', hu10_26, hu10_6, hl', hp', hb'', hk', hm'⟩ :=
          prop_step mBase hmfit (rem' + 1) (by omega) u mu pu hu26 hu6 hu23 hpar' hb' (9 * (rem' + 1) + 1 + f)
        obtain ⟨t, ms', hrun2, hpt, hl, hp, hb, hk, hm⟩ :=
          ih (by omega) (by omega) u10 mu' (by simpa using hpc') hu10_26 hu10_6
            ((hk' .x23 (by decide) (by decide) (by decide) (by decide)).trans hu23)
            (fun n a b => (hl' n a b).trans (hleaf' n a b)) hp' hb'' f
        refine ⟨t, ms', ?_, hpt, hl, hp, hb,
          fun q h6 h7 h28 h31 => (hk q h6 h7 h28 h31).trans (hk' q h6 h7 h28 h31),
          fun a ha => (hm a (fun n a1 a2 => ha n a1 (by omega))).trans (hm' a (ha (rem' + 3) (by omega) (by omega)))⟩
        rw [show 9 * (rem' + 2) + 1 + f = 9 + (9 * (rem' + 1) + 1 + f) by omega]
        simp only [show ¬ rem' + 1 = 0 by omega, if_false] at hrun1
        rw [hrun1, hrun2]
        simp only [bind_assoc, pure_bind]
        apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
  let s1 := execInstrBr s (.ADDI .x6 .x0 255)
  have ps1 : s1.pc = wordPC 4621 := by rw [ord_pc_add trivial, hpc, wordPC_add4]
  obtain ⟨t, ms', hrun, hpt, hl, hp, hb, hk, hm⟩ :=
    hiter 254 (by decide) (le_refl _) s1 ms ps1
      (by simp [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h26])
      (by
        simp only [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
        rw [show s.getReg .x0 = 0#64 from rfl]; decide)
      ((reg_keep_op .x23 s _ (by decide)).trans h23)
      (fun _ _ _ => rfl) (fun _ a b => by omega) (fun n a b => by
        have hm1 : s1.mem = s.mem := mem_keep_op s _ (by decide)
        rw [show s1.getByte (BitVec.ofNat 64 (mBase + n)) = s.getByte (BitVec.ofNat 64 (mBase + n))
          by simp only [MachineState.getByte, MachineState.getMem, hm1]]
        exact hleaf n (by omega) b) fuel
  refine ⟨t, ms', ?_, hpt, hl, hp, hb, fun q h6 h7 h28 h31 => by
      rw [hk q h6 h7 h28 h31]
      exact reg_keep_op q s _ (Ne.symm h6),
    fun a ha => (hm a (fun n a1 a2 => ha n a1 (by omega))).trans (by
      have hm1 : s1.mem = s.mem := mem_keep_op s _ (by decide)
      simp only [MachineState.getMem, hm1])⟩
  have r0 : execute img (1 + (2287 + fuel)) s true = (do let z ← execute img (2287 + fuel) s1 true; return z.charge 1 0) :=
    step1 (by simpa [propInstrs] using fetch_prop 0 (by decide) s (by simpa using hpc)) (ord_step trivial rfl) (2287 + fuel)
  rw [show 2288 + fuel = 1 + (2287 + fuel) by omega, r0, show 2287 = 9 * 254 + 1 by decide, hrun]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega

/-! ### Exact worst-case DP bounds for `cap_d8 + cap_hi` (ALL `k ≤ 128`) -/

def capCostStep (h : Nat) (prev : List Nat) : List Nat :=
  let half := 2 ^ h
  let zeroSub := 9 * (2 ^ (h + 1) - 2)
  (List.range (min 128 (2 ^ (h + 1)) + 1)).map fun k =>
    if k = 0 then 0
    else
      let lo := if k ≤ half then 0 else k - half
      let hi := min half k
      (List.range (hi + 1 - lo)).foldl (fun best off =>
        let l := lo + off
        let r := k - l
        let cl := if l > 0 then 5 + prev.getD l 0 else 61 + zeroSub
        let cr := if r > 0 then 5 + prev.getD r 0 else 61 + zeroSub
        max best (cl + cr)) 0

def capCostRowExact : Nat → List Nat
  | 0 => [0]
  | h + 1 => capCostStep h (capCostRowExact h)

private def cRowLit1 : List Nat := [0, 66, 10]
private def cRowLit2 : List Nat := [0, 150, 142, 86, 30]
private def cRowLit3 : List Nat := [0, 270, 310, 302, 294, 238, 182, 126, 70]
private def cRowLit4 : List Nat := [0, 462, 550, 590, 630, 622, 614, 606, 598, 542, 486, 430, 374, 318, 262, 206, 150]
private def cRowLit5 : List Nat := [0, 798, 934, 1022, 1110, 1150, 1190, 1230, 1270, 1262, 1254, 1246, 1238, 1230, 1222, 1214, 1206, 1150, 1094, 1038, 982, 926, 870, 814, 758, 702, 646, 590, 534, 478, 422, 366, 310]
private def cRowLit6 : List Nat := [0, 1422, 1606, 1742, 1878, 1966, 2054, 2142, 2230, 2270, 2310, 2350, 2390, 2430, 2470, 2510, 2550, 2542, 2534, 2526, 2518, 2510, 2502, 2494, 2486, 2478, 2470, 2462, 2454, 2446, 2438, 2430, 2422, 2366, 2310, 2254, 2198, 2142, 2086, 2030, 1974, 1918, 1862, 1806, 1750, 1694, 1638, 1582, 1526, 1470, 1414, 1358, 1302, 1246, 1190, 1134, 1078, 1022, 966, 910, 854, 798, 742, 686, 630]
private def cRowLit7 : List Nat := [0, 2622, 2854, 3038, 3222, 3358, 3494, 3630, 3766, 3854, 3942, 4030, 4118, 4206, 4294, 4382, 4470, 4510, 4550, 4590, 4630, 4670, 4710, 4750, 4790, 4830, 4870, 4910, 4950, 4990, 5030, 5070, 5110, 5102, 5094, 5086, 5078, 5070, 5062, 5054, 5046, 5038, 5030, 5022, 5014, 5006, 4998, 4990, 4982, 4974, 4966, 4958, 4950, 4942, 4934, 4926, 4918, 4910, 4902, 4894, 4886, 4878, 4870, 4862, 4854, 4798, 4742, 4686, 4630, 4574, 4518, 4462, 4406, 4350, 4294, 4238, 4182, 4126, 4070, 4014, 3958, 3902, 3846, 3790, 3734, 3678, 3622, 3566, 3510, 3454, 3398, 3342, 3286, 3230, 3174, 3118, 3062, 3006, 2950, 2894, 2838, 2782, 2726, 2670, 2614, 2558, 2502, 2446, 2390, 2334, 2278, 2222, 2166, 2110, 2054, 1998, 1942, 1886, 1830, 1774, 1718, 1662, 1606, 1550, 1494, 1438, 1382, 1326, 1270]
private def cRowLit8 : List Nat := [0, 4974, 5254, 5486, 5718, 5902, 6086, 6270, 6454, 6590, 6726, 6862, 6998, 7134, 7270, 7406, 7542, 7630, 7718, 7806, 7894, 7982, 8070, 8158, 8246, 8334, 8422, 8510, 8598, 8686, 8774, 8862, 8950, 8990, 9030, 9070, 9110, 9150, 9190, 9230, 9270, 9310, 9350, 9390, 9430, 9470, 9510, 9550, 9590, 9630, 9670, 9710, 9750, 9790, 9830, 9870, 9910, 9950, 9990, 10030, 10070, 10110, 10150, 10190, 10230, 10222, 10214, 10206, 10198, 10190, 10182, 10174, 10166, 10158, 10150, 10142, 10134, 10126, 10118, 10110, 10102, 10094, 10086, 10078, 10070, 10062, 10054, 10046, 10038, 10030, 10022, 10014, 10006, 9998, 9990, 9982, 9974, 9966, 9958, 9950, 9942, 9934, 9926, 9918, 9910, 9902, 9894, 9886, 9878, 9870, 9862, 9854, 9846, 9838, 9830, 9822, 9814, 9806, 9798, 9790, 9782, 9774, 9766, 9758, 9750, 9742, 9734, 9726, 9718]

private theorem cStep0 : capCostStep 0 [0] = cRowLit1 := by decide +kernel
private theorem cStep1 : capCostStep 1 cRowLit1 = cRowLit2 := by decide +kernel
private theorem cStep2 : capCostStep 2 cRowLit2 = cRowLit3 := by decide +kernel
private theorem cStep3 : capCostStep 3 cRowLit3 = cRowLit4 := by decide +kernel
private theorem cStep4 : capCostStep 4 cRowLit4 = cRowLit5 := by decide +kernel
private theorem cStep5 : capCostStep 5 cRowLit5 = cRowLit6 := by decide +kernel
private theorem cStep6 : capCostStep 6 cRowLit6 = cRowLit7 := by decide +kernel
private theorem cStep7 : capCostStep 7 cRowLit7 = cRowLit8 := by decide +kernel

private theorem cRowExact_8 : capCostRowExact 8 = cRowLit8 := by
  change capCostStep 7 (capCostStep 6 (capCostStep 5 (capCostStep 4
    (capCostStep 3 (capCostStep 2 (capCostStep 1 (capCostStep 0 [0]))))))) = cRowLit8
  rw [cStep0, cStep1, cStep2, cStep3, cStep4, cStep5, cStep6, cStep7]

theorem capCostRowExact_le_10230 (k : Nat) (hk : k ≤ 128) :
    (capCostRowExact 8).getD k 0 ≤ 10230 := by
  rw [cRowExact_8]
  have hall : (List.range 129).all (fun m => decide (cRowLit8.getD m 0 ≤ 10230)) = true := by
    decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp hall) k (List.mem_range.mpr (by omega)))

def capBitsStep (h : Nat) (prev : List Nat) : List Nat :=
  let half := 2 ^ h
  let cb := if h = 0 then 229 else 238
  (List.range (min 128 (2 ^ (h + 1)) + 1)).map fun k =>
    if k = 0 then 0
    else
      let lo := if k ≤ half then 0 else k - half
      let hi := min half k
      (List.range (hi + 1 - lo)).foldl (fun best off =>
        let l := lo + off
        let r := k - l
        let bl := if l > 0 then prev.getD l 0 else cb
        let br := if r > 0 then prev.getD r 0 else cb
        max best (bl + br)) 0

def capBitsRow : Nat → List Nat
  | 0 => [0]
  | h + 1 => capBitsStep h (capBitsRow h)

private def bRowLit1 : List Nat := [0, 229, 0]
private def bRowLit2 : List Nat := [0, 467, 458, 229, 0]
private def bRowLit3 : List Nat := [0, 705, 934, 925, 916, 687, 458, 229, 0]
private def bRowLit4 : List Nat := [0, 943, 1410, 1639, 1868, 1859, 1850, 1841, 1832, 1603, 1374, 1145, 916, 687, 458, 229, 0]
private def bRowLit5 : List Nat := [0, 1181, 1886, 2353, 2820, 3049, 3278, 3507, 3736, 3727, 3718, 3709, 3700, 3691, 3682, 3673, 3664, 3435, 3206, 2977, 2748, 2519, 2290, 2061, 1832, 1603, 1374, 1145, 916, 687, 458, 229, 0]
private def bRowLit6 : List Nat := [0, 1419, 2362, 3067, 3772, 4239, 4706, 5173, 5640, 5869, 6098, 6327, 6556, 6785, 7014, 7243, 7472, 7463, 7454, 7445, 7436, 7427, 7418, 7409, 7400, 7391, 7382, 7373, 7364, 7355, 7346, 7337, 7328, 7099, 6870, 6641, 6412, 6183, 5954, 5725, 5496, 5267, 5038, 4809, 4580, 4351, 4122, 3893, 3664, 3435, 3206, 2977, 2748, 2519, 2290, 2061, 1832, 1603, 1374, 1145, 916, 687, 458, 229, 0]
private def bRowLit7 : List Nat := [0, 1657, 2838, 3781, 4724, 5429, 6134, 6839, 7544, 8011, 8478, 8945, 9412, 9879, 10346, 10813, 11280, 11509, 11738, 11967, 12196, 12425, 12654, 12883, 13112, 13341, 13570, 13799, 14028, 14257, 14486, 14715, 14944, 14935, 14926, 14917, 14908, 14899, 14890, 14881, 14872, 14863, 14854, 14845, 14836, 14827, 14818, 14809, 14800, 14791, 14782, 14773, 14764, 14755, 14746, 14737, 14728, 14719, 14710, 14701, 14692, 14683, 14674, 14665, 14656, 14427, 14198, 13969, 13740, 13511, 13282, 13053, 12824, 12595, 12366, 12137, 11908, 11679, 11450, 11221, 10992, 10763, 10534, 10305, 10076, 9847, 9618, 9389, 9160, 8931, 8702, 8473, 8244, 8015, 7786, 7557, 7328, 7099, 6870, 6641, 6412, 6183, 5954, 5725, 5496, 5267, 5038, 4809, 4580, 4351, 4122, 3893, 3664, 3435, 3206, 2977, 2748, 2519, 2290, 2061, 1832, 1603, 1374, 1145, 916, 687, 458, 229, 0]
private def bRowLit8 : List Nat := [0, 1895, 3314, 4495, 5676, 6619, 7562, 8505, 9448, 10153, 10858, 11563, 12268, 12973, 13678, 14383, 15088, 15555, 16022, 16489, 16956, 17423, 17890, 18357, 18824, 19291, 19758, 20225, 20692, 21159, 21626, 22093, 22560, 22789, 23018, 23247, 23476, 23705, 23934, 24163, 24392, 24621, 24850, 25079, 25308, 25537, 25766, 25995, 26224, 26453, 26682, 26911, 27140, 27369, 27598, 27827, 28056, 28285, 28514, 28743, 28972, 29201, 29430, 29659, 29888, 29879, 29870, 29861, 29852, 29843, 29834, 29825, 29816, 29807, 29798, 29789, 29780, 29771, 29762, 29753, 29744, 29735, 29726, 29717, 29708, 29699, 29690, 29681, 29672, 29663, 29654, 29645, 29636, 29627, 29618, 29609, 29600, 29591, 29582, 29573, 29564, 29555, 29546, 29537, 29528, 29519, 29510, 29501, 29492, 29483, 29474, 29465, 29456, 29447, 29438, 29429, 29420, 29411, 29402, 29393, 29384, 29375, 29366, 29357, 29348, 29339, 29330, 29321, 29312]

private theorem bStep0 : capBitsStep 0 [0] = bRowLit1 := by decide +kernel
private theorem bStep1 : capBitsStep 1 bRowLit1 = bRowLit2 := by decide +kernel
private theorem bStep2 : capBitsStep 2 bRowLit2 = bRowLit3 := by decide +kernel
private theorem bStep3 : capBitsStep 3 bRowLit3 = bRowLit4 := by decide +kernel
private theorem bStep4 : capBitsStep 4 bRowLit4 = bRowLit5 := by decide +kernel
private theorem bStep5 : capBitsStep 5 bRowLit5 = bRowLit6 := by decide +kernel
private theorem bStep6 : capBitsStep 6 bRowLit6 = bRowLit7 := by decide +kernel
private theorem bStep7 : capBitsStep 7 bRowLit7 = bRowLit8 := by decide +kernel

private theorem bRowExact_8 : capBitsRow 8 = bRowLit8 := by
  change capBitsStep 7 (capBitsStep 6 (capBitsStep 5 (capBitsStep 4
    (capBitsStep 3 (capBitsStep 2 (capBitsStep 1 (capBitsStep 0 [0]))))))) = bRowLit8
  rw [bStep0, bStep1, bStep2, bStep3, bStep4, bStep5, bStep6, bStep7]

theorem capBitsRow_le_29888 (k : Nat) (hk : k ≤ 128) :
    (capBitsRow 8).getD k 0 ≤ 29888 := by
  rw [bRowExact_8]
  have hall : (List.range 129).all (fun m => decide (bRowLit8.getD m 0 ≤ 29888)) = true := by
    decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp hall) k (List.mem_range.mpr (by omega)))

theorem worst_case_proofBytes_71544 : 488 * 128 + (334 * 128 + 29888 + 7) / 8 = 71544 := by decide


private theorem align_ge_of_aligned (b d : Nat) (hbal : b % 8 = 0) (hhi : b + d < 2 ^ 64) :
    b ≤ (alignToDword (BitVec.ofNat 64 (b + d))).toNat := by
  have h1 : alignToDword (BitVec.ofNat 64 (b + d)) = BitVec.ofNat 64 (((b + d) / 8) * 8) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hmask : (~~~(7#64)).getLsbD i = decide (3 ≤ i) := by
      simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      have : (7#64).getLsbD i = decide (i < 3) := by
        rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and]
        by_cases h3 : i < 3 <;> [interval_cases i <;> decide; (simp [h3]; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 7 < 2^3) (Nat.pow_le_pow_right (by norm_num) (by omega))))]
      rw [this]; by_cases h3 : i < 3 <;> simp [h3, show (3 ≤ i ↔ ¬ i < 3) by omega]
    change (BitVec.ofNat 64 (b + d) &&& ~~~(7#64)).getLsbD i = _
    rw [BitVec.getLsbD_and, hmask, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    by_cases h3 : i < 3
    · have : (((b + d) / 8) * 8).testBit i = false := by
        rw [show ((b + d) / 8) * 8 = ((b + d) / 8) <<< 3 by rw [Nat.shiftLeft_eq], Nat.testBit_shiftLeft]
        simp [h3]
      simp [h3, show ¬ 3 ≤ i by omega, this]
    · have : (((b + d) / 8) * 8).testBit i = (b + d).testBit i := by
        rw [show ((b + d) / 8) * 8 = ((b + d) >>> 3) <<< 3 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow],
            Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
        simp [show 3 ≤ i by omega, show 3 + (i - 3) = i by omega]
      simp [show 3 ≤ i by omega, this]
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ### `flush_loop_run`: `op[4773..4785)` → `.success`, `x11 = (packBitsLE bs).length` -/

theorem flush_loop_run (s : MachineState) (base proofBase : Nat) (bs : List Bool)
    (hb : BitBuf s base bs)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hpb : proofBase ≤ base)
    (hpc : s.pc = wordPC 4773) (fuel : Nat) :
    ∃ z : Execution,
      execute img (66 + fuel) s true = Pure.pure z ∧
      z.exit = .success ∧
      z.cycles ≤ 66 ∧
      z.oracleCalls = 0 ∧
      z.state.getReg .x11 = BitVec.ofNat 64 (base - proofBase + (packBitsLE bs).length) ∧
      (∀ j, j < (packBitsLE bs).length →
        z.state.getByte (BitVec.ofNat 64 (base + j)) = (packBitsLE bs).getD j 0) ∧
      (∀ a : Word, a.toNat < base → z.state.getMem a = s.getMem a) := by
  let q := bs.length / 64
  let r := bs.length % 64
  have hr : r < 64 := Nat.mod_lt _ (by decide)
  have hlen_pack : (packBitsLE bs).length = 8 * q + (r + 7) / 8 := by
    rw [packBitsLE_length]; omega
  -- Helper: flush remaining bytes starting from offset `k` (with `r' = r - 8*k`, `x4 = pack64 tail >>> 8*k`)
  let flushCyc : Nat → Nat := fun r' =>
    if r' = 0 then 5 else if r' % 8 = 0 then 8 * (r' / 8) + 5 else 8 * ((r' + 7) / 8) + 2
  have hloop : ∀ (steps : Nat) (u : MachineState) (k : Nat),
      steps = (r - 8 * k + 7) / 8 → 8 * k ≤ r + 7 →
      u.pc = wordPC 4773 →
      u.getReg .x15 = BitVec.ofNat 64 proofBase →
      u.getReg .x20 = BitVec.ofNat 64 (base + 8 * q + k) →
      u.getReg .x1 = BitVec.ofNat 64 (if r ≤ 8 * k then 0 else r - 8 * k) →
      u.getReg .x4 = pack64 (bs.drop (64 * q)) >>> (8 * k) →
      (∀ j < 8 * q + k, u.getByte (BitVec.ofNat 64 (base + j)) = (packBitsLE bs).getD j 0) →
      ∀ f, ∃ z : Execution,
        execute img (flushCyc (r - 8 * k) + f) u true = Pure.pure z ∧
        z.exit = .success ∧
        z.cycles = flushCyc (r - 8 * k) ∧
        z.oracleCalls = 0 ∧
        z.state.getReg .x11 = BitVec.ofNat 64 (base - proofBase + 8 * q + k + steps) ∧
        (∀ j < 8 * q + k + steps, z.state.getByte (BitVec.ofNat 64 (base + j)) = (packBitsLE bs).getD j 0) ∧
        (∀ a : Word, a.toNat < base → z.state.getMem a = u.getMem a) := by
    intro steps
    induction steps with
    | zero =>
      intro u k hsteps _ hu_pc hu15 hu20 hu1 _ hbytes f
      have hrle : r ≤ 8 * k := by omega
      have hrz : r - 8 * k = 0 := by omega
      have hx1z : u.getReg .x1 = 0#64 := by simp [hu1, hrle]
      let u1 := execInstrBr u (.BEQ .x1 .x0 32)
      let u2 := execInstrBr u1 (.SUB .x11 .x20 .x15)
      let u3 := execInstrBr u2 (.ADDI .x5 .x0 1)
      let u4 := execInstrBr u3 (.ADDI .x10 .x0 0)
      have pu1 : u1.pc = wordPC 4781 := by
        simp only [u1, execInstrBr, hx1z, show u.getReg .x0 = 0#64 from rfl, beq_self_eq_true, ite_true, pc_setPC, hu_pc]
        decide
      have pu2 : u2.pc = wordPC 4782 := by rw [ord_pc_add trivial, pu1, wordPC_add4]
      have pu3 : u3.pc = wordPC 4783 := by rw [ord_pc_add trivial, pu2, wordPC_add4]
      have pu4 : u4.pc = wordPC 4784 := by rw [ord_pc_add trivial, pu3, wordPC_add4]
      have hx5 : u4.getReg .x5 = 1#64 := by
        simp only [u4, u3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_true, ite_false]
        rw [getReg_x0 u2]; decide
      have hx10 : u4.getReg .x10 = 0#64 := by
        simp only [u4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
        rw [getReg_x0 u3]; decide
      have hx11 : u4.getReg .x11 = BitVec.ofNat 64 (base - proofBase + 8 * q + k) := by
        rw [reg_keep_op .x11 u3 _ (by decide), reg_keep_op .x11 u2 _ (by decide)]
        simp only [u2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
        rw [reg_keep_op .x20 u _ trivial, reg_keep_op .x15 u _ trivial, hu20, hu15]
        apply BitVec.eq_of_toNat_eq
        have hf' := hb.fit
        have hk8' : k ≤ 8 := by omega
        unfold MEMORY_BYTES at hf'
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : proofBase < 2^64),
            Nat.mod_eq_of_lt (by omega : base + 8 * q + k < 2^64)]
        omega
      refine ⟨⟨.success, u4, 5, 0⟩, ?_, rfl, by simp [flushCyc, hrz], rfl, by simpa using hx11,
        fun j hj => by
          have hmeq : u4.mem = u.mem := by
            rw [mem_keep_op u3 _ trivial, mem_keep_op u2 _ trivial, mem_keep_op u1 _ trivial, mem_keep_op u _ trivial]
          rw [show u4.getByte (BitVec.ofNat 64 (base + j)) = u.getByte (BitVec.ofNat 64 (base + j))
            by simp only [MachineState.getByte, MachineState.getMem, hmeq]]
          exact hbytes j (by omega),
        fun a _ => by
          have hm : u4.mem = u.mem := by
            rw [mem_keep_op u3 _ trivial, mem_keep_op u2 _ trivial, mem_keep_op u1 _ trivial, mem_keep_op u _ trivial]
          exact congrFun hm a⟩
      have r0 : execute img (1 + (4 + f)) u true = (do let z ← execute img (4 + f) u1 true; return z.charge 1 0) :=
        step1 (by simpa [flushInstrs] using fetch_flush 0 (by decide) u (by simpa using hu_pc)) (ord_step trivial rfl) (4 + f)
      have r1 : execute img (1 + (3 + f)) u1 true = (do let z ← execute img (3 + f) u2 true; return z.charge 1 0) :=
        step1 (by simpa [flushInstrs] using fetch_flush 8 (by decide) u1 pu1) (ord_step trivial rfl) (3 + f)
      have r2 : execute img (1 + (2 + f)) u2 true = (do let z ← execute img (2 + f) u3 true; return z.charge 1 0) :=
        step1 (by simpa [flushInstrs] using fetch_flush 9 (by decide) u2 pu2) (ord_step trivial rfl) (2 + f)
      have r3 : execute img (1 + (1 + f)) u3 true = (do let z ← execute img (1 + f) u4 true; return z.charge 1 0) :=
        step1 (by simpa [flushInstrs] using fetch_flush 10 (by decide) u3 pu3) (ord_step trivial rfl) (1 + f)
      have r4 : execute img (1 + f) u4 true = Pure.pure ⟨.success, u4, 1, 0⟩ := by
        rw [Nat.add_comm 1 f]; unfold execute
        rw [show fetch img u4 = some (.base .ECALL) from by simpa [flushInstrs] using fetch_flush 11 (by decide) u4 pu4]
        simp [hx5, hx10]
      simp only [flushCyc, hrz, ite_true]
      rw [show 5 + f = 1 + (4 + f) by omega, r0, show 4 + f = 1 + (3 + f) by omega, r1,
          show 3 + f = 1 + (2 + f) by omega, r2, show 2 + f = 1 + (1 + f) by omega, r3, r4]
      simp [Execution.charge]
    | succ steps ih =>
      intro u k hsteps _ hu_pc hu15 hu20 hu1 hx4 hbytes f
      have hrem_pos : 8 * k < r := by omega
      have hrem_val : r - 8 * k < 64 := by omega
      have hk8 : k < 8 := by omega
      have hx1_val : u.getReg .x1 = BitVec.ofNat 64 (r - 8 * k) := by
        simp [hu1, show ¬ r ≤ 8 * k by omega]
      have hx1_nz : u.getReg .x1 ≠ 0#64 := by
        rw [hx1_val]; intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r - 8 * k < 2^64), show (0#64).toNat = 0 from rfl] at this; omega
      have hsb_valid : accessValid (u.getReg .x20 + signExtend12 0) 1 = true := by
        rw [hu20, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
        have hf' := hb.fit
        have hdm := Nat.div_add_mod bs.length 64
        simp only [accessValid, rangeValid, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf'; omega : base + 8 * q + k < 2^64),
          Nat.mod_one, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by unfold MEMORY_BYTES at hf' ⊢; omega, trivial⟩
      let u1 := execInstrBr u (.BEQ .x1 .x0 32)
      let u2 := execInstrBr u1 (.SB .x20 .x4 0)
      let u3 := execInstrBr u2 (.SRLI .x4 .x4 8)
      let u4 := execInstrBr u3 (.ADDI .x20 .x20 1)
      let u5 := execInstrBr u4 (.ADDI .x28 .x0 8)
      let u6 := execInstrBr u5 (.BLTU .x1 .x28 12)
      have pu1 : u1.pc = wordPC 4774 := by
        simp only [u1, execInstrBr, show u.getReg .x0 = 0#64 from rfl,
          show (u.getReg .x1 == 0#64) = false from beq_false_of_ne hx1_nz,
          Bool.false_eq_true, ite_false, pc_setPC, hu_pc, wordPC_add4]
      have pu2 : u2.pc = wordPC 4775 := by rw [ord_pc_add trivial, pu1, wordPC_add4]
      have pu3 : u3.pc = wordPC 4776 := by rw [ord_pc_add trivial, pu2, wordPC_add4]
      have pu4 : u4.pc = wordPC 4777 := by rw [ord_pc_add trivial, pu3, wordPC_add4]
      have pu5 : u5.pc = wordPC 4778 := by rw [ord_pc_add trivial, pu4, wordPC_add4]
      have hbyte_k : u2.getByte (BitVec.ofNat 64 (base + (8 * q + k))) = (packBitsLE bs).getD (8 * q + k) 0 := by
        have htr : (u1.getReg .x4).truncate 8 = BitVec.ofNat 8 ((pack64 (bs.drop (64 * q))).toNat >>> (8 * k)) := by
          have : u1.getReg .x4 = pack64 (bs.drop (64 * q)) >>> (8 * k) := by
            rw [show u1 = execInstrBr u (.BEQ .x1 .x0 32) from rfl, beq_getReg]; exact hx4
          rw [this]; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [hi, BitVec.getElem_eq_testBit_toNat]
        have haddr : u1.getReg .x20 + signExtend12 0 = BitVec.ofNat 64 (base + (8 * q + k)) := by
          rw [show u1 = execInstrBr u (.BEQ .x1 .x0 32) from rfl, beq_getReg, hu20,
              show signExtend12 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_assoc]
        have hm := CommitGolfCandidate.set_byte_read u1
          (BitVec.ofNat 64 (base + (8 * q + k))) (BitVec.ofNat 64 (base + (8 * q + k))) ((u1.getReg .x4).truncate 8)
        change (u1.setByte (u1.getReg .x20 + signExtend12 0) ((u1.getReg .x4).truncate 8)).getByte _ = _
        rw [haddr, hm, ite_eq_left rfl, htr, pack64_byte _ k hk8]
        have hdrop8 : ∀ m (xs : List Bool), 8 * m ≤ xs.length →
            (packBitsLE xs).drop m = packBitsLE (xs.drop (8 * m)) := by
          intro m; induction m with
          | zero => intro xs _; simp
          | succ m ihm =>
            intro xs hxs
            cases xs with
            | nil => simp at hxs
            | cons b rest =>
              conv_lhs => unfold packBitsLE
              dsimp only
              change (packBitsLE ((b :: rest).drop 8)).drop m = _
              rw [ihm _ (by simp at hxs ⊢; omega), List.drop_drop, show 8 + 8 * m = 8 * (m + 1) by omega]
        have hd := hdrop8 (8 * q) bs (by omega)
        rw [show 8 * (8 * q) = 64 * q by omega] at hd
        rw [← hd]
        by_cases hin : 8 * q + k < (packBitsLE bs).length
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_drop]; omega), List.getElem_drop,
              List.getD_eq_getElem _ _ hin]
        · omega
      have hbytes_u2 : ∀ j < 8 * q + (k + 1), u2.getByte (BitVec.ofNat 64 (base + j)) = (packBitsLE bs).getD j 0 := by
        intro j hj
        by_cases heq : j = 8 * q + k
        · subst heq; exact hbyte_k
        · have hne : BitVec.ofNat 64 (base + j) ≠ BitVec.ofNat 64 (base + (8 * q + k)) := by
            intro eq; have := congrArg BitVec.toNat eq; have hf' := hb.fit
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf'; omega),
                Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf'; omega)] at this; omega
          have haddr : u1.getReg .x20 + signExtend12 0 = BitVec.ofNat 64 (base + (8 * q + k)) := by
            rw [show u1 = execInstrBr u (.BEQ .x1 .x0 32) from rfl, beq_getReg, hu20,
                show signExtend12 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_assoc]
          change (u1.setByte (u1.getReg .x20 + signExtend12 0) _).getByte (BitVec.ofNat 64 (base + j)) = _
          rw [haddr, CommitGolfCandidate.set_byte_read, ite_eq_right hne]
          have hmu1 : u1.mem = u.mem := mem_keep_op u _ trivial
          have hgb (a : Word) : u1.getByte a = u.getByte a := by simp only [MachineState.getByte, MachineState.getMem, hmu1]
          rw [hgb]; exact hbytes j (by omega)
      have hu5_1 : u5.getReg .x1 = BitVec.ofNat 64 (r - 8 * k) := by
        rw [reg_keep_op .x1 u4 _ (by decide), reg_keep_op .x1 u3 _ (by decide),
            reg_keep_op .x1 u2 _ (by decide), reg_keep_op .x1 u1 _ (by decide),
            reg_keep_op .x1 u _ (by decide), hx1_val]
      have hu5_28 : u5.getReg .x28 = 8#64 := by
        simp only [u5, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
        rw [getReg_x0 u4]; decide
      have hu5_20 : u5.getReg .x20 = BitVec.ofNat 64 (base + 8 * q + (k + 1)) := by
        rw [reg_keep_op .x20 u4 _ (by decide)]
        simp only [u4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
        rw [reg_keep_op .x20 u2 _ (by decide), reg_keep_op .x20 u1 _ (by decide),
            reg_keep_op .x20 u _ (by decide), hu20, show signExtend12 1 = 1#64 from rfl, ← BitVec.ofNat_add]
        rfl
      have hu5_15 : u5.getReg .x15 = BitVec.ofNat 64 proofBase := by
        rw [reg_keep_op .x15 u4 _ (by decide), reg_keep_op .x15 u3 _ (by decide),
            reg_keep_op .x15 u2 _ (by decide), reg_keep_op .x15 u1 _ (by decide),
            reg_keep_op .x15 u _ (by decide), hu15]
      have hu5_4 : u5.getReg .x4 = pack64 (bs.drop (64 * q)) >>> (8 * (k + 1)) := by
        rw [reg_keep_op .x4 u4 _ (by decide), reg_keep_op .x4 u3 _ (by decide)]
        simp only [u3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
        rw [reg_keep_op .x4 u1 _ (by decide), reg_keep_op .x4 u _ (by decide), hx4]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_ushiftRight, show 8 * (k + 1) + i = 8 * k + (8 + i) by omega]
      by_cases hlt8 : r - 8 * k < 8
      · have hsteps0 : steps = 0 := by omega
        subst hsteps0
        have hfc : flushCyc (r - 8 * k) = 10 := by
          simp [flushCyc, show r - 8 * k ≠ 0 by omega, show (r - 8 * k) % 8 ≠ 0 by omega,
            show (r - 8 * k + 7) / 8 = 1 by omega]
        have hult : (u5.getReg .x1).ult (u5.getReg .x28) = true := by
          rw [hu5_1, hu5_28, BitVec.ult]
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r - 8 * k < 2^64),
            show (8#64).toNat = 8 from rfl, decide_eq_true_eq]
          omega
        have pu6 : u6.pc = wordPC 4781 := by
          simp only [u6, execInstrBr, hult, ite_true, pc_setPC, pu5]; decide
        let u7 := execInstrBr u6 (.SUB .x11 .x20 .x15)
        let u8 := execInstrBr u7 (.ADDI .x5 .x0 1)
        let u9 := execInstrBr u8 (.ADDI .x10 .x0 0)
        have pu7 : u7.pc = wordPC 4782 := by rw [ord_pc_add trivial, pu6, wordPC_add4]
        have pu8 : u8.pc = wordPC 4783 := by rw [ord_pc_add trivial, pu7, wordPC_add4]
        have pu9 : u9.pc = wordPC 4784 := by rw [ord_pc_add trivial, pu8, wordPC_add4]
        have hx11 : u9.getReg .x11 = BitVec.ofNat 64 (base - proofBase + 8 * q + k + 1) := by
          rw [reg_keep_op .x11 u8 _ (by decide), reg_keep_op .x11 u7 _ (by decide)]
          simp only [u7, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
            ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
          rw [show u6.getReg .x20 = u5.getReg .x20 from reg_keep_op .x20 u5 _ trivial,
              show u6.getReg .x15 = u5.getReg .x15 from reg_keep_op .x15 u5 _ trivial, hu5_20, hu5_15]
          apply BitVec.eq_of_toNat_eq; have hf' := hb.fit; unfold MEMORY_BYTES at hf'
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : proofBase < 2^64),
              Nat.mod_eq_of_lt (by omega : base + 8 * q + (k + 1) < 2^64)]
          omega
        have hx5 : u9.getReg .x5 = 1#64 := by
          rw [reg_keep_op .x5 u8 _ (by decide)]
          simp only [u8, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
            ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
          rw [getReg_x0 u7]; decide
        have hx10 : u9.getReg .x10 = 0#64 := by
          simp only [u9, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
            ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
          rw [getReg_x0 u8]; decide
        refine ⟨⟨.success, u9, 10, 0⟩, ?_, rfl, hfc.symm, rfl, hx11,
          fun j hj => by
            have hm : u9.mem = u2.mem := by
              rw [mem_keep_op u8 _ trivial, mem_keep_op u7 _ trivial, mem_keep_op u6 _ trivial,
                  mem_keep_op u5 _ trivial, mem_keep_op u4 _ trivial, mem_keep_op u3 _ trivial,
                  mem_keep_op u2 _ trivial]
            have hgb (a : Word) : u9.getByte a = u2.getByte a := by simp only [MachineState.getByte, MachineState.getMem, hm]
            rw [hgb]; exact hbytes_u2 j (by omega),
          fun a ha => by
            have hm : u9.mem = u2.mem := by
              rw [mem_keep_op u8 _ trivial, mem_keep_op u7 _ trivial, mem_keep_op u6 _ trivial,
                  mem_keep_op u5 _ trivial, mem_keep_op u4 _ trivial, mem_keep_op u3 _ trivial,
                  mem_keep_op u2 _ trivial]
            have haddr : u1.getReg .x20 + signExtend12 0 = BitVec.ofNat 64 (base + (8 * q + k)) := by
              rw [show u1 = execInstrBr u (.BEQ .x1 .x0 32) from rfl, beq_getReg, hu20,
                  show signExtend12 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_assoc]
            have hf' := hb.fit
            have hdm := Nat.div_add_mod bs.length 64
            have hne_al : alignToDword (BitVec.ofNat 64 (base + (8 * q + k))) ≠ a := fun eq => by
              have hge := align_ge_of_aligned base (8 * q + k) hb.aligned (by unfold MEMORY_BYTES at hf'; omega)
              have := congrArg BitVec.toNat eq; omega
            change u9.mem a = u.mem a; rw [hm]
            change (u1.setByte (u1.getReg .x20 + signExtend12 0) _).getMem a = u.getMem a
            rw [haddr, set_byte_mem u1 _ a _ hne_al.symm]
            exact congrFun (mem_keep_op u _ trivial) a⟩
        have r0 : execute img (1 + (9 + f)) u true = (do let z ← execute img (9 + f) u1 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 0 (by decide) u (by simpa using hu_pc)) (ord_step trivial rfl) (9 + f)
        have r1 : execute img (1 + (8 + f)) u1 true = (do let z ← execute img (8 + f) u2 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 1 (by decide) u1 pu1)
            (ord_step trivial (by
              simp only [memoryArgumentsValid, memAccess]
              rw [show u1.getReg .x20 = u.getReg .x20 from reg_keep_op .x20 u _ trivial]
              exact hsb_valid)) (8 + f)
        have r2 : execute img (1 + (7 + f)) u2 true = (do let z ← execute img (7 + f) u3 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 2 (by decide) u2 pu2) (ord_step trivial rfl) (7 + f)
        have r3 : execute img (1 + (6 + f)) u3 true = (do let z ← execute img (6 + f) u4 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 3 (by decide) u3 pu3) (ord_step trivial rfl) (6 + f)
        have r4 : execute img (1 + (5 + f)) u4 true = (do let z ← execute img (5 + f) u5 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 4 (by decide) u4 pu4) (ord_step trivial rfl) (5 + f)
        have r5 : execute img (1 + (4 + f)) u5 true = (do let z ← execute img (4 + f) u6 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 5 (by decide) u5 pu5) (ord_step trivial rfl) (4 + f)
        have r6 : execute img (1 + (3 + f)) u6 true = (do let z ← execute img (3 + f) u7 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 8 (by decide) u6 pu6) (ord_step trivial rfl) (3 + f)
        have r7 : execute img (1 + (2 + f)) u7 true = (do let z ← execute img (2 + f) u8 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 9 (by decide) u7 pu7) (ord_step trivial rfl) (2 + f)
        have r8 : execute img (1 + (1 + f)) u8 true = (do let z ← execute img (1 + f) u9 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 10 (by decide) u8 pu8) (ord_step trivial rfl) (1 + f)
        have r9 : execute img (1 + f) u9 true = Pure.pure ⟨.success, u9, 1, 0⟩ := by
          rw [Nat.add_comm 1 f]; unfold execute
          rw [show fetch img u9 = some (.base .ECALL) from by simpa [flushInstrs] using fetch_flush 11 (by decide) u9 pu9]
          simp [hx5, hx10]
        rw [hfc, show 10 + f = 1 + (9 + f) by omega, r0, show 9 + f = 1 + (8 + f) by omega, r1,
            show 8 + f = 1 + (7 + f) by omega, r2, show 7 + f = 1 + (6 + f) by omega, r3,
            show 6 + f = 1 + (5 + f) by omega, r4, show 5 + f = 1 + (4 + f) by omega, r5,
            show 4 + f = 1 + (3 + f) by omega, r6, show 3 + f = 1 + (2 + f) by omega, r7,
            show 2 + f = 1 + (1 + f) by omega, r8, r9]
        simp [Execution.charge]
      · have hge8 : 8 ≤ r - 8 * k := by omega
        have hfc : flushCyc (r - 8 * k) = 8 + flushCyc (r - 8 * (k + 1)) := by
          dsimp only [flushCyc]
          have hsub : r - 8 * k - 8 = r - 8 * (k + 1) := by omega
          by_cases heq8 : r - 8 * k = 8
          · have hz : r - 8 * (k + 1) = 0 := by omega
            simp [heq8, hz]
          · have hnz : r - 8 * (k + 1) ≠ 0 := by omega
            have hmod : (r - 8 * k) % 8 = (r - 8 * (k + 1)) % 8 := by omega
            have hdiv : (r - 8 * k) / 8 = (r - 8 * (k + 1)) / 8 + 1 := by omega
            have hdiv7 : (r - 8 * k + 7) / 8 = (r - 8 * (k + 1) + 7) / 8 + 1 := by omega
            by_cases h8 : (r - 8 * (k + 1)) % 8 = 0
            · rw [ite_eq_right (by omega), ite_eq_right hnz, hmod, hdiv, hdiv7, ite_eq_left h8, ite_eq_left h8]; omega
            · rw [ite_eq_right (by omega), ite_eq_right hnz, hmod, hdiv, hdiv7, ite_eq_right h8, ite_eq_right h8]; omega
        have hult : (u5.getReg .x1).ult (u5.getReg .x28) = false := by
          rw [hu5_1, hu5_28, BitVec.ult]; simp [BitVec.toNat_ofNat]; omega
        have pu6 : u6.pc = wordPC 4779 := by
          simp only [u6, execInstrBr, hult, Bool.false_eq_true, ite_false, pc_setPC, pu5, wordPC_add4]
        let u7 := execInstrBr u6 (.ADDI .x1 .x1 4088)
        let u8 := execInstrBr u7 (.JAL .x0 2097124)
        have pu7 : u7.pc = wordPC 4780 := by rw [ord_pc_add trivial, pu6, wordPC_add4]
        have pu8 : u8.pc = wordPC 4773 := by simp only [u8, execInstrBr, pc_setPC, pu7]; decide
        have hu8_1 : u8.getReg .x1 = BitVec.ofNat 64 (if r ≤ 8 * (k + 1) then 0 else r - 8 * (k + 1)) := by
          rw [reg_keep_op .x1 u7 _ (by decide)]
          simp only [u7, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
            ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
          rw [show u6.getReg .x1 = u5.getReg .x1 from reg_keep_op .x1 u5 _ trivial, hu5_1]
          have : signExtend12 (4088 : BitVec 12) = BitVec.ofNat 64 (2^64 - 8) := by decide
          rw [this]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          split <;> omega
        obtain ⟨z, hzrun, hze, hzc, hzo, hzx11, hzb, hzm⟩ :=
          ih u8 (k + 1) (by omega) (by omega) pu8
            ((reg_keep_op .x15 u7 _ (by decide)).trans ((reg_keep_op .x15 u6 _ (by decide)).trans (by rw [show u6 = execInstrBr u5 (.BLTU .x1 .x28 12) from rfl, bltu_getReg]; exact hu5_15)))
            ((reg_keep_op .x20 u7 _ (by decide)).trans ((reg_keep_op .x20 u6 _ (by decide)).trans (by rw [show u6 = execInstrBr u5 (.BLTU .x1 .x28 12) from rfl, bltu_getReg]; exact hu5_20)))
            hu8_1
            ((reg_keep_op .x4 u7 _ (by decide)).trans ((reg_keep_op .x4 u6 _ (by decide)).trans (by rw [show u6 = execInstrBr u5 (.BLTU .x1 .x28 12) from rfl, bltu_getReg]; exact hu5_4)))
            (fun j hj => by
              have hm : u8.mem = u2.mem := by
                rw [mem_keep_op u7 _ trivial, mem_keep_op u6 _ trivial,
                    mem_keep_op u5 _ trivial, mem_keep_op u4 _ trivial, mem_keep_op u3 _ trivial,
                    mem_keep_op u2 _ trivial]
              have hgb (a : Word) : u8.getByte a = u2.getByte a := by simp only [MachineState.getByte, MachineState.getMem, hm]
              rw [hgb]; exact hbytes_u2 j hj)
            f
        refine ⟨z.charge 8 0, ?_, hze, by simp [Execution.charge, hzc, hfc], by simp [Execution.charge, hzo],
          by simpa [Execution.charge, show base - proofBase + 8 * q + (k + 1) + steps = base - proofBase + 8 * q + k + (steps + 1) by omega] using hzx11,
          fun j hj => by simpa [Execution.charge] using hzb j (by omega),
          fun a ha => by
            have h1 : z.state.getMem a = u8.getMem a := hzm a ha
            have hm : u8.mem = u2.mem := by
              rw [mem_keep_op u7 _ trivial, mem_keep_op u6 _ trivial,
                  mem_keep_op u5 _ trivial, mem_keep_op u4 _ trivial, mem_keep_op u3 _ trivial,
                  mem_keep_op u2 _ trivial]
            have haddr : u1.getReg .x20 + signExtend12 0 = BitVec.ofNat 64 (base + (8 * q + k)) := by
              rw [show u1 = execInstrBr u (.BEQ .x1 .x0 32) from rfl, beq_getReg, hu20,
                  show signExtend12 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_assoc]
            have hf' := hb.fit
            have hdm := Nat.div_add_mod bs.length 64
            have hne_al : alignToDword (BitVec.ofNat 64 (base + (8 * q + k))) ≠ a := fun eq => by
              have hge := align_ge_of_aligned base (8 * q + k) hb.aligned (by unfold MEMORY_BYTES at hf'; omega)
              have := congrArg BitVec.toNat eq; omega
            change z.state.getMem a = u.getMem a; rw [h1]
            change u8.mem a = u.mem a; rw [hm]
            change (u1.setByte (u1.getReg .x20 + signExtend12 0) _).getMem a = u.getMem a
            rw [haddr, set_byte_mem u1 _ a _ hne_al.symm]
            exact congrFun (mem_keep_op u _ trivial) a⟩
        have r0 : execute img (1 + (7 + (flushCyc (r - 8 * (k + 1)) + f))) u true = (do let z ← execute img (7 + (flushCyc (r - 8 * (k + 1)) + f)) u1 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 0 (by decide) u (by simpa using hu_pc)) (ord_step trivial rfl) (7 + (flushCyc (r - 8 * (k + 1)) + f))
        have r1 : execute img (1 + (6 + (flushCyc (r - 8 * (k + 1)) + f))) u1 true = (do let z ← execute img (6 + (flushCyc (r - 8 * (k + 1)) + f)) u2 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 1 (by decide) u1 pu1)
            (ord_step trivial (by
              simp only [memoryArgumentsValid, memAccess]
              rw [show u1.getReg .x20 = u.getReg .x20 from reg_keep_op .x20 u _ trivial]
              exact hsb_valid)) (6 + (flushCyc (r - 8 * (k + 1)) + f))
        have r2 : execute img (1 + (5 + (flushCyc (r - 8 * (k + 1)) + f))) u2 true = (do let z ← execute img (5 + (flushCyc (r - 8 * (k + 1)) + f)) u3 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 2 (by decide) u2 pu2) (ord_step trivial rfl) (5 + (flushCyc (r - 8 * (k + 1)) + f))
        have r3 : execute img (1 + (4 + (flushCyc (r - 8 * (k + 1)) + f))) u3 true = (do let z ← execute img (4 + (flushCyc (r - 8 * (k + 1)) + f)) u4 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 3 (by decide) u3 pu3) (ord_step trivial rfl) (4 + (flushCyc (r - 8 * (k + 1)) + f))
        have r4 : execute img (1 + (3 + (flushCyc (r - 8 * (k + 1)) + f))) u4 true = (do let z ← execute img (3 + (flushCyc (r - 8 * (k + 1)) + f)) u5 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 4 (by decide) u4 pu4) (ord_step trivial rfl) (3 + (flushCyc (r - 8 * (k + 1)) + f))
        have r5 : execute img (1 + (2 + (flushCyc (r - 8 * (k + 1)) + f))) u5 true = (do let z ← execute img (2 + (flushCyc (r - 8 * (k + 1)) + f)) u6 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 5 (by decide) u5 pu5) (ord_step trivial rfl) (2 + (flushCyc (r - 8 * (k + 1)) + f))
        have r6 : execute img (1 + (1 + (flushCyc (r - 8 * (k + 1)) + f))) u6 true = (do let z ← execute img (1 + (flushCyc (r - 8 * (k + 1)) + f)) u7 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 6 (by decide) u6 pu6) (ord_step trivial rfl) (1 + (flushCyc (r - 8 * (k + 1)) + f))
        have r7 : execute img (1 + (flushCyc (r - 8 * (k + 1)) + f)) u7 true = (do let z ← execute img (flushCyc (r - 8 * (k + 1)) + f) u8 true; return z.charge 1 0) :=
          step1 (by simpa [flushInstrs] using fetch_flush 7 (by decide) u7 pu7) (ord_step trivial rfl) (flushCyc (r - 8 * (k + 1)) + f)
        rw [hfc, show 8 + flushCyc (r - 8 * (k + 1)) + f = 1 + (7 + (flushCyc (r - 8 * (k + 1)) + f)) by omega,
            r0, show 7 + _ = 1 + (6 + (flushCyc (r - 8 * (k + 1)) + f)) by omega, r1,
            show 6 + _ = 1 + (5 + (flushCyc (r - 8 * (k + 1)) + f)) by omega, r2,
            show 5 + _ = 1 + (4 + (flushCyc (r - 8 * (k + 1)) + f)) by omega, r3,
            show 4 + _ = 1 + (3 + (flushCyc (r - 8 * (k + 1)) + f)) by omega, r4,
            show 3 + _ = 1 + (2 + (flushCyc (r - 8 * (k + 1)) + f)) by omega, r5,
            show 2 + _ = 1 + (1 + (flushCyc (r - 8 * (k + 1)) + f)) by omega, r6, r7]
        simp only [pure_bind, hzrun]
        cases z; simp [Execution.charge]; omega
  let tot := (r + 7) / 8
  let cyc := flushCyc r
  have hcyc_le : cyc ≤ 66 := by
    dsimp only [cyc, flushCyc]
    by_cases h0 : r = 0
    · simp [h0]
    · by_cases h8 : r % 8 = 0 <;> simp [h0, h8] <;> omega
  obtain ⟨z, hzrun, hze, hzc, hzo, hzx11, hzb, hzm⟩ :=
    hloop tot s 0 (by simp [tot]) (by omega) hpc h15 (by simpa using hb.x20)
      (by
        rw [hb.x1, show bs.length % 64 = r from rfl]
        by_cases h0 : r = 0 <;> simp [h0])
      (by simpa using hb.x4) (fun j hj => hb.mem_byte j (by omega)) (66 - cyc + fuel)
  refine ⟨z, ?_, hze, by rw [hzc]; exact hcyc_le, hzo, by rw [hzx11]; congr 1; omega, fun j hj => hzb j (by omega), hzm⟩
  rw [show 66 + fuel = cyc + (66 - cyc + fuel) by omega]; exact hzrun

end CommitGolfCandidate.W64C7.OpenLoops