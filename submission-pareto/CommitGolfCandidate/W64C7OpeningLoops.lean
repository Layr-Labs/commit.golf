import CommitGolfCandidate.W64C7OpeningRun
import CommitGolfCandidate.WriteMemory

/-! # Stream init, mark propagation, cap emission loops, flush loop, and exact worst-case DP bounds

Covers:
- `init_stream_run`: `op[4098] → op[4400..4410) → op[4100]` (`11` cycles exact)
- `prop_loop_run`: `op[4620..4631)` (`1,782` cycles exact)
- `cap_loop_run`: generic over `cap_d8` (`4631..4702`, `256..512`, `tailW = 37`) and
  `cap_hi` (`4702..4773`, `2..256`, `tailW = 46`)
- `capCostRowExact_le_8182` & `capBitsRow_le_29888` (global max over ALL `k ≤ 128`!)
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
set_option maxHeartbeats 10000000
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

theorem fetch_prop (j : Nat) (hj : j < 13) (s : MachineState) (pc : s.pc = wordPC (4620 + j)) :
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

theorem fetch_capD8 (j : Nat) (hj : j < 70) (s : MachineState) (pc : s.pc = wordPC (4633 + j)) :
    fetch img s = some (.base ((capInstrs 256 512 37).getD j .EBREAK)) := by
  have f := fetch_patch (233 + j) (by omega) s (by rw [show 4400 + (233 + j) = 4633 + j by omega]; exact pc)
  have h : allPatchInstrs.getD (233 + j) .EBREAK = (capInstrs 256 512 37).getD j .EBREAK := by
    have h1 : j < (capInstrs 256 512 37).length := by rw [capD8_len]; exact hj
    rw [List.getD_eq_getElem _ _ (by rw [allPatch_len]; omega), List.getD_eq_getElem _ _ h1]
    simp only [allPatchInstrs, List.append_assoc]
    rw [List.getElem_append_right (by rw [init_len]; omega)]
    simp only [init_len]
    rw [List.getElem_append_right (by rw [bandB_len]; omega)]
    simp only [bandB_len]
    rw [List.getElem_append_right (by rw [prop_len]; omega)]
    simp only [prop_len, show 233 + j - 10 - 210 - 13 = j by omega]
    exact List.getElem_append_left h1
  rwa [h] at f

theorem fetch_capHi (j : Nat) (hj : j < 70) (s : MachineState) (pc : s.pc = wordPC (4703 + j)) :
    fetch img s = some (.base ((capInstrs 2 256 46).getD j .EBREAK)) := by
  have f := fetch_patch (303 + j) (by omega) s (by rw [show 4400 + (303 + j) = 4703 + j by omega]; exact pc)
  have h : allPatchInstrs.getD (303 + j) .EBREAK = (capInstrs 2 256 46).getD j .EBREAK := by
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
    simp only [capD8_len, show 303 + j - 10 - 210 - 13 - 70 = j by omega]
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
    simp only [capHi_len, show 373 + j - 10 - 210 - 13 - 70 - 70 = j by omega]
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

/-! ### `prop_loop_run`: pointer-carrying mark propagation (`1,782` cycles exact) -/

def markBool (b : Byte) : Bool := b != 0

/-- Four instructions computing and storing one propagated parent, parameterized by
its code slot and the two load/store displacements. -/
private theorem prop_any_4 (mBase : Nat) (hmfit : mBase + 512 ≤ MEMORY_BYTES)
    (j0 : Nat) (hj0 : j0 + 4 ≤ 13) (idx : Nat) (hidx2 : 2 ≤ idx) (hidx : idx < 256)
    (off0 off1 offS : BitVec 12) (u : MachineState) (mu : Nat → Bool)
    (pu : u.pc = wordPC (4620 + j0))
    (hop0 : propInstrs.getD j0 .EBREAK = .LBU .x31 .x7 off0)
    (hop1 : propInstrs.getD (j0 + 1) .EBREAK = .LBU .x28 .x7 off1)
    (hop2 : propInstrs.getD (j0 + 2) .EBREAK = .OR .x31 .x31 .x28)
    (hop3 : propInstrs.getD (j0 + 3) .EBREAK = .SB .x30 .x31 offS)
    (ha0 : u.getReg .x7 + signExtend12 off0 = BitVec.ofNat 64 (mBase + 2 * idx))
    (ha1 : u.getReg .x7 + signExtend12 off1 = BitVec.ofNat 64 (mBase + 2 * idx + 1))
    (haS : u.getReg .x30 + signExtend12 offS = BitVec.ofNat 64 (mBase + idx))
    (hl : u.getByte (BitVec.ofNat 64 (mBase + 2 * idx)) = if mu (2 * idx) then 1 else 0)
    (hr : u.getByte (BitVec.ofNat 64 (mBase + 2 * idx + 1)) = if mu (2 * idx + 1) then 1 else 0)
    (f : Nat) :
    ∃ u4 : MachineState,
      execute img (4 + f) u true = (do let z ← execute img f u4 true; return z.charge 4 0) ∧
      u4.pc = wordPC (4620 + j0 + 4) ∧
      (∀ n, n < 512 → u4.getByte (BitVec.ofNat 64 (mBase + n)) =
        if n = idx then (if (mu (2 * idx) || mu (2 * idx + 1)) then 1 else 0)
        else u.getByte (BitVec.ofNat 64 (mBase + n))) ∧
      (∀ q : Reg, q ≠ .x28 → q ≠ .x31 → u4.getReg q = u.getReg q) ∧
      (∀ a : Word, alignToDword (BitVec.ofNat 64 (mBase + idx)) ≠ a → u4.getMem a = u.getMem a) := by
  have hchild : 2 * idx + 1 < 512 := by omega
  have hv0 : accessValid (u.getReg .x7 + signExtend12 off0) 1 = true := by
    rw [ha0]
    have hlt : mBase + 2 * idx < 2^64 := by unfold MEMORY_BYTES at hmfit; omega
    simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_one,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, trivial⟩
  have hv1 : accessValid (u.getReg .x7 + signExtend12 off1) 1 = true := by
    rw [ha1]
    have hlt : mBase + 2 * idx + 1 < 2^64 := by unfold MEMORY_BYTES at hmfit; omega
    simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_one,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, trivial⟩
  have hvw : accessValid (u.getReg .x30 + signExtend12 offS) 1 = true := by
    rw [haS]
    have hlt : mBase + idx < 2^64 := by unfold MEMORY_BYTES at hmfit; omega
    simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_one,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, trivial⟩
  let u1 := execInstrBr u (.LBU .x31 .x7 off0)
  let u2 := execInstrBr u1 (.LBU .x28 .x7 off1)
  let u3 := execInstrBr u2 (.OR .x31 .x31 .x28)
  let u4 := execInstrBr u3 (.SB .x30 .x31 offS)
  have hu1_31 : u1.getReg .x31 = if mu (2 * idx) then 1#64 else 0#64 := by
    simp only [u1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, ha0]
    have hm : u.getByte (BitVec.ofNat 64 (mBase + 2 * idx)) = if mu (2 * idx) then 1 else 0 := hl
    rw [hm]; cases mu (2 * idx) <;> decide
  have hu2_28 : u2.getReg .x28 = if mu (2 * idx + 1) then 1#64 else 0#64 := by
    have ha1' : u1.getReg .x7 + signExtend12 off1 = BitVec.ofNat 64 (mBase + 2 * idx + 1) := by
      rw [reg_keep_op .x7 u _ (by simp)]; exact ha1
    simp only [u2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, ha1']
    have hm : u1.getByte (BitVec.ofNat 64 (mBase + 2 * idx + 1)) = if mu (2 * idx + 1) then 1 else 0 := by
      simp only [u1, MachineState.getByte, MachineState.getMem, mem_setPC, mem_setReg]
      exact hr
    rw [hm]; cases mu (2 * idx + 1) <;> decide
  have hu3_31 : u3.getReg .x31 = if (mu (2 * idx) || mu (2 * idx + 1)) then 1#64 else 0#64 := by
    simp only [u3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, hu2_28]
    have h31 : u2.getReg .x31 = if mu (2 * idx) then 1#64 else 0#64 :=
      (reg_keep_op .x31 u1 _ (by simp)).trans hu1_31
    rw [h31]; cases mu (2 * idx) <;> cases mu (2 * idx + 1) <;> decide
  have haS3 : u3.getReg .x30 + signExtend12 offS = BitVec.ofNat 64 (mBase + idx) := by
    rw [reg_keep_op .x30 u2 _ (by simp), reg_keep_op .x30 u1 _ (by simp), reg_keep_op .x30 u _ (by simp)]
    exact haS
  have hu3_mem : u3.mem = u.mem :=
    (mem_keep_op u2 (.OR .x31 .x31 .x28) trivial).trans <|
    (mem_keep_op u1 (.LBU .x28 .x7 off1) trivial).trans (mem_keep_op u (.LBU .x31 .x7 off0) trivial)
  have hu4_byte (n : Nat) (hn : n < 512) : u4.getByte (BitVec.ofNat 64 (mBase + n)) =
      if n = idx then (if (mu (2 * idx) || mu (2 * idx + 1)) then 1 else 0)
      else u.getByte (BitVec.ofNat 64 (mBase + n)) := by
    have htr : (u3.getReg .x31).truncate 8 = if (mu (2 * idx) || mu (2 * idx + 1)) then (1 : Byte) else 0 := by
      rw [hu3_31]; cases mu (2 * idx) <;> cases mu (2 * idx + 1) <;> decide
    have hgb : u4.getByte (BitVec.ofNat 64 (mBase + n)) =
        (u3.setByte (BitVec.ofNat 64 (mBase + idx)) ((u3.getReg .x31).truncate 8)).getByte (BitVec.ofNat 64 (mBase + n)) := by
      simp only [u4, execInstrBr, haS3, MachineState.getByte, MachineState.getMem, mem_setPC]
    rw [hgb, CommitGolfCandidate.set_byte_read, htr]
    by_cases heq : n = idx
    · subst heq; simp
    · have hne : BitVec.ofNat 64 (mBase + n) ≠ BitVec.ofNat 64 (mBase + idx) := by
        intro eq; have hv := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hmfit; omega),
          Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hmfit; omega)] at hv; omega
      rw [ite_eq_right hne, ite_eq_right heq]
      simp only [MachineState.getByte, MachineState.getMem, hu3_mem]
  have hu4_keep : ∀ q : Reg, q ≠ .x28 → q ≠ .x31 → u4.getReg q = u.getReg q := by
    intro q h28 h31
    have h4q : u4.getReg q = u3.getReg q := by
      change ((u3.setByte (u3.getReg .x30 + signExtend12 offS) ((u3.getReg .x31).truncate 8)).setPC (u3.pc + 4#64)).getReg q = u3.getReg q
      rw [MachineState.getReg_setPC, MachineState.setByte, TwoPermutationPrototype.Opening.getReg_setMem]
    rw [h4q, reg_keep_op q u2 _ (Ne.symm h31), reg_keep_op q u1 _ (Ne.symm h28), reg_keep_op q u _ (Ne.symm h31)]
  have pu1 : u1.pc = wordPC (4620 + j0 + 1) := by rw [ord_pc_add trivial, pu, wordPC_add4]
  have pu2 : u2.pc = wordPC (4620 + j0 + 2) := by rw [ord_pc_add trivial, pu1, wordPC_add4]
  have pu3 : u3.pc = wordPC (4620 + j0 + 3) := by rw [ord_pc_add trivial, pu2, wordPC_add4]
  have pu4 : u4.pc = wordPC (4620 + j0 + 4) := by rw [ord_pc_add trivial, pu3, wordPC_add4]
  have hmem4 : ∀ a : Word, alignToDword (BitVec.ofNat 64 (mBase + idx)) ≠ a → u4.getMem a = u.getMem a := by
    intro a ha
    have hm : u4.getMem a = (u3.setByte (BitVec.ofNat 64 (mBase + idx)) ((u3.getReg .x31).truncate 8)).getMem a := by
      simp only [u4, execInstrBr, haS3, MachineState.getMem, mem_setPC]
    rw [hm, set_byte_mem u3 (BitVec.ofNat 64 (mBase + idx)) a _ (Ne.symm ha)]
    simp only [MachineState.getMem, hu3_mem]
  refine ⟨u4, ?_, pu4, hu4_byte, hu4_keep, hmem4⟩
  have r0 : execute img (1 + (3 + f)) u true = (do let z ← execute img (3 + f) u1 true; return z.charge 1 0) :=
    step1 (by have ff := fetch_prop j0 (by omega) u (by simpa using pu); rw [hop0] at ff; exact ff)
      (ord_step trivial (by simpa [memoryArgumentsValid, memAccess] using hv0)) (3 + f)
  have r1 : execute img (1 + (2 + f)) u1 true = (do let z ← execute img (2 + f) u2 true; return z.charge 1 0) :=
    step1 (by have ff := fetch_prop (j0 + 1) (by omega) u1 (by simpa [Nat.add_assoc] using pu1); rw [hop1] at ff; exact ff)
      (ord_step trivial (by simp only [memoryArgumentsValid, memAccess]; rw [reg_keep_op .x7 u _ (by simp)]; exact hv1)) (2 + f)
  have r2 : execute img (1 + (1 + f)) u2 true = (do let z ← execute img (1 + f) u3 true; return z.charge 1 0) :=
    step1 (by have ff := fetch_prop (j0 + 2) (by omega) u2 (by simpa [Nat.add_assoc] using pu2); rw [hop2] at ff; exact ff) (ord_step trivial rfl) (1 + f)
  have r3 : execute img (1 + f) u3 true = (do let z ← execute img f u4 true; return z.charge 1 0) :=
    step1 (by have ff := fetch_prop (j0 + 3) (by omega) u3 (by simpa [Nat.add_assoc] using pu3); rw [hop3] at ff; exact ff)
      (ord_step trivial (by simp only [memoryArgumentsValid, memAccess]; rw [haS3, ← haS]; exact hvw)) f
  rw [show 4 + f = 1 + (3 + f) by omega, r0, show 3 + f = 1 + (2 + f) by omega, r1,
    show 2 + f = 1 + (1 + f) by omega, r2, r3]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega

private theorem step_addi (rd rs1 : Reg) (imm : BitVec 12) (nextPC : Word)
    (s : MachineState) (f : Nat) (hf : fetch img s = some (.base (.ADDI rd rs1 imm)))
    (hnext : s.pc + 4 = nextPC) :
    ∃ t : MachineState, execute img (1 + f) s true = (do let z ← execute img f t true; return z.charge 1 0) ∧
      t.pc = nextPC ∧ t.getReg rd = (if rd = .x0 then 0#64 else s.getReg rs1 + signExtend12 imm) ∧
      (∀ q : Reg, q ≠ rd → t.getReg q = s.getReg q) ∧ t.mem = s.mem := by
  refine ⟨execInstrBr s (.ADDI rd rs1 imm), step1 hf (ord_step trivial rfl) f,
    by rw [ord_pc_add trivial, hnext], ?_, fun q hq => reg_keep_op q s (.ADDI rd rs1 imm) (Ne.symm hq), mem_keep_op s (.ADDI rd rs1 imm) trivial⟩
  simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any]
  by_cases h0 : rd = .x0
  · subst h0; simp [getReg_x0]
  · simp [h0]

private theorem step_bne (r1 r2 : Reg) (imm : BitVec 13) (pcT pcF : Word)
    (s : MachineState) (f : Nat) (hf : fetch img s = some (.base (.BNE r1 r2 imm)))
    (ht : s.pc + signExtend13 imm = pcT) (hfl : s.pc + 4 = pcF) :
    ∃ t : MachineState, execute img (1 + f) s true = (do let z ← execute img f t true; return z.charge 1 0) ∧
      t.pc = (if s.getReg r1 ≠ s.getReg r2 then pcT else pcF) ∧ (∀ q : Reg, t.getReg q = s.getReg q) ∧ t.mem = s.mem := by
  refine ⟨execInstrBr s (.BNE r1 r2 imm), step1 hf (ord_step trivial rfl) f, ?_, fun q => bne_getReg s r1 r2 q imm, bne_mem s r1 r2 imm⟩
  by_cases hne : s.getReg r1 ≠ s.getReg r2
  · have hc : (s.getReg r1 != s.getReg r2) = true := by rw [bne_iff_ne]; exact hne
    simp only [execInstrBr, hc, ite_true, ite_eq_left hne, pc_setPC, ht]
  · push Not at hne
    have hc : (s.getReg r1 != s.getReg r2) = false := by simp [hne]
    simp only [execInstrBr, hc, Bool.false_eq_true, ite_false, show ¬ (s.getReg r1 ≠ s.getReg r2) by simp [hne], pc_setPC, hfl]

/-- Eleven-cycle pair step: two parents, then shared cursor updates and one edge. -/
private theorem prop_pair (mBase : Nat) (hmfit : mBase + 512 ≤ MEMORY_BYTES)
    (rem : Nat) (hrem1 : 1 ≤ rem) (hrem : rem ≤ 253) (u : MachineState) (mu : Nat → Bool)
    (pu : u.pc = wordPC 4622) (hu26 : u.getReg .x26 = BitVec.ofNat 64 mBase)
    (hu7 : u.getReg .x7 = BitVec.ofNat 64 (mBase + 2 * (rem + 2) - 2))
    (hu30 : u.getReg .x30 = BitVec.ofNat 64 (mBase + (rem + 2)))
    (hpar' : ∀ n, rem + 3 ≤ n → n < 256 → mu n = (mu (2 * n) || mu (2 * n + 1)))
    (hb' : ∀ n, rem + 3 ≤ n → n < 512 → u.getByte (BitVec.ofNat 64 (mBase + n)) = if mu n then 1 else 0)
    (f : Nat) :
    ∃ u7 : MachineState, ∃ mu' : Nat → Bool,
      execute img (11 + f) u true = (do let z ← execute img f u7 true; return z.charge 11 0) ∧
      u7.pc = (if rem = 1 then wordPC 4633 else wordPC 4622) ∧
      u7.getReg .x26 = BitVec.ofNat 64 mBase ∧
      u7.getReg .x7 = BitVec.ofNat 64 (mBase + 2 * rem - 2) ∧
      u7.getReg .x30 = BitVec.ofNat 64 (mBase + rem) ∧
      (∀ n, 256 ≤ n → n < 512 → mu' n = mu n) ∧
      (∀ n, rem + 1 ≤ n → n < 256 → mu' n = (mu' (2 * n) || mu' (2 * n + 1))) ∧
      (∀ n, rem + 1 ≤ n → n < 512 → u7.getByte (BitVec.ofNat 64 (mBase + n)) = if mu' n then 1 else 0) ∧
      (∀ q : Reg, q ≠ .x7 → q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → u7.getReg q = u.getReg q) ∧
      (∀ a : Word,
        alignToDword (BitVec.ofNat 64 (mBase + (rem + 2))) ≠ a →
        alignToDword (BitVec.ofNat 64 (mBase + (rem + 1))) ≠ a → u7.getMem a = u.getMem a) := by
  have hiA2 : 2 ≤ rem + 2 := by omega
  have hiA : rem + 2 < 256 := by omega
  have hiB2 : 2 ≤ rem + 1 := by omega
  have hiB : rem + 1 < 256 := by omega
  have ha0 : u.getReg .x7 + signExtend12 (2 : BitVec 12) = BitVec.ofNat 64 (mBase + 2 * (rem + 2)) := by
    rw [hu7, show signExtend12 (2 : BitVec 12) = 2#64 from rfl, ← BitVec.ofNat_add]
    congr 1 <;> omega
  have ha1 : u.getReg .x7 + signExtend12 (3 : BitVec 12) = BitVec.ofNat 64 (mBase + 2 * (rem + 2) + 1) := by
    rw [hu7, show signExtend12 (3 : BitVec 12) = 3#64 from rfl, ← BitVec.ofNat_add]
    congr 1 <;> omega
  have haS : u.getReg .x30 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (mBase + (rem + 2)) := by
    rw [hu30, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
  have hl0 : u.getByte (BitVec.ofNat 64 (mBase + 2 * (rem + 2))) =
      if mu (2 * (rem + 2)) then 1 else 0 := hb' (2 * (rem + 2)) (by omega) (by omega)
  have hr0 : u.getByte (BitVec.ofNat 64 (mBase + 2 * (rem + 2) + 1)) =
      if mu (2 * (rem + 2) + 1) then 1 else 0 := hb' (2 * (rem + 2) + 1) (by omega) (by omega)
  obtain ⟨u4, hr4, pu4, hb4, hk4, hm4⟩ := prop_any_4 mBase hmfit 2 (by decide) (rem + 2) hiA2 hiA
    2 3 0 u mu pu (by decide) (by decide) (by decide) (by decide) ha0 ha1 haS hl0 hr0 (7 + f)
  have ha0' : u4.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (mBase + 2 * (rem + 1)) := by
    rw [hk4 .x7 (by decide) (by decide), hu7, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    congr 1 <;> omega
  have ha1' : u4.getReg .x7 + signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 (mBase + 2 * (rem + 1) + 1) := by
    rw [hk4 .x7 (by decide) (by decide), hu7, show signExtend12 (1 : BitVec 12) = 1#64 from rfl, ← BitVec.ofNat_add]
    congr 1 <;> omega
  have haS' : u4.getReg .x30 + signExtend12 4095 = BitVec.ofNat 64 (mBase + (rem + 1)) := by
    rw [hk4 .x30 (by decide) (by decide), hu30]
    have hse : signExtend12 (4095 : BitVec 12) = BitVec.ofNat 64 (2^64 - 1) := by decide
    rw [hse]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at hmfit; omega
  have hl'' : u4.getByte (BitVec.ofNat 64 (mBase + 2 * (rem + 1))) =
      if mu (2 * (rem + 1)) then 1 else 0 := by
    have hne : 2 * (rem + 1) ≠ rem + 2 := by omega
    calc
      _ = u.getByte (BitVec.ofNat 64 (mBase + 2 * (rem + 1))) := by
        simpa only [if_neg hne] using hb4 (2 * (rem + 1)) (by omega)
      _ = _ := hb' _ (by omega) (by omega)
  have hr'' : u4.getByte (BitVec.ofNat 64 (mBase + 2 * (rem + 1) + 1)) =
      if mu (2 * (rem + 1) + 1) then 1 else 0 := by
    have hne : 2 * (rem + 1) + 1 ≠ rem + 2 := by omega
    calc
      _ = u4.getByte (BitVec.ofNat 64 (mBase + (2 * (rem + 1) + 1))) := by congr 2 <;> omega
      _ = u.getByte (BitVec.ofNat 64 (mBase + (2 * (rem + 1) + 1))) := by
        simpa only [if_neg hne] using hb4 (2 * (rem + 1) + 1) (by omega)
      _ = _ := hb' _ (by omega) (by omega)
  obtain ⟨u5, hr5, pu5, hb5, hk5, hm5⟩ := prop_any_4 mBase hmfit 6 (by decide) (rem + 1) hiB2 hiB
    0 1 4095 u4 mu pu4 (by decide) (by decide) (by decide) (by decide) ha0' ha1' haS' hl'' hr'' (3 + f)
  have hu5_7 := (hk5 .x7 (by decide) (by decide)).trans ((hk4 .x7 (by decide) (by decide)).trans hu7)
  have hu5_30 := (hk5 .x30 (by decide) (by decide)).trans ((hk4 .x30 (by decide) (by decide)).trans hu30)
  have hu5_26 := (hk5 .x26 (by decide) (by decide)).trans ((hk4 .x26 (by decide) (by decide)).trans hu26)
  obtain ⟨u6, hr6, pu6, h6_7, hk6, hm6⟩ := step_addi .x7 .x7 4092 (wordPC 4631) u5 (2 + f)
    (by simpa [propInstrs] using fetch_prop 10 (by decide) u5 pu5) (by rw [pu5, wordPC_add4])
  have hu6_7 : u6.getReg .x7 = BitVec.ofNat 64 (mBase + 2 * rem - 2) := by
    rw [h6_7, ite_eq_right (by decide : Reg.x7 ≠ .x0), hu5_7]
    apply BitVec.eq_of_toNat_eq
    have hse : signExtend12 (4092 : BitVec 12) = BitVec.ofNat 64 (2^64 - 4) := by decide
    rw [hse, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at hmfit; omega
  have hu6_30 := (hk6 .x30 (by decide)).trans hu5_30
  have hu6_26 := (hk6 .x26 (by decide)).trans hu5_26
  obtain ⟨u7, hr7, pu7, hu7_30', hk7, hm7⟩ := step_addi .x30 .x30 4094 (wordPC 4632) u6 (1 + f)
    (by simpa [propInstrs] using fetch_prop 11 (by decide) u6 pu6) (by rw [pu6, wordPC_add4])
  have hu7_30 : u7.getReg .x30 = BitVec.ofNat 64 (mBase + rem) := by
    rw [hu7_30', ite_eq_right (by decide : Reg.x30 ≠ .x0), hu6_30]
    apply BitVec.eq_of_toNat_eq
    have hse : signExtend12 (4094 : BitVec 12) = BitVec.ofNat 64 (2^64 - 2) := by decide
    rw [hse, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at hmfit; omega
  obtain ⟨u8, hr8, pu8, hk8, hm8⟩ := step_bne .x7 .x26 8152 (wordPC 4622) (wordPC 4633) u7 f
    (by simpa [propInstrs] using fetch_prop 12 (by decide) u7 pu7) (by rw [pu7]; decide) (by rw [pu7, wordPC_add4])
  have hu8_26 := (hk8 .x26).trans ((hk7 .x26 (by decide)).trans hu6_26)
  have hu8_7 := (hk8 .x7).trans ((hk7 .x7 (by decide)).trans hu6_7)
  have hu8_30 := (hk8 .x30).trans hu7_30
  have hpc8 : u8.pc = if rem = 1 then wordPC 4633 else wordPC 4622 := by
    rw [pu8]
    by_cases hz : rem = 1
    · subst rem
      have heq : u7.getReg .x7 = u7.getReg .x26 := by
        rw [hk7 .x7 (by decide), hk7 .x26 (by decide), hu6_7, hu6_26]
        congr 1
      simp [heq]
    · have hne : u7.getReg .x7 ≠ u7.getReg .x26 := by
        rw [hk7 .x7 (by decide), hk7 .x26 (by decide), hu6_7, hu6_26]
        intro he; have hv := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hmfit; omega),
          Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hmfit; omega)] at hv
        omega
      simp [hz, hne]
  let idxA := rem + 2
  let idxB := rem + 1
  let muA : Nat → Bool := fun n => if n = idxA then (mu (2 * idxA) || mu (2 * idxA + 1)) else mu n
  let muB : Nat → Bool := fun n => if n = idxB then (muA (2 * idxB) || muA (2 * idxB + 1)) else muA n
  have hk_all : ∀ q : Reg, q ≠ .x7 → q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → u8.getReg q = u.getReg q := by
    intro q h7 h28 h30 h31
    exact (hk8 q).trans ((hk7 q h30).trans ((hk6 q h7).trans ((hk5 q h28 h31).trans (hk4 q h28 h31))))
  have hm86 : u8.mem = u5.mem := hm8.trans (hm7.trans hm6)
  have hrun : execute img (11 + f) u true =
      (do let z ← execute img f u8 true; return z.charge 11 0) := by
    rw [show 11 + f = 4 + (7 + f) by omega, hr4, show 7 + f = 4 + (3 + f) by omega, hr5,
      show 3 + f = 1 + (2 + f) by omega, hr6, show 2 + f = 1 + (1 + f) by omega, hr7, hr8]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
  refine ⟨u8, muB, hrun, hpc8, hu8_26, hu8_7, hu8_30,
    fun n a b => by simp [muB, muA, idxA, idxB, show n ≠ rem + 2 by omega, show n ≠ rem + 1 by omega],
    ?_, ?_, hk_all, ?_⟩
  · intro n hn hni
    by_cases hA : n = idxA
    · subst n
      have h2a : 2 * idxA ≠ idxA := by dsimp [idxA]; omega
      have h2b : 2 * idxA ≠ idxB := by dsimp [idxA, idxB]; omega
      have h2a1 : 2 * idxA + 1 ≠ idxA := by dsimp [idxA]; omega
      have h2b1 : 2 * idxA + 1 ≠ idxB := by dsimp [idxA, idxB]; omega
      have hAB : idxA ≠ rem + 1 := by dsimp [idxA]; omega
      have h2rem : 2 * idxA ≠ rem := by dsimp [idxA]; omega
      simp [muB, muA, idxB, h2a, h2b, h2a1, h2b1, hAB, h2rem]
    · by_cases hB : n = idxB
      · subst n
        have h2a : 2 * idxB ≠ idxA := by dsimp [idxA, idxB]; omega
        have h2b : 2 * idxB ≠ idxB := by dsimp [idxB]; omega
        have h2a1 : 2 * idxB + 1 ≠ idxA := by dsimp [idxA, idxB]; omega
        have h2b1 : 2 * idxB + 1 ≠ idxB := by dsimp [idxB]; omega
        simp [muB, muA, h2a, h2b, h2a1, h2b1]
      · have hn' : rem + 3 ≤ n := by dsimp [idxA, idxB] at hA hB; omega
        have h2a : 2 * n ≠ idxA := by dsimp [idxA]; omega
        have h2b : 2 * n ≠ idxB := by dsimp [idxB]; omega
        have h2a1 : 2 * n + 1 ≠ idxA := by dsimp [idxA]; omega
        have h2b1 : 2 * n + 1 ≠ idxB := by dsimp [idxB]; omega
        simp [muB, muA, hA, hB, h2a, h2b, h2a1, h2b1, hpar' n hn' hni]
  · intro n hn hni
    have hbyte : u8.getByte (BitVec.ofNat 64 (mBase + n)) = u5.getByte (BitVec.ofNat 64 (mBase + n)) := by
      simp only [MachineState.getByte, MachineState.getMem, hm86]
    rw [hbyte, hb5 n hni]
    dsimp only [muB, muA, idxA, idxB]
    by_cases hB : n = rem + 1
    · subst n
      have h2a : 2 * (rem + 1) ≠ rem + 2 := by omega
      have h2b : 2 * (rem + 1) + 1 ≠ rem + 2 := by omega
      simp [h2a, h2b]
    · rw [hb4 n hni]
      by_cases hA : n = rem + 2
      · subst n; simp [show rem + 2 ≠ rem + 1 by omega]
      · simp [hA, hB, hb' n (by omega) hni]
  · intro a haA haB
    have h8 : u8.getMem a = u5.getMem a := congrFun hm86 a
    rw [h8, hm5 a haB, hm4 a haA]

 theorem prop_loop_run (s : MachineState) (mBase : Nat)
    (hmfit : mBase + 512 ≤ MEMORY_BYTES)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 mBase) (h23 : s.getReg .x23 = 1)
    (hpc : s.pc = wordPC 4620) (ms : Nat → Bool)
    (hleaf : ∀ n, 256 ≤ n → n < 512 → s.getByte (BitVec.ofNat 64 (mBase + n)) = if ms n then 1 else 0)
    (fuel : Nat) :
    ∃ t : MachineState, ∃ ms' : Nat → Bool,
      execute img (1399 + fuel) s true = (do let z ← execute img fuel t true; return z.charge 1399 0) ∧
      t.pc = wordPC 4633 ∧
      (∀ n, 256 ≤ n → n < 512 → ms' n = ms n) ∧
      (∀ n, 2 ≤ n → n < 256 → ms' n = (ms' (2 * n) || ms' (2 * n + 1))) ∧
      (∀ n, 2 ≤ n → n < 512 → t.getByte (BitVec.ofNat 64 (mBase + n)) = if ms' n then 1 else 0) ∧
      (∀ q : Reg, q ≠ .x6 → q ≠ .x7 → q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → t.getReg q = s.getReg q) ∧
      (∀ a : Word, (∀ n, 2 ≤ n → n < 256 → alignToDword (BitVec.ofNat 64 (mBase + n)) ≠ a) → t.getMem a = s.getMem a) := by
  have hiter : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 127) (u : MachineState) (mu : Nat → Bool),
      u.pc = wordPC 4622 → u.getReg .x26 = BitVec.ofNat 64 mBase →
      u.getReg .x7 = BitVec.ofNat 64 (mBase + 4 * k) →
      u.getReg .x30 = BitVec.ofNat 64 (mBase + (2 * k + 1)) →
      (∀ n, 256 ≤ n → n < 512 → mu n = ms n) →
      (∀ n, 2 * k + 2 ≤ n → n < 256 → mu n = (mu (2 * n) || mu (2 * n + 1))) →
      (∀ n, 2 * k + 2 ≤ n → n < 512 → u.getByte (BitVec.ofNat 64 (mBase + n)) = if mu n then 1 else 0) →
      ∀ f, ∃ t : MachineState, ∃ ms' : Nat → Bool,
        execute img (11 * k + f) u true = (do let z ← execute img f t true; return z.charge (11 * k) 0) ∧
        t.pc = wordPC 4633 ∧
        (∀ n, 256 ≤ n → n < 512 → ms' n = ms n) ∧
        (∀ n, 2 ≤ n → n < 256 → ms' n = (ms' (2 * n) || ms' (2 * n + 1))) ∧
        (∀ n, 2 ≤ n → n < 512 → t.getByte (BitVec.ofNat 64 (mBase + n)) = if ms' n then 1 else 0) ∧
        (∀ q : Reg, q ≠ .x6 → q ≠ .x7 → q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → t.getReg q = u.getReg q) ∧
        (∀ a : Word, (∀ n, 2 ≤ n → n ≤ 2 * k + 1 → alignToDword (BitVec.ofNat 64 (mBase + n)) ≠ a) → t.getMem a = u.getMem a) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk u mu pu hu26 hu7 hu30 hleaf' hpar' hb' f
      cases k with
      | zero =>
        have ha7 : u.getReg .x7 = BitVec.ofNat 64 (mBase + 2 * (1 + 2) - 2) := by
          rw [hu7]; congr 1
        have ha30 : u.getReg .x30 = BitVec.ofNat 64 (mBase + (1 + 2)) := by simpa using hu30
        obtain ⟨u8, mu', hrun, hpc', _, _, _, hl', hp', hb'', hk', hm'⟩ :=
          prop_pair mBase hmfit 1 (by decide) (by decide) u mu pu hu26 ha7 ha30 hpar' hb' f
        exact ⟨u8, mu', by simpa using hrun, by simpa using hpc',
          fun n a b => (hl' n a b).trans (hleaf' n a b), hp', hb'',
          fun q h6 h7 h28 h30 h31 => hk' q h7 h28 h30 h31,
          fun a ha => hm' a (ha 3 (by omega) (by omega)) (ha 2 (by omega) (by omega))⟩
      | succ k' =>
        have hr1 : 1 ≤ 2 * (k' + 1) + 1 := by omega
        have hrem_le : 2 * (k' + 1) + 1 ≤ 253 := by omega
        have ha7 : u.getReg .x7 = BitVec.ofNat 64 (mBase + 2 * ((2 * (k' + 1) + 1) + 2) - 2) := by
          rw [hu7]; congr 1 <;> omega
        have ha30 : u.getReg .x30 = BitVec.ofNat 64 (mBase + ((2 * (k' + 1) + 1) + 2)) := by
          rw [hu30]; congr 1 <;> omega
        obtain ⟨u8, mu', hr1', hpc', hu8_26, hu8_7, hu8_30, hl', hp', hb'', hk', hm'⟩ :=
          prop_pair mBase hmfit (2 * (k' + 1) + 1) hr1 hrem_le u mu pu hu26 ha7 ha30 hpar' hb' (11 * (k' + 1) + f)
        have hrem_ne : 2 * (k' + 1) + 1 ≠ 1 := by omega
        obtain ⟨t, ms', hr2', hpt, hl, hp, hb, hk, hm⟩ :=
          ih (by omega) (by omega) u8 mu' (by simpa [hrem_ne] using hpc') hu8_26
            (by rw [hu8_7]; congr 1 <;> omega) (by exact hu8_30)
            (fun n a b => (hl' n a b).trans (hleaf' n a b)) hp' hb'' f
        refine ⟨t, ms', ?_, hpt, hl, hp, hb,
          fun q h6 h7 h28 h30 h31 => (hk q h6 h7 h28 h30 h31).trans (hk' q h7 h28 h30 h31),
          fun a ha => (hm a (fun n a1 a2 => ha n a1 (by omega))).trans (hm' a (ha (2 * (k' + 1) + 3) (by omega) (by omega)) (ha (2 * (k' + 1) + 2) (by omega) (by omega)))⟩
        rw [show 11 * (k' + 2) + f = 11 + (11 * (k' + 1) + f) by omega, hr1', hr2']
        simp only [bind_assoc, pure_bind]
        apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
  let s1 := execInstrBr s (.ADDI .x7 .x26 508)
  let s2 := execInstrBr s1 (.ADDI .x30 .x26 255)
  have ps1 : s1.pc = wordPC 4621 := by rw [ord_pc_add trivial, hpc, wordPC_add4]
  have ps2 : s2.pc = wordPC 4622 := by rw [ord_pc_add trivial, ps1, wordPC_add4]
  have hs2_26 : s2.getReg .x26 = s.getReg .x26 := by
    simp only [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_true, ite_false]
  have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 (mBase + 508) := by
    simp only [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_true, ite_false, h26]
    rw [show signExtend12 (508 : BitVec 12) = 508#64 from rfl, ← BitVec.ofNat_add]
  have hs2_30 : s2.getReg .x30 = BitVec.ofNat 64 (mBase + 255) := by
    simp only [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_true, ite_false, h26]
    rw [show signExtend12 (255 : BitVec 12) = 255#64 from rfl, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s.mem := by simp only [s2, s1, execInstrBr, mem_setPC, mem_setReg]
  obtain ⟨t, ms', hrun, hpt, hl, hp, hb, hk, hm⟩ :=
    hiter 127 (by decide) (le_refl _) s2 ms ps2 (hs2_26.trans h26)
      (by simpa using hs2_7) (by simpa using hs2_30)
      (fun _ _ _ => rfl) (fun _ a b => by omega) (fun n a b => by
        rw [show s2.getByte (BitVec.ofNat 64 (mBase + n)) = s.getByte (BitVec.ofNat 64 (mBase + n))
          by simp only [MachineState.getByte, MachineState.getMem, hs2_mem]]
        exact hleaf n (by omega) b) fuel
  refine ⟨t, ms', ?_, hpt, hl, hp, hb, fun q h6 h7 h28 h30 h31 => by
      rw [hk q h6 h7 h28 h30 h31]
      simp only [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_true, ite_false]
      simp [h6, h7, h28, h30, h31],
    fun a ha => (hm a (fun n a1 a2 => ha n a1 (by omega))).trans (by simp only [MachineState.getMem, hs2_mem])⟩
  have r0 : execute img (1 + (1 + (11 * 127 + fuel))) s true =
      (do let z ← execute img (1 + (11 * 127 + fuel)) s1 true; return z.charge 1 0) :=
    step1 (by simpa [propInstrs] using fetch_prop 0 (by decide) s (by simpa using hpc)) (ord_step trivial rfl) _
  have r1 : execute img (1 + (11 * 127 + fuel)) s1 true =
      (do let z ← execute img (11 * 127 + fuel) s2 true; return z.charge 1 0) :=
    step1 (by simpa [propInstrs] using fetch_prop 1 (by decide) s1 ps1) (ord_step trivial rfl) _
  rw [show 1399 + fuel = 1 + (1 + (11 * 127 + fuel)) by omega, r0, r1, hrun]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega

/-! ### Exact worst-case DP bounds for `cap_d8 + cap_hi` (ALL `k ≤ 128`) -/

def capCostStep (h : Nat) (prev : List Nat) : List Nat :=
  let half := 2 ^ h
  let zeroSub := 8 * (2 ^ (h + 1) - 2)
  (List.range (min 128 (2 ^ (h + 1)) + 1)).map fun k =>
    if k = 0 then 0
    else
      let lo := if k ≤ half then 0 else k - half
      let hi := min half k
      (List.range (hi + 1 - lo)).foldl (fun best off =>
        let l := lo + off
        let r := k - l
        let cl := if l > 0 then 5 + prev.getD l 0 else 46 + zeroSub
        let cr := if r > 0 then 5 + prev.getD r 0 else 46 + zeroSub
        max best (cl + cr)) 0

def capCostRowExact : Nat → List Nat
  | 0 => [0]
  | h + 1 => capCostStep h (capCostRowExact h)

private def cRowLit1 : List Nat := [0, 51, 10]
private def cRowLit2 : List Nat := [0, 118, 112, 71, 30]
private def cRowLit3 : List Nat := [0, 217, 246, 240, 234, 193, 152, 111, 70]
private def cRowLit4 : List Nat := [0, 380, 444, 473, 502, 496, 490, 484, 478, 437, 396, 355, 314, 273, 232, 191, 150]
private def cRowLit5 : List Nat := [0, 671, 770, 834, 898, 927, 956, 985, 1014, 1008, 1002, 996, 990, 984, 978, 972, 966, 925, 884, 843, 802, 761, 720, 679, 638, 597, 556, 515, 474, 433, 392, 351, 310]
private def cRowLit6 : List Nat := [0, 1218, 1352, 1451, 1550, 1614, 1678, 1742, 1806, 1835, 1864, 1893, 1922, 1951, 1980, 2009, 2038, 2032, 2026, 2020, 2014, 2008, 2002, 1996, 1990, 1984, 1978, 1972, 1966, 1960, 1954, 1948, 1942, 1901, 1860, 1819, 1778, 1737, 1696, 1655, 1614, 1573, 1532, 1491, 1450, 1409, 1368, 1327, 1286, 1245, 1204, 1163, 1122, 1081, 1040, 999, 958, 917, 876, 835, 794, 753, 712, 671, 630]
private def cRowLit7 : List Nat := [0, 2277, 2446, 2580, 2714, 2813, 2912, 3011, 3110, 3174, 3238, 3302, 3366, 3430, 3494, 3558, 3622, 3651, 3680, 3709, 3738, 3767, 3796, 3825, 3854, 3883, 3912, 3941, 3970, 3999, 4028, 4057, 4086, 4080, 4074, 4068, 4062, 4056, 4050, 4044, 4038, 4032, 4026, 4020, 4014, 4008, 4002, 3996, 3990, 3984, 3978, 3972, 3966, 3960, 3954, 3948, 3942, 3936, 3930, 3924, 3918, 3912, 3906, 3900, 3894, 3853, 3812, 3771, 3730, 3689, 3648, 3607, 3566, 3525, 3484, 3443, 3402, 3361, 3320, 3279, 3238, 3197, 3156, 3115, 3074, 3033, 2992, 2951, 2910, 2869, 2828, 2787, 2746, 2705, 2664, 2623, 2582, 2541, 2500, 2459, 2418, 2377, 2336, 2295, 2254, 2213, 2172, 2131, 2090, 2049, 2008, 1967, 1926, 1885, 1844, 1803, 1762, 1721, 1680, 1639, 1598, 1557, 1516, 1475, 1434, 1393, 1352, 1311, 1270]
private def cRowLit8 : List Nat := [0, 4360, 4564, 4733, 4902, 5036, 5170, 5304, 5438, 5537, 5636, 5735, 5834, 5933, 6032, 6131, 6230, 6294, 6358, 6422, 6486, 6550, 6614, 6678, 6742, 6806, 6870, 6934, 6998, 7062, 7126, 7190, 7254, 7283, 7312, 7341, 7370, 7399, 7428, 7457, 7486, 7515, 7544, 7573, 7602, 7631, 7660, 7689, 7718, 7747, 7776, 7805, 7834, 7863, 7892, 7921, 7950, 7979, 8008, 8037, 8066, 8095, 8124, 8153, 8182, 8176, 8170, 8164, 8158, 8152, 8146, 8140, 8134, 8128, 8122, 8116, 8110, 8104, 8098, 8092, 8086, 8080, 8074, 8068, 8062, 8056, 8050, 8044, 8038, 8032, 8026, 8020, 8014, 8008, 8002, 7996, 7990, 7984, 7978, 7972, 7966, 7960, 7954, 7948, 7942, 7936, 7930, 7924, 7918, 7912, 7906, 7900, 7894, 7888, 7882, 7876, 7870, 7864, 7858, 7852, 7846, 7840, 7834, 7828, 7822, 7816, 7810, 7804, 7798]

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

theorem capCostRowExact_le_8182 (k : Nat) (hk : k ≤ 128) :
    (capCostRowExact 8).getD k 0 ≤ 8182 := by
  rw [cRowExact_8]
  have hall : (List.range 129).all (fun m => decide (cRowLit8.getD m 0 ≤ 8182)) = true := by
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