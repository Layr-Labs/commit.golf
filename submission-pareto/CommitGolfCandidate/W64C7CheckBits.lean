import CommitGolfCandidate.W64C7CheckCode
import CommitGolfCandidate.W64C7Format

/-! # Bitstream reader & record unpacker for `W64-C7+d14+d8` `check`

Proves exact RV64 execution semantics (0 oracle calls) for:
- `reject_run` (`ch[1294..1297)`)
- `skip_l2_run` (`ch[1297..1306)`)
- `readBitsWord_eq_natOfBits` (`read_bits` agrees bit-for-bit with `unpackBytesLE`)
- `read_bits_ok_run` & `read_bits_fail_run` (`ch[1224..1294)`)
-/
namespace CommitGolfCandidate.W64C7.CheckBits
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.CheckCode

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute

abbrev STATE_BUF : Nat := 0x56000
abbrev REC_BUF : Nat := 0x50000
abbrev PROOF_BASE : Nat := 13824430176
abbrev MEM_CAP : Nat := 2 ^ 36

/-! ### Bit-list conversion helpers -/

def natOfBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

theorem natOfBits_lt (bs : List Bool) : natOfBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [natOfBits, List.length_cons, Nat.pow_succ]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem natOfBits_testBit (bs : List Bool) (i : Nat) :
    (natOfBits bs).testBit i = bs.getD i false := by
  induction bs generalizing i with
  | nil => simp [natOfBits]
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [natOfBits, Nat.testBit_zero]
    | succ i =>
      simp only [natOfBits, List.getD_cons_succ, Nat.testBit_succ]
      rw [show ((if b then 1 else 0) + 2 * natOfBits bs) / 2 = natOfBits bs by
        cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega]
      exact ih i

theorem natOfBits_eq_of_testBit {bs : List Bool} {x : Nat} (hx : x < 2 ^ bs.length)
    (hbit : ∀ i < bs.length, x.testBit i = bs.getD i false) :
    x = natOfBits bs := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [natOfBits_testBit]
  by_cases hi : i < bs.length
  · exact hbit i hi
  · have h1 : x.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : bs.getD i false = false := List.getD_eq_default _ _ (by omega)
    rw [h1, h2]

theorem natOfBits_bitsOfNat (w x : Nat) : natOfBits (bitsOfNat w x) = x % 2 ^ w := by
  symm; apply natOfBits_eq_of_testBit
  · rw [bitsOfNat_length]; exact Nat.mod_lt _ (by positivity)
  · intro i hi; rw [bitsOfNat_length] at hi
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    unfold bitsOfNat
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

theorem unpackBytesLE_getD (bytes : List Byte) (pos : Nat) :
    (unpackBytesLE bytes).getD pos false = (bytes.getD (pos / 8) 0).toNat.testBit (pos % 8) := by
  induction bytes generalizing pos with
  | nil => simp [unpackBytesLE]
  | cons b rest ih =>
    rw [unpackBytesLE, List.flatMap_cons]
    by_cases h8 : pos < 8
    · rw [List.getD_eq_getElem _ _ (by simp [bitsOfNat_length]; omega),
          List.getElem_append_left (by simp [bitsOfNat_length]; omega)]
      simp only [bitsOfNat, List.getElem_map, List.getElem_range]
      rw [Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [bitsOfNat_length]; omega),
          bitsOfNat_length, ← List.getD_eq_getElem?_getD]
      have hdiv : pos / 8 = (pos - 8) / 8 + 1 := by omega
      have hmod : pos % 8 = (pos - 8) % 8 := by omega
      rw [hdiv, hmod, List.getD_cons_succ]; exact ih (pos - 8)

theorem take_drop_unpack_testBit (bytes : List Byte) (bitPos w i : Nat) (hi : i < w) :
    (((unpackBytesLE bytes).drop bitPos).take w).getD i false =
      (bytes.getD ((bitPos + i) / 8) 0).toNat.testBit ((bitPos + i) % 8) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD]
  exact unpackBytesLE_getD bytes (bitPos + i)

theorem take_drop_unpack_eq_bitsOfNat (bytes : List Byte) (bitPos w : Nat)
    (hfit : bitPos + w ≤ 8 * bytes.length) :
    natOfBits (((unpackBytesLE bytes).drop bitPos).take w) =
      natOfBits (bitsOfNat w (natOfBits (((unpackBytesLE bytes).drop bitPos).take w))) := by
  have hlen : (((unpackBytesLE bytes).drop bitPos).take w).length = w := by
    rw [List.length_take, List.length_drop, unpackBytesLE_length]; omega
  rw [natOfBits_bitsOfNat, Nat.mod_eq_of_lt (by
    have h := natOfBits_lt (((unpackBytesLE bytes).drop bitPos).take w); rw [hlen] at h; exact h)]

/-! ### Exact `execute` & state helpers on `cimg` -/

def seqCyc (ops : List Instr) : Nat :=
  ops.foldl (fun a o => a + instructionCycles (.base o)) 0

theorem seqCyc_drop_step (ops : List Instr) (k : Nat) (hk : k < ops.length) :
    seqCyc (ops.drop k) = instructionCycles (.base (ops.getD k .EBREAK)) + seqCyc (ops.drop (k + 1)) := by
  have hdrop : ops.drop k = ops.getD k .EBREAK :: ops.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hk]
    exact congrArg (· :: _) (List.getD_eq_getElem ops .EBREAK hk).symm
  rw [seqCyc, hdrop, List.foldl_cons, Nat.zero_add]
  have hfold : ∀ (ls : List Instr) (a : Nat), ls.foldl (fun x o => x + instructionCycles (.base o)) a =
      a + ls.foldl (fun x o => x + instructionCycles (.base o)) 0 := by
    intro ls; induction ls with
    | nil => intro a; simp
    | cons o ls ih => intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ih, ih (instructionCycles (.base o))]; omega
  exact hfold (ops.drop (k + 1)) _

theorem charge_eq (z : Execution) (a b c d : Nat) :
    (z.charge a b).charge c d = z.charge (c + a) (d + b) := by
  cases z; exact congrArg₂ (Execution.mk _ _) (by dsimp only [Execution.charge]; omega) (by dsimp only [Execution.charge]; omega)

theorem exec_step_one (s t : MachineState) (op : Instr) (fuel : Nat)
    (hf : fetch cimg s = some (.base op))
    (hs : ordinaryStep s (.base op) = some t) :
    execute cimg (1 + fuel) s false =
      (do let z ← execute cimg fuel t false; pure (z.charge (instructionCycles (.base op)) 0)) := by
  rw [Nat.add_comm 1 fuel]
  exact execute_ordinary_step cimg (.base op) s t fuel false hf hs

theorem exec_run_seq (s : MachineState) (ops : List Instr) (base fuel : Nat)
    (hf : ∀ j, j < ops.length → ∀ u, u.pc = wordPC (base + j) →
      fetch cimg u = some (.base (ops.getD j .EBREAK)))
    (hstep : ∀ j, j < ops.length →
      ordinaryStep ((ops.take j).foldl execInstrBr s) (.base (ops.getD j .EBREAK)) =
        some ((ops.take (j + 1)).foldl execInstrBr s))
    (hpc : ∀ j, j < ops.length → ((ops.take j).foldl execInstrBr s).pc = wordPC (base + j)) :
    execute cimg (ops.length + fuel) s false =
      (do let z ← execute cimg fuel (ops.foldl execInstrBr s) false; pure (z.charge (seqCyc ops) 0)) := by
  have aux : ∀ k (hk : k ≤ ops.length),
      execute cimg ((ops.length - k) + fuel) ((ops.take k).foldl execInstrBr s) false =
        (do let z ← execute cimg fuel (ops.foldl execInstrBr s) false; pure (z.charge (seqCyc (ops.drop k)) 0)) := by
    intro k hk
    induction hr : ops.length - k generalizing k with
    | zero =>
      have heq : k = ops.length := by omega
      subst heq; rw [List.take_length, List.drop_length, Nat.zero_add]
      have hid : (fun z : Execution => (Pure.pure (z.charge (seqCyc []) 0) : OracleComp World Execution)) = Pure.pure := by
        funext z; cases z; simp [Execution.charge, seqCyc]
      rw [hid, bind_pure]
    | succ r ih =>
      have hlt : k < ops.length := by omega
      have hr' : ops.length - (k + 1) = r := by omega
      rw [show r + 1 + fuel = 1 + (r + fuel) by omega,
          exec_step_one _ _ _ _ (hf k hlt _ (hpc k hlt)) (hstep k hlt),
          ih (k + 1) (by omega) hr', seqCyc_drop_step ops k hlt]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro z; apply congrArg Pure.pure
      cases z; exact congrArg₂ (Execution.mk _ _) (by dsimp only [Execution.charge]; omega) (by dsimp only [Execution.charge]; omega)
  simpa using aux 0 (Nat.zero_le _)

theorem pc_setReg (t : MachineState) (r : Reg) (v : Word) : (t.setReg r v).pc = t.pc := by
  unfold MachineState.setReg; split <;> rfl
theorem pc_setMem (t : MachineState) (a v : Word) : (t.setMem a v).pc = t.pc := rfl
theorem pc_setPC (t : MachineState) (w : Word) : (t.setPC w).pc = w := rfl
theorem getReg_setMem (t : MachineState) (a v : Word) (r : Reg) : (t.setMem a v).getReg r = t.getReg r := rfl
theorem getReg_setPC (t : MachineState) (w : Word) (r : Reg) : (t.setPC w).getReg r = t.getReg r := rfl
theorem getReg_setReg_ne (t : MachineState) (q r : Reg) (v : Word) (h : r ≠ q) :
    (t.setReg q v).getReg r = t.getReg r := by
  rw [TwoPermutationPrototype.Opening.getReg_setReg, ite_eq_right (fun hx => h hx.1.symm)]
theorem getReg_setReg_eq (t : MachineState) (q : Reg) (v : Word) (h : q ≠ .x0) :
    (t.setReg q v).getReg q = v := by
  rw [TwoPermutationPrototype.Opening.getReg_setReg, ite_eq_left ⟨rfl, h⟩]
theorem getReg_x0 (t : MachineState) : t.getReg .x0 = 0 := rfl
theorem getMem_setMem' (t : MachineState) (a v b : Word) :
    (t.setMem a v).getMem b = if b = a then v else t.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]
theorem getMem_setReg' (t : MachineState) (r : Reg) (v b : Word) :
    (t.setReg r v).getMem b = t.getMem b := by unfold MachineState.setReg; split <;> rfl
theorem mem_setReg (t : MachineState) (r : Reg) (v : Word) : (t.setReg r v).mem = t.mem := by
  unfold MachineState.setReg; split <;> rfl
theorem mem_setPC (t : MachineState) (w : Word) : (t.setPC w).mem = t.mem := rfl

theorem wordPC_step (n : Nat) (hn : n < 2 ^ 30) :
    wordPC n + 4 = wordPC (n + 1) := by
  unfold wordPC; apply BitVec.eq_of_toNat_eq; simp; omega

theorem wordPC_add_off (n off : Nat) (hn : n < 2 ^ 30) (ho : off < 4096) :
    wordPC n + BitVec.ofNat 64 (4 * off) = wordPC (n + off) := by
  unfold wordPC; apply BitVec.eq_of_toNat_eq; simp; omega

theorem accessValid_of_bounds (a : Word) (sz : Nat) (hsz : 0 < sz)
    (hal : a.toNat % sz = 0) (hfit : a.toNat + sz ≤ MEM_CAP) :
    accessValid a sz = true := by
  unfold accessValid rangeValid MEMORY_BYTES
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, hal⟩

theorem ord_addi (t : MachineState) (rd rs1 : Reg) (imm : BitVec 12) :
    ordinaryStep t (.base (.ADDI rd rs1 imm)) = some (execInstrBr t (.ADDI rd rs1 imm)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_bgeu (t : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13) :
    ordinaryStep t (.base (.BGEU rs1 rs2 imm)) = some (execInstrBr t (.BGEU rs1 rs2 imm)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_bltu (t : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13) :
    ordinaryStep t (.base (.BLTU rs1 rs2 imm)) = some (execInstrBr t (.BLTU rs1 rs2 imm)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_beq (t : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13) :
    ordinaryStep t (.base (.BEQ rs1 rs2 imm)) = some (execInstrBr t (.BEQ rs1 rs2 imm)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_bne (t : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13) :
    ordinaryStep t (.base (.BNE rs1 rs2 imm)) = some (execInstrBr t (.BNE rs1 rs2 imm)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_slli (t : MachineState) (rd rs1 : Reg) (sh : BitVec 6) :
    ordinaryStep t (.base (.SLLI rd rs1 sh)) = some (execInstrBr t (.SLLI rd rs1 sh)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_srli (t : MachineState) (rd rs1 : Reg) (sh : BitVec 6) :
    ordinaryStep t (.base (.SRLI rd rs1 sh)) = some (execInstrBr t (.SRLI rd rs1 sh)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_sll (t : MachineState) (rd rs1 rs2 : Reg) :
    ordinaryStep t (.base (.SLL rd rs1 rs2)) = some (execInstrBr t (.SLL rd rs1 rs2)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_srl (t : MachineState) (rd rs1 rs2 : Reg) :
    ordinaryStep t (.base (.SRL rd rs1 rs2)) = some (execInstrBr t (.SRL rd rs1 rs2)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_or (t : MachineState) (rd rs1 rs2 : Reg) :
    ordinaryStep t (.base (.OR rd rs1 rs2)) = some (execInstrBr t (.OR rd rs1 rs2)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_andi (t : MachineState) (rd rs1 : Reg) (imm : BitVec 12) :
    ordinaryStep t (.base (.ANDI rd rs1 imm)) = some (execInstrBr t (.ANDI rd rs1 imm)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_xori (t : MachineState) (rd rs1 : Reg) (imm : BitVec 12) :
    ordinaryStep t (.base (.XORI rd rs1 imm)) = some (execInstrBr t (.XORI rd rs1 imm)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_add (t : MachineState) (rd rs1 rs2 : Reg) :
    ordinaryStep t (.base (.ADD rd rs1 rs2)) = some (execInstrBr t (.ADD rd rs1 rs2)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_sub (t : MachineState) (rd rs1 rs2 : Reg) :
    ordinaryStep t (.base (.SUB rd rs1 rs2)) = some (execInstrBr t (.SUB rd rs1 rs2)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_lui (t : MachineState) (rd : Reg) (imm : BitVec 20) :
    ordinaryStep t (.base (.LUI rd imm)) = some (execInstrBr t (.LUI rd imm)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_jal (t : MachineState) (rd : Reg) (imm : BitVec 21) :
    ordinaryStep t (.base (.JAL rd imm)) = some (execInstrBr t (.JAL rd imm)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]
theorem ord_jalr (t : MachineState) (rd rs1 : Reg) (imm : BitVec 12) :
    ordinaryStep t (.base (.JALR rd rs1 imm)) = some (execInstrBr t (.JALR rd rs1 imm)) := by
  simp [ordinaryStep, memoryArgumentsValid, memAccess]

theorem ord_lbu (t : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (hfit : (t.getReg rs1 + signExtend12 imm).toNat < MEM_CAP) :
    ordinaryStep t (.base (.LBU rd rs1 imm)) = some (execInstrBr t (.LBU rd rs1 imm)) := by
  have ha := accessValid_of_bounds (t.getReg rs1 + signExtend12 imm) 1 (by decide) (by omega) (by omega)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, ha]

theorem ord_ld (t : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (hal : (t.getReg rs1 + signExtend12 imm).toNat % 8 = 0)
    (hfit : (t.getReg rs1 + signExtend12 imm).toNat + 8 ≤ MEM_CAP) :
    ordinaryStep t (.base (.LD rd rs1 imm)) = some (execInstrBr t (.LD rd rs1 imm)) := by
  have ha := accessValid_of_bounds (t.getReg rs1 + signExtend12 imm) 8 (by decide) hal hfit
  simp [ordinaryStep, memoryArgumentsValid, memAccess, ha]

theorem ord_sd (t : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12)
    (hal : (t.getReg rs1 + signExtend12 imm).toNat % 8 = 0)
    (hfit : (t.getReg rs1 + signExtend12 imm).toNat + 8 ≤ MEM_CAP) :
    ordinaryStep t (.base (.SD rs1 rs2 imm)) = some (execInstrBr t (.SD rs1 rs2 imm)) := by
  have ha := accessValid_of_bounds (t.getReg rs1 + signExtend12 imm) 8 (by decide) hal hfit
  simp [ordinaryStep, memoryArgumentsValid, memAccess, ha]

/-! ### `reject_run` (`ch[1294..1297)`) -/

theorem reject_run (s : MachineState) (pc : s.pc = wordPC 1294) (fuel : Nat) :
    execute cimg (3 + fuel) s false =
      Pure.pure ⟨.failure, ((s.setReg .x5 1).setReg .x10 1).setPC (wordPC 1296), 3, 0⟩ := by
  let s1 := (s.setReg .x5 1).setPC (wordPC 1295)
  let s2 := ((s.setReg .x5 1).setReg .x10 1).setPC (wordPC 1296)
  have hf0 : fetch cimg s = some (.base (.ADDI .x5 .x0 1)) := fetch_rejectInstrs 0 (by decide) s pc
  have hf1 : fetch cimg s1 = some (.base (.ADDI .x10 .x0 1)) := fetch_rejectInstrs 1 (by decide) s1 rfl
  have hf2 : fetch cimg s2 = some (.base .ECALL) := fetch_rejectInstrs 2 (by decide) s2 rfl
  have hs0 : ordinaryStep s (.base (.ADDI .x5 .x0 1)) = some s1 := by
    rw [ord_addi]; simp [execInstrBr, signExtend12, pc, s1, wordPC]; rfl
  have hs1 : ordinaryStep s1 (.base (.ADDI .x10 .x0 1)) = some s2 := by
    rw [ord_addi]; simp [execInstrBr, signExtend12, s1, s2, wordPC]; rfl
  rw [show 3 + fuel = 1 + (1 + (1 + fuel)) by omega,
      exec_step_one s s1 _ _ hf0 hs0, exec_step_one s1 s2 _ _ hf1 hs1]
  simp only [bind_assoc, pure_bind, charge_eq]
  rw [show 1 + fuel = fuel + 1 by omega]
  have ht0 : s2.getReg .x5 = 1 := rfl
  have ha0 : s2.getReg .x10 = 1 := rfl
  simp only [execute, hf2, ht0, ha0, Execution.charge]; rfl

/-! ### `skip_l2_run` (`ch[1297..1306)`) -/

def skipL2Post (s : MachineState) : MachineState :=
  let u0 := execInstrBr s (.LUI .x30 (BitVec.ofNat 20 86))
  let u1 := execInstrBr u0 (.SD .x30 .x15 (BitVec.ofNat 12 0))
  let u2 := execInstrBr u1 (.ADDI .x7 .x0 (BitVec.ofNat 12 488))
  let u3 := execInstrBr u2 (.MUL .x7 .x7 .x16)
  let u4 := execInstrBr u3 (.ADD .x7 .x15 .x7)
  let u5 := execInstrBr u4 (.SD .x30 .x7 (BitVec.ofNat 12 8))
  let u6 := execInstrBr u5 (.SD .x30 .x0 (BitVec.ofNat 12 16))
  let u7 := execInstrBr u6 (.ADDI .x6 .x0 (BitVec.ofNat 12 488))
  execInstrBr u7 (.JAL .x0 (BitVec.ofNat 21 2091936))

theorem se12_ofNat_lt (n : Nat) (hn : n < 2048) :
    signExtend12 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
  unfold signExtend12
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hmsb : (BitVec.ofNat 12 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hmsb]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 12)]

private theorem se21_2091936 :
    signExtend21 (BitVec.ofNat 21 2091936) = BitVec.ofNat 64 (2 ^ 64 - 5216) := by
  unfold signExtend21
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hto : (BitVec.ofNat 21 2091936).toNat = 2091936 := by
    rw [BitVec.toNat_ofNat]
  have hmsb : (BitVec.ofNat 21 2091936).msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, hto]; norm_num
  rw [hmsb]; simp only [ite_true, BitVec.toNat_setWidth, hto, BitVec.toNat_ofNat]; norm_num

private theorem skipL2_sb_bounds (off : Nat) (hoff : off = 0 ∨ off = 8 ∨ off = 16) :
    (BitVec.ofNat 64 STATE_BUF + signExtend12 (BitVec.ofNat 12 off)).toNat % 8 = 0 ∧
    (BitVec.ofNat 64 STATE_BUF + signExtend12 (BitVec.ofNat 12 off)).toNat + 8 ≤ MEM_CAP := by
  have hlt : off < 2048 := by rcases hoff with rfl | rfl | rfl <;> omega
  have hto : (BitVec.ofNat 64 STATE_BUF + signExtend12 (BitVec.ofNat 12 off)).toNat = STATE_BUF + off := by
    rw [se12_ofNat_lt off hlt, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
    unfold STATE_BUF; rcases hoff with rfl | rfl | rfl <;> norm_num
  rw [hto]; unfold STATE_BUF MEM_CAP
  rcases hoff with rfl | rfl | rfl <;> norm_num

theorem getReg_setPC_eq (s : MachineState) (v : Word) (r : Reg) :
    (s.setPC v).getReg r = s.getReg r := rfl

theorem getReg_setMem_eq (s : MachineState) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := rfl

theorem getMem_setReg_eq (s : MachineState) (r : Reg) (v a : Word) :
    (s.setReg r v).getMem a = s.getMem a := by
  by_cases h : r = .x0 <;> simp [MachineState.setReg, MachineState.getMem, h]

theorem getMem_setMem_self (s : MachineState) (a v : Word) : (s.setMem a v).getMem a = v := by
  simp [MachineState.getMem, MachineState.setMem, MachineState.setByte, MachineState.getByte]

theorem getMem_setPC_eq (s : MachineState) (v a : Word) :
    (s.setPC v).getMem a = s.getMem a := rfl

private theorem getReg_setReg_any' (s : MachineState) (rd r : Reg) (v : Word) :
    (s.setReg rd v).getReg r = if rd ≠ .x0 ∧ r = rd then v else s.getReg r := by
  by_cases h0 : rd = .x0
  · subst h0; simp [MachineState.setReg, MachineState.getReg]
  · by_cases heq : r = rd
    · subst heq; simp [h0, MachineState.setReg, MachineState.getReg]
    · simp [h0, heq, MachineState.setReg, MachineState.getReg]

theorem ord_mul (t : MachineState) (rd rs1 rs2 : Reg) :
    ordinaryStep t (.base (.MUL rd rs1 rs2)) = some (execInstrBr t (.MUL rd rs1 rs2)) := rfl

theorem wordPC_add4 (n : Nat) : wordPC n + 4 = wordPC (n + 1) := by
  unfold wordPC; rw [show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  congr 1

private theorem lui_86_val :
    (((BitVec.ofNat 20 86).zeroExtend 32 <<< 12).signExtend 64 : Word) = BitVec.ofNat 64 STATE_BUF := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hto : ((BitVec.ofNat 20 86).zeroExtend 32 <<< 12 : BitVec 32).toNat = STATE_BUF := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; unfold STATE_BUF; omega
  have hmsb : ((BitVec.ofNat 20 86).zeroExtend 32 <<< 12 : BitVec 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hto]; unfold STATE_BUF; omega
  rw [hmsb]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero, BitVec.toNat_setWidth, hto, BitVec.toNat_ofNat]

private theorem lui_86_eq (s : MachineState) :
    (execInstrBr s (.LUI .x30 (BitVec.ofNat 20 86))).getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
  dsimp only [execInstrBr]
  rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x30 ≠ .x0)]
  exact lui_86_val

theorem skipL2Post_pc (s : MachineState) (pc : s.pc = wordPC 1297) :
    (skipL2Post s).pc = wordPC 1 := by
  let u0 := execInstrBr s (.LUI .x30 (BitVec.ofNat 20 86))
  let u1 := execInstrBr u0 (.SD .x30 .x15 (BitVec.ofNat 12 0))
  let u2 := execInstrBr u1 (.ADDI .x7 .x0 (BitVec.ofNat 12 488))
  let u3 := execInstrBr u2 (.MUL .x7 .x7 .x16)
  let u4 := execInstrBr u3 (.ADD .x7 .x15 .x7)
  let u5 := execInstrBr u4 (.SD .x30 .x7 (BitVec.ofNat 12 8))
  let u6 := execInstrBr u5 (.SD .x30 .x0 (BitVec.ofNat 12 16))
  let u7 := execInstrBr u6 (.ADDI .x6 .x0 (BitVec.ofNat 12 488))
  have p0 : u0.pc = wordPC 1298 := by simp only [u0, execInstrBr, pc_setPC, pc_setReg, pc, wordPC_add4]
  have p1 : u1.pc = wordPC 1299 := by simp only [u1, execInstrBr, pc_setPC, pc_setMem, p0, wordPC_add4]
  have p2 : u2.pc = wordPC 1300 := by simp only [u2, execInstrBr, pc_setPC, pc_setReg, p1, wordPC_add4]
  have p3 : u3.pc = wordPC 1301 := by simp only [u3, execInstrBr, pc_setPC, pc_setReg, p2, wordPC_add4]
  have p4 : u4.pc = wordPC 1302 := by simp only [u4, execInstrBr, pc_setPC, pc_setReg, p3, wordPC_add4]
  have p5 : u5.pc = wordPC 1303 := by simp only [u5, execInstrBr, pc_setPC, pc_setMem, p4, wordPC_add4]
  have p6 : u6.pc = wordPC 1304 := by simp only [u6, execInstrBr, pc_setPC, pc_setMem, p5, wordPC_add4]
  have p7 : u7.pc = wordPC 1305 := by simp only [u7, execInstrBr, pc_setPC, pc_setReg, p6, wordPC_add4]
  change (execInstrBr u7 (.JAL .x0 (BitVec.ofNat 21 2091936))).pc = wordPC 1
  dsimp only [execInstrBr]
  rw [pc_setPC, p7, se21_2091936]
  unfold wordPC
  apply BitVec.eq_of_toNat_eq
  have h1 : (4096 + 4 * 1305) % 2 ^ 64 = 9316 := by norm_num
  have h2 : (2 ^ 64 - 5216) % 2 ^ 64 = 2 ^ 64 - 5216 := by norm_num
  have h3 : (4096 + 4 * 1) % 2 ^ 64 = 4100 := by norm_num
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1, h2, h3]
  norm_num

theorem skipL2Post_reg (s : MachineState) (r : Reg) (h6 : r ≠ .x6) (h7 : r ≠ .x7) (h30 : r ≠ .x30) :
    (skipL2Post s).getReg r = s.getReg r := by
  let u0 := execInstrBr s (.LUI .x30 (BitVec.ofNat 20 86))
  let u1 := execInstrBr u0 (.SD .x30 .x15 (BitVec.ofNat 12 0))
  let u2 := execInstrBr u1 (.ADDI .x7 .x0 (BitVec.ofNat 12 488))
  let u3 := execInstrBr u2 (.MUL .x7 .x7 .x16)
  let u4 := execInstrBr u3 (.ADD .x7 .x15 .x7)
  let u5 := execInstrBr u4 (.SD .x30 .x7 (BitVec.ofNat 12 8))
  let u6 := execInstrBr u5 (.SD .x30 .x0 (BitVec.ofNat 12 16))
  let u7 := execInstrBr u6 (.ADDI .x6 .x0 (BitVec.ofNat 12 488))
  change (execInstrBr u7 (.JAL .x0 (BitVec.ofNat 21 2091936))).getReg r = s.getReg r
  have g0 : u0.getReg r = s.getReg r := by dsimp only [u0, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h30]
  have g1 : u1.getReg r = u0.getReg r := by dsimp only [u1, execInstrBr]; rw [getReg_setPC_eq, getReg_setMem_eq]
  have g2 : u2.getReg r = u1.getReg r := by dsimp only [u2, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h7]
  have g3 : u3.getReg r = u2.getReg r := by dsimp only [u3, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h7]
  have g4 : u4.getReg r = u3.getReg r := by dsimp only [u4, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h7]
  have g5 : u5.getReg r = u4.getReg r := by dsimp only [u5, execInstrBr]; rw [getReg_setPC_eq, getReg_setMem_eq]
  have g6 : u6.getReg r = u5.getReg r := by dsimp only [u6, execInstrBr]; rw [getReg_setPC_eq, getReg_setMem_eq]
  have g7 : u7.getReg r = u6.getReg r := by dsimp only [u7, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h6]
  have g8 : (execInstrBr u7 (.JAL .x0 (BitVec.ofNat 21 2091936))).getReg r = u7.getReg r := by
    dsimp only [execInstrBr]; rw [getReg_setPC_eq]; simp [MachineState.setReg, MachineState.getReg]
  rw [g8, g7, g6, g5, g4, g3, g2, g1, g0]

theorem skipL2Post_x6 (s : MachineState) : (skipL2Post s).getReg .x6 = 488 := by
  let u0 := execInstrBr s (.LUI .x30 (BitVec.ofNat 20 86))
  let u1 := execInstrBr u0 (.SD .x30 .x15 (BitVec.ofNat 12 0))
  let u2 := execInstrBr u1 (.ADDI .x7 .x0 (BitVec.ofNat 12 488))
  let u3 := execInstrBr u2 (.MUL .x7 .x7 .x16)
  let u4 := execInstrBr u3 (.ADD .x7 .x15 .x7)
  let u5 := execInstrBr u4 (.SD .x30 .x7 (BitVec.ofNat 12 8))
  let u6 := execInstrBr u5 (.SD .x30 .x0 (BitVec.ofNat 12 16))
  let u7 := execInstrBr u6 (.ADDI .x6 .x0 (BitVec.ofNat 12 488))
  change (execInstrBr u7 (.JAL .x0 (BitVec.ofNat 21 2091936))).getReg .x6 = 488
  have h8 : (execInstrBr u7 (.JAL .x0 (BitVec.ofNat 21 2091936))).getReg .x6 = u7.getReg .x6 := by
    dsimp only [execInstrBr]; simp [MachineState.setReg, MachineState.getReg, MachineState.setPC]
  rw [h8]; dsimp only [u7, execInstrBr]
  rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0)]
  change 0#64 + signExtend12 (BitVec.ofNat 12 488) = 488
  rw [se12_ofNat_lt 488 (by omega), BitVec.zero_add]; rfl

theorem skipL2Post_state (s : MachineState) :
    (skipL2Post s).getMem (BitVec.ofNat 64 STATE_BUF) = s.getReg .x15 ∧
    (skipL2Post s).getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = s.getReg .x15 + BitVec.ofNat 64 488 * s.getReg .x16 ∧
    (skipL2Post s).getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = 0 := by
  let u0 := execInstrBr s (.LUI .x30 (BitVec.ofNat 20 86))
  let u1 := execInstrBr u0 (.SD .x30 .x15 (BitVec.ofNat 12 0))
  let u2 := execInstrBr u1 (.ADDI .x7 .x0 (BitVec.ofNat 12 488))
  let u3 := execInstrBr u2 (.MUL .x7 .x7 .x16)
  let u4 := execInstrBr u3 (.ADD .x7 .x15 .x7)
  let u5 := execInstrBr u4 (.SD .x30 .x7 (BitVec.ofNat 12 8))
  let u6 := execInstrBr u5 (.SD .x30 .x0 (BitVec.ofNat 12 16))
  let u7 := execInstrBr u6 (.ADDI .x6 .x0 (BitVec.ofNat 12 488))
  change (execInstrBr u7 (.JAL .x0 (BitVec.ofNat 21 2091936))).getMem (BitVec.ofNat 64 STATE_BUF) = _ ∧
         (execInstrBr u7 (.JAL .x0 (BitVec.ofNat 21 2091936))).getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = _ ∧
         (execInstrBr u7 (.JAL .x0 (BitVec.ofNat 21 2091936))).getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = 0
  have h30_0 : u0.getReg .x30 = BitVec.ofNat 64 STATE_BUF := lui_86_eq s
  have h15_0 : u0.getReg .x15 = s.getReg .x15 := by
    dsimp only [u0, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x15 ≠ .x30)]
  have h0_eq : BitVec.ofNat 64 STATE_BUF + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 STATE_BUF := by
    rw [se12_ofNat_lt 0 (by omega)]; simp
  have h8_eq : BitVec.ofNat 64 STATE_BUF + signExtend12 (BitVec.ofNat 12 8) = BitVec.ofNat 64 (STATE_BUF + 8) := by
    rw [se12_ofNat_lt 8 (by omega), ← BitVec.ofNat_add]
  have h16_eq : BitVec.ofNat 64 STATE_BUF + signExtend12 (BitVec.ofNat 12 16) = BitVec.ofNat 64 (STATE_BUF + 16) := by
    rw [se12_ofNat_lt 16 (by omega), ← BitVec.ofNat_add]
  have h488 : (0#64 + signExtend12 (BitVec.ofNat 12 488) : Word) = BitVec.ofNat 64 488 := by
    rw [se12_ofNat_lt 488 (by omega), BitVec.zero_add]
  have hm1 : ∀ a, u1.getMem a = (u0.setMem (BitVec.ofNat 64 STATE_BUF) (s.getReg .x15)).getMem a := by
    intro a; dsimp only [u1, execInstrBr]; rw [getMem_setPC_eq, h30_0, h0_eq, h15_0]
  have h30_4 : u4.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [u4, u3, u2, u1, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x7),
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x7),
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x7),
        getReg_setPC_eq, getReg_setMem_eq, h30_0]
  have h7_4 : u4.getReg .x7 = s.getReg .x15 + BitVec.ofNat 64 488 * s.getReg .x16 := by
    have h15_3 : u3.getReg .x15 = s.getReg .x15 := by
      dsimp only [u3, u2, u1, execInstrBr]
      rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x15 ≠ .x7),
          getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x15 ≠ .x7),
          getReg_setPC_eq, getReg_setMem_eq, h15_0]
    have h16_2 : u2.getReg .x16 = s.getReg .x16 := by
      dsimp only [u2, u1, u0, execInstrBr]
      rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x16 ≠ .x7),
          getReg_setPC_eq, getReg_setMem_eq,
          getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x16 ≠ .x30)]
    have h7_2 : u2.getReg .x7 = BitVec.ofNat 64 488 := by
      dsimp only [u2, execInstrBr]
      rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0)]
      exact h488
    have h7_3 : u3.getReg .x7 = BitVec.ofNat 64 488 * s.getReg .x16 := by
      dsimp only [u3, execInstrBr]
      rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h7_2, h16_2]
    dsimp only [u4, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h15_3, h7_3]
  have h30_5 : u5.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [u5, execInstrBr]; rw [getReg_setPC_eq, getReg_setMem_eq, h30_4]
  have hmem_tail : ∀ a, (execInstrBr u7 (.JAL .x0 (BitVec.ofNat 21 2091936))).getMem a = u6.getMem a := by
    intro a; dsimp only [u7, execInstrBr]
    rw [getMem_setPC_eq, getMem_setReg_eq, getMem_setPC_eq, getMem_setReg_eq]
  have hm5 : ∀ a, u5.getMem a = (u4.setMem (BitVec.ofNat 64 (STATE_BUF + 8)) (s.getReg .x15 + BitVec.ofNat 64 488 * s.getReg .x16)).getMem a := by
    intro a; dsimp only [u5, execInstrBr]; rw [getMem_setPC_eq, h30_4, h8_eq, h7_4]
  have hm6 : ∀ a, u6.getMem a = (u5.setMem (BitVec.ofNat 64 (STATE_BUF + 16)) 0).getMem a := by
    intro a; dsimp only [u6, execInstrBr]; rw [getMem_setPC_eq, h30_5, h16_eq]; rfl
  have hm4 : ∀ a, u4.getMem a = u1.getMem a := by
    intro a; dsimp only [u4, u3, u2, execInstrBr]
    rw [getMem_setPC_eq, getMem_setReg_eq, getMem_setPC_eq, getMem_setReg_eq, getMem_setPC_eq, getMem_setReg_eq]
  have hne08 : BitVec.ofNat 64 STATE_BUF ≠ BitVec.ofNat 64 (STATE_BUF + 8) := fun h => by
    have := congrArg BitVec.toNat h; simp [STATE_BUF] at this
  have hne016 : BitVec.ofNat 64 STATE_BUF ≠ BitVec.ofNat 64 (STATE_BUF + 16) := fun h => by
    have := congrArg BitVec.toNat h; simp [STATE_BUF] at this
  have hne816 : BitVec.ofNat 64 (STATE_BUF + 8) ≠ BitVec.ofNat 64 (STATE_BUF + 16) := fun h => by
    have := congrArg BitVec.toNat h; simp [STATE_BUF] at this
  refine ⟨?_, ?_, ?_⟩
  · rw [hmem_tail, hm6, MachineState.getMem_setMem_ne hne016, hm5, MachineState.getMem_setMem_ne hne08, hm4, hm1]
    exact getMem_setMem_self u0 _ _
  · rw [hmem_tail, hm6, MachineState.getMem_setMem_ne hne816, hm5]
    exact getMem_setMem_self u4 _ _
  · rw [hmem_tail, hm6]
    exact getMem_setMem_self u5 _ _

theorem skip_l2_run (s : MachineState) (pc : s.pc = wordPC 1297) (fuel : Nat) :
    execute cimg (9 + fuel) s false =
      (do let z ← execute cimg fuel (skipL2Post s) false; pure (z.charge 12 0)) := by
  let u0 := execInstrBr s (.LUI .x30 (BitVec.ofNat 20 86))
  let u1 := execInstrBr u0 (.SD .x30 .x15 (BitVec.ofNat 12 0))
  let u2 := execInstrBr u1 (.ADDI .x7 .x0 (BitVec.ofNat 12 488))
  let u3 := execInstrBr u2 (.MUL .x7 .x7 .x16)
  let u4 := execInstrBr u3 (.ADD .x7 .x15 .x7)
  let u5 := execInstrBr u4 (.SD .x30 .x7 (BitVec.ofNat 12 8))
  let u6 := execInstrBr u5 (.SD .x30 .x0 (BitVec.ofNat 12 16))
  let u7 := execInstrBr u6 (.ADDI .x6 .x0 (BitVec.ofNat 12 488))
  let u8 := execInstrBr u7 (.JAL .x0 (BitVec.ofNat 21 2091936))
  have p0 : u0.pc = wordPC 1298 := by simp only [u0, execInstrBr, pc_setPC, pc_setReg, pc, wordPC_add4]
  have p1 : u1.pc = wordPC 1299 := by simp only [u1, execInstrBr, pc_setPC, pc_setMem, p0, wordPC_add4]
  have p2 : u2.pc = wordPC 1300 := by simp only [u2, execInstrBr, pc_setPC, pc_setReg, p1, wordPC_add4]
  have p3 : u3.pc = wordPC 1301 := by simp only [u3, execInstrBr, pc_setPC, pc_setReg, p2, wordPC_add4]
  have p4 : u4.pc = wordPC 1302 := by simp only [u4, execInstrBr, pc_setPC, pc_setReg, p3, wordPC_add4]
  have p5 : u5.pc = wordPC 1303 := by simp only [u5, execInstrBr, pc_setPC, pc_setMem, p4, wordPC_add4]
  have p6 : u6.pc = wordPC 1304 := by simp only [u6, execInstrBr, pc_setPC, pc_setMem, p5, wordPC_add4]
  have p7 : u7.pc = wordPC 1305 := by simp only [u7, execInstrBr, pc_setPC, pc_setReg, p6, wordPC_add4]
  have h30_0 : u0.getReg .x30 = BitVec.ofNat 64 STATE_BUF := lui_86_eq s
  have h30_4 : u4.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    simp only [u4, u3, u2, u1, execInstrBr, getReg_setPC_eq, getReg_setMem_eq, getReg_setReg_any', ne_eq, reduceCtorEq, and_false, ite_false]; exact h30_0
  have h30_5 : u5.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    simp only [u5, execInstrBr, getReg_setPC_eq, getReg_setMem_eq]; exact h30_4
  have r0 := exec_step_one s u0 _ (8 + fuel) (fetch_skipL2Instrs 0 (by decide) s pc) (ord_lui s _ _)
  have hb0 := skipL2_sb_bounds 0 (Or.inl rfl)
  have r1 := exec_step_one u0 u1 _ (7 + fuel) (fetch_skipL2Instrs 1 (by decide) u0 p0) (ord_sd u0 _ _ _ (by rw [h30_0]; exact hb0.1) (by rw [h30_0]; exact hb0.2))
  have r2 := exec_step_one u1 u2 _ (6 + fuel) (fetch_skipL2Instrs 2 (by decide) u1 p1) (ord_addi u1 _ _ _)
  have r3 := exec_step_one u2 u3 _ (5 + fuel) (fetch_skipL2Instrs 3 (by decide) u2 p2) (ord_mul u2 _ _ _)
  have r4 := exec_step_one u3 u4 _ (4 + fuel) (fetch_skipL2Instrs 4 (by decide) u3 p3) (ord_add u3 _ _ _)
  have hb8 := skipL2_sb_bounds 8 (Or.inr (Or.inl rfl))
  have r5 := exec_step_one u4 u5 _ (3 + fuel) (fetch_skipL2Instrs 5 (by decide) u4 p4) (ord_sd u4 _ _ _ (by rw [h30_4]; exact hb8.1) (by rw [h30_4]; exact hb8.2))
  have hb16 := skipL2_sb_bounds 16 (Or.inr (Or.inr rfl))
  have r6 := exec_step_one u5 u6 _ (2 + fuel) (fetch_skipL2Instrs 6 (by decide) u5 p5) (ord_sd u5 _ _ _ (by rw [h30_5]; exact hb16.1) (by rw [h30_5]; exact hb16.2))
  have r7 := exec_step_one u6 u7 _ (1 + fuel) (fetch_skipL2Instrs 7 (by decide) u6 p6) (ord_addi u6 _ _ _)
  have r8 := exec_step_one u7 u8 _ fuel (fetch_skipL2Instrs 8 (by decide) u7 p7) (ord_jal u7 _ _)
  rw [show 9 + fuel = 1 + (8 + fuel) by omega, r0, show 8 + fuel = 1 + (7 + fuel) by omega, r1,
      show 7 + fuel = 1 + (6 + fuel) by omega, r2, show 6 + fuel = 1 + (5 + fuel) by omega, r3,
      show 5 + fuel = 1 + (4 + fuel) by omega, r4, show 4 + fuel = 1 + (3 + fuel) by omega, r5,
      show 3 + fuel = 1 + (2 + fuel) by omega, r6, show 2 + fuel = 1 + (1 + fuel) by omega, r7,
      show 1 + fuel = 1 + fuel by rfl, r8]
  simp only [bind_assoc, pure_bind, charge_eq]
  have hcyc : instructionCycles (.base (skipL2Instrs.getD 0 .EBREAK)) +
      (instructionCycles (.base (skipL2Instrs.getD 1 .EBREAK)) +
      (instructionCycles (.base (skipL2Instrs.getD 2 .EBREAK)) +
      (instructionCycles (.base (skipL2Instrs.getD 3 .EBREAK)) +
      (instructionCycles (.base (skipL2Instrs.getD 4 .EBREAK)) +
      (instructionCycles (.base (skipL2Instrs.getD 5 .EBREAK)) +
      (instructionCycles (.base (skipL2Instrs.getD 6 .EBREAK)) +
      (instructionCycles (.base (skipL2Instrs.getD 7 .EBREAK)) +
       instructionCycles (.base (skipL2Instrs.getD 8 .EBREAK))))))))) = 12 := by
    simp [skipL2Instrs, instructionCycles]
  rw [hcyc]; simp only [Nat.add_zero]; rfl

/-! ### `readBitsWord` & `readBitsWord_eq_natOfBits` -/

def readBitsWord (s : MachineState) (streamBase bitPos w : Nat) : Word :=
  let byteIdx := bitPos / 8
  let bitOff := bitPos % 8
  let endPtr := (s.getReg .x15 + s.getReg .x17).toNat
  let base := streamBase + byteIdx
  let acc := (List.range 8).foldl (fun (a : Word) bi =>
    if base + bi < endPtr then
      a ||| ((s.getByte (BitVec.ofNat 64 (base + bi))).zeroExtend 64 <<< (8 * bi))
    else a) 0
  let acc1 := acc >>> bitOff
  let acc2 := if bitOff + w > 64 ∧ base + 8 < endPtr then
      acc1 ||| ((s.getByte (BitVec.ofNat 64 (base + 8))).zeroExtend 64 <<< (64 - bitOff))
    else acc1
  if w = 64 then acc2 else (acc2 <<< (64 - w)) >>> (64 - w)

theorem readBitsWord_eq_natOfBits (s : MachineState) (streamBase bitPos w : Nat)
    (streamBytes : List Byte)
    (hw1 : 1 ≤ w) (hw64 : w ≤ 64)
    (hend : (s.getReg .x15 + s.getReg .x17).toNat = streamBase + streamBytes.length)
    (hfit : bitPos + w ≤ 8 * streamBytes.length)
    (hbytes : ∀ k, k < streamBytes.length →
      s.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0) :
    (readBitsWord s streamBase bitPos w).toNat =
      natOfBits (((unpackBytesLE streamBytes).drop bitPos).take w) := by
  have hlen : (((unpackBytesLE streamBytes).drop bitPos).take w).length = w := by
    rw [List.length_take, List.length_drop, unpackBytesLE_length]; omega
  apply natOfBits_eq_of_testBit
  · rw [hlen]
    by_cases h64 : w = 64
    · subst h64; exact (readBitsWord s streamBase bitPos 64).isLt
    · unfold readBitsWord; dsimp only
      rw [ite_eq_right h64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      apply Nat.div_lt_of_lt_mul
      rw [show 2 ^ (64 - w) * 2 ^ w = 2 ^ 64 by rw [← Nat.pow_add]; congr 1; omega]
      exact BitVec.isLt _
  · intro i hi; rw [hlen] at hi
    rw [take_drop_unpack_testBit streamBytes bitPos w i hi]
    let byteIdx := bitPos / 8; let bitOff := bitPos % 8; let base := streamBase + byteIdx
    let acc := (List.range 8).foldl (fun (a : Word) bi =>
      if base + bi < streamBase + streamBytes.length then
        a ||| ((s.getByte (BitVec.ofNat 64 (base + bi))).zeroExtend 64 <<< (8 * bi))
      else a) 0
    have hacc_bit (t : Nat) (ht : t < 64) :
        acc.toNat.testBit t =
          if byteIdx + t / 8 < streamBytes.length then
            (streamBytes.getD (byteIdx + t / 8) 0).toNat.testBit (t % 8)
          else false := by
      have aux : ∀ n (hn : n ≤ 8),
          ((List.range n).foldl (fun (a : Word) bi =>
            if base + bi < streamBase + streamBytes.length then
              a ||| ((s.getByte (BitVec.ofNat 64 (base + bi))).zeroExtend 64 <<< (8 * bi))
            else a) 0).toNat.testBit t =
          if t / 8 < n ∧ byteIdx + t / 8 < streamBytes.length then
            (streamBytes.getD (byteIdx + t / 8) 0).toNat.testBit (t % 8)
          else false := by
        intro n hn; induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          by_cases hlt : base + n < streamBase + streamBytes.length
          · rw [ite_eq_left hlt, BitVec.toNat_or, Nat.testBit_or, ih (by omega)]
            have hidx : byteIdx + n < streamBytes.length := by dsimp only [base] at hlt; omega
            have hget : s.getByte (BitVec.ofNat 64 (base + n)) = streamBytes.getD (byteIdx + n) 0 := by
              rw [show base + n = streamBase + (byteIdx + n) by dsimp only [base]; omega]
              exact hbytes (byteIdx + n) hidx
            rw [hget]
            have hsh : (((streamBytes.getD (byteIdx + n) 0).zeroExtend 64 <<< (8 * n)).toNat).testBit t =
                if t / 8 = n then (streamBytes.getD (byteIdx + n) 0).toNat.testBit (t % 8) else false := by
              rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
                  show (streamBytes.getD (byteIdx + n) 0).toNat % 2 ^ 64 = (streamBytes.getD (byteIdx + n) 0).toNat from
                    Nat.mod_eq_of_lt (lt_of_lt_of_le (BitVec.isLt _) (by decide)),
                  Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and, Nat.testBit_shiftLeft]
              by_cases heq : t / 8 = n
              · rw [ite_eq_left heq, decide_eq_true (by omega), Bool.true_and, show t - 8 * n = t % 8 by omega]
              · rw [ite_eq_right heq]
                by_cases hle : 8 * n ≤ t
                · rw [decide_eq_true hle, Bool.true_and]
                  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega)))
                · simp [hle]
            rw [hsh]
            by_cases heq : t / 8 = n
            · have hnotlt : ¬ (t / 8 < n ∧ byteIdx + t / 8 < streamBytes.length) := by intro ⟨h1, _⟩; omega
              have hlt' : t / 8 < n + 1 ∧ byteIdx + t / 8 < streamBytes.length := ⟨by omega, by rw [heq]; exact hidx⟩
              rw [ite_eq_left heq, ite_eq_left hlt', ite_eq_right hnotlt, Bool.false_or, heq]
            · rw [ite_eq_right heq, Bool.or_false]
              by_cases h1 : t / 8 < n ∧ byteIdx + t / 8 < streamBytes.length
              · rw [ite_eq_left h1, ite_eq_left ⟨by omega, h1.2⟩]
              · rw [ite_eq_right h1, ite_eq_right (by intro ⟨ha, hb⟩; apply h1; exact ⟨by omega, hb⟩)]
          · rw [ite_eq_right hlt, ih (by omega)]
            by_cases h1 : t / 8 < n ∧ byteIdx + t / 8 < streamBytes.length
            · rw [ite_eq_left h1, ite_eq_left ⟨by omega, h1.2⟩]
            · rw [ite_eq_right h1, ite_eq_right (by
                intro ⟨ha, hb⟩; apply h1; refine ⟨?_, hb⟩
                by_contra hc
                have heq : t / 8 = n := by omega
                have hb' : byteIdx + n < streamBytes.length := heq ▸ hb
                exact hlt (by dsimp only [base]; omega))]
      simpa only [show t / 8 < 8 by omega, true_and] using aux 8 (le_refl _)
    have hmask (x : Word) : (if w = 64 then x else (x <<< (64 - w)) >>> (64 - w)).toNat.testBit i = x.toNat.testBit i := by
      by_cases h64 : w = 64
      · simp [h64]
      · rw [ite_eq_right h64, BitVec.toNat_ushiftRight, Nat.testBit_shiftRight,
            BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow,
            decide_eq_true (by omega : 64 - w + i < 64), Bool.true_and,
            Nat.testBit_shiftLeft, decide_eq_true (by omega : 64 - w ≤ 64 - w + i), Bool.true_and,
            show 64 - w + i - (64 - w) = i by omega]
    unfold readBitsWord; dsimp only
    rw [hend, hmask]
    change (if bitOff + w > 64 ∧ base + 8 < streamBase + streamBytes.length then
        (acc >>> bitOff) ||| ((s.getByte (BitVec.ofNat 64 (base + 8))).zeroExtend 64 <<< (64 - bitOff))
      else acc >>> bitOff).toNat.testBit i = _
    have hk_lt : (bitPos + i) / 8 < streamBytes.length := by omega
    by_cases hlo : bitOff + i < 64
    · have h9 : (if bitOff + w > 64 ∧ base + 8 < streamBase + streamBytes.length then
          (acc >>> bitOff) ||| ((s.getByte (BitVec.ofNat 64 (base + 8))).zeroExtend 64 <<< (64 - bitOff))
        else acc >>> bitOff).toNat.testBit i = (acc >>> bitOff).toNat.testBit i := by
        split
        · rw [BitVec.toNat_or, Nat.testBit_or, BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow,
              decide_eq_true (by omega : i < 64), Bool.true_and, Nat.testBit_shiftLeft,
              decide_eq_false (by omega : ¬ 64 - bitOff ≤ i), Bool.false_and, Bool.or_false]
        · rfl
      rw [h9, BitVec.toNat_ushiftRight, Nat.testBit_shiftRight, hacc_bit (bitOff + i) hlo]
      have hdiv : byteIdx + (bitOff + i) / 8 = (bitPos + i) / 8 := by dsimp only [byteIdx, bitOff]; omega
      have hmod : (bitOff + i) % 8 = (bitPos + i) % 8 := by dsimp only [bitOff]; omega
      rw [hdiv, hmod, ite_eq_left hk_lt]
    · have hcond : bitOff + w > 64 ∧ base + 8 < streamBase + streamBytes.length := by
        dsimp only [base, byteIdx, bitOff] at *; omega
      rw [ite_eq_left hcond, BitVec.toNat_or, Nat.testBit_or]
      have h1 : (acc >>> bitOff).toNat.testBit i = false := by
        rw [BitVec.toNat_ushiftRight, Nat.testBit_shiftRight]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le acc.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h1, Bool.false_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
          Nat.testBit_mod_two_pow, decide_eq_true (by omega : i < 64), Bool.true_and,
          Nat.testBit_shiftLeft, decide_eq_true (by omega : 64 - bitOff ≤ i), Bool.true_and]
      have hidx8 : byteIdx + 8 < streamBytes.length := by dsimp only [base] at hcond; omega
      have hget8 : s.getByte (BitVec.ofNat 64 (base + 8)) = streamBytes.getD (byteIdx + 8) 0 := by
        rw [show base + 8 = streamBase + (byteIdx + 8) by dsimp only [base]; omega]
        exact hbytes (byteIdx + 8) hidx8
      rw [hget8, show (streamBytes.getD (byteIdx + 8) 0).toNat % 2 ^ 64 = (streamBytes.getD (byteIdx + 8) 0).toNat from
            Nat.mod_eq_of_lt (lt_of_lt_of_le (BitVec.isLt _) (by decide))]
      have hdiv8 : (bitPos + i) / 8 = byteIdx + 8 := by dsimp only [byteIdx, bitOff] at *; omega
      have hmod8 : (bitPos + i) % 8 = i - (64 - bitOff) := by dsimp only [byteIdx, bitOff] at *; omega
      rw [hdiv8, hmod8]

/-! ### `read_bits` execution (`ch[1224..1294)`) -/

def rbPreserved (r : Reg) : Prop :=
  r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31

private theorem ofNat_toNat_lt {a : Nat} (ha : a < MEM_CAP) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MEM_CAP at ha; omega)]

private theorem rb_byte_step (s : MachineState) (bi : Nat) (hbi : bi < 8)
    (base endPtr : Nat) (acc : Word)
    (hpc : s.pc = wordPC (1237 + 5 * bi))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 base)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 endPtr)
    (hx31 : s.getReg .x31 = acc)
    (hfit : base + bi < MEM_CAP) (hend_fit : endPtr ≤ MEM_CAP) :
    let acc' := if base + bi < endPtr then
        acc ||| ((s.getByte (BitVec.ofNat 64 (base + bi))).zeroExtend 64 <<< (8 * bi))
      else acc
    ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ 5 ∧
      t.pc = wordPC (1237 + 5 * (bi + 1)) ∧
      t.getReg .x31 = acc' ∧
      (∀ r, r ≠ .x28 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧
      ∀ fuel, execute cimg (5 + fuel) s false =
        (do let z ← execute cimg (fuel + (5 - cyc)) t false; pure (z.charge cyc 0)) := by
  have he_lt : endPtr < 2 ^ 64 := by unfold MEM_CAP at hend_fit; omega
  let s1 := execInstrBr s (.ADDI .x28 .x10 (BitVec.ofNat 12 bi))
  have hfetch (off : Nat) (ho : off < 5) (u : MachineState) (hu : u.pc = wordPC (1237 + 5 * bi + off)) :
      fetch cimg u = some (.base (readBitsInstrs.getD (13 + 5 * bi + off) .EBREAK)) :=
    fetch_readBitsInstrs (13 + 5 * bi + off) (by omega) u (by rw [hu]; congr 1; omega)
  have hf0 : fetch cimg s = some (.base (.ADDI .x28 .x10 (BitVec.ofNat 12 bi))) := by
    have h := hfetch 0 (by decide) s (by simpa using hpc)
    interval_cases bi <;> simpa [readBitsInstrs] using h
  have hs0 := ord_addi s .x28 .x10 (BitVec.ofNat 12 bi)
  have hs1_pc : s1.pc = wordPC (1237 + 5 * bi + 1) := by
    simp only [s1, execInstrBr, pc_setReg, pc_setPC, hpc]; exact wordPC_step _ (by omega)
  have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 (base + bi) := by
    simp only [s1, execInstrBr, getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), hx10, signExtend12]
    rw [show (BitVec.signExtend 64 (BitVec.ofNat 12 bi) : Word) = BitVec.ofNat 64 bi by
      interval_cases bi <;> decide, ← BitVec.ofNat_add]
  have hs1_x7 : s1.getReg .x7 = BitVec.ofNat 64 endPtr := by
    simp only [s1, execInstrBr, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x28), hx7]
  have hs1_x31 : s1.getReg .x31 = acc := by
    simp only [s1, execInstrBr, getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x28), hx31]
  have hf1 : fetch cimg s1 = some (.base (.BGEU .x28 .x7 (BitVec.ofNat 13 16))) := by
    have h := hfetch 1 (by decide) s1 hs1_pc
    interval_cases bi <;> simpa [readBitsInstrs] using h
  let s2 := execInstrBr s1 (.BGEU .x28 .x7 (BitVec.ofNat 13 16))
  have hs1_step := ord_bgeu s1 .x28 .x7 (BitVec.ofNat 13 16)
  have htn28 : (s1.getReg .x28).toNat = base + bi := by rw [hs1_x28, ofNat_toNat_lt hfit]
  have htn7 : (s1.getReg .x7).toNat = endPtr := by rw [hs1_x7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he_lt]
  have hm2 : s2.mem = s.mem := by dsimp only [s2, s1, execInstrBr]; split <;> rfl
  by_cases hlt : base + bi < endPtr
  · have hs2_pc : s2.pc = wordPC (1237 + 5 * bi + 2) := by
      dsimp only [s2, execInstrBr]
      rw [ite_eq_right (by simp only [BitVec.ult, htn28, htn7, decide_eq_true_eq]; omega : ¬ (¬ (s1.getReg .x28).ult (s1.getReg .x7) = true)), hs1_pc]
      exact wordPC_step _ (by omega)
    have hf2 : fetch cimg s2 = some (.base (.LBU .x28 .x28 (BitVec.ofNat 12 0))) := by
      have h := hfetch 2 (by decide) s2 hs2_pc
      interval_cases bi <;> simpa [readBitsInstrs] using h
    have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 (base + bi) := by
      dsimp only [s2, execInstrBr]; split <;> exact hs1_x28
    have hs2_addr : s2.getReg .x28 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 (base + bi) := by
      rw [hs2_x28, show signExtend12 (BitVec.ofNat 12 0) = (0 : Word) by decide]; exact BitVec.add_zero _
    let s3 := execInstrBr s2 (.LBU .x28 .x28 (BitVec.ofNat 12 0))
    have hs2_step := ord_lbu s2 .x28 .x28 (BitVec.ofNat 12 0) (by rw [hs2_addr, ofNat_toNat_lt hfit]; exact hfit)
    have hs3_pc : s3.pc = wordPC (1237 + 5 * bi + 3) := by
      simp only [s3, execInstrBr, pc_setReg, pc_setPC, hs2_pc]; exact wordPC_step _ (by omega)
    have hf3 : fetch cimg s3 = some (.base (.SLLI .x28 .x28 (BitVec.ofNat 6 (8 * bi)))) := by
      have h := hfetch 3 (by decide) s3 hs3_pc
      interval_cases bi <;> simpa [readBitsInstrs] using h
    let s4 := execInstrBr s3 (.SLLI .x28 .x28 (BitVec.ofNat 6 (8 * bi)))
    have hs3_step := ord_slli s3 .x28 .x28 (BitVec.ofNat 6 (8 * bi))
    have hs4_pc : s4.pc = wordPC (1237 + 5 * bi + 4) := by
      simp only [s4, execInstrBr, pc_setReg, pc_setPC, hs3_pc]; exact wordPC_step _ (by omega)
    have hf4 : fetch cimg s4 = some (.base (.OR .x31 .x31 .x28)) := by
      have h := hfetch 4 (by decide) s4 hs4_pc
      interval_cases bi <;> simpa [readBitsInstrs] using h
    let s5 := execInstrBr s4 (.OR .x31 .x31 .x28)
    have hs4_step := ord_or s4 .x31 .x31 .x28
    refine ⟨s5, 5, le_refl _, ?_, ?_, ?_, ?_, fun fuel => ?_⟩
    · simp only [s5, execInstrBr, pc_setReg, pc_setPC, hs4_pc]
      exact (wordPC_step _ (by omega)).trans (by congr 1)
    · simp only [ite_eq_left hlt]
      have hbyte : s3.getReg .x28 = (s.getByte (BitVec.ofNat 64 (base + bi))).zeroExtend 64 := by
        simp only [s3, execInstrBr, getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), hs2_addr]
        change (s2.getByte (BitVec.ofNat 64 (base + bi))).zeroExtend 64 = _
        unfold MachineState.getByte MachineState.getMem; rw [hm2]
      have hsh : s4.getReg .x28 = (s.getByte (BitVec.ofNat 64 (base + bi))).zeroExtend 64 <<< (8 * bi) := by
        simp only [s4, execInstrBr, getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), hbyte]
        have hmod : (BitVec.ofNat 6 (8 * bi)).toNat = 8 * bi := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
      have hs4_x31 : s4.getReg .x31 = acc := by
        simp only [s4, s3, execInstrBr, getReg_setPC,
          getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x28)]
        dsimp only [s2, execInstrBr]; split <;> exact hs1_x31
      simp only [s5, execInstrBr, getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), hs4_x31, hsh]
    · intro r h28 h31
      simp only [s5, s4, s3, execInstrBr, getReg_setPC,
        getReg_setReg_ne _ _ _ _ h28, getReg_setReg_ne _ _ _ _ h31]
      dsimp only [s2, s1, execInstrBr]; split <;> simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h28]
    · simp only [s5, s4, s3, execInstrBr, mem_setReg, mem_setPC, hm2]
    · rw [show 5 + fuel = 1 + (1 + (1 + (1 + (1 + fuel)))) by omega,
          exec_step_one s s1 _ _ hf0 hs0, exec_step_one s1 s2 _ _ hf1 hs1_step,
          exec_step_one s2 s3 _ _ hf2 hs2_step, exec_step_one s3 s4 _ _ hf3 hs3_step,
          exec_step_one s4 s5 _ _ hf4 hs4_step]
      simp only [bind_assoc, pure_bind, charge_eq, Nat.sub_self, Nat.add_zero]
      apply bind_congr; intro z; apply congrArg Pure.pure; cases z
      exact congrArg₂ (Execution.mk _ _) (by
        have : instructionCycles (.base (.ADDI .x28 .x10 (BitVec.ofNat 12 bi))) = 1 := rfl
        have : instructionCycles (.base (.BGEU .x28 .x7 (BitVec.ofNat 13 16))) = 1 := rfl
        have : instructionCycles (.base (.LBU .x28 .x28 (BitVec.ofNat 12 0))) = 1 := rfl
        have : instructionCycles (.base (.SLLI .x28 .x28 (BitVec.ofNat 6 (8 * bi)))) = 1 := rfl
        have : instructionCycles (.base (.OR .x31 .x31 .x28)) = 1 := rfl
        dsimp only [Execution.charge]; omega) rfl
  · have hs2_pc : s2.pc = wordPC (1237 + 5 * (bi + 1)) := by
      dsimp only [s2, execInstrBr]
      rw [ite_eq_left (by simp only [BitVec.ult, htn28, htn7, decide_eq_true_eq]; omega : ¬ (s1.getReg .x28).ult (s1.getReg .x7) = true), hs1_pc]
      rw [show signExtend13 (BitVec.ofNat 13 16) = BitVec.ofNat 64 (4 * 4) by decide]
      exact (wordPC_add_off _ 4 (by omega) (by decide)).trans (by congr 1)
    refine ⟨s2, 2, by decide, hs2_pc, ?_, ?_, hm2, fun fuel => ?_⟩
    · rw [ite_eq_right hlt]; dsimp only [s2, execInstrBr]; split <;> exact hs1_x31
    · intro r h28 _; dsimp only [s2, s1, execInstrBr]; split <;> simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h28]
    · rw [show 5 + fuel = 1 + (1 + (fuel + 3)) by omega,
          exec_step_one s s1 _ _ hf0 hs0, exec_step_one s1 s2 _ _ hf1 hs1_step]
      simp only [bind_assoc, pure_bind, charge_eq, show 5 - 2 = 3 by decide]
      apply bind_congr; intro z; apply congrArg Pure.pure; cases z
      exact congrArg₂ (Execution.mk _ _) (by
        have : instructionCycles (.base (.ADDI .x28 .x10 (BitVec.ofNat 12 bi))) = 1 := rfl
        have : instructionCycles (.base (.BGEU .x28 .x7 (BitVec.ofNat 13 16))) = 1 := rfl
        dsimp only [Execution.charge]; omega) rfl

private theorem rb_byte_loop (s : MachineState) (base endPtr : Nat)
    (hpc : s.pc = wordPC 1237)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 base)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 endPtr)
    (hx31 : s.getReg .x31 = 0)
    (hfit : base + 8 ≤ MEM_CAP) (hend_fit : endPtr ≤ MEM_CAP) :
    let acc := (List.range 8).foldl (fun (a : Word) bi =>
      if base + bi < endPtr then
        a ||| ((s.getByte (BitVec.ofNat 64 (base + bi))).zeroExtend 64 <<< (8 * bi))
      else a) 0
    ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ 40 ∧
      t.pc = wordPC 1277 ∧
      t.getReg .x31 = acc ∧
      (∀ r, r ≠ .x28 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧
      ∀ fuel, execute cimg (40 + fuel) s false =
        (do let z ← execute cimg (fuel + (40 - cyc)) t false; pure (z.charge cyc 0)) := by
  have aux : ∀ n (hn : n ≤ 8),
      ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ 5 * n ∧
        t.pc = wordPC (1237 + 5 * n) ∧
        t.getReg .x31 = (List.range n).foldl (fun (a : Word) bi =>
          if base + bi < endPtr then
            a ||| ((s.getByte (BitVec.ofNat 64 (base + bi))).zeroExtend 64 <<< (8 * bi))
          else a) 0 ∧
        (∀ r, r ≠ .x28 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
        t.mem = s.mem ∧
        ∀ fuel, execute cimg (5 * n + fuel) s false =
          (do let z ← execute cimg (fuel + (5 * n - cyc)) t false; pure (z.charge cyc 0)) := by
    intro n hn; induction n with
    | zero =>
      refine ⟨s, 0, by decide, hpc, hx31, fun _ _ _ => rfl, rfl, fun fuel => ?_⟩
      simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_self, Nat.add_zero]
      have hid : (fun z : Execution => (Pure.pure (z.charge 0 0) : OracleComp World Execution)) = Pure.pure := by
        funext z; cases z; simp [Execution.charge]
      rw [hid, bind_pure]
    | succ n ih =>
      obtain ⟨u, c1, hc1, upc, ux31, ureg, umem, urun⟩ := ih (by omega)
      have hx10_u : u.getReg .x10 = BitVec.ofNat 64 base := (ureg .x10 (by decide) (by decide)).trans hx10
      have hx7_u : u.getReg .x7 = BitVec.ofNat 64 endPtr := (ureg .x7 (by decide) (by decide)).trans hx7
      obtain ⟨t, c2, hc2, tpc, tx31, treg, tmem, trun⟩ :=
        rb_byte_step u n (by omega) base endPtr _ upc hx10_u hx7_u ux31 (by omega) hend_fit
      have hbyte_u : u.getByte (BitVec.ofNat 64 (base + n)) = s.getByte (BitVec.ofNat 64 (base + n)) := by
        unfold MachineState.getByte MachineState.getMem; rw [umem]
      refine ⟨t, c1 + c2, by omega, tpc, ?_, ?_, tmem.trans umem, fun fuel => ?_⟩
      · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simpa only [hbyte_u] using tx31
      · intro r h28 h31; exact (treg r h28 h31).trans (ureg r h28 h31)
      · rw [show 5 * (n + 1) + fuel = 5 * n + (5 + fuel) by omega, urun (5 + fuel),
            show 5 + fuel + (5 * n - c1) = 5 + (fuel + (5 * n - c1)) by omega, trun (fuel + (5 * n - c1))]
        simp only [bind_assoc, pure_bind, charge_eq,
          show fuel + (5 * n - c1) + (5 - c2) = fuel + (5 * (n + 1) - (c1 + c2)) by omega]
  exact aux 8 (le_refl _)

#print axioms readBitsWord_eq_natOfBits
#print axioms skip_l2_run
#print axioms reject_run
#print axioms rb_byte_step
#print axioms rb_byte_loop


/-! ### `read_bits_fail_run` & `read_bits_ok_run` (`ch[1224..1294)`) -/

theorem se13_ofNat_lt (n : Nat) (hn : n < 4096) :
    signExtend13 (BitVec.ofNat 13 n) = BitVec.ofNat 64 n := by
  unfold signExtend13
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hmsb : (BitVec.ofNat 13 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hmsb]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 13)]

theorem wordPC_add_words (i k : Nat) (hi : 4096 + 4 * (i + k) < 2 ^ 64) :
    wordPC i + BitVec.ofNat 64 (4 * k) = wordPC (i + k) := by
  unfold wordPC
  rw [← BitVec.ofNat_add]
  congr 1; omega

theorem state_buf_off_valid (off : Nat) (hoff : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) :
    let a := BitVec.ofNat 64 STATE_BUF + signExtend12 (BitVec.ofNat 12 off)
    a = BitVec.ofNat 64 (STATE_BUF + off) ∧ a.toNat % 8 = 0 ∧ a.toNat + 8 ≤ MEM_CAP := by
  have hlt : off < 2048 := by rcases hoff with rfl | rfl | rfl | rfl <;> omega
  have heq : BitVec.ofNat 64 STATE_BUF + signExtend12 (BitVec.ofNat 12 off) =
      BitVec.ofNat 64 (STATE_BUF + off) := by
    rw [se12_ofNat_lt off hlt, ← BitVec.ofNat_add]
  have hto : (BitVec.ofNat 64 (STATE_BUF + off)).toNat = STATE_BUF + off := by
    rw [BitVec.toNat_ofNat]
    unfold STATE_BUF; rcases hoff with rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, hto]; unfold STATE_BUF; rcases hoff with rfl | rfl | rfl | rfl <;> norm_num
  · rw [heq, hto]; unfold STATE_BUF MEM_CAP; rcases hoff with rfl | rfl | rfl | rfl <;> norm_num

theorem getByte_setMem_of_ne_dword (s : MachineState) (a v k : Word)
    (hne : alignToDword k ≠ a) :
    (s.setMem a v).getByte k = s.getByte k := by
  unfold MachineState.getByte
  rw [MachineState.getMem_setMem_ne hne]

private theorem rb_prefix_run (s : MachineState) (streamBase bitPos w proofBase proofLen : Nat)
    (hpc : s.pc = wordPC 1224)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 w)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hxs : s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase)
    (hxb : s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 bitPos)
    (hbw_lt : bitPos + w + 7 < 2 ^ 64)
    (hsb_lt : streamBase + (bitPos + w + 7) / 8 < 2 ^ 64)
    (hend_lt : proofBase + proofLen < 2 ^ 64)
    (hs_lt : streamBase < 2 ^ 64) :
    ∃ u : MachineState,
      u.pc = wordPC 1233 ∧
      u.getReg .x30 = BitVec.ofNat 64 STATE_BUF ∧
      u.getReg .x28 = BitVec.ofNat 64 streamBase ∧
      u.getReg .x29 = BitVec.ofNat 64 bitPos ∧
      u.getReg .x10 = BitVec.ofNat 64 (bitPos + w) ∧
      u.getReg .x12 = BitVec.ofNat 64 (streamBase + (bitPos + w + 7) / 8) ∧
      u.getReg .x7 = BitVec.ofNat 64 (proofBase + proofLen) ∧
      (∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → u.getReg r = s.getReg r) ∧
      (∀ a, u.getMem a = (s.setMem (BitVec.ofNat 64 (STATE_BUF + 16)) (BitVec.ofNat 64 (bitPos + w))).getMem a) ∧
      ∀ fuel, execute cimg (9 + fuel) s false =
        (do let z ← execute cimg fuel u false; pure (z.charge 9 0)) := by
  let s1 := execInstrBr s (.LUI .x30 (BitVec.ofNat 20 86))
  let s2 := execInstrBr s1 (.LD .x28 .x30 (BitVec.ofNat 12 8))
  let s3 := execInstrBr s2 (.LD .x29 .x30 (BitVec.ofNat 12 16))
  let s4 := execInstrBr s3 (.ADD .x10 .x29 .x14)
  let s5 := execInstrBr s4 (.SD .x30 .x10 (BitVec.ofNat 12 16))
  let s6 := execInstrBr s5 (.ADDI .x12 .x10 (BitVec.ofNat 12 7))
  let s7 := execInstrBr s6 (.SRLI .x12 .x12 (BitVec.ofNat 6 3))
  let s8 := execInstrBr s7 (.ADD .x12 .x28 .x12)
  let s9 := execInstrBr s8 (.ADD .x7 .x15 .x17)
  have p1 : s1.pc = wordPC 1225 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 1226 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have p3 : s3.pc = wordPC 1227 := by dsimp only [s3, execInstrBr]; rw [pc_setPC, p2, wordPC_add4]
  have p4 : s4.pc = wordPC 1228 := by dsimp only [s4, execInstrBr]; rw [pc_setPC, p3, wordPC_add4]
  have p5 : s5.pc = wordPC 1229 := by dsimp only [s5, execInstrBr]; rw [pc_setPC, p4, wordPC_add4]
  have p6 : s6.pc = wordPC 1230 := by dsimp only [s6, execInstrBr]; rw [pc_setPC, p5, wordPC_add4]
  have p7 : s7.pc = wordPC 1231 := by dsimp only [s7, execInstrBr]; rw [pc_setPC, p6, wordPC_add4]
  have p8 : s8.pc = wordPC 1232 := by dsimp only [s8, execInstrBr]; rw [pc_setPC, p7, wordPC_add4]
  have p9 : s9.pc = wordPC 1233 := by dsimp only [s9, execInstrBr]; rw [pc_setPC, p8, wordPC_add4]
  have hb8 := state_buf_off_valid 8 (Or.inr (Or.inl rfl))
  have hb16 := state_buf_off_valid 16 (Or.inr (Or.inr (Or.inl rfl)))
  have h30_1 : s1.getReg .x30 = BitVec.ofNat 64 STATE_BUF := lui_86_eq s
  have h28_2 : s2.getReg .x28 = BitVec.ofNat 64 streamBase := by
    dsimp only [s2, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), h30_1, hb8.1]
    exact hxs
  have h30_2 : s2.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [s2, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x28), h30_1]
  have h29_3 : s3.getReg .x29 = BitVec.ofNat 64 bitPos := by
    dsimp only [s3, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), h30_2, hb16.1]
    exact hxb
  have h30_3 : s3.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [s3, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x29), h30_2]
  have h28_3 : s3.getReg .x28 = BitVec.ofNat 64 streamBase := by
    dsimp only [s3, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x29), h28_2]
  have h14_3 : s3.getReg .x14 = BitVec.ofNat 64 w := by
    dsimp only [s3, s2, s1, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x14 ≠ .x29),
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x14 ≠ .x28),
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x14 ≠ .x30), hx14]
  have h10_4 : s4.getReg .x10 = BitVec.ofNat 64 (bitPos + w) := by
    dsimp only [s4, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0), h29_3, h14_3, ← BitVec.ofNat_add]
  have h30_4 : s4.getReg .x30 = BitVec.ofNat 64 STATE_BUF := by
    dsimp only [s4, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x10), h30_3]
  have h29_4 : s4.getReg .x29 = BitVec.ofNat 64 bitPos := by
    dsimp only [s4, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x10), h29_3]
  have h28_4 : s4.getReg .x28 = BitVec.ofNat 64 streamBase := by
    dsimp only [s4, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x10), h28_3]
  have h12_6 : s6.getReg .x12 = BitVec.ofNat 64 (bitPos + w + 7) := by
    dsimp only [s6, s5, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0),
        getReg_setPC_eq, getReg_setMem_eq, h10_4, se12_ofNat_lt 7 (by omega), ← BitVec.ofNat_add]
  have h12_7 : s7.getReg .x12 = BitVec.ofNat 64 ((bitPos + w + 7) / 8) := by
    dsimp only [s7, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0), h12_6]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show 3 % 2 ^ 6 = 3 by norm_num,
        Nat.mod_eq_of_lt (by omega : bitPos + w + 7 < 2 ^ 64),
        Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 by norm_num]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (bitPos + w + 7) / 8 < 2 ^ 64)]
  have h28_7 : s7.getReg .x28 = BitVec.ofNat 64 streamBase := by
    dsimp only [s7, s6, s5, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x12),
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x12),
        getReg_setPC_eq, getReg_setMem_eq, h28_4]
  have h12_8 : s8.getReg .x12 = BitVec.ofNat 64 (streamBase + (bitPos + w + 7) / 8) := by
    dsimp only [s8, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0), h28_7, h12_7, ← BitVec.ofNat_add]
  have h15_8 : s8.getReg .x15 = BitVec.ofNat 64 proofBase := by
    dsimp only [s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr]
    simp only [getReg_setPC_eq, getReg_setMem_eq,
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x15 ≠ .x12),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x15 ≠ .x10),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x15 ≠ .x29),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x15 ≠ .x28),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x15 ≠ .x30), hx15]
  have h17_8 : s8.getReg .x17 = BitVec.ofNat 64 proofLen := by
    dsimp only [s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr]
    simp only [getReg_setPC_eq, getReg_setMem_eq,
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x17 ≠ .x12),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x17 ≠ .x10),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x17 ≠ .x29),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x17 ≠ .x28),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x17 ≠ .x30), hx17]
  have h7_9 : s9.getReg .x7 = BitVec.ofNat 64 (proofBase + proofLen) := by
    dsimp only [s9, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), h15_8, h17_8, ← BitVec.ofNat_add]
  have hmem9 : ∀ a, s9.getMem a =
      (s.setMem (BitVec.ofNat 64 (STATE_BUF + 16)) (BitVec.ofNat 64 (bitPos + w))).getMem a := by
    intro a
    dsimp only [s9, s8, s7, s6, s5, execInstrBr]
    rw [getMem_setPC_eq, getMem_setReg_eq, getMem_setPC_eq, getMem_setReg_eq,
        getMem_setPC_eq, getMem_setReg_eq, getMem_setPC_eq, getMem_setReg_eq,
        getMem_setPC_eq, h30_4, hb16.1, h10_4]
    have h4 : s4.mem = s.mem := by
      dsimp only [s4, s3, s2, s1, execInstrBr]
      simp only [mem_setPC, mem_setReg]
    simp only [MachineState.getMem, MachineState.setMem, h4]
  refine ⟨s9, p9, ?_, ?_, ?_, ?_, ?_, h7_9, ?_, hmem9, fun fuel => ?_⟩
  · dsimp only [s9, s8, s7, s6, s5, execInstrBr]
    simp only [getReg_setPC_eq, getReg_setMem_eq,
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x7),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x30 ≠ .x12), h30_4]
  · dsimp only [s9, s8, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x7),
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x12), h28_7]
  · dsimp only [s9, s8, s7, s6, s5, execInstrBr]
    simp only [getReg_setPC_eq, getReg_setMem_eq,
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x7),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x12), h29_4]
  · dsimp only [s9, s8, s7, s6, s5, execInstrBr]
    simp only [getReg_setPC_eq, getReg_setMem_eq,
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x7),
      getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x12), h10_4]
  · dsimp only [s9, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x7), h12_8]
  · intro r h7 h10 h12 h28 h29 h30
    dsimp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr]
    simp only [getReg_setPC_eq, getReg_setMem_eq,
      getReg_setReg_ne _ _ _ _ h7, getReg_setReg_ne _ _ _ _ h12,
      getReg_setReg_ne _ _ _ _ h10, getReg_setReg_ne _ _ _ _ h29,
      getReg_setReg_ne _ _ _ _ h28, getReg_setReg_ne _ _ _ _ h30]
  · have f0 := fetch_readBitsInstrs 0 (by decide) s hpc
    have f1 := fetch_readBitsInstrs 1 (by decide) s1 p1
    have f2 := fetch_readBitsInstrs 2 (by decide) s2 p2
    have f3 := fetch_readBitsInstrs 3 (by decide) s3 p3
    have f4 := fetch_readBitsInstrs 4 (by decide) s4 p4
    have f5 := fetch_readBitsInstrs 5 (by decide) s5 p5
    have f6 := fetch_readBitsInstrs 6 (by decide) s6 p6
    have f7 := fetch_readBitsInstrs 7 (by decide) s7 p7
    have f8 := fetch_readBitsInstrs 8 (by decide) s8 p8
    have r0 := exec_step_one s s1 _ (8 + fuel) f0 (ord_lui s _ _)
    have r1 := exec_step_one s1 s2 _ (7 + fuel) f1 (ord_ld s1 _ _ _ (by rw [h30_1]; exact hb8.2.1) (by rw [h30_1]; exact hb8.2.2))
    have r2 := exec_step_one s2 s3 _ (6 + fuel) f2 (ord_ld s2 _ _ _ (by rw [h30_2]; exact hb16.2.1) (by rw [h30_2]; exact hb16.2.2))
    have r3 := exec_step_one s3 s4 _ (5 + fuel) f3 (ord_add s3 _ _ _)
    have r4 := exec_step_one s4 s5 _ (4 + fuel) f4 (ord_sd s4 _ _ _ (by rw [h30_4]; exact hb16.2.1) (by rw [h30_4]; exact hb16.2.2))
    have r5 := exec_step_one s5 s6 _ (3 + fuel) f5 (ord_addi s5 _ _ _)
    have r6 := exec_step_one s6 s7 _ (2 + fuel) f6 (ord_srli s6 _ _ _)
    have r7 := exec_step_one s7 s8 _ (1 + fuel) f7 (ord_add s7 _ _ _)
    have r8 := exec_step_one s8 s9 _ fuel f8 (ord_add s8 _ _ _)
    rw [show 9 + fuel = 1 + (8 + fuel) by omega, r0, show 8 + fuel = 1 + (7 + fuel) by omega, r1,
        show 7 + fuel = 1 + (6 + fuel) by omega, r2, show 6 + fuel = 1 + (5 + fuel) by omega, r3,
        show 5 + fuel = 1 + (4 + fuel) by omega, r4, show 4 + fuel = 1 + (3 + fuel) by omega, r5,
        show 3 + fuel = 1 + (2 + fuel) by omega, r6, show 2 + fuel = 1 + (1 + fuel) by omega, r7,
        show 1 + fuel = 1 + fuel by rfl, r8]
    simp only [bind_assoc, pure_bind, charge_eq]
    have hcyc : instructionCycles (.base (readBitsInstrs.getD 0 .EBREAK)) +
        (instructionCycles (.base (readBitsInstrs.getD 1 .EBREAK)) +
        (instructionCycles (.base (readBitsInstrs.getD 2 .EBREAK)) +
        (instructionCycles (.base (readBitsInstrs.getD 3 .EBREAK)) +
        (instructionCycles (.base (readBitsInstrs.getD 4 .EBREAK)) +
        (instructionCycles (.base (readBitsInstrs.getD 5 .EBREAK)) +
        (instructionCycles (.base (readBitsInstrs.getD 6 .EBREAK)) +
        (instructionCycles (.base (readBitsInstrs.getD 7 .EBREAK)) +
         instructionCycles (.base (readBitsInstrs.getD 8 .EBREAK))))))))) = 9 := by
      rfl
    rw [hcyc]

theorem read_bits_fail_run (s : MachineState) (streamBase bitPos w proofBase proofLen : Nat)
    (hpc : s.pc = wordPC 1224)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 w)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hxs : s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase)
    (hxb : s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 bitPos)
    (hbw_lt : bitPos + w + 7 < 2 ^ 64)
    (hsb_lt : streamBase + (bitPos + w + 7) / 8 < 2 ^ 64)
    (hend_lt : proofBase + proofLen < 2 ^ 64)
    (hs_lt : streamBase < 2 ^ 64)
    (hfail : proofBase + proofLen < streamBase + (bitPos + w + 7) / 8)
    (fuel : Nat) :
    ∃ z : Execution, execute cimg (13 + fuel) s false = pure z ∧
      z.exit = .failure ∧ z.cycles = 13 ∧ z.oracleCalls = 0 := by
  obtain ⟨u, upc, _, _, _, _, hx12, hx7, _, _, hpre⟩ :=
    rb_prefix_run s streamBase bitPos w proofBase proofLen hpc hx14 hx15 hx17 hxs hxb hbw_lt hsb_lt hend_lt hs_lt
  have hf9 := fetch_readBitsInstrs 9 (by decide) u upc
  let u1 := execInstrBr u (.BLTU .x7 .x12 (BitVec.ofNat 13 244))
  have hlt : (u.getReg .x7).ult (u.getReg .x12) = true := by
    simp only [BitVec.ult, hx7, hx12, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hend_lt, Nat.mod_eq_of_lt hsb_lt, decide_eq_true_eq]
    exact hfail
  have hp1 : u1.pc = wordPC 1294 := by
    dsimp only [u1, execInstrBr]
    rw [ite_eq_left hlt, pc_setPC, upc, se13_ofNat_lt 244 (by omega)]
    exact wordPC_add_words 1233 61 (by norm_num)
  have hrej := reject_run u1 hp1 fuel
  have hstep := exec_step_one u u1 _ (3 + fuel) hf9 (ord_bltu u _ _ _)
  have hc9 : instructionCycles (.base (readBitsInstrs.getD 9 .EBREAK)) = 1 := rfl
  refine ⟨⟨.failure, ((u1.setReg .x5 1).setReg .x10 1).setPC (wordPC 1296), 13, 0⟩, ?_, rfl, rfl, rfl⟩
  rw [show 13 + fuel = 9 + (1 + (3 + fuel)) by omega, hpre (1 + (3 + fuel)), hstep, hrej]
  simp only [bind_assoc, pure_bind, charge_eq, hc9, Nat.add_zero]
  rfl

theorem alignToDword_ne_of_ge (k st : Nat) (hklt : k < 2 ^ 64) (hst : st + 8 ≤ k) (hst_al : st % 8 = 0) :
    alignToDword (BitVec.ofNat 64 k) ≠ BitVec.ofNat 64 st := by
  intro heq
  have hdiv : ∀ (x : Nat), x < 2 ^ 64 → ((alignToDword (BitVec.ofNat 64 x)) >>> 3).toNat = x / 8 := by
    intro x hx
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.toNat_ushiftRight, Nat.testBit_shiftRight]
    unfold alignToDword
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.testBit_and,
        show x / 8 = x >>> 3 from (Nat.shiftRight_eq_div_pow x 3).symm, Nat.testBit_shiftRight]
    by_cases hi : 3 + i < 64
    · have hmask : (~~~(7#64)).toNat.testBit (3 + i) = true := by
        have hm : (~~~(7#64)) = BitVec.ofNat 64 (2 ^ 64 - 8) :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_not]; norm_num)
        have h7 : (2 ^ 64 - 8) = (2 ^ 61 - 1) <<< 3 := by norm_num
        rw [hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by norm_num), h7,
            Nat.testBit_shiftLeft, decide_eq_true (by omega : 3 ≤ 3 + i), Bool.true_and,
            show 3 + i - 3 = i by omega, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      rw [hmask, Bool.and_true]
    · have hx0 : x.testBit (3 + i) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hx0, Bool.false_and]
  have hst_al_eq : alignToDword (BitVec.ofNat 64 st) = BitVec.ofNat 64 st := by
    apply BitVec.eq_of_toNat_eq
    unfold alignToDword
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : st < 2 ^ 64)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 3
    · have h0 : st.testBit i = false := by
        rw [show st = (st / 8) <<< 3 by omega, Nat.testBit_shiftLeft,
            decide_eq_false (by omega), Bool.false_and]
      rw [h0, Bool.false_and]
    · by_cases hi64 : i < 64
      · have hm : (~~~(7#64)) = BitVec.ofNat 64 (2 ^ 64 - 8) :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_not]; norm_num)
        have h7 : (2 ^ 64 - 8) = (2 ^ 61 - 1) <<< 3 := by norm_num
        rw [hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by norm_num), h7,
            Nat.testBit_shiftLeft, decide_eq_true (by omega : 3 ≤ i), Bool.true_and,
            Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : i - 3 < 61), Bool.and_true]
      · have h0 : st.testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : st < 2 ^ 64) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [h0, Bool.false_and]
  have h3 : (alignToDword (BitVec.ofNat 64 k)) >>> 3 = (alignToDword (BitVec.ofNat 64 st)) >>> 3 := by
    rw [hst_al_eq]; exact congrArg (fun a : Word => a >>> 3) heq
  have ht := congrArg BitVec.toNat h3
  rw [hdiv k hklt, hdiv st (by omega)] at ht
  omega

private theorem rb_instr_cyc (j : Nat) (hj : j < 70) :
    instructionCycles (.base (readBitsInstrs.getD j .EBREAK)) = 1 := by
  interval_cases j <;> rfl

private theorem rb_mid_run (w4 : MachineState) (base endPtr bitOff w : Nat) (acc0 : Word)
    (hbyte8 : base + 8 < endPtr → w4.getByte (BitVec.ofNat 64 (base + 8)) = w4.getByte (BitVec.ofNat 64 (base + 8)))
    (hpc : w4.pc = wordPC 1281)
    (hx7 : w4.getReg .x7 = BitVec.ofNat 64 endPtr)
    (hx10 : w4.getReg .x10 = BitVec.ofNat 64 base)
    (hx12 : w4.getReg .x12 = BitVec.ofNat 64 (bitOff + w))
    (hx28 : w4.getReg .x28 = BitVec.ofNat 64 bitOff)
    (hx29 : w4.getReg .x29 = BitVec.ofNat 64 64)
    (hx31 : w4.getReg .x31 = acc0 >>> bitOff)
    (hbo : bitOff < 8) (hw1 : 1 ≤ w) (hw64 : w ≤ 64)
    (hend_fit : endPtr + 8 ≤ MEM_CAP) (hbase_le : base ≤ endPtr) :
    let acc1 := if 64 < bitOff + w ∧ base + 8 < endPtr then
        (acc0 >>> bitOff) ||| ((w4.getByte (BitVec.ofNat 64 (base + 8))).zeroExtend 64 <<< (64 - bitOff))
      else acc0 >>> bitOff
    ∃ m : MachineState, ∃ c_mid : Nat, c_mid ≤ 7 ∧
      m.pc = wordPC 1288 ∧ m.getReg .x31 = acc1 ∧
      (∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → m.getReg r = w4.getReg r) ∧
      m.mem = w4.mem ∧
      ∀ fuel, execute cimg (7 + fuel) w4 false =
        (do let z ← execute cimg (fuel + (7 - c_mid)) m false; pure (z.charge c_mid 0)) := by
  let _ := hbyte8; let _ := hbase_le
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hend_lt : endPtr < 2 ^ 64 := by omega
  have f81 := fetch_readBitsInstrs 57 (by decide) w4 hpc
  let w5 := execInstrBr w4 (.BGEU .x29 .x12 (BitVec.ofNat 13 28))
  by_cases h64 : 64 < bitOff + w
  · have hnbge : ¬ (¬ (w4.getReg .x29).ult (w4.getReg .x12) = true) := by
      simp only [BitVec.ult, hx29, hx12, BitVec.toNat_ofNat,
        show 64 % 2 ^ 64 = 64 by norm_num, Nat.mod_eq_of_lt (by omega : bitOff + w < 2 ^ 64), decide_eq_true_eq]
      omega
    have hw5_pc : w5.pc = wordPC 1282 := by
      dsimp only [w5, execInstrBr]; rw [ite_eq_right hnbge, pc_setPC, hpc, wordPC_add4]
    let w6 := execInstrBr w5 (.ADDI .x12 .x10 (BitVec.ofNat 12 8))
    let w7 := execInstrBr w6 (.BGEU .x12 .x7 (BitVec.ofNat 13 20))
    have hw6_pc : w6.pc = wordPC 1283 := by dsimp only [w6, execInstrBr]; rw [pc_setPC, hw5_pc, wordPC_add4]
    have hw5_x10 : w5.getReg .x10 = BitVec.ofNat 64 base := by
      dsimp only [w5, execInstrBr]; rw [ite_eq_right hnbge, getReg_setPC_eq, hx10]
    have hw5_x7 : w5.getReg .x7 = BitVec.ofNat 64 endPtr := by
      dsimp only [w5, execInstrBr]; rw [ite_eq_right hnbge, getReg_setPC_eq, hx7]
    have hw6_x12 : w6.getReg .x12 = BitVec.ofNat 64 (base + 8) := by
      dsimp only [w6, execInstrBr]
      rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0), hw5_x10,
          se12_ofNat_lt 8 (by omega), ← BitVec.ofNat_add]
    have hw6_x7 : w6.getReg .x7 = BitVec.ofNat 64 endPtr := by
      dsimp only [w6, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x12), hw5_x7]
    have f82 := fetch_readBitsInstrs 58 (by decide) w5 hw5_pc
    have f83 := fetch_readBitsInstrs 59 (by decide) w6 hw6_pc
    by_cases hb8 : base + 8 < endPtr
    · have hnbge2 : ¬ (¬ (w6.getReg .x12).ult (w6.getReg .x7) = true) := by
        simp only [BitVec.ult, hw6_x12, hw6_x7, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : base + 8 < 2 ^ 64), Nat.mod_eq_of_lt hend_lt, decide_eq_true_eq]
        omega
      have hw7_pc : w7.pc = wordPC 1284 := by
        dsimp only [w7, execInstrBr]; rw [ite_eq_right hnbge2, pc_setPC, hw6_pc, wordPC_add4]
      have hw7_x12 : w7.getReg .x12 = BitVec.ofNat 64 (base + 8) := by
        dsimp only [w7, execInstrBr]; rw [ite_eq_right hnbge2, getReg_setPC_eq, hw6_x12]
      have haddr7 : w7.getReg .x12 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 (base + 8) := by
        rw [hw7_x12, se12_ofNat_lt 0 (by omega)]; simp
      have hm7 : w7.mem = w4.mem := by
        have h76 : w7.mem = w6.mem := by dsimp only [w7, execInstrBr]; rw [ite_eq_right hnbge2]; rfl
        have h54 : w5.mem = w4.mem := by dsimp only [w5, execInstrBr]; rw [ite_eq_right hnbge]; rfl
        exact h76.trans h54
      let w8 := execInstrBr w7 (.LBU .x12 .x12 (BitVec.ofNat 12 0))
      let w9 := execInstrBr w8 (.SUB .x28 .x29 .x28)
      let w10 := execInstrBr w9 (.SLL .x12 .x12 .x28)
      let w11 := execInstrBr w10 (.OR .x31 .x31 .x12)
      have hw8_pc : w8.pc = wordPC 1285 := by dsimp only [w8, execInstrBr]; rw [pc_setPC, hw7_pc, wordPC_add4]
      have hw9_pc : w9.pc = wordPC 1286 := by dsimp only [w9, execInstrBr]; rw [pc_setPC, hw8_pc, wordPC_add4]
      have hw10_pc : w10.pc = wordPC 1287 := by dsimp only [w10, execInstrBr]; rw [pc_setPC, hw9_pc, wordPC_add4]
      have hw11_pc : w11.pc = wordPC 1288 := by dsimp only [w11, execInstrBr]; rw [pc_setPC, hw10_pc, wordPC_add4]
      have hw7_x29 : w7.getReg .x29 = BitVec.ofNat 64 64 := by
        have h1 : w7.getReg .x29 = w6.getReg .x29 := by dsimp only [w7, execInstrBr]; rw [ite_eq_right hnbge2]; rfl
        have h2 : w6.getReg .x29 = w5.getReg .x29 := by dsimp only [w6, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x12)]
        have h3 : w5.getReg .x29 = w4.getReg .x29 := by dsimp only [w5, execInstrBr]; rw [ite_eq_right hnbge]; rfl
        exact (h1.trans (h2.trans h3)).trans hx29
      have hw7_x28 : w7.getReg .x28 = BitVec.ofNat 64 bitOff := by
        have h1 : w7.getReg .x28 = w6.getReg .x28 := by dsimp only [w7, execInstrBr]; rw [ite_eq_right hnbge2]; rfl
        have h2 : w6.getReg .x28 = w5.getReg .x28 := by dsimp only [w6, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x12)]
        have h3 : w5.getReg .x28 = w4.getReg .x28 := by dsimp only [w5, execInstrBr]; rw [ite_eq_right hnbge]; rfl
        exact (h1.trans (h2.trans h3)).trans hx28
      have hw7_x31 : w7.getReg .x31 = acc0 >>> bitOff := by
        have h1 : w7.getReg .x31 = w6.getReg .x31 := by dsimp only [w7, execInstrBr]; rw [ite_eq_right hnbge2]; rfl
        have h2 : w6.getReg .x31 = w5.getReg .x31 := by dsimp only [w6, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x12)]
        have h3 : w5.getReg .x31 = w4.getReg .x31 := by dsimp only [w5, execInstrBr]; rw [ite_eq_right hnbge]; rfl
        exact (h1.trans (h2.trans h3)).trans hx31
      have hw8_x12 : w8.getReg .x12 = (w4.getByte (BitVec.ofNat 64 (base + 8))).zeroExtend 64 := by
        dsimp only [w8, execInstrBr]
        rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0), haddr7]
        simp only [MachineState.getByte, MachineState.getMem, hm7]
      have hw9_x28 : w9.getReg .x28 = BitVec.ofNat 64 (64 - bitOff) := by
        dsimp only [w9, w8, execInstrBr]
        rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0),
            getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x12), hw7_x29,
            getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x12), hw7_x28]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show 64 % 2 ^ 64 = 64 by norm_num, Nat.mod_eq_of_lt (by omega : bitOff < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 64 - bitOff < 2 ^ 64)]; omega
      have hw10_x12 : w10.getReg .x12 = (w4.getByte (BitVec.ofNat 64 (base + 8))).zeroExtend 64 <<< (64 - bitOff) := by
        have h12_9 : w9.getReg .x12 = (w4.getByte (BitVec.ofNat 64 (base + 8))).zeroExtend 64 := by
          dsimp only [w9, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x28), hw8_x12]
        dsimp only [w10, execInstrBr]
        rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0), h12_9, hw9_x28,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 - bitOff < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 64 - bitOff < 64)]
      have hw11_x31 : w11.getReg .x31 = (acc0 >>> bitOff) ||| ((w4.getByte (BitVec.ofNat 64 (base + 8))).zeroExtend 64 <<< (64 - bitOff)) := by
        have h31_10 : w10.getReg .x31 = acc0 >>> bitOff := by
          have ha : w10.getReg .x31 = w9.getReg .x31 := by dsimp only [w10, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x12)]
          have hb : w9.getReg .x31 = w8.getReg .x31 := by dsimp only [w9, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x28)]
          have hc : w8.getReg .x31 = w7.getReg .x31 := by dsimp only [w8, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x12)]
          exact (ha.trans (hb.trans hc)).trans hw7_x31
        dsimp only [w11, execInstrBr]
        rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0), h31_10, hw10_x12]
      refine ⟨w11, 7, le_refl _, hw11_pc, ?_, ?_, hm7, fun fuel => ?_⟩
      · simp only [h64, hb8, and_self, ite_true]; exact hw11_x31
      · intro r h12 h28 h29 h31
        have h1 : w11.getReg r = w10.getReg r := by dsimp only [w11, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h31]
        have h2 : w10.getReg r = w9.getReg r := by dsimp only [w10, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h12]
        have h3 : w9.getReg r = w8.getReg r := by dsimp only [w9, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h28]
        have h4 : w8.getReg r = w7.getReg r := by dsimp only [w8, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h12]
        have h5 : w7.getReg r = w6.getReg r := by dsimp only [w7, execInstrBr]; rw [ite_eq_right hnbge2]; rfl
        have h6 : w6.getReg r = w5.getReg r := by dsimp only [w6, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h12]
        have h7 : w5.getReg r = w4.getReg r := by dsimp only [w5, execInstrBr]; rw [ite_eq_right hnbge]; rfl
        exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))
      · have f84 := fetch_readBitsInstrs 60 (by decide) w7 hw7_pc
        have f85 := fetch_readBitsInstrs 61 (by decide) w8 hw8_pc
        have f86 := fetch_readBitsInstrs 62 (by decide) w9 hw9_pc
        have f87 := fetch_readBitsInstrs 63 (by decide) w10 hw10_pc
        have r0 := exec_step_one w4 w5 _ (6 + fuel) f81 (ord_bgeu w4 _ _ _)
        have r1 := exec_step_one w5 w6 _ (5 + fuel) f82 (ord_addi w5 _ _ _)
        have r2 := exec_step_one w6 w7 _ (4 + fuel) f83 (ord_bgeu w6 _ _ _)
        have r3 := exec_step_one w7 w8 _ (3 + fuel) f84 (ord_lbu w7 _ _ _ (by rw [haddr7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
        have r4 := exec_step_one w8 w9 _ (2 + fuel) f85 (ord_sub w8 _ _ _)
        have r5 := exec_step_one w9 w10 _ (1 + fuel) f86 (ord_sll w9 _ _ _)
        have r6 := exec_step_one w10 w11 _ fuel f87 (ord_or w10 _ _ _)
        rw [show 7 + fuel = 1 + (6 + fuel) by omega, r0,
            show 6 + fuel = 1 + (5 + fuel) by omega, r1,
            show 5 + fuel = 1 + (4 + fuel) by omega, r2,
            show 4 + fuel = 1 + (3 + fuel) by omega, r3,
            show 3 + fuel = 1 + (2 + fuel) by omega, r4,
            show 2 + fuel = 1 + (1 + fuel) by omega, r5,
            show 1 + fuel = 1 + fuel by rfl, r6]
        simp only [bind_assoc, pure_bind, charge_eq, Nat.sub_self, Nat.add_zero,
          rb_instr_cyc 57 (by decide), rb_instr_cyc 58 (by decide), rb_instr_cyc 59 (by decide),
          rb_instr_cyc 60 (by decide), rb_instr_cyc 61 (by decide), rb_instr_cyc 62 (by decide),
          rb_instr_cyc 63 (by decide)]
    · have hbge2 : ¬ (w6.getReg .x12).ult (w6.getReg .x7) = true := by
        simp only [BitVec.ult, hw6_x12, hw6_x7, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : base + 8 < 2 ^ 64), Nat.mod_eq_of_lt hend_lt, decide_eq_true_eq]
        omega
      have hw7_pc : w7.pc = wordPC 1288 := by
        dsimp only [w7, execInstrBr]; rw [ite_eq_left hbge2, pc_setPC, hw6_pc, se13_ofNat_lt 20 (by omega)]
        exact wordPC_add_words 1283 5 (by norm_num)
      refine ⟨w7, 3, by decide, hw7_pc, ?_, ?_, ?_, fun fuel => ?_⟩
      · simp only [hb8, and_false, ite_false]
        have h1 : w7.getReg .x31 = w6.getReg .x31 := by dsimp only [w7, execInstrBr]; rw [ite_eq_left hbge2]; rfl
        have h2 : w6.getReg .x31 = w5.getReg .x31 := by dsimp only [w6, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x12)]
        have h3 : w5.getReg .x31 = w4.getReg .x31 := by dsimp only [w5, execInstrBr]; rw [ite_eq_right hnbge]; rfl
        exact (h1.trans (h2.trans h3)).trans hx31
      · intro r h12 _ _ _
        have h1 : w7.getReg r = w6.getReg r := by dsimp only [w7, execInstrBr]; rw [ite_eq_left hbge2]; rfl
        have h2 : w6.getReg r = w5.getReg r := by dsimp only [w6, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h12]
        have h3 : w5.getReg r = w4.getReg r := by dsimp only [w5, execInstrBr]; rw [ite_eq_right hnbge]; rfl
        exact h1.trans (h2.trans h3)
      · have h1 : w7.mem = w6.mem := by dsimp only [w7, execInstrBr]; rw [ite_eq_left hbge2]; rfl
        have h3 : w5.mem = w4.mem := by dsimp only [w5, execInstrBr]; rw [ite_eq_right hnbge]; rfl
        exact h1.trans h3
      · have r0 := exec_step_one w4 w5 _ (6 + fuel) f81 (ord_bgeu w4 _ _ _)
        have r1 := exec_step_one w5 w6 _ (5 + fuel) f82 (ord_addi w5 _ _ _)
        have r2 := exec_step_one w6 w7 _ (4 + fuel) f83 (ord_bgeu w6 _ _ _)
        rw [show 7 + fuel = 1 + (6 + fuel) by omega, r0,
            show 6 + fuel = 1 + (5 + fuel) by omega, r1,
            show 5 + fuel = 1 + (4 + fuel) by omega, r2,
            show 4 + fuel = fuel + (7 - 3) by omega]
        simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
          rb_instr_cyc 57 (by decide), rb_instr_cyc 58 (by decide), rb_instr_cyc 59 (by decide)]
  · have hbge : ¬ (w4.getReg .x29).ult (w4.getReg .x12) = true := by
      simp only [BitVec.ult, hx29, hx12, BitVec.toNat_ofNat,
        show 64 % 2 ^ 64 = 64 by norm_num, Nat.mod_eq_of_lt (by omega : bitOff + w < 2 ^ 64), decide_eq_true_eq]
      omega
    have hw5_pc : w5.pc = wordPC 1288 := by
      dsimp only [w5, execInstrBr]; rw [ite_eq_left hbge, pc_setPC, hpc, se13_ofNat_lt 28 (by omega)]
      exact wordPC_add_words 1281 7 (by norm_num)
    refine ⟨w5, 1, by decide, hw5_pc, ?_, ?_, ?_, fun fuel => ?_⟩
    · simp only [h64, false_and, ite_false]
      dsimp only [w5, execInstrBr]; rw [ite_eq_left hbge, getReg_setPC_eq, hx31]
    · intro r _ _ _ _; dsimp only [w5, execInstrBr]; rw [ite_eq_left hbge, getReg_setPC_eq]
    · dsimp only [w5, execInstrBr]; rw [ite_eq_left hbge]; rfl
    · have r0 := exec_step_one w4 w5 _ (6 + fuel) f81 (ord_bgeu w4 _ _ _)
      rw [show 7 + fuel = 1 + (6 + fuel) by omega, r0, show 6 + fuel = fuel + (7 - 1) by omega]
      simp only [rb_instr_cyc 57 (by decide)]

private theorem rb_tail_run (m : MachineState) (w retIdx : Nat) (acc1 : Word)
    (hpc : m.pc = wordPC 1288)
    (hx1 : m.getReg .x1 = wordPC retIdx)
    (hx14 : m.getReg .x14 = BitVec.ofNat 64 w)
    (hx31 : m.getReg .x31 = acc1)
    (hw1 : 1 ≤ w) (hw64 : w ≤ 64)
    (hret_fit : 4096 + 4 * retIdx < 2 ^ 64) :
    ∃ t : MachineState, ∃ c_tail : Nat, c_tail ≤ 6 ∧
      t.pc = wordPC retIdx ∧
      t.getReg .x31 = (if w = 64 then acc1 else (acc1 <<< (64 - w)) >>> (64 - w)) ∧
      (∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → t.getReg r = m.getReg r) ∧
      t.mem = m.mem ∧
      ∀ fuel, execute cimg (6 + fuel) m false =
        (do let z ← execute cimg (fuel + (6 - c_tail)) t false; pure (z.charge c_tail 0)) := by
  let z1 := execInstrBr m (.ADDI .x29 .x0 (BitVec.ofNat 12 64))
  let z2 := execInstrBr z1 (.BEQ .x14 .x29 (BitVec.ofNat 13 16))
  have hz1_pc : z1.pc = wordPC 1289 := by dsimp only [z1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have hz1_x29 : z1.getReg .x29 = BitVec.ofNat 64 64 := by
    dsimp only [z1, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), se12_ofNat_lt 64 (by omega)]; rfl
  have hz1_x14 : z1.getReg .x14 = BitVec.ofNat 64 w := by
    dsimp only [z1, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x14 ≠ .x29), hx14]
  have hz1_x31 : z1.getReg .x31 = acc1 := by
    dsimp only [z1, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x29), hx31]
  have hz1_x1 : z1.getReg .x1 = wordPC retIdx := by
    dsimp only [z1, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ .x29), hx1]
  have hjalr_pc : ∀ st : MachineState, st.getReg .x1 = wordPC retIdx →
      (execInstrBr st (.JALR .x0 .x1 (BitVec.ofNat 12 0))).pc = wordPC retIdx := by
    intro st hx1'
    dsimp only [execInstrBr]; rw [pc_setPC, hx1', se12_ofNat_lt 0 (by omega), BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq; unfold wordPC
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hret_fit]
    have hmask : (~~~(1#64)) = BitVec.ofNat 64 (2 ^ 64 - 2) :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_not]; norm_num)
    rw [hmask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by norm_num)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi : i = 0
    · subst hi
      have h0 : (4096 + 4 * retIdx).testBit 0 = false := by
        rw [show 4096 + 4 * retIdx = (1024 + retIdx) <<< 2 by omega, Nat.testBit_shiftLeft]; simp
      rw [h0, Bool.false_and]
    · by_cases hi64 : i < 64
      · have h1 : (2 ^ 64 - 2).testBit i = true := by
          have : 2 ^ 64 - 2 = (2 ^ 63 - 1) <<< 1 := by norm_num
          rw [this, Nat.testBit_shiftLeft, decide_eq_true (by omega : 1 ≤ i), Bool.true_and,
              Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
        rw [h1, Bool.and_true]
      · have h0 : (4096 + 4 * retIdx).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hret_fit (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [h0, Bool.false_and]
  have f88 := fetch_readBitsInstrs 64 (by decide) m hpc
  have f89 := fetch_readBitsInstrs 65 (by decide) z1 hz1_pc
  by_cases hw_eq : w = 64
  · have heq : (z1.getReg .x14 == z1.getReg .x29) = true := beq_iff_eq.mpr (by rw [hz1_x14, hz1_x29, hw_eq])
    have hz2_pc : z2.pc = wordPC 1293 := by
      dsimp only [z2, execInstrBr]; rw [ite_eq_left heq, pc_setPC, hz1_pc, se13_ofNat_lt 16 (by omega)]
      exact wordPC_add_words 1289 4 (by norm_num)
    let z3 := execInstrBr z2 (.JALR .x0 .x1 (BitVec.ofNat 12 0))
    have hz2_x1 : z2.getReg .x1 = wordPC retIdx := by
      dsimp only [z2, execInstrBr]; rw [ite_eq_left heq, getReg_setPC_eq, hz1_x1]
    refine ⟨z3, 3, by decide, hjalr_pc z2 hz2_x1, ?_, ?_, ?_, fun fuel => ?_⟩
    · rw [ite_eq_left hw_eq]; dsimp only [z3, execInstrBr]
      rw [getReg_setPC_eq, show (z2.setReg .x0 _).getReg .x31 = z2.getReg .x31 by rfl]
      dsimp only [z2, execInstrBr]; rw [ite_eq_left heq, getReg_setPC_eq, hz1_x31]
    · intro r _ h29 _
      dsimp only [z3, execInstrBr]
      rw [getReg_setPC_eq, show (z2.setReg .x0 _).getReg r = z2.getReg r by rfl]
      have h2 : z2.getReg r = z1.getReg r := by dsimp only [z2, execInstrBr]; rw [ite_eq_left heq]; rfl
      have h1 : z1.getReg r = m.getReg r := by dsimp only [z1, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h29]
      exact h2.trans h1
    · have h3 : z3.mem = z2.mem := rfl
      have h2 : z2.mem = z1.mem := by dsimp only [z2, execInstrBr]; rw [ite_eq_left heq]; rfl
      exact h3.trans h2
    · have f93 := fetch_readBitsInstrs 69 (by decide) z2 hz2_pc
      have r0 := exec_step_one m z1 _ (5 + fuel) f88 (ord_addi m _ _ _)
      have r1 := exec_step_one z1 z2 _ (4 + fuel) f89 (ord_beq z1 _ _ _)
      have r2 := exec_step_one z2 z3 _ (3 + fuel) f93 (ord_jalr z2 _ _ _)
      rw [show 6 + fuel = 1 + (5 + fuel) by omega, r0,
          show 5 + fuel = 1 + (4 + fuel) by omega, r1,
          show 4 + fuel = 1 + (3 + fuel) by omega, r2,
          show 3 + fuel = fuel + (6 - 3) by omega]
      simp only [bind_assoc, pure_bind, charge_eq, Nat.add_zero,
        rb_instr_cyc 64 (by decide), rb_instr_cyc 65 (by decide), rb_instr_cyc 69 (by decide)]
  · have hne : ¬ ((z1.getReg .x14 == z1.getReg .x29) = true) := by
      rw [beq_iff_eq, hz1_x14, hz1_x29]; intro h; apply hw_eq
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 2 ^ 64)] at this
      simpa using this
    have hz2_pc : z2.pc = wordPC 1290 := by
      dsimp only [z2, execInstrBr]; rw [ite_eq_right hne, pc_setPC, hz1_pc, wordPC_add4]
    let z3 := execInstrBr z2 (.SUB .x28 .x29 .x14)
    let z4 := execInstrBr z3 (.SLL .x31 .x31 .x28)
    let z5 := execInstrBr z4 (.SRL .x31 .x31 .x28)
    let z6 := execInstrBr z5 (.JALR .x0 .x1 (BitVec.ofNat 12 0))
    have hz3_pc : z3.pc = wordPC 1291 := by dsimp only [z3, execInstrBr]; rw [pc_setPC, hz2_pc, wordPC_add4]
    have hz4_pc : z4.pc = wordPC 1292 := by dsimp only [z4, execInstrBr]; rw [pc_setPC, hz3_pc, wordPC_add4]
    have hz5_pc : z5.pc = wordPC 1293 := by dsimp only [z5, execInstrBr]; rw [pc_setPC, hz4_pc, wordPC_add4]
    have hz2_x29 : z2.getReg .x29 = BitVec.ofNat 64 64 := by dsimp only [z2, execInstrBr]; rw [ite_eq_right hne]; exact hz1_x29
    have hz2_x14 : z2.getReg .x14 = BitVec.ofNat 64 w := by dsimp only [z2, execInstrBr]; rw [ite_eq_right hne]; exact hz1_x14
    have hz3_x28 : z3.getReg .x28 = BitVec.ofNat 64 (64 - w) := by
      dsimp only [z3, execInstrBr]
      rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), hz2_x29, hz2_x14]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show 64 % 2 ^ 64 = 64 by norm_num, Nat.mod_eq_of_lt (by omega : w < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 64 - w < 2 ^ 64)]
      have hsub : (2 ^ 64 - w + 64) % 2 ^ 64 = 64 - w := by omega
      exact hsub
    have hz5_x31 : z5.getReg .x31 = (acc1 <<< (64 - w)) >>> (64 - w) := by
      have h31_3 : z3.getReg .x31 = acc1 := by
        have h2 : z2.getReg .x31 = acc1 := by dsimp only [z2, execInstrBr]; rw [ite_eq_right hne]; exact hz1_x31
        dsimp only [z3, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x28), h2]
      have h31_4 : z4.getReg .x31 = acc1 <<< (64 - w) := by
        dsimp only [z4, execInstrBr]
        rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0),
            h31_3, hz3_x28, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 - w < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 64 - w < 64)]
      have h28_4 : z4.getReg .x28 = BitVec.ofNat 64 (64 - w) := by
        dsimp only [z4, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x31), hz3_x28]
      dsimp only [z5, execInstrBr]
      rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0),
          h31_4, h28_4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 - w < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 64 - w < 64)]
    have hz5_x1 : z5.getReg .x1 = wordPC retIdx := by
      have h2 : z2.getReg .x1 = wordPC retIdx := by dsimp only [z2, execInstrBr]; rw [ite_eq_right hne]; exact hz1_x1
      dsimp only [z5, z4, z3, execInstrBr]
      rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ .x31),
          getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ .x31),
          getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x1 ≠ .x28), h2]
    refine ⟨z6, 6, le_refl _, hjalr_pc z5 hz5_x1, ?_, ?_, ?_, fun fuel => ?_⟩
    · rw [ite_eq_right hw_eq]; dsimp only [z6, execInstrBr]
      rw [getReg_setPC_eq, show (z5.setReg .x0 _).getReg .x31 = z5.getReg .x31 by rfl, hz5_x31]
    · intro r h28 h29 h31
      dsimp only [z6, execInstrBr]
      rw [getReg_setPC_eq, show (z5.setReg .x0 _).getReg r = z5.getReg r by rfl]
      have h2 : z2.getReg r = z1.getReg r := by dsimp only [z2, execInstrBr]; rw [ite_eq_right hne]; rfl
      have h1 : z1.getReg r = m.getReg r := by dsimp only [z1, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h29]
      dsimp only [z5, z4, z3, execInstrBr]
      rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h31,
          getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h31,
          getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h28, h2, h1]
    · have h2 : z2.mem = z1.mem := by dsimp only [z2, execInstrBr]; rw [ite_eq_right hne]; rfl
      exact h2
    · have f90 := fetch_readBitsInstrs 66 (by decide) z2 hz2_pc
      have f91 := fetch_readBitsInstrs 67 (by decide) z3 hz3_pc
      have f92 := fetch_readBitsInstrs 68 (by decide) z4 hz4_pc
      have f93 := fetch_readBitsInstrs 69 (by decide) z5 hz5_pc
      have r0 := exec_step_one m z1 _ (5 + fuel) f88 (ord_addi m _ _ _)
      have r1 := exec_step_one z1 z2 _ (4 + fuel) f89 (ord_beq z1 _ _ _)
      have r2 := exec_step_one z2 z3 _ (3 + fuel) f90 (ord_sub z2 _ _ _)
      have r3 := exec_step_one z3 z4 _ (2 + fuel) f91 (ord_sll z3 _ _ _)
      have r4 := exec_step_one z4 z5 _ (1 + fuel) f92 (ord_srl z4 _ _ _)
      have r5 := exec_step_one z5 z6 _ fuel f93 (ord_jalr z5 _ _ _)
      rw [show 6 + fuel = 1 + (5 + fuel) by omega, r0,
          show 5 + fuel = 1 + (4 + fuel) by omega, r1,
          show 4 + fuel = 1 + (3 + fuel) by omega, r2,
          show 3 + fuel = 1 + (2 + fuel) by omega, r3,
          show 2 + fuel = 1 + (1 + fuel) by omega, r4,
          show 1 + fuel = 1 + fuel by rfl, r5]
      simp only [bind_assoc, pure_bind, charge_eq, Nat.sub_self, Nat.add_zero,
        rb_instr_cyc 64 (by decide), rb_instr_cyc 65 (by decide), rb_instr_cyc 66 (by decide),
        rb_instr_cyc 67 (by decide), rb_instr_cyc 68 (by decide), rb_instr_cyc 69 (by decide)]

theorem read_bits_ok_run (s : MachineState) (streamBase bitPos w proofBase proofLen retIdx : Nat)
    (hpc : s.pc = wordPC 1224)
    (hx1 : s.getReg .x1 = wordPC retIdx)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 w)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 proofBase)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hxs : s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase)
    (hxb : s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 bitPos)
    (hw1 : 1 ≤ w) (hw64 : w ≤ 64)
    (hs_ge : STATE_BUF + 24 ≤ streamBase)
    (hbw_lt : bitPos + w + 7 < 2 ^ 64)
    (hend_fit : proofBase + proofLen + 8 ≤ MEM_CAP)
    (hok : streamBase + (bitPos + w + 7) / 8 ≤ proofBase + proofLen)
    (hret_fit : 4096 + 4 * retIdx < 2 ^ 64) :
    ∃ t : MachineState, ∃ cyc : Nat, cyc ≤ 70 ∧
      t.pc = wordPC retIdx ∧
      t.getReg .x31 = readBitsWord s streamBase bitPos w ∧
      (∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = (s.setMem (BitVec.ofNat 64 (STATE_BUF + 16)) (BitVec.ofNat 64 (bitPos + w))).getMem a) ∧
      ∀ fuel, execute cimg (70 + fuel) s false =
        (do let z ← execute cimg (fuel + (70 - cyc)) t false; pure (z.charge cyc 0)) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hend_lt : proofBase + proofLen < 2 ^ 64 := by omega
  have hsb_lt : streamBase + (bitPos + w + 7) / 8 < 2 ^ 64 := by omega
  have hbase_fit : streamBase + bitPos / 8 + 8 ≤ MEM_CAP := by omega
  have hs_lt : streamBase < 2 ^ 64 := by omega
  obtain ⟨u, upc, _, h28u, h29u, _, h12u, h7u, ureg, umem, hpre⟩ :=
    rb_prefix_run s streamBase bitPos w proofBase proofLen hpc hx14 hx15 hx17 hxs hxb hbw_lt hsb_lt hend_lt hs_lt
  let u1 := execInstrBr u (.BLTU .x7 .x12 (BitVec.ofNat 13 244))
  have hnlt : ¬ ((u.getReg .x7).ult (u.getReg .x12) = true) := by
    simp only [BitVec.ult, h7u, h12u, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hend_lt, Nat.mod_eq_of_lt hsb_lt, decide_eq_true_eq]
    omega
  have hp1 : u1.pc = wordPC 1234 := by
    dsimp only [u1, execInstrBr]; rw [ite_eq_right hnlt, pc_setPC, upc, wordPC_add4]
  let u2 := execInstrBr u1 (.SRLI .x10 .x29 (BitVec.ofNat 6 3))
  let u3 := execInstrBr u2 (.ADD .x10 .x28 .x10)
  let u4 := execInstrBr u3 (.ADDI .x31 .x0 (BitVec.ofNat 12 0))
  have hp2 : u2.pc = wordPC 1235 := by dsimp only [u2, execInstrBr]; rw [pc_setPC, hp1, wordPC_add4]
  have hp3 : u3.pc = wordPC 1236 := by dsimp only [u3, execInstrBr]; rw [pc_setPC, hp2, wordPC_add4]
  have hp4 : u4.pc = wordPC 1237 := by dsimp only [u4, execInstrBr]; rw [pc_setPC, hp3, wordPC_add4]
  have h10_2 : u2.getReg .x10 = BitVec.ofNat 64 (bitPos / 8) := by
    dsimp only [u2, u1, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0),
        ite_eq_right hnlt, getReg_setPC_eq, h29u]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        show (3#6).toNat = 3 by rfl, Nat.mod_eq_of_lt (by omega : bitPos < 2 ^ 64),
        Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 by norm_num,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bitPos / 8 < 2 ^ 64)]
  have h28_2 : u2.getReg .x28 = BitVec.ofNat 64 streamBase := by
    dsimp only [u2, u1, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x10),
        ite_eq_right hnlt, getReg_setPC_eq, h28u]
  have h10_4 : u4.getReg .x10 = BitVec.ofNat 64 (streamBase + bitPos / 8) := by
    dsimp only [u4, u3, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x10 ≠ .x31),
        getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x10 ≠ .x0),
        h28_2, h10_2, ← BitVec.ofNat_add]
  have h7_4 : u4.getReg .x7 = BitVec.ofNat 64 (proofBase + proofLen) := by
    dsimp only [u4, u3, u2, u1, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x31),
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x10),
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x7 ≠ .x10),
        ite_eq_right hnlt, getReg_setPC_eq, h7u]
  have h31_4 : u4.getReg .x31 = 0 := by
    dsimp only [u4, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0),
        se12_ofNat_lt 0 (by omega)]; rfl
  have hmem4 : u4.mem = u.mem := by
    dsimp only [u4, u3, u2, u1, execInstrBr]; rw [ite_eq_right hnlt]; rfl
  have hbyte4 : ∀ k, streamBase ≤ k → k < 2 ^ 64 →
      u4.getByte (BitVec.ofNat 64 k) = s.getByte (BitVec.ofNat 64 k) := by
    intro k hk hklt
    have hgu : u4.getByte (BitVec.ofNat 64 k) =
        (s.setMem (BitVec.ofNat 64 (STATE_BUF + 16)) (BitVec.ofNat 64 (bitPos + w))).getByte (BitVec.ofNat 64 k) := by
      unfold MachineState.getByte
      rw [show u4.getMem (alignToDword (BitVec.ofNat 64 k)) = u.getMem (alignToDword (BitVec.ofNat 64 k)) from
            by simp only [MachineState.getMem, hmem4], umem]
    rw [hgu]
    exact getByte_setMem_of_ne_dword s _ _ _ (alignToDword_ne_of_ge k (STATE_BUF + 16) hklt (by omega) (by unfold STATE_BUF; norm_num))
  obtain ⟨v, c_lp, hc_lp, vpc, vx31, vreg, vmem, vrun⟩ :=
    rb_byte_loop u4 (streamBase + bitPos / 8) (proofBase + proofLen) hp4 h10_4 h7_4 h31_4 hbase_fit (by omega)
  have u4_other : ∀ r, r ≠ .x10 → r ≠ .x31 → u4.getReg r = u.getReg r := by
    intro r h10 h31
    dsimp only [u4, u3, u2, u1, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h31,
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h10,
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h10,
        ite_eq_right hnlt, getReg_setPC_eq]
  have v_x29 : v.getReg .x29 = BitVec.ofNat 64 bitPos :=
    (vreg .x29 (by decide) (by decide)).trans ((u4_other .x29 (by decide) (by decide)).trans h29u)
  have v_x14 : v.getReg .x14 = BitVec.ofNat 64 w :=
    (vreg .x14 (by decide) (by decide)).trans ((u4_other .x14 (by decide) (by decide)).trans
      ((ureg .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx14))
  have v_x10 : v.getReg .x10 = BitVec.ofNat 64 (streamBase + bitPos / 8) :=
    (vreg .x10 (by decide) (by decide)).trans h10_4
  have v_x7 : v.getReg .x7 = BitVec.ofNat 64 (proofBase + proofLen) :=
    (vreg .x7 (by decide) (by decide)).trans h7_4
  have v_x1 : v.getReg .x1 = wordPC retIdx :=
    (vreg .x1 (by decide) (by decide)).trans ((u4_other .x1 (by decide) (by decide)).trans
      ((ureg .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx1))
  let base := streamBase + bitPos / 8
  let bitOff := bitPos % 8
  let acc0 := (List.range 8).foldl (fun (a : Word) bi =>
    if base + bi < proofBase + proofLen then
      a ||| ((s.getByte (BitVec.ofNat 64 (base + bi))).zeroExtend 64 <<< (8 * bi))
    else a) 0
  have hv_acc : v.getReg .x31 = acc0 := by
    rw [vx31]; congr 1; funext a bi
    by_cases hlt : base + bi < proofBase + proofLen
    · rw [ite_eq_left hlt, ite_eq_left hlt, hbyte4 (base + bi) (by omega) (by omega)]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
  let w1 := execInstrBr v (.ANDI .x28 .x29 (BitVec.ofNat 12 7))
  let w2 := execInstrBr w1 (.SRL .x31 .x31 .x28)
  let w3 := execInstrBr w2 (.ADD .x12 .x28 .x14)
  let w4 := execInstrBr w3 (.ADDI .x29 .x0 (BitVec.ofNat 12 64))
  have hw1_pc : w1.pc = wordPC 1278 := by dsimp only [w1, execInstrBr]; rw [pc_setPC, vpc, wordPC_add4]
  have hw2_pc : w2.pc = wordPC 1279 := by dsimp only [w2, execInstrBr]; rw [pc_setPC, hw1_pc, wordPC_add4]
  have hw3_pc : w3.pc = wordPC 1280 := by dsimp only [w3, execInstrBr]; rw [pc_setPC, hw2_pc, wordPC_add4]
  have hw4_pc : w4.pc = wordPC 1281 := by dsimp only [w4, execInstrBr]; rw [pc_setPC, hw3_pc, wordPC_add4]
  have hw1_x28 : w1.getReg .x28 = BitVec.ofNat 64 bitOff := by
    dsimp only [w1, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0), v_x29, se12_ofNat_lt 7 (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show 7 % 2 ^ 64 = 7 by norm_num, Nat.mod_eq_of_lt (by omega : bitPos < 2 ^ 64),
        show (7 : Nat) = 2 ^ 3 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (by omega : bitOff < 2 ^ 64)]
  have hw2_x31 : w2.getReg .x31 = acc0 >>> bitOff := by
    dsimp only [w2, w1, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x31 ≠ .x0),
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x28), hv_acc,
        getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0)]
    have h28 : v.getReg .x29 &&& signExtend12 (BitVec.ofNat 12 7) = BitVec.ofNat 64 bitOff := by
      have h := hw1_x28; dsimp only [w1, execInstrBr] at h
      rwa [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x28 ≠ .x0)] at h
    rw [h28, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bitOff < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : bitOff < 64)]
  have hw3_x12 : w3.getReg .x12 = BitVec.ofNat 64 (bitOff + w) := by
    have h28_2 : w2.getReg .x28 = BitVec.ofNat 64 bitOff := by
      dsimp only [w2, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x31), hw1_x28]
    have h14_2 : w2.getReg .x14 = BitVec.ofNat 64 w := by
      dsimp only [w2, w1, execInstrBr]
      rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x14 ≠ .x31),
          getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x14 ≠ .x28), v_x14]
    dsimp only [w3, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x12 ≠ .x0), h28_2, h14_2, ← BitVec.ofNat_add]
  have hw4_other : ∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → w4.getReg r = v.getReg r := by
    intro r h12 h28 h29 h31
    dsimp only [w4, w3, w2, w1, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h29,
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h12,
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h31,
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ h28]
  have hw4_x7 := (hw4_other .x7 (by decide) (by decide) (by decide) (by decide)).trans v_x7
  have hw4_x10 := (hw4_other .x10 (by decide) (by decide) (by decide) (by decide)).trans v_x10
  have hw4_x12 : w4.getReg .x12 = BitVec.ofNat 64 (bitOff + w) := by
    dsimp only [w4, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x12 ≠ .x29), hw3_x12]
  have hw4_x28 : w4.getReg .x28 = BitVec.ofNat 64 bitOff := by
    dsimp only [w4, w3, w2, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x29),
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x12),
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x28 ≠ .x31), hw1_x28]
  have hw4_x29 : w4.getReg .x29 = BitVec.ofNat 64 64 := by
    dsimp only [w4, execInstrBr]; rw [getReg_setPC_eq, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), se12_ofNat_lt 64 (by omega)]; rfl
  have hw4_x31 : w4.getReg .x31 = acc0 >>> bitOff := by
    dsimp only [w4, w3, execInstrBr]
    rw [getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x29),
        getReg_setPC_eq, getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x12), hw2_x31]
  have hw4_mem : w4.mem = u4.mem := vmem
  have hw4_byte8 : w4.getByte (BitVec.ofNat 64 (base + 8)) = s.getByte (BitVec.ofNat 64 (base + 8)) := by
    have : w4.getByte (BitVec.ofNat 64 (base + 8)) = u4.getByte (BitVec.ofNat 64 (base + 8)) := by
      simp only [MachineState.getByte, MachineState.getMem, hw4_mem]
    rw [this, hbyte4 (base + 8) (by omega) (by omega)]
  obtain ⟨m, c_mid, hc_mid, mpc, mx31, mreg, mmem, mrun⟩ :=
    rb_mid_run w4 base (proofBase + proofLen) bitOff w acc0 (fun _ => rfl)
      hw4_pc hw4_x7 hw4_x10 hw4_x12 hw4_x28 hw4_x29 hw4_x31 (by omega) hw1 hw64 hend_fit (by omega)
  have mx1 : m.getReg .x1 = wordPC retIdx :=
    (mreg .x1 (by decide) (by decide) (by decide) (by decide)).trans
      ((hw4_other .x1 (by decide) (by decide) (by decide) (by decide)).trans v_x1)
  have mx14 : m.getReg .x14 = BitVec.ofNat 64 w :=
    (mreg .x14 (by decide) (by decide) (by decide) (by decide)).trans
      ((hw4_other .x14 (by decide) (by decide) (by decide) (by decide)).trans v_x14)
  obtain ⟨t, c_tail, hc_tail, tpc, tx31, treg, tmem, trun⟩ :=
    rb_tail_run m w retIdx _ mpc mx1 mx14 mx31 hw1 hw64 hret_fit
  refine ⟨t, 9 + 4 + c_lp + 4 + c_mid + c_tail, by omega, tpc, ?_, ?_, ?_, fun fuel => ?_⟩
  · rw [tx31]; simp only [hw4_byte8]; unfold readBitsWord; dsimp only [base, bitOff, acc0]
    have hend_eq : (s.getReg .x15 + s.getReg .x17).toNat = proofBase + proofLen := by
      rw [hx15, hx17, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hend_lt]
    rw [hend_eq]
  · intro r h7 h10 h12 h28 h29 h30 h31
    exact (treg r h28 h29 h31).trans ((mreg r h12 h28 h29 h31).trans
      ((hw4_other r h12 h28 h29 h31).trans ((vreg r h28 h31).trans
        ((u4_other r h10 h31).trans (ureg r h7 h10 h12 h28 h29 h30)))))
  · intro a
    have hm : t.mem = u.mem := tmem.trans (mmem.trans (hw4_mem.trans hmem4))
    simp only [MachineState.getMem, hm]; exact umem a
  · have f9 := fetch_readBitsInstrs 9 (by decide) u upc
    have f10 := fetch_readBitsInstrs 10 (by decide) u1 hp1
    have f11 := fetch_readBitsInstrs 11 (by decide) u2 hp2
    have f12 := fetch_readBitsInstrs 12 (by decide) u3 hp3
    have f53 := fetch_readBitsInstrs 53 (by decide) v vpc
    have f54 := fetch_readBitsInstrs 54 (by decide) w1 hw1_pc
    have f55 := fetch_readBitsInstrs 55 (by decide) w2 hw2_pc
    have f56 := fetch_readBitsInstrs 56 (by decide) w3 hw3_pc
    have r9 := exec_step_one u u1 _ (60 + fuel) f9 (ord_bltu u _ _ _)
    have r10 := exec_step_one u1 u2 _ (59 + fuel) f10 (ord_srli u1 _ _ _)
    have r11 := exec_step_one u2 u3 _ (58 + fuel) f11 (ord_add u2 _ _ _)
    have r12 := exec_step_one u3 u4 _ (57 + fuel) f12 (ord_addi u3 _ _ _)
    have r53 := exec_step_one v w1 _ (16 + fuel + (40 - c_lp)) f53 (ord_andi v _ _ _)
    have r54 := exec_step_one w1 w2 _ (15 + fuel + (40 - c_lp)) f54 (ord_srl w1 _ _ _)
    have r55 := exec_step_one w2 w3 _ (14 + fuel + (40 - c_lp)) f55 (ord_add w2 _ _ _)
    have r56 := exec_step_one w3 w4 _ (13 + fuel + (40 - c_lp)) f56 (ord_addi w3 _ _ _)
    rw [show 70 + fuel = 9 + (61 + fuel) by omega, hpre (61 + fuel),
        show 61 + fuel = 1 + (60 + fuel) by omega, r9,
        show 60 + fuel = 1 + (59 + fuel) by omega, r10,
        show 59 + fuel = 1 + (58 + fuel) by omega, r11,
        show 58 + fuel = 1 + (57 + fuel) by omega, r12,
        show 57 + fuel = 40 + (17 + fuel) by omega, vrun (17 + fuel),
        show 17 + fuel + (40 - c_lp) = 1 + (16 + fuel + (40 - c_lp)) by omega, r53,
        show 16 + fuel + (40 - c_lp) = 1 + (15 + fuel + (40 - c_lp)) by omega, r54,
        show 15 + fuel + (40 - c_lp) = 1 + (14 + fuel + (40 - c_lp)) by omega, r55,
        show 14 + fuel + (40 - c_lp) = 1 + (13 + fuel + (40 - c_lp)) by omega, r56,
        show 13 + fuel + (40 - c_lp) = 7 + (6 + fuel + (40 - c_lp)) by omega,
        mrun (6 + fuel + (40 - c_lp)),
        show 6 + fuel + (40 - c_lp) + (7 - c_mid) = 6 + (fuel + (40 - c_lp) + (7 - c_mid)) by omega,
        trun (fuel + (40 - c_lp) + (7 - c_mid))]
    simp only [bind_assoc, pure_bind, charge_eq,
      rb_instr_cyc 9 (by decide), rb_instr_cyc 10 (by decide), rb_instr_cyc 11 (by decide), rb_instr_cyc 12 (by decide),
      rb_instr_cyc 53 (by decide), rb_instr_cyc 54 (by decide), rb_instr_cyc 55 (by decide), rb_instr_cyc 56 (by decide),
      show fuel + (40 - c_lp) + (7 - c_mid) + (6 - c_tail) =
           fuel + (70 - (9 + 4 + c_lp + 4 + c_mid + c_tail)) by omega]
    apply bind_congr; intro z; apply congrArg Pure.pure; cases z
    exact congrArg₂ (Execution.mk _ _) (by dsimp only [Execution.charge]; omega) rfl

#print axioms read_bits_fail_run
#print axioms read_bits_ok_run

end CommitGolfCandidate.W64C7.CheckBits
