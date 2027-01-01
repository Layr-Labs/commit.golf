import CommitGolfCandidate.W64C7OpeningStream

/-! # Execution proofs for `W64-C7+d14+d8` bitstream segments

- `push_bits_run`: generic `emit_push_bits` (`1 ≤ w ≤ 64`, 13 words if `w = 64`, 15 words if `w < 64`)
- `init_stream_run`: `op[4098] → [4400..4410) → op[4100]` (`11` cycles)
- `prop_loop_run`: `op[4620..4631)` (`mark[256..511] → mark[2..255]`, `1,782` cycles)
- `cap_loop_run`: generic loop for both `cap_d8` (`256..512`, `229`b) and `cap_hi` (`2..256`, `238`b)
- `flush_loop_run`: `op[4773..4785)` (`packBitsLE` final bytes + `ECALL` exit)
- `capCostBound_le_9718`: kernel-verified tree DP bound on cap-stage cycles for `k ≤ 128`
-/
namespace CommitGolfCandidate.W64C7.OpenStream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open CommitGolfCandidate.W64C7.Format

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits

/-! ### Micro-helpers -/

theorem ord_pc_add {s : MachineState} {op : Instr}
    (h : match op with
      | .JAL .. | .JALR .. | .BEQ .. | .BNE .. | .BLT .. | .BGE .. | .BLTU .. | .BGEU .. | .ECALL | .EBREAK => False
      | _ => True) :
    (execInstrBr s op).pc = s.pc + 4 := by
  cases op <;> simp_all [execInstrBr, MachineState.setPC]

theorem ord_step {s : MachineState} {op : Instr}
    (h : match op with
      | .ADDI .. | .ANDI .. | .XORI .. | .SLLI .. | .SRLI ..
      | .ADD .. | .SUB .. | .MUL .. | .SLL .. | .SRL .. | .AND .. | .OR .. | .XOR ..
      | .LD .. | .LBU .. | .SD .. | .SB ..
      | .BEQ .. | .BNE .. | .BLTU .. | .BGEU .. | .JAL .. => True
      | _ => False)
    (hv : memoryArgumentsValid s op = true) :
    ordinaryStep s (.base op) = some (execInstrBr s op) := by
  cases op <;> simp [ordinaryStep, hv] at h ⊢

theorem step1 {s : MachineState} {op : Instr}
    (hf : fetch img s = some (.base op))
    (hs : ordinaryStep s (.base op) = some (execInstrBr s op))
    (fuel : Nat)
    (cy : instructionCycles (.base op) = 1 := by rfl) :
    execute img (1 + fuel) s true =
      (do let z ← execute img fuel (execInstrBr s op) true; return z.charge 1 0) := by
  rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ true hf hs, cy]

theorem getReg_setReg_any (s : MachineState) (r₁ r₂ : Reg) (v : Word) :
    (s.setReg r₁ v).getReg r₂ = if r₁ ≠ .x0 ∧ r₂ = r₁ then v else s.getReg r₂ := by
  by_cases h1 : r₁ = .x0
  · subst h1; simp [MachineState.setReg]
  · by_cases h2 : r₂ = r₁
    · subst h2; simp [h1, MachineState.getReg_setReg_eq h1]
    · simp [h1, h2, MachineState.getReg_setReg_ne s r₁ r₂ v (Ne.symm h2)]

theorem pc_setPC (s : MachineState) (a : Word) : (s.setPC a).pc = a := rfl
@[simp] theorem bltu_getReg (s : MachineState) (r₁ r₂ q : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BLTU r₁ r₂ imm)).getReg q = s.getReg q := by
  simp only [execInstrBr]; split <;> rfl
@[simp] theorem bne_getReg (s : MachineState) (r₁ r₂ q : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BNE r₁ r₂ imm)).getReg q = s.getReg q := by
  simp only [execInstrBr]; split <;> rfl
@[simp] theorem beq_getReg (s : MachineState) (r₁ r₂ q : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BEQ r₁ r₂ imm)).getReg q = s.getReg q := by
  simp only [execInstrBr]; split <;> rfl
@[simp] theorem bltu_getMem (s : MachineState) (r₁ r₂ : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BLTU r₁ r₂ imm)).getMem a = s.getMem a := by
  simp only [execInstrBr]; split <;> rfl
@[simp] theorem bne_getMem (s : MachineState) (r₁ r₂ : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BNE r₁ r₂ imm)).getMem a = s.getMem a := by
  simp only [execInstrBr]; split <;> rfl
@[simp] theorem beq_getMem (s : MachineState) (r₁ r₂ : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BEQ r₁ r₂ imm)).getMem a = s.getMem a := by
  simp only [execInstrBr]; split <;> rfl
@[simp] theorem bltu_mem (s : MachineState) (r₁ r₂ : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BLTU r₁ r₂ imm)).mem = s.mem := by
  simp only [execInstrBr]; split <;> rfl
@[simp] theorem bne_mem (s : MachineState) (r₁ r₂ : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BNE r₁ r₂ imm)).mem = s.mem := by
  simp only [execInstrBr]; split <;> rfl

theorem wordPC_add4 (n : Nat) : wordPC n + 4 = wordPC (n + 1) := by
  unfold wordPC
  rw [show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  congr 1

theorem wordPC_add_k (n k : Nat) : wordPC n + BitVec.ofNat 64 (4 * k) = wordPC (n + k) := by
  unfold wordPC; rw [← BitVec.ofNat_add]; congr 1; omega

theorem signExtend12_ofNat_lt (k : Nat) (hk : k < 2048) :
    signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  unfold signExtend12
  have hmsb : (BitVec.ofNat 12 k).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_signExtend]
  simp [hmsb, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem signExtend12_neg (k : Nat) (hk : 0 < k) (hhi : k ≤ 2048) :
    signExtend12 (BitVec.ofNat 12 (4096 - k)) = BitVec.ofNat 64 (2^64 - k) := by
  apply BitVec.eq_of_toNat_eq
  unfold signExtend12
  have hmsb : (BitVec.ofNat 12 (4096 - k)).msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_signExtend]
  simp [hmsb, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem signExtend21_neg (k : Nat) (hk : 0 < k) (hhi : k < 2^20) :
    signExtend21 (BitVec.ofNat 21 (2^21 - k)) = BitVec.ofNat 64 (2^64 - k) := by
  apply BitVec.eq_of_toNat_eq
  unfold signExtend21
  have hmsb : (BitVec.ofNat 21 (2^21 - k)).msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_signExtend]
  simp only [hmsb, ite_true, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 2^21 - k < 2^21),
      Nat.mod_eq_of_lt (by omega : 2^21 - k < 2^64),
      Nat.mod_eq_of_lt (by omega : 2^64 - k < 2^64)]
  omega

theorem signExtend13_neg (k : Nat) (hk : 0 < k) (hhi : k < 4096) :
    signExtend13 (BitVec.ofNat 13 (8192 - k)) = BitVec.ofNat 64 (2^64 - k) := by
  apply BitVec.eq_of_toNat_eq
  unfold signExtend13
  have hmsb : (BitVec.ofNat 13 (8192 - k)).msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_signExtend]
  simp [hmsb, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem patch_fetch_sub (off : Nat) (ops : List Instr)
    (heq : (allPatchInstrs.drop off).take ops.length = ops)
    (hhi : off + ops.length ≤ 385)
    (j : Nat) (hj : j < ops.length) (s : MachineState) (pc : s.pc = wordPC (4400 + off + j)) :
    fetch img s = some (.base (ops.getD j .EBREAK)) := by
  have f := fetch_patch (off + j) (by omega) s (by simpa [Nat.add_assoc] using pc)
  have hget : allPatchInstrs.getD (off + j) .EBREAK = ops.getD j .EBREAK := by
    have h1 := congrArg (fun l => l.getD j .EBREAK) heq
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop]; have := allPatch_len; omega),
        List.getElem_take, List.getElem_drop,
        ← List.getD_eq_getElem _ _ (by rw [allPatch_len]; omega)] at h1
    exact h1
  rwa [hget] at f

theorem pushBits_len (w : Nat) : (pushBitsInstrs w).length = if w < 64 then 15 else 13 := by
  unfold pushBitsInstrs; split <;> simp [pushBitsFixedTail]

theorem seq2_exec {s : MachineState} {op0 op1 : Instr} {a b : Nat}
    (r0 : ∀ k, execute img (a + k) s true =
      (do let z ← execute img k (execInstrBr s op0) true; return z.charge a 0))
    (r1 : ∀ k, execute img (b + k) (execInstrBr s op0) true =
      (do let z ← execute img k (execInstrBr (execInstrBr s op0) op1) true; return z.charge b 0))
    (fuel : Nat) :
    execute img ((a + b) + fuel) s true =
      (do let z ← execute img fuel (execInstrBr (execInstrBr s op0) op1) true; return z.charge (a + b) 0) := by
  rw [show a + b + fuel = a + (b + fuel) by omega, r0, r1]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge, Nat.add_assoc]

/-! ### `push_bits_run` — single theorem for all 16 call sites -/

def pushBitsTail (w : Nat) : List Instr :=
  [.SLL .x28 .x31 .x1, .OR .x4 .x4 .x28, .ADDI .x30 .x1 (BitVec.ofNat 12 w), .ADDI .x28 .x0 64,
   .BLTU .x30 .x28 32, .SD .x20 .x4 0, .ADDI .x20 .x20 8, .BNE .x1 .x0 12,
   .ADDI .x4 .x0 0, .JAL .x0 12, .SUB .x28 .x28 .x1, .SRL .x4 .x31 .x28, .ANDI .x1 .x30 63]

private theorem push_tail_run (startPC w : Nat) (hw1 : 1 ≤ w) (hw64 : w ≤ 64)
    (base : Nat) (bs bits : List Bool) (hlen : bits.length = w)
    (s : MachineState) (hb : BitBuf s base bs)
    (hfit2 : base + 8 * ((bs.length + w + 63) / 64) + 64 ≤ MEMORY_BYTES)
    (hx31 : s.getReg .x31 = pack64 bits)
    (hpc : s.pc = wordPC startPC)
    (hf : ∀ j < 13, ∀ x, x.pc = wordPC (startPC + j) →
      fetch img x = some (.base ((pushBitsTail w).getD j .EBREAK))) :
    ∃ t : MachineState, ∃ cyc : Nat,
      cyc = (if bs.length % 64 + w < 64 then 6 else 11) ∧
      (∀ fuel, execute img (cyc + fuel) s true =
        (do let z ← execute img fuel t true; return z.charge cyc 0)) ∧
      BitBuf t base (bs ++ bits) ∧
      t.pc = wordPC (startPC + 13) ∧
      (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x20 → q ≠ .x28 → q ≠ .x30 → q ≠ .x31 →
        t.getReg q = s.getReg q) ∧
      (∀ a : Word, (bs.length % 64 + w < 64 ∨ a ≠ BitVec.ofNat 64 (base + 8 * (bs.length / 64))) →
        t.getMem a = s.getMem a) := by
  have hr := Nat.mod_lt bs.length (by decide : 0 < 64)
  set r := bs.length % 64
  set q := bs.length / 64
  set s1 := execInstrBr s (.SLL .x28 .x31 .x1)
  set s2 := execInstrBr s1 (.OR .x4 .x4 .x28)
  set s3 := execInstrBr s2 (.ADDI .x30 .x1 (BitVec.ofNat 12 w))
  set s4 := execInstrBr s3 (.ADDI .x28 .x0 64)
  set s5 := execInstrBr s4 (.BLTU .x30 .x28 32)
  have ps1 : s1.pc = wordPC (startPC + 1) := by rw [ord_pc_add trivial, hpc, wordPC_add4]
  have ps2 : s2.pc = wordPC (startPC + 2) := by rw [ord_pc_add trivial, ps1, wordPC_add4]
  have ps3 : s3.pc = wordPC (startPC + 3) := by rw [ord_pc_add trivial, ps2, wordPC_add4]
  have ps4 : s4.pc = wordPC (startPC + 4) := by rw [ord_pc_add trivial, ps3, wordPC_add4]
  have hs1_28 : s1.getReg .x28 = pack64 bits <<< r := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hx31, hb.x1,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
    change pack64 bits <<< ((BitVec.ofNat 64 r).toNat % 64) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2^64), Nat.mod_eq_of_lt hr]
  have hs2_4 : s2.getReg .x4 = pack64 (bs.drop (64 * q)) ||| (pack64 bits <<< r) := by
    rw [show s2.getReg .x4 = s1.getReg .x4 ||| s1.getReg .x28 by
      simp only [s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true], hs1_28]
    simp only [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb.x4,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]; rfl
  have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 (r + w) := by
    rw [show s3.getReg .x30 = s2.getReg .x1 + signExtend12 (BitVec.ofNat 12 w) by
      simp only [s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]]
    have h2_1 : s2.getReg .x1 = BitVec.ofNat 64 r := by
      simp only [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb.x1,
        ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]; rfl
    rw [h2_1, signExtend12_ofNat_lt w (by omega), ← BitVec.ofNat_add]
  have hs4_28 : s4.getReg .x28 = BitVec.ofNat 64 64 := by
    rw [show s4.getReg .x28 = s3.getReg .x0 + signExtend12 64#12 by
      simp [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any]]
    rw [show s3.getReg .x0 = 0#64 from rfl, BitVec.zero_add,
        show (64#12 : BitVec 12) = BitVec.ofNat 12 64 from rfl, signExtend12_ofNat_lt 64 (by decide)]
  have hs4_30 : s4.getReg .x30 = BitVec.ofNat 64 (r + w) := by
    simp only [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs3_30,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
  have hs4_1 : s4.getReg .x1 = BitVec.ofNat 64 r := by
    simp only [s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb.x1,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]; rfl
  have hs4_4 : s4.getReg .x4 = pack64 (bs.drop (64 * q)) ||| (pack64 bits <<< r) := by
    simp only [s4, s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs2_4,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
  have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 (base + 8 * q) := by
    simp only [s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb.x20,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]; rfl
  have hs4_31 : s4.getReg .x31 = pack64 bits := by
    simp only [s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hx31,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
  have hs4_mem : s4.mem = s.mem := by simp only [s4, s3, s2, s1, execInstrBr]; rfl
  have hs4_keep (reg : Reg) (h1 : reg ≠ .x1) (h4 : reg ≠ .x4) (h20 : reg ≠ .x20)
      (h28 : reg ≠ .x28) (h30 : reg ≠ .x30) (h31 : reg ≠ .x31) : s4.getReg reg = s.getReg reg := by
    simp only [s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      h4, h28, h30, and_false, ite_false]
  have hpre : ∀ k, execute img (5 + k) s true =
      (do let z ← execute img k s5 true; return z.charge 5 0) := by
    intro k
    have r0 := step1 (by simpa [pushBitsTail] using hf 0 (by decide) s (by simpa using hpc)) (ord_step trivial rfl) (4 + k)
    have r1 := step1 (by simpa [pushBitsTail] using hf 1 (by decide) s1 ps1) (ord_step trivial rfl) (3 + k)
    have r2 := step1 (by simpa [pushBitsTail] using hf 2 (by decide) s2 ps2) (ord_step trivial rfl) (2 + k)
    have r3 := step1 (by simpa [pushBitsTail] using hf 3 (by decide) s3 ps3) (ord_step trivial rfl) (1 + k)
    have r4 := step1 (by simpa [pushBitsTail] using hf 4 (by decide) s4 ps4) (ord_step trivial rfl) k
    rw [show 5 + k = 1 + (4 + k) by omega, r0,
        show execInstrBr s (.SLL .x28 .x31 .x1) = s1 from rfl,
        show 4 + k = 1 + (3 + k) by omega, r1,
        show execInstrBr s1 (.OR .x4 .x4 .x28) = s2 from rfl,
        show 3 + k = 1 + (2 + k) by omega, r2,
        show execInstrBr s2 (.ADDI .x30 .x1 (BitVec.ofNat 12 w)) = s3 from rfl,
        show 2 + k = 1 + (1 + k) by omega, r3,
        show execInstrBr s3 (.ADDI .x28 .x0 64#12) = s4 from rfl, r4]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
  have hlt_iff : BitVec.ult (s4.getReg .x30) (s4.getReg .x28) = decide (r + w < 64) := by
    rw [hs4_30, hs4_28]; simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : r + w < 2^64), Nat.mod_eq_of_lt (by decide : 64 < 2^64)]
  have hs5_reg (reg : Reg) : s5.getReg reg = s4.getReg reg := bltu_getReg s4 .x30 .x28 reg 32
  have hs5_mem : s5.mem = s.mem := (bltu_mem s4 .x30 .x28 32).trans hs4_mem
  by_cases hnf : r + w < 64
  · have ps5 : s5.pc = wordPC (startPC + 12) := by
      simp only [s5, execInstrBr, pc_setPC, hlt_iff, hnf, decide_true, ite_true, ps4]
      change wordPC (startPC + 4) + BitVec.ofNat 64 (4 * 8) = wordPC (startPC + 12)
      rw [wordPC_add_k]
    set t := execInstrBr s5 (.ANDI .x1 .x30 63)
    refine ⟨t, 6, by simp [r, hnf], ?_, ?_, ?_, ?_, ?_⟩
    · intro fuel
      rw [show 6 + fuel = 5 + (1 + fuel) by omega, hpre (1 + fuel),
          step1 (by simpa [pushBitsTail] using hf 12 (by decide) s5 ps5) (ord_step trivial rfl) fuel]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
    · have hlen_drop : (bs.drop (64 * q)).length = r := by rw [List.length_drop]; omega
      have hdiv_new : (bs ++ bits).length / 64 = q := by rw [List.length_append, hlen]; omega
      have hmod_new : (bs ++ bits).length % 64 = r + w := by rw [List.length_append, hlen]; omega
      have hx1_t : t.getReg .x1 = BitVec.ofNat 64 (r + w) := by
        simp only [t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs5_reg, hs4_30,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
        apply BitVec.eq_of_toNat_eq
        have : signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 63 := by decide
        rw [this, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show 63 % 2^64 = 2^6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        omega
      refine ⟨hb.aligned, by rw [List.length_append, hlen]; exact hfit2, ?_, ?_, ?_, ?_⟩
      · rw [hdiv_new]; simp only [t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs5_reg, hs4_20, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
      · rw [hmod_new]; exact hx1_t
      · rw [hdiv_new, show (bs ++ bits).drop (64 * q) = bs.drop (64 * q) ++ bits by
          rw [List.drop_append_of_le_length (by omega)]]
        simp only [t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs5_reg, hs4_4,
          ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
        rw [← hlen_drop, pack64_append _ _ (by omega)]
      · intro k hk; rw [hdiv_new] at hk
        simp only [t, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
        change s5.getMem (BitVec.ofNat 64 (base + 8 * k)) = _
        have hk64 : 64 * (k + 1) ≤ bs.length := by omega
        rw [show s5.getMem (BitVec.ofNat 64 (base + 8 * k)) = s.getMem (BitVec.ofNat 64 (base + 8 * k)) from
              (bltu_getMem s4 .x30 .x28 32 _).trans (congrFun hs4_mem _),
            hb.mem k hk, List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · rw [ord_pc_add trivial, ps5, wordPC_add4]
    · intro reg h1 h4 h20 h28 h30 h31
      simp only [t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs5_reg, h1, and_false, ite_false,
        hs4_keep reg h1 h4 h20 h28 h30 h31]
    · intro a _; simp only [t, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      exact congrFun hs5_mem a
  · have hge : 64 ≤ r + w := by omega
    have ps5 : s5.pc = wordPC (startPC + 5) := by
      simp only [s5, execInstrBr, pc_setPC, hlt_iff, hnf, decide_false, Bool.false_eq_true, ite_false, ps4, wordPC_add4]
    have hsd_valid : accessValid (s5.getReg .x20 + signExtend12 0) 8 = true := by
      have ha := hb.aligned; have hf' := hb.fit
      rw [hs5_reg .x20, hs4_20, show signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 0 from by decide, BitVec.add_zero]
      exact TwoPermutationPrototype.Opening.aligned_access _ (by omega) (by unfold MEMORY_BYTES at *; omega)
    set s6 := execInstrBr s5 (.SD .x20 .x4 0)
    set s7 := execInstrBr s6 (.ADDI .x20 .x20 8)
    set s8 := execInstrBr s7 (.BNE .x1 .x0 12)
    have ps6 : s6.pc = wordPC (startPC + 6) := by rw [ord_pc_add trivial, ps5, wordPC_add4]
    have ps7 : s7.pc = wordPC (startPC + 7) := by rw [ord_pc_add trivial, ps6, wordPC_add4]
    have hs7_1 : s7.getReg .x1 = BitVec.ofNat 64 r := by
      simp only [s7, s6, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, hs5_reg, hs4_1,
        ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
    have hs7_20 : s7.getReg .x20 = BitVec.ofNat 64 (base + 8 * (q + 1)) := by
      simp only [s7, s6, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, hs5_reg, hs4_20,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
      rw [show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, signExtend12_ofNat_lt 8 (by decide), ← BitVec.ofNat_add]; congr 1
    have hs7_28 : s7.getReg .x28 = BitVec.ofNat 64 64 := by
      simp only [s7, s6, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, hs5_reg, hs4_28,
        ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
    have hs7_30 : s7.getReg .x30 = BitVec.ofNat 64 (r + w) := by
      simp only [s7, s6, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, hs5_reg, hs4_30,
        ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
    have hs7_31 : s7.getReg .x31 = pack64 bits := by
      simp only [s7, s6, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, hs5_reg, hs4_31,
        ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
    have hs7_mem (a : Word) : s7.getMem a =
        if a = BitVec.ofNat 64 (base + 8 * q) then pack64 (bs.drop (64 * q) ++ bits.take (64 - r)) else s.getMem a := by
      have hlen_drop : (bs.drop (64 * q)).length = r := by rw [List.length_drop]; omega
      simp only [s7, s6, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        hs5_reg, hs4_20, hs4_4, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]
      by_cases heq : a = BitVec.ofNat 64 (base + 8 * q)
      · subst heq; rw [ite_eq_left rfl, MachineState.getMem_setMem_eq,
          ← hlen_drop, pack64_append_lo64 _ _ (by omega) (by omega)]
      · rw [ite_eq_right heq, MachineState.getMem_setMem_ne heq]
        exact congrFun hs5_mem a
    have hs7_keep (reg : Reg) (h1 : reg ≠ .x1) (h4 : reg ≠ .x4) (h20 : reg ≠ .x20)
        (h28 : reg ≠ .x28) (h30 : reg ≠ .x30) (h31 : reg ≠ .x31) : s7.getReg reg = s.getReg reg := by
      simp only [s7, s6, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, hs5_reg, h20, and_false, ite_false,
        hs4_keep reg h1 h4 h20 h28 h30 h31]
    have hfinish (s11 : MachineState)
        (ps11 : s11.pc = wordPC (startPC + 12))
        (h20 : s11.getReg .x20 = BitVec.ofNat 64 (base + 8 * (q + 1)))
        (h30 : s11.getReg .x30 = BitVec.ofNat 64 (r + w))
        (h4 : s11.getReg .x4 = pack64 (bits.drop (64 - r)))
        (hm11 : s11.mem = s7.mem)
        (hkeep11 : ∀ reg, reg ≠ .x1 → reg ≠ .x4 → reg ≠ .x20 → reg ≠ .x28 → reg ≠ .x30 → reg ≠ .x31 →
          s11.getReg reg = s.getReg reg)
        (hrun11 : ∀ k, execute img (2 + k) s8 true =
          (do let z ← execute img k s11 true; return z.charge 2 0)) :
        ∃ t cyc, cyc = (if bs.length % 64 + w < 64 then 6 else 11) ∧
          (∀ fuel, execute img (cyc + fuel) s true =
            (do let z ← execute img fuel t true; return z.charge cyc 0)) ∧
          BitBuf t base (bs ++ bits) ∧
          t.pc = wordPC (startPC + 13) ∧
          (∀ reg, reg ≠ .x1 → reg ≠ .x4 → reg ≠ .x20 → reg ≠ .x28 → reg ≠ .x30 → reg ≠ .x31 →
            t.getReg reg = s.getReg reg) ∧
          (∀ a, (bs.length % 64 + w < 64 ∨ a ≠ BitVec.ofNat 64 (base + 8 * q)) → t.getMem a = s.getMem a) := by
      set t := execInstrBr s11 (.ANDI .x1 .x30 63)
      have hdiv_new : (bs ++ bits).length / 64 = q + 1 := by rw [List.length_append, hlen]; omega
      have hmod_new : (bs ++ bits).length % 64 = r + w - 64 := by rw [List.length_append, hlen]; omega
      have hx1_t : t.getReg .x1 = BitVec.ofNat 64 (r + w - 64) := by
        simp only [t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h30,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
        apply BitVec.eq_of_toNat_eq
        have : signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 63 := by decide
        rw [this, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show 63 % 2^64 = 2^6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r + w < 2^64),
            Nat.mod_eq_of_lt (by omega : r + w - 64 < 2^64)]; omega
      refine ⟨t, 11, by simp [r, hnf], ?_, ?_, ?_, ?_, ?_⟩
      · intro fuel
        have r5 := step1 (by simpa [pushBitsTail] using hf 5 (by decide) s5 ps5)
            (ord_step trivial (by simpa [memoryArgumentsValid, memAccess] using hsd_valid)) (5 + fuel)
        have r6 := step1 (by simpa [pushBitsTail] using hf 6 (by decide) s6 ps6) (ord_step trivial rfl) (4 + fuel)
        have r7 := step1 (by simpa [pushBitsTail] using hf 7 (by decide) s7 ps7) (ord_step trivial rfl) (3 + fuel)
        have r12 := step1 (by simpa [pushBitsTail] using hf 12 (by decide) s11 ps11) (ord_step trivial rfl) fuel
        rw [show 11 + fuel = 5 + (6 + fuel) by omega, hpre (6 + fuel),
            show 6 + fuel = 1 + (5 + fuel) by omega, r5,
            show execInstrBr s5 (.SD .x20 .x4 0#12) = s6 from rfl,
            show 5 + fuel = 1 + (4 + fuel) by omega, r6,
            show execInstrBr s6 (.ADDI .x20 .x20 8#12) = s7 from rfl,
            show 4 + fuel = 1 + (3 + fuel) by omega, r7,
            show execInstrBr s7 (.BNE .x1 .x0 12#13) = s8 from rfl,
            show 3 + fuel = 2 + (1 + fuel) by omega, hrun11 (1 + fuel), r12]
        simp only [bind_assoc, pure_bind]
        apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
      · refine ⟨hb.aligned, by rw [List.length_append, hlen]; exact hfit2, ?_, ?_, ?_, ?_⟩
        · rw [hdiv_new]; simp [t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h20]
        · rw [hmod_new]; exact hx1_t
        · rw [hdiv_new, show (bs ++ bits).drop (64 * (q + 1)) = bits.drop (64 - r) by
            rw [List.drop_append]
            have h1 : bs.length ≤ 64 * (q + 1) := by omega
            have h2 : 64 * (q + 1) - bs.length = 64 - r := by omega
            rw [List.drop_eq_nil_of_le h1, List.nil_append, h2]]
          simp [t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h4]
        · intro k hk; rw [hdiv_new] at hk
          simp only [t, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
          by_cases hkq : k = q
          · subst hkq
            change s11.getMem (BitVec.ofNat 64 (base + 8 * q)) = _
            rw [show s11.getMem (BitVec.ofNat 64 (base + 8 * q)) = s7.getMem (BitVec.ofNat 64 (base + 8 * q)) from congrFun hm11 _,
                hs7_mem, ite_eq_left rfl,
                List.drop_append_of_le_length (by omega)]
            congr 1
            rw [List.take_append (l₁ := bs.drop (64 * q)) (l₂ := bits) (i := 64)]
            congr 1
            · exact (List.take_of_length_le (by rw [List.length_drop]; omega)).symm
            · congr 1; rw [List.length_drop]; omega
          · have hne : BitVec.ofNat 64 (base + 8 * k) ≠ BitVec.ofNat 64 (base + 8 * q) := by
              intro eq; have := congrArg BitVec.toNat eq
              have hf' := hb.fit
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf'; omega),
                  Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf'; omega)] at this
              omega
            have hk64 : 64 * (k + 1) ≤ bs.length := by omega
            change s11.getMem (BitVec.ofNat 64 (base + 8 * k)) = _
            rw [show s11.getMem (BitVec.ofNat 64 (base + 8 * k)) = s7.getMem (BitVec.ofNat 64 (base + 8 * k)) from congrFun hm11 _,
                hs7_mem, ite_eq_right hne, hb.mem k (by omega),
                List.drop_append_of_le_length (by omega),
                List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      · rw [ord_pc_add trivial, ps11, wordPC_add4]
      · intro reg h1 h4' h20' h28' h30' h31'
        simp [t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h1, hkeep11 reg h1 h4' h20' h28' h30' h31']
      · intro a ha
        simp only [t, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
        change s11.getMem a = s.getMem a
        rw [show s11.getMem a = s7.getMem a from congrFun hm11 a, hs7_mem a]
        rcases ha with hl | hne
        · exact absurd hl hnf
        · rw [ite_eq_right hne]
    by_cases hr0 : r = 0
    · have hz : s7.getReg .x1 = 0#64 := by rw [hs7_1, hr0]
      have ps8 : s8.pc = wordPC (startPC + 8) := by
        simp only [s8, execInstrBr, hz, show s7.getReg .x0 = 0#64 from rfl, bne_self_eq_false,
          Bool.false_eq_true, ite_false, pc_setPC, ps7, wordPC_add4]
      set s9 := execInstrBr s8 (.ADDI .x4 .x0 0)
      set s10 := execInstrBr s9 (.JAL .x0 12)
      have ps9 : s9.pc = wordPC (startPC + 9) := by rw [ord_pc_add trivial, ps8, wordPC_add4]
      have ps10 : s10.pc = wordPC (startPC + 12) := by
        simp only [s10, execInstrBr, pc_setPC, ps9]
        change wordPC (startPC + 9) + BitVec.ofNat 64 (4 * 3) = wordPC (startPC + 12)
        rw [wordPC_add_k]
      apply hfinish s10 ps10
        (by simp only [s10, s9, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
              show s8.getReg .x20 = s7.getReg .x20 from bne_getReg s7 .x1 .x0 .x20 12#13, hs7_20,
              ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false])
        (by simp only [s10, s9, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
              show s8.getReg .x30 = s7.getReg .x30 from bne_getReg s7 .x1 .x0 .x30 12#13, hs7_30,
              ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false])
        (by rw [hr0, Nat.sub_zero, List.drop_eq_nil_of_le (by omega)]
            simp only [s10, s9, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
              ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true, pack64, pack64Nat]
            rfl)
        (by simp only [s10, s9, execInstrBr]; exact bne_mem s7 .x1 .x0 12#13)
        (fun reg h1 h4 h20 h28 h30 h31 => by
          simp only [s10, s9, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
            show s8.getReg reg = s7.getReg reg from bne_getReg s7 .x1 .x0 reg 12#13, h4, and_false, ite_false]
          exact hs7_keep reg h1 h4 h20 h28 h30 h31)
        (fun k => by
          have r8 := step1 (by simpa [pushBitsTail] using hf 8 (by decide) s8 ps8) (ord_step trivial rfl) (1 + k)
          have r9 := step1 (by simpa [pushBitsTail] using hf 9 (by decide) s9 ps9) (ord_step trivial rfl) k
          rw [show 2 + k = 1 + (1 + k) by omega, r8,
              show execInstrBr s8 (.ADDI .x4 .x0 0#12) = s9 from rfl, r9]
          simp only [bind_assoc, pure_bind]
          apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega)
    · have hnz : s7.getReg .x1 ≠ 0 := by
        rw [hs7_1]; intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2^64)] at this; exact hr0 this
      have ps8 : s8.pc = wordPC (startPC + 10) := by
        have hnz' : ¬ s7.getReg .x1 = 0#64 := hnz
        have hcond : (s7.getReg .x1 != s7.getReg .x0) = true := by
          rw [show s7.getReg .x0 = 0#64 from rfl, bne_iff_ne]; exact hnz'
        simp only [s8, execInstrBr, hcond, ite_true, pc_setPC, ps7,
          show signExtend13 12 = BitVec.ofNat 64 (4 * 3) from rfl, wordPC_add_k]
      set s9 := execInstrBr s8 (.SUB .x28 .x28 .x1)
      set s10 := execInstrBr s9 (.SRL .x4 .x31 .x28)
      have ps9 : s9.pc = wordPC (startPC + 11) := by rw [ord_pc_add trivial, ps8, wordPC_add4]
      have ps10 : s10.pc = wordPC (startPC + 12) := by rw [ord_pc_add trivial, ps9, wordPC_add4]
      have hs9_28 : s9.getReg .x28 = BitVec.ofNat 64 (64 - r) := by
        simp only [s9, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          show s8.getReg .x28 = s7.getReg .x28 from bne_getReg s7 .x1 .x0 .x28 12#13,
          show s8.getReg .x1 = s7.getReg .x1 from bne_getReg s7 .x1 .x0 .x1 12#13, hs7_28, hs7_1,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      apply hfinish s10 ps10
        (by simp only [s10, s9, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
              show s8.getReg .x20 = s7.getReg .x20 from bne_getReg s7 .x1 .x0 .x20 12#13, hs7_20,
              ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false])
        (by simp only [s10, s9, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
              show s8.getReg .x30 = s7.getReg .x30 from bne_getReg s7 .x1 .x0 .x30 12#13, hs7_30,
              ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false])
        (by simp only [s10, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs9_28,
              ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
            have h31' : s9.getReg .x31 = pack64 bits := by
              simp only [s9, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
                show s8.getReg .x31 = s7.getReg .x31 from bne_getReg s7 .x1 .x0 .x31 12#13, hs7_31,
                ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
            rw [h31']
            change pack64 bits >>> ((BitVec.ofNat 64 (64 - r)).toNat % 64) = _
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 - r < 2^64),
                Nat.mod_eq_of_lt (by omega : 64 - r < 64)]
            have hhi := pack64_append_hi (bs.drop (64 * q)) bits (by rw [List.length_drop]; omega)
              (by rw [List.length_drop]; omega) (by omega)
            simpa [show (bs.drop (64 * q)).length = r by rw [List.length_drop]; omega] using hhi.symm)
        (by simp only [s10, s9, execInstrBr]; exact bne_mem s7 .x1 .x0 12#13)
        (fun reg h1 h4 h20 h28 h30 h31 => by
          simp only [s10, s9, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
            show s8.getReg reg = s7.getReg reg from bne_getReg s7 .x1 .x0 reg 12#13,
            h4, h28, and_false, ite_false]
          exact hs7_keep reg h1 h4 h20 h28 h30 h31)
        (fun k => by
          have r8 := step1 (by simpa [pushBitsTail] using hf 10 (by decide) s8 ps8) (ord_step trivial rfl) (1 + k)
          have r9 := step1 (by simpa [pushBitsTail] using hf 11 (by decide) s9 ps9) (ord_step trivial rfl) k
          rw [show 2 + k = 1 + (1 + k) by omega, r8, r9]
          simp only [bind_assoc, pure_bind]
          apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega)

theorem push_fixed_tail_run (startPC w : Nat) (hw1 : 1 ≤ w) (hw64 : w < 64)
    (base : Nat) (bs bits : List Bool) (hlen : bits.length = w)
    (s : MachineState) (hb : BitBuf s base bs)
    (hfit2 : base + 8 * ((bs.length + w + 63) / 64) + 64 ≤ MEMORY_BYTES)
    (hx31 : s.getReg .x31 = pack64 bits)
    (hpc : s.pc = wordPC startPC)
    (hf : ∀ j < 13, ∀ x, x.pc = wordPC (startPC + j) →
      fetch img x = some (.base ((pushBitsFixedTail w).getD j .EBREAK))) :
    ∃ t : MachineState, ∃ cyc : Nat,
      cyc = (if bs.length % 64 + w < 64 then 6 else 9) ∧
      (∀ fuel, execute img (cyc + fuel) s true =
        (do let z ← execute img fuel t true; return z.charge cyc 0)) ∧
      BitBuf t base (bs ++ bits) ∧
      t.pc = wordPC (startPC + 13) ∧
      (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x20 → q ≠ .x28 → q ≠ .x30 → q ≠ .x31 →
        t.getReg q = s.getReg q) ∧
      (∀ a : Word, (bs.length % 64 + w < 64 ∨ a ≠ BitVec.ofNat 64 (base + 8 * (bs.length / 64))) →
        t.getMem a = s.getMem a) := by
  have hr := Nat.mod_lt bs.length (by decide : 0 < 64)
  set r := bs.length % 64
  set q := bs.length / 64
  set s1 := execInstrBr s (.SLL .x28 .x31 .x1)
  set s2 := execInstrBr s1 (.OR .x4 .x4 .x28)
  set s3 := execInstrBr s2 (.ADDI .x28 .x0 (BitVec.ofNat 12 (64 - w)))
  set s4 := execInstrBr s3 (.BGEU .x1 .x28 20)
  have ps1 : s1.pc = wordPC (startPC + 1) := by rw [ord_pc_add trivial, hpc, wordPC_add4]
  have ps2 : s2.pc = wordPC (startPC + 2) := by rw [ord_pc_add trivial, ps1, wordPC_add4]
  have ps3 : s3.pc = wordPC (startPC + 3) := by rw [ord_pc_add trivial, ps2, wordPC_add4]
  have hs1_28 : s1.getReg .x28 = pack64 bits <<< r := by
    simp only [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hx31, hb.x1,
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
    change pack64 bits <<< ((BitVec.ofNat 64 r).toNat % 64) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2^64), Nat.mod_eq_of_lt hr]
  have hs2_4 : s2.getReg .x4 = pack64 (bs.drop (64 * q)) ||| (pack64 bits <<< r) := by
    rw [show s2.getReg .x4 = s1.getReg .x4 ||| s1.getReg .x28 by
      simp only [s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true], hs1_28]
    simp only [s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb.x4,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
    rfl
  have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 (64 - w) := by
    rw [show s3.getReg .x28 = s2.getReg .x0 + signExtend12 (BitVec.ofNat 12 (64-w)) by
      simp [s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any]]
    rw [show s2.getReg .x0 = 0#64 from rfl, BitVec.zero_add, signExtend12_ofNat_lt _ (by omega)]
  have hs3_1 : s3.getReg .x1 = BitVec.ofNat 64 r := by
    simp only [s3, s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb.x1,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
    rfl
  have hs3_4 : s3.getReg .x4 = pack64 (bs.drop (64 * q)) ||| (pack64 bits <<< r) := by
    simp only [s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs2_4,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
  have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 (base + 8 * q) := by
    simp only [s3, s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb.x20,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
    rfl
  have hs3_31 : s3.getReg .x31 = pack64 bits := by
    simp only [s3, s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hx31,
      ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
  have hs3_mem : s3.mem = s.mem := by simp only [s3, s2, s1, execInstrBr]; rfl
  have hs3_keep (reg : Reg) (h1 : reg ≠ .x1) (h4 : reg ≠ .x4) (h20 : reg ≠ .x20)
      (h28 : reg ≠ .x28) (h30 : reg ≠ .x30) (h31 : reg ≠ .x31) : s3.getReg reg = s.getReg reg := by
    simp only [s3, s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
      h4, h28, and_false, ite_false]
  have hpre : ∀ k, execute img (4 + k) s true =
      (do let z ← execute img k s4 true; return z.charge 4 0) := by
    intro k
    have r0 := step1 (by simpa [pushBitsFixedTail] using hf 0 (by decide) s (by simpa using hpc)) (ord_step trivial rfl) (3 + k)
    have r1 := step1 (by simpa [pushBitsFixedTail] using hf 1 (by decide) s1 ps1) (ord_step trivial rfl) (2 + k)
    have r2 := step1 (by simpa [pushBitsFixedTail] using hf 2 (by decide) s2 ps2) (ord_step trivial rfl) (1 + k)
    have r3 := step1 (by simpa [pushBitsFixedTail] using hf 3 (by decide) s3 ps3) (ord_step trivial rfl) k
    rw [show 4 + k = 1 + (3 + k) by omega, r0,
        show execInstrBr s (.SLL .x28 .x31 .x1) = s1 from rfl,
        show 3 + k = 1 + (2 + k) by omega, r1,
        show execInstrBr s1 (.OR .x4 .x4 .x28) = s2 from rfl,
        show 2 + k = 1 + (1 + k) by omega, r2,
        show execInstrBr s2 (.ADDI .x28 .x0 (BitVec.ofNat 12 (64-w))) = s3 from rfl, r3]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
  have hlt_iff : BitVec.ult (s3.getReg .x1) (s3.getReg .x28) = decide (r < 64-w) := by
    rw [hs3_1, hs3_28]; simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : r < 2^64), Nat.mod_eq_of_lt (by omega : 64-w < 2^64)]
  have hs4_reg (reg : Reg) : s4.getReg reg = s3.getReg reg := by simp only [s4, execInstrBr]; split <;> rfl
  have hs4_mem : s4.mem = s.mem := by simp only [s4, execInstrBr]; split <;> exact hs3_mem
  by_cases hnf : r + w < 64
  · have hrlt : r < 64-w := by omega
    have ps4 : s4.pc = wordPC (startPC + 4) := by
      simp only [s4, execInstrBr, pc_setPC, hlt_iff, hrlt, decide_true, not_true, ite_false, ps3, wordPC_add4]
    set t := execInstrBr s4 (.ADDI .x1 .x1 (BitVec.ofNat 12 w))
    set u := execInstrBr t (.JAL .x0 32)
    have hu_reg (reg : Reg) : u.getReg reg = t.getReg reg := by cases reg <;> simp [u, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any]
    have hu_getMem (a : Word) : u.getMem a = t.getMem a := by simp [u, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    refine ⟨u, 6, by simp [r, hnf], ?_, ?_, ?_, ?_, ?_⟩
    · intro fuel
      rw [show 6 + fuel = 4 + (2 + fuel) by omega, hpre (2+fuel),
          show 2 + fuel = 1 + (1 + fuel) by omega,
          step1 (by simpa [pushBitsFixedTail] using hf 4 (by decide) s4 ps4) (ord_step trivial rfl) (1 + fuel),
          step1 (by simpa [pushBitsFixedTail] using hf 5 (by decide) t (by rw [ord_pc_add trivial, ps4, wordPC_add4])) (ord_step trivial rfl) fuel]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
    · have hlen_drop : (bs.drop (64*q)).length = r := by rw [List.length_drop]; omega
      have hdiv_new : (bs ++ bits).length / 64 = q := by rw [List.length_append,hlen]; omega
      have hmod_new : (bs ++ bits).length % 64 = r+w := by rw [List.length_append,hlen]; omega
      have hx1_t : u.getReg .x1 = BitVec.ofNat 64 (r+w) := by
        simp only [hu_reg, t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs4_reg, hs3_1,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
        rw [signExtend12_ofNat_lt w (by omega), ← BitVec.ofNat_add]
      refine ⟨hb.aligned, by rw [List.length_append,hlen]; exact hfit2, ?_, ?_, ?_, ?_⟩
      · rw [hdiv_new]; simp only [hu_reg, t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          hs4_reg, hs3_20, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
      · rw [hmod_new]; exact hx1_t
      · rw [hdiv_new, show (bs++bits).drop (64*q)=bs.drop (64*q) ++ bits by
          rw [List.drop_append_of_le_length (by omega)]]
        simp only [hu_reg, t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs4_reg, hs3_4,
          ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
        rw [← hlen_drop, pack64_append _ _ (by omega)]
      · intro k hk; rw [hdiv_new] at hk
        simp only [hu_getMem, t, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
        change s4.getMem (BitVec.ofNat 64 (base+8*k))=_
        have hk64 : 64*(k+1) ≤ bs.length := by omega
        rw [show s4.getMem (BitVec.ofNat 64 (base+8*k))=s.getMem (BitVec.ofNat 64 (base+8*k)) from congrFun hs4_mem _, hb.mem k (by omega),
          List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop];omega)]
    · have ptt : t.pc = wordPC (startPC + 5) := by rw [ord_pc_add trivial, ps4, wordPC_add4]
      simp only [u, execInstrBr, pc_setPC, ptt]
      change wordPC (startPC + 5) + BitVec.ofNat 64 (4 * 8) = wordPC (startPC + 13)
      rw [wordPC_add_k]
    · intro reg h1 h4 h20 h28 h30 h31
      simp only [hu_reg, t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs4_reg,
        h1, and_false, ite_false, hs3_keep reg h1 h4 h20 h28 h30 h31]
    · intro a _; simp only [hu_getMem, t, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      exact congrFun hs4_mem a
  · have hge : 64 ≤ r+w := by omega
    have hr0 : r ≠ 0 := by omega
    have ps4 : s4.pc = wordPC (startPC + 8) := by
      simp only [s4, execInstrBr, pc_setPC, hlt_iff, show ¬r<64-w by omega, decide_false,
        Bool.false_eq_true, ite_false, ps3]
      change wordPC (startPC + 3) + BitVec.ofNat 64 (4 * 5) = wordPC (startPC + 8)
      rw [wordPC_add_k]
    have hsd_valid : accessValid (s4.getReg .x20 + signExtend12 0) 8 = true := by
      have ha := hb.aligned; have hf' := hb.fit
      rw [hs4_reg, hs3_20, show signExtend12 (0:BitVec 12)=BitVec.ofNat 64 0 from by decide,BitVec.add_zero]
      exact TwoPermutationPrototype.Opening.aligned_access _ (by omega) (by unfold MEMORY_BYTES at *;omega)
    set s5 := execInstrBr s4 (.SD .x20 .x4 0)
    set s6 := execInstrBr s5 (.ADDI .x20 .x20 8)
    set s7 := execInstrBr s6 (.SUB .x30 .x0 .x1)
    set s8 := execInstrBr s7 (.SRL .x4 .x31 .x30)
    set s9 := execInstrBr s8 (.ADDI .x1 .x1 (BitVec.ofNat 12 (4096-(64-w))))
    set t := s9
    have ps5 : s5.pc=wordPC (startPC+9):= by rw [ord_pc_add trivial,ps4,wordPC_add4]
    have ps6 : s6.pc=wordPC (startPC+10):= by rw [ord_pc_add trivial,ps5,wordPC_add4]
    have ps7 : s7.pc=wordPC (startPC+11):= by rw [ord_pc_add trivial,ps6,wordPC_add4]
    have ps8 : s8.pc=wordPC (startPC+12):= by rw [ord_pc_add trivial,ps7,wordPC_add4]
    have ps9 : s9.pc=wordPC (startPC+13):= by rw [ord_pc_add trivial,ps8,wordPC_add4]
    have pt : t.pc=wordPC (startPC+13):= ps9
    have hs6_20 : s6.getReg .x20=BitVec.ofNat 64 (base+8*(q+1)):= by
      simp only [s6,s5,execInstrBr,MachineState.getReg_setPC,getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem,hs4_reg,hs3_20,
        ne_eq,reduceCtorEq,not_false_eq_true,and_self,and_false,ite_true,ite_false]
      rw [show (8:BitVec 12)=BitVec.ofNat 12 8 from rfl,signExtend12_ofNat_lt 8 (by decide),←BitVec.ofNat_add];congr 1
    have hs7_30 : s7.getReg .x30=BitVec.ofNat 64 (2^64-r):= by
      simp only [s7,s6,s5,execInstrBr,MachineState.getReg_setPC,getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem,hs4_reg,hs3_1,
        ne_eq,reduceCtorEq,not_false_eq_true,and_self,and_false,ite_true,ite_false]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub,show s3.getReg .x0=0#64 from rfl,BitVec.toNat_ofNat,
        BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      simp only [Nat.zero_mod,Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega:r<2^64),Nat.mod_eq_of_lt (by omega:2^64-r<2^64)]
    have h20 : t.getReg .x20=BitVec.ofNat 64 (base+8*(q+1)):= by
      simp only [t,s9,s8,s7,execInstrBr,MachineState.getReg_setPC,getReg_setReg_any,hs6_20,
        ne_eq,reduceCtorEq,not_false_eq_true,and_false,false_and,ite_false]
    have hx1 : t.getReg .x1=BitVec.ofNat 64 (r+w-64):= by
      simp only [t,s9,s8,s7,s6,s5,execInstrBr,MachineState.getReg_setPC,getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem,hs4_reg,hs3_1,
        ne_eq,reduceCtorEq,not_false_eq_true,and_self,and_false,false_and,ite_true,ite_false]
      rw [signExtend12_neg (64-w) (by omega) (by omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega:r<2^64),Nat.mod_eq_of_lt (by omega:r+w-64<2^64)]
      have hsum : r+(2^64-(64-w))<2^65:= by omega
      omega
    have h4 : t.getReg .x4=pack64 (bits.drop (64-r)):= by
      have h31 : s7.getReg .x31=pack64 bits:= by
        simp only [s7,s6,s5,execInstrBr,MachineState.getReg_setPC,getReg_setReg_any,
          TwoPermutationPrototype.Opening.getReg_setMem,hs4_reg,hs3_31,
          ne_eq,reduceCtorEq,not_false_eq_true,and_false,ite_false]
      simp only [t,s9,s8,execInstrBr,MachineState.getReg_setPC,getReg_setReg_any,h31,hs7_30,
        ne_eq,reduceCtorEq,not_false_eq_true,and_self,and_false,false_and,ite_true,ite_false]
      change pack64 bits >>> ((BitVec.ofNat 64 (2^64-r)).toNat%64)=_
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega:2^64-r<2^64),show (2^64-r)%64=64-r by omega]
      have hhi:=pack64_append_hi (bs.drop (64*q)) bits (by rw [List.length_drop];omega)
        (by rw [List.length_drop];omega) (by omega)
      simpa [show (bs.drop (64*q)).length=r by rw [List.length_drop];omega] using hhi.symm
    have hm : ∀ a,t.getMem a=if a=BitVec.ofNat 64 (base+8*q) then
        pack64 (bs.drop (64*q)++bits.take (64-r)) else s.getMem a:= by
      intro a
      simp only [t,s9,s8,s7,s6,execInstrBr,MachineState.getMem_setPC,MachineState.getMem_setReg]
      change s5.getMem a=_
      simp only [s5,execInstrBr,MachineState.getMem_setPC,hs4_reg,hs3_20,hs3_4,
        show signExtend12 (0:BitVec 12)=0#64 by decide,BitVec.add_zero]
      by_cases heq:a=BitVec.ofNat 64 (base+8*q)
      · subst heq;rw [ite_eq_left rfl,MachineState.getMem_setMem_eq]
        have ha:(bs.drop (64*q)).length=r:= by rw [List.length_drop];omega
        rw [←ha];exact (pack64_append_lo64 _ _ (by omega) (by omega)).symm
      · rw [ite_eq_right heq,MachineState.getMem_setMem_ne heq];exact congrFun hs4_mem a
    have hkeep : ∀ reg, reg ≠ .x1 → reg ≠ .x4 → reg ≠ .x20 → reg ≠ .x28 → reg ≠ .x30 → reg ≠ .x31 →
        t.getReg reg = s.getReg reg := by
      intro reg h1 h4' h20' h28' h30' h31'
      simp only [t,s9,s8,s7,s6,s5,execInstrBr,MachineState.getReg_setPC,getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem,hs4_reg,h1,h4',h20',h28',h30',
        ne_eq,reduceCtorEq,not_false_eq_true,not_true,and_self,and_false,false_and,ite_false,
        hs3_keep reg h1 h4' h20' h28' h30' h31']
    have hrun : ∀ k,execute img (5+k) s4 true=(do let z←execute img k t true;return z.charge 5 0):= by
      intro k
      have r5:=step1 (by simpa [pushBitsFixedTail] using hf 8 (by decide) s4 ps4)
        (ord_step trivial (by simpa [memoryArgumentsValid,memAccess] using hsd_valid)) (4+k)
      have r6:=step1 (by simpa [pushBitsFixedTail] using hf 9 (by decide) s5 ps5) (ord_step trivial rfl) (3+k)
      have r7:=step1 (by simpa [pushBitsFixedTail] using hf 10 (by decide) s6 ps6) (ord_step trivial rfl) (2+k)
      have r8:=step1 (by simpa [pushBitsFixedTail] using hf 11 (by decide) s7 ps7) (ord_step trivial rfl) (1+k)
      have r9:=step1 (by simpa [pushBitsFixedTail] using hf 12 (by decide) s8 ps8) (ord_step trivial rfl) k
      rw [show 5+k=1+(4+k) by omega,r5,show execInstrBr s4 (.SD .x20 .x4 0#12)=s5 from rfl,
        show 4+k=1+(3+k) by omega,r6,show execInstrBr s5 (.ADDI .x20 .x20 8#12)=s6 from rfl,
        show 3+k=1+(2+k) by omega,r7,show execInstrBr s6 (.SUB .x30 .x0 .x1)=s7 from rfl,
        show 2+k=1+(1+k) by omega,r8,show execInstrBr s7 (.SRL .x4 .x31 .x30)=s8 from rfl,r9]
      simp only [bind_assoc,pure_bind]
      apply bind_congr;intro z;apply congrArg Pure.pure;cases z;simp [Execution.charge];omega
    refine ⟨t,9,by simp[r,hnf],?_,?_,pt,hkeep,?_⟩
    · intro fuel;rw [show 9+fuel=4+(5+fuel) by omega,hpre (5+fuel),hrun]
      simp only [bind_assoc,pure_bind]
      apply bind_congr;intro z;apply congrArg Pure.pure;cases z;simp [Execution.charge];omega
    · have hdiv_new:(bs++bits).length/64=q+1:= by rw [List.length_append,hlen];omega
      have hmod_new:(bs++bits).length%64=r+w-64:= by rw [List.length_append,hlen];omega
      refine ⟨hb.aligned,by rw [List.length_append,hlen];exact hfit2,?_,?_,?_,?_⟩
      · rw [hdiv_new,h20]
      · rw [hmod_new,hx1]
      · rw [hdiv_new,show (bs++bits).drop (64*(q+1))=bits.drop (64-r) by
          rw [List.drop_append]
          have h1:bs.length≤64*(q+1):= by omega
          have h2:64*(q+1)-bs.length=64-r:= by omega
          rw [List.drop_eq_nil_of_le h1,List.nil_append,h2],h4]
      · intro k hk;rw [hdiv_new] at hk
        rw [hm]
        by_cases hkq:k=q
        · subst hkq;rw [ite_eq_left rfl,List.drop_append_of_le_length (by omega)]
          congr 1;rw [List.take_append (l₁:=bs.drop (64*q)) (l₂:=bits) (i:=64)];congr 1
          · exact (List.take_of_length_le (by rw [List.length_drop];omega)).symm
          · congr 1;rw [List.length_drop];omega
        · have hne:BitVec.ofNat 64 (base+8*k)≠BitVec.ofNat 64 (base+8*q):= by
            intro eq;have he:=congrArg BitVec.toNat eq;have hf':=hb.fit
            rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf';omega),
              Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf';omega)] at he;omega
          have hk64:64*(k+1)≤bs.length:= by omega
          rw [ite_eq_right hne,hb.mem k (by omega),List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by rw [List.length_drop];omega)]
    · intro a ha;rw [hm];rcases ha with hl|hne
      · exact absurd hl hnf
      · rw [ite_eq_right hne]

theorem push_bits_run (startPC w : Nat) (hw1 : 1 ≤ w) (hw64 : w ≤ 64)
    (base : Nat) (bs : List Bool) (v : Nat)
    (s : MachineState) (hb : BitBuf s base bs)
    (hfit2 : base + 8 * ((bs.length + w + 63) / 64) + 64 ≤ MEMORY_BYTES)
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 v)
    (hpc : s.pc = wordPC startPC)
    (hf : ∀ j < (pushBitsInstrs w).length, ∀ x, x.pc = wordPC (startPC + j) →
      fetch img x = some (.base ((pushBitsInstrs w).getD j .EBREAK))) :
    ∃ t : MachineState, ∃ cyc : Nat,
      cyc = (if w < 64 then 2 + (if bs.length % 64 + w < 64 then 6 else 9) else (if bs.length % 64 + w < 64 then 6 else 11)) ∧
      (∀ fuel, execute img (cyc + fuel) s true =
        (do let z ← execute img fuel t true; return z.charge cyc 0)) ∧
      BitBuf t base (bs ++ bitsOfNat w v) ∧
      t.pc = wordPC (startPC + (pushBitsInstrs w).length) ∧
      (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x20 → q ≠ .x28 → q ≠ .x30 → q ≠ .x31 →
        t.getReg q = s.getReg q) ∧
      (∀ a : Word, (bs.length % 64 + w < 64 ∨ a ≠ BitVec.ofNat 64 (base + 8 * (bs.length / 64))) →
        t.getMem a = s.getMem a) := by
  by_cases hwlt : w < 64
  · have hlenP : (pushBitsInstrs w).length = 15 := by simp [pushBits_len, hwlt]
    set s1 := execInstrBr s (.SLLI .x31 .x31 (BitVec.ofNat 6 (64 - w)))
    set s2 := execInstrBr s1 (.SRLI .x31 .x31 (BitVec.ofNat 6 (64 - w)))
    have ps1 : s1.pc = wordPC (startPC + 1) := by rw [ord_pc_add trivial, hpc, wordPC_add4]
    have ps2 : s2.pc = wordPC (startPC + 2) := by rw [ord_pc_add trivial, ps1, wordPC_add4]
    have hs2_31 : s2.getReg .x31 = pack64 (bitsOfNat w v) := by
      rw [pack64_bitsOfNat w v hw64]
      simp only [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hx31,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
          Nat.testBit_mod_two_pow]
      have hsh : (BitVec.ofNat 6 (64 - w)).toNat = 64 - w := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hsh]
      by_cases hlt : i < w
      · rw [decide_eq_true hlt, Bool.true_and, BitVec.getLsbD_shiftLeft,
            decide_eq_true (show 64 - w + i < 64 by omega), Bool.true_and,
            decide_eq_false (show ¬ 64 - w + i < 64 - w by omega), Bool.not_false, Bool.true_and,
            show 64 - w + i - (64 - w) = i by omega, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
      · rw [decide_eq_false hlt, Bool.false_and, BitVec.getLsbD_of_ge _ _ (by omega)]
    have hb2 : BitBuf s2 base bs :=
      ⟨hb.aligned, hb.fit,
       by simp [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb.x20],
       by simp [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb.x1],
       by simp [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hb.x4],
       fun k hk => by simp [s2, s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg, hb.mem k hk]⟩
    have hf_tail : ∀ j < 13, ∀ x, x.pc = wordPC (startPC + 2 + j) →
        fetch img x = some (.base ((pushBitsFixedTail w).getD j .EBREAK)) := by
      intro j hj x px
      have f := hf (2 + j) (by omega) x (by simpa [Nat.add_assoc] using px)
      have heq : (pushBitsInstrs w).getD (2 + j) .EBREAK = (pushBitsFixedTail w).getD j .EBREAK := by
        interval_cases j <;> simp [pushBitsInstrs, hwlt, pushBitsFixedTail]
      rwa [heq] at f
    obtain ⟨t, cyc, hcyc, hrun, hbt, hpt, hkt, hmt⟩ := push_fixed_tail_run (startPC + 2) w hw1 hwlt
      base bs (bitsOfNat w v) (bitsOfNat_length w v) s2 hb2 hfit2 hs2_31 ps2 hf_tail
    refine ⟨t, 2 + cyc, by simp [hwlt, hcyc], ?_, hbt, by rw [hpt, hlenP], ?_, ?_⟩
    · intro fuel
      have r0 := step1 (by simpa [pushBitsInstrs, hwlt] using hf 0 (by omega) s (by simpa using hpc))
          (ord_step trivial rfl) (1 + (cyc + fuel))
      have r1 := step1 (by simpa [pushBitsInstrs, hwlt] using hf 1 (by omega) s1 ps1)
          (ord_step trivial rfl) (cyc + fuel)
      rw [show 2 + cyc + fuel = 1 + (1 + (cyc + fuel)) by omega, r0, r1, hrun fuel]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
    · intro q h1 h4 h20 h28 h30 h31
      rw [hkt q h1 h4 h20 h28 h30 h31]
      simp [s2, s1, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h31]
    · intro a ha; rw [hmt a ha]; simp [s2, s1, execInstrBr]
  · have hw_eq : w = 64 := by omega
    subst hw_eq
    have hlenP : (pushBitsInstrs 64).length = 13 := by simp [pushBits_len]
    have hx31' : s.getReg .x31 = pack64 (bitsOfNat 64 v) := by
      rw [pack64_bitsOfNat 64 v (le_refl _), hx31]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have hf_tail : ∀ j < 13, ∀ x, x.pc = wordPC (startPC + j) →
        fetch img x = some (.base ((pushBitsTail 64).getD j .EBREAK)) := by
      intro j hj x px
      have f := hf j (by omega) x px
      have heq : (pushBitsInstrs 64).getD j .EBREAK = (pushBitsTail 64).getD j .EBREAK := by
        simp [pushBitsInstrs, pushBitsTail]
      rwa [heq] at f
    obtain ⟨t, cyc, hcyc, hrun, hbt, hpt, hkt, hmt⟩ := push_tail_run startPC 64 hw1 hw64
      base bs (bitsOfNat 64 v) (bitsOfNat_length 64 v) s hb hfit2 hx31' hpc hf_tail
    exact ⟨t, cyc, by simp [hcyc], hrun, hbt, by rw [hpt, hlenP], hkt, hmt⟩

/-! Saved full-word continuation. -/

/-! ### `capCostBound` — kernel-verified `≤ 9,718` tree DP bound for `k ≤ 128` -/

/-- Full-word push with a four-cycle zero-residue path and a seven-cycle
nonzero-residue path. The thirteen-word footprint and exit PC are unchanged. -/
theorem push_bits64_run (startPC base : Nat) (bs bits : List Bool) (hlen : bits.length = 64)
    (s : MachineState) (hb : BitBuf s base bs)
    (hfit2 : base + 8 * ((bs.length + 64 + 63) / 64) + 64 ≤ MEMORY_BYTES)
    (hx31 : s.getReg .x31 = pack64 bits)
    (hpc : s.pc = wordPC startPC)
    (hf : ∀ j < 13, ∀ x, x.pc = wordPC (startPC + j) →
      fetch img x = some (.base (pushBits64Instrs.getD j .EBREAK))) :
    ∃ t : MachineState, ∃ cyc : Nat,
      cyc = (if bs.length % 64 = 0 then 4 else 7) ∧
      (∀ fuel, execute img (cyc + fuel) s true =
        (do let z ← execute img fuel t true; return z.charge cyc 0)) ∧
      BitBuf t base (bs ++ bits) ∧
      t.pc = wordPC (startPC + 13) ∧
      (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x20 → q ≠ .x28 → q ≠ .x30 → q ≠ .x31 →
        t.getReg q = s.getReg q) ∧
      (∀ a : Word, (bs.length % 64 + 64 < 64 ∨ a ≠ BitVec.ofNat 64 (base + 8 * (bs.length / 64))) →
        t.getMem a = s.getMem a) ∧
      (bs.length % 64 = 0 ∨ t.getReg .x30 = BitVec.ofNat 64 (2^64 - bs.length % 64)) := by
  have hr := Nat.mod_lt bs.length (by decide : 0 < 64)
  set r := bs.length % 64
  set q := bs.length / 64
  set s1 := execInstrBr s (.BNE .x1 .x0 28)
  have hs1_1 : s1.getReg .x1 = BitVec.ofNat 64 r := by
    simpa only [s1, bne_getReg] using hb.x1
  have hs1_31 : s1.getReg .x31 = pack64 bits := by
    simpa only [s1, bne_getReg] using hx31
  have hs1_keep (reg : Reg) : s1.getReg reg = s.getReg reg := by
    exact bne_getReg s .x1 .x0 reg 28
  have hs1_mem : s1.mem = s.mem := bne_mem s .x1 .x0 28
  have hfinish (t : MachineState) (cc : Nat)
      (hcc : 1 + cc = if r = 0 then 4 else 7)
      (pt : t.pc = wordPC (startPC + 13))
      (hx1 : t.getReg .x1 = BitVec.ofNat 64 r)
      (h20 : t.getReg .x20 = BitVec.ofNat 64 (base + 8 * (q + 1)))
      (h4 : t.getReg .x4 = pack64 (bits.drop (64 - r)))
      (hm : ∀ a, t.getMem a =
        if a = BitVec.ofNat 64 (base + 8 * q) then
          pack64 (bs.drop (64 * q) ++ bits.take (64 - r)) else s.getMem a)
      (hkeep : ∀ reg, reg ≠ .x1 → reg ≠ .x4 → reg ≠ .x20 → reg ≠ .x28 → reg ≠ .x30 → reg ≠ .x31 →
        t.getReg reg = s.getReg reg)
      (hx30 : r = 0 ∨ t.getReg .x30 = BitVec.ofNat 64 (2^64 - r))
      (hrun : ∀ k, execute img (cc + k) s1 true =
        (do let z ← execute img k t true; return z.charge cc 0)) :
      ∃ t : MachineState, ∃ cyc : Nat, cyc = (if r = 0 then 4 else 7) ∧
        (∀ fuel, execute img (cyc + fuel) s true =
          (do let z ← execute img fuel t true; return z.charge cyc 0)) ∧
        BitBuf t base (bs ++ bits) ∧ t.pc = wordPC (startPC + 13) ∧
        (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x20 → q ≠ .x28 → q ≠ .x30 → q ≠ .x31 →
          t.getReg q = s.getReg q) ∧
        (∀ a : Word, (r + 64 < 64 ∨ a ≠ BitVec.ofNat 64 (base + 8 * q)) →
          t.getMem a = s.getMem a) ∧
        (r = 0 ∨ t.getReg .x30 = BitVec.ofNat 64 (2^64 - r)) := by
    have hdiv_new : (bs ++ bits).length / 64 = q + 1 := by rw [List.length_append, hlen]; omega
    have hmod_new : (bs ++ bits).length % 64 = r := by rw [List.length_append, hlen]; omega
    have hstep : ∀ k, execute img ((1 + cc) + k) s true =
        (do let z ← execute img k t true; return z.charge (1 + cc) 0) := by
      intro k
      rw [show 1 + cc + k = 1 + (cc + k) by omega,
        step1 (by simpa [pushBits64Instrs] using hf 0 (by decide) s (by simpa using hpc))
          (ord_step trivial rfl) (cc + k),
        show execInstrBr s (.BNE .x1 .x0 28#13) = s1 from rfl, hrun]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
    refine ⟨t, 1 + cc, hcc, ?_, ?_, pt, hkeep, ?_, hx30⟩
    · intro fuel; rw [hstep]
    · refine ⟨hb.aligned, by rw [List.length_append, hlen]; exact hfit2, ?_, ?_, ?_, ?_⟩
      · rw [hdiv_new, h20]
      · rw [hmod_new, hx1]
      · rw [hdiv_new, show (bs ++ bits).drop (64 * (q + 1)) = bits.drop (64 - r) by
          rw [List.drop_append]
          have h1 : bs.length ≤ 64 * (q + 1) := by omega
          have h2 : 64 * (q + 1) - bs.length = 64 - r := by omega
          rw [List.drop_eq_nil_of_le h1, List.nil_append, h2], h4]
      · intro k hk; rw [hdiv_new] at hk
        rw [hm]
        by_cases hkq : k = q
        · subst hkq; rw [ite_eq_left rfl, List.drop_append_of_le_length (by omega)]
          congr 1
          rw [List.take_append (l₁ := bs.drop (64 * q)) (l₂ := bits) (i := 64)]
          congr 1
          · exact (List.take_of_length_le (by rw [List.length_drop]; omega)).symm
          · congr 1; rw [List.length_drop]; omega
        · have hne : BitVec.ofNat 64 (base + 8 * k) ≠ BitVec.ofNat 64 (base + 8 * q) := by
            intro eq; have he := congrArg BitVec.toNat eq
            have hf' := hb.fit
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf'; omega),
              Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf'; omega)] at he
            omega
          have hk64 : 64 * (k + 1) ≤ bs.length := by omega
          rw [ite_eq_right hne, hb.mem k (by omega),
            List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · intro a ha
      rw [hm]
      rcases ha with hl | hne
      · omega
      · rw [ite_eq_right hne]
  by_cases hr0 : r = 0
  · have hz : s.getReg .x1 = 0#64 := by
      rw [hb.x1, show bs.length % 64 = 0 from hr0]
    have ps1 : s1.pc = wordPC (startPC + 1) := by
      simp only [s1, execInstrBr, hz, show s.getReg .x0 = 0#64 from rfl, bne_self_eq_false,
        Bool.false_eq_true, ite_false, pc_setPC, hpc, wordPC_add4]
    set s2 := execInstrBr s1 (.SD .x20 .x31 0)
    set s3 := execInstrBr s2 (.ADDI .x20 .x20 8)
    set t := execInstrBr s3 (.JAL .x0 40)
    have hsd_valid : accessValid (s1.getReg .x20 + signExtend12 0) 8 = true := by
      have ha := hb.aligned; have hf' := hb.fit
      rw [hs1_keep, hb.x20, show signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 0 from by decide,
        BitVec.add_zero]
      exact TwoPermutationPrototype.Opening.aligned_access _ (by omega) (by unfold MEMORY_BYTES at *; omega)
    have ps2 : s2.pc = wordPC (startPC + 2) := by rw [ord_pc_add trivial, ps1, wordPC_add4]
    have ps3 : s3.pc = wordPC (startPC + 3) := by rw [ord_pc_add trivial, ps2, wordPC_add4]
    have pt : t.pc = wordPC (startPC + 13) := by
      simp only [t, execInstrBr, pc_setPC, ps3]
      change wordPC (startPC + 3) + BitVec.ofNat 64 (4 * 10) = wordPC (startPC + 13)
      rw [wordPC_add_k]
    have h20 : t.getReg .x20 = BitVec.ofNat 64 (base + 8 * (q + 1)) := by
      simp only [t, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, hs1_keep, hb.x20,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, false_and, ite_true, ite_false]
      rw [show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, signExtend12_ofNat_lt 8 (by decide), ← BitVec.ofNat_add]
      congr 1
    have hm : ∀ a, t.getMem a =
        if a = BitVec.ofNat 64 (base + 8 * q) then
          pack64 (bs.drop (64 * q) ++ bits.take (64 - r)) else s.getMem a := by
      intro a
      simp only [t, s3, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      change s2.getMem a = _
      simp only [s2, execInstrBr, MachineState.getMem_setPC, hs1_keep, hb.x20,
        show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero, hs1_31, hx31]
      by_cases heq : a = BitVec.ofNat 64 (base + 8 * q)
      · subst heq; rw [ite_eq_left rfl, MachineState.getMem_setMem_eq]
        rw [hr0, Nat.sub_zero, List.take_of_length_le (by omega)]
        have hd : bs.drop (64 * q) = [] := by
          apply List.drop_eq_nil_of_le
          have hdm := Nat.mod_add_div bs.length 64
          dsimp [q] at *
          omega
        rw [hd, List.nil_append]
      · rw [ite_eq_right heq, MachineState.getMem_setMem_ne heq]
        exact congrFun hs1_mem a
    refine hfinish t 3 (by simp [hr0]) pt ?_ h20 ?_ hm ?_ ?_ ?_
    · rw [show t.getReg .x1 = s2.getReg .x1 by
        simp [t, s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any],
        show s2.getReg .x1 = s1.getReg .x1 from
          TwoPermutationPrototype.Opening.getReg_setMem s1
            (s1.getReg .x20 + signExtend12 0) (s1.getReg .x31) .x1]
      exact hs1_1
    · rw [hr0, Nat.sub_zero, List.drop_eq_nil_of_le (by omega)]
      have hz4 : s.getReg .x4 = 0 := by
        rw [hb.x4]
        have hd : bs.drop (64 * (bs.length / 64)) = [] := by
          apply List.drop_eq_nil_of_le
          have hdm := Nat.mod_add_div bs.length 64
          omega
        rw [hd]; rfl
      simp only [t, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, hs1_keep, hz4,
        ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false, pack64, pack64Nat]
      rfl
    · intro reg h1 h4 h20' h28 h30 h31
      simp only [t, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, h20', ne_eq, reduceCtorEq,
        not_false_eq_true, not_true, and_self, and_false, false_and, ite_false, hs1_keep]
    · exact Or.inl hr0
    · intro k
      have r1 := step1 (by simpa [pushBits64Instrs] using hf 1 (by decide) s1 ps1)
        (ord_step trivial (by simpa [memoryArgumentsValid, memAccess] using hsd_valid)) (2 + k)
      have r2 := step1 (by simpa [pushBits64Instrs] using hf 2 (by decide) s2 ps2) (ord_step trivial rfl) (1 + k)
      have r3 := step1 (by simpa [pushBits64Instrs] using hf 3 (by decide) s3 ps3) (ord_step trivial rfl) k
      rw [show 3 + k = 1 + (2 + k) by omega, r1,
        show execInstrBr s1 (.SD .x20 .x31 0#12) = s2 from rfl,
        show 2 + k = 1 + (1 + k) by omega, r2,
        show execInstrBr s2 (.ADDI .x20 .x20 8#12) = s3 from rfl, r3]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
  · have hnz : s.getReg .x1 ≠ 0 := by
      rw [hb.x1]; intro h; have he := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2^64)] at he; exact hr0 he
    have ps1 : s1.pc = wordPC (startPC + 7) := by
      have hcond : (s.getReg .x1 != s.getReg .x0) = true := by
        rw [show s.getReg .x0 = 0#64 from rfl, bne_iff_ne]; exact hnz
      simp only [s1, execInstrBr, hcond, ite_true, pc_setPC, hpc,
        show signExtend13 28 = BitVec.ofNat 64 (4 * 7) from rfl, wordPC_add_k]
    set s2 := execInstrBr s1 (.SUB .x30 .x0 .x1)
    set s3 := execInstrBr s2 (.SLL .x28 .x31 .x1)
    set s4 := execInstrBr s3 (.OR .x4 .x4 .x28)
    set s5 := execInstrBr s4 (.SD .x20 .x4 0)
    set s6 := execInstrBr s5 (.ADDI .x20 .x20 8)
    set t := execInstrBr s6 (.SRL .x4 .x31 .x30)
    have ps2 : s2.pc = wordPC (startPC + 8) := by rw [ord_pc_add trivial, ps1, wordPC_add4]
    have ps3 : s3.pc = wordPC (startPC + 9) := by rw [ord_pc_add trivial, ps2, wordPC_add4]
    have ps4 : s4.pc = wordPC (startPC + 10) := by rw [ord_pc_add trivial, ps3, wordPC_add4]
    have ps5 : s5.pc = wordPC (startPC + 11) := by rw [ord_pc_add trivial, ps4, wordPC_add4]
    have ps6 : s6.pc = wordPC (startPC + 12) := by rw [ord_pc_add trivial, ps5, wordPC_add4]
    have pt : t.pc = wordPC (startPC + 13) := by rw [ord_pc_add trivial, ps6, wordPC_add4]
    have hs2_30 : s2.getReg .x30 = BitVec.ofNat 64 (2^64 - r) := by
      simp only [s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs1_1,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, show s1.getReg .x0 = 0#64 from rfl, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Nat.zero_mod, Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega : r < 2^64),
        Nat.mod_eq_of_lt (by omega : 2^64 - r < 2^64)]
    have hs3_28 : s3.getReg .x28 = pack64 bits <<< r := by
      simp only [s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        show s2.getReg .x31 = s1.getReg .x31 by simp [s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any], hs1_31,
        show s2.getReg .x1 = s1.getReg .x1 by simp [s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any], hs1_1,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
      change pack64 bits <<< ((BitVec.ofNat 64 r).toNat % 64) = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2^64), Nat.mod_eq_of_lt hr]
    have hs4_4 : s4.getReg .x4 = pack64 (bs.drop (64 * q)) ||| (pack64 bits <<< r) := by
      rw [show s4.getReg .x4 = s3.getReg .x4 ||| s3.getReg .x28 by
        simp only [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true], hs3_28]
      simp only [s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs1_keep, hb.x4,
        ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
      rfl
    have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 (base + 8 * q) := by
      simp only [s4, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs1_keep, hb.x20,
        ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
      rfl
    have hsd_valid : accessValid (s4.getReg .x20 + signExtend12 0) 8 = true := by
      have ha := hb.aligned; have hf' := hb.fit
      rw [hs4_20, show signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 0 from by decide, BitVec.add_zero]
      exact TwoPermutationPrototype.Opening.aligned_access _ (by omega) (by unfold MEMORY_BYTES at *; omega)
    have h20 : t.getReg .x20 = BitVec.ofNat 64 (base + 8 * (q + 1)) := by
      simp only [t, s6, s5, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, hs4_20,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_true, ite_false]
      rw [show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, signExtend12_ofNat_lt 8 (by decide), ← BitVec.ofNat_add]
      congr 1
    have hm : ∀ a, t.getMem a =
        if a = BitVec.ofNat 64 (base + 8 * q) then
          pack64 (bs.drop (64 * q) ++ bits.take (64 - r)) else s.getMem a := by
      intro a
      simp only [t, s6, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      change s5.getMem a = _
      simp only [s5, execInstrBr, MachineState.getMem_setPC, hs4_20, hs4_4,
        show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]
      by_cases heq : a = BitVec.ofNat 64 (base + 8 * q)
      · subst heq
        rw [ite_eq_left rfl, MachineState.getMem_setMem_eq]
        have ha : (bs.drop (64 * q)).length = r := by rw [List.length_drop]; omega
        rw [← ha]
        exact (pack64_append_lo64 _ _ (by omega) (by omega)).symm
      · rw [ite_eq_right heq, MachineState.getMem_setMem_ne heq]
        simp only [s4, s3, s2, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
        exact congrFun hs1_mem a
    refine hfinish t 6 (by simp [hr0]) pt ?_ h20 ?_ hm ?_ ?_ ?_
    · simp only [t, s6, s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, hs1_1,
        ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
    · have ht31 : s6.getReg .x31 = pack64 bits := by
        simp only [s6, s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          TwoPermutationPrototype.Opening.getReg_setMem, hs1_31,
          ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
      have ht30 : s6.getReg .x30 = BitVec.ofNat 64 (2^64 - r) := by
        simp only [s6, s5, s4, s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          TwoPermutationPrototype.Opening.getReg_setMem, hs2_30,
          ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
      simp only [t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, ht31, ht30,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
      change pack64 bits >>> ((BitVec.ofNat 64 (2^64 - r)).toNat % 64) = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2^64 - r < 2^64),
        show (2^64 - r) % 64 = 64 - r by omega]
      have hhi := pack64_append_hi (bs.drop (64 * q)) bits (by rw [List.length_drop]; omega)
        (by rw [List.length_drop]; omega) (by omega)
      simpa [show (bs.drop (64 * q)).length = r by rw [List.length_drop]; omega] using hhi.symm
    · intro reg h1 h4 h20' h28 h30 h31
      simp only [t, s6, s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, h4, h20', h28, h30, and_false, ite_false, hs1_keep]
    · refine Or.inr ?_
      have ht30' : s6.getReg .x30 = BitVec.ofNat 64 (2^64 - r) := by
        simp only [s6, s5, s4, s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          TwoPermutationPrototype.Opening.getReg_setMem, hs2_30,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_false]
      simp only [t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, ht30',
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_false]
    · intro k
      have r2 := step1 (by simpa [pushBits64Instrs] using hf 7 (by decide) s1 ps1) (ord_step trivial rfl) (5 + k)
      have r3 := step1 (by simpa [pushBits64Instrs] using hf 8 (by decide) s2 ps2) (ord_step trivial rfl) (4 + k)
      have r4 := step1 (by simpa [pushBits64Instrs] using hf 9 (by decide) s3 ps3) (ord_step trivial rfl) (3 + k)
      have r5 := step1 (by simpa [pushBits64Instrs] using hf 10 (by decide) s4 ps4)
        (ord_step trivial (by simpa [memoryArgumentsValid, memAccess] using hsd_valid)) (2 + k)
      have r6 := step1 (by simpa [pushBits64Instrs] using hf 11 (by decide) s5 ps5) (ord_step trivial rfl) (1 + k)
      have r7 := step1 (by simpa [pushBits64Instrs] using hf 12 (by decide) s6 ps6) (ord_step trivial rfl) k
      rw [show 6 + k = 1 + (5 + k) by omega, r2,
        show execInstrBr s1 (.SUB .x30 .x0 .x1) = s2 from rfl,
        show 5 + k = 1 + (4 + k) by omega, r3,
        show execInstrBr s2 (.SLL .x28 .x31 .x1) = s3 from rfl,
        show 4 + k = 1 + (3 + k) by omega, r4,
        show execInstrBr s3 (.OR .x4 .x4 .x28) = s4 from rfl,
        show 3 + k = 1 + (2 + k) by omega, r5,
        show execInstrBr s4 (.SD .x20 .x4 0#12) = s5 from rfl,
        show 2 + k = 1 + (1 + k) by omega, r6,
        show execInstrBr s5 (.ADDI .x20 .x20 8#12) = s6 from rfl, r7]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega

/-- Saved full-word continuation with a four-cycle zero-residue path and a six-cycle
nonzero-residue path. `x30` was computed by the preceding full-word push. The thirteen-word footprint and exit PC are unchanged. -/
theorem push_bits64_saved_run (startPC base : Nat) (bs bits : List Bool) (hlen : bits.length = 64)
    (s : MachineState) (hb : BitBuf s base bs)
    (hfit2 : base + 8 * ((bs.length + 64 + 63) / 64) + 64 ≤ MEMORY_BYTES)
    (hx31 : s.getReg .x31 = pack64 bits)
    (hx30in : bs.length % 64 = 0 ∨ s.getReg .x30 = BitVec.ofNat 64 (2^64 - bs.length % 64))
    (hpc : s.pc = wordPC startPC)
    (hf : ∀ j < 13, ∀ x, x.pc = wordPC (startPC + j) →
      fetch img x = some (.base (pushBits64SavedInstrs.getD j .EBREAK))) :
    ∃ t : MachineState, ∃ cyc : Nat,
      cyc = (if bs.length % 64 = 0 then 4 else 6) ∧
      (∀ fuel, execute img (cyc + fuel) s true =
        (do let z ← execute img fuel t true; return z.charge cyc 0)) ∧
      BitBuf t base (bs ++ bits) ∧
      t.pc = wordPC (startPC + 13) ∧
      (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x20 → q ≠ .x28 → q ≠ .x30 → q ≠ .x31 →
        t.getReg q = s.getReg q) ∧
      (∀ a : Word, (bs.length % 64 + 64 < 64 ∨ a ≠ BitVec.ofNat 64 (base + 8 * (bs.length / 64))) →
        t.getMem a = s.getMem a) ∧
      (bs.length % 64 = 0 ∨ t.getReg .x30 = BitVec.ofNat 64 (2^64 - bs.length % 64)) := by
  have hr := Nat.mod_lt bs.length (by decide : 0 < 64)
  set r := bs.length % 64
  set q := bs.length / 64
  set s1 := execInstrBr s (.BNE .x1 .x0 32)
  have hs1_1 : s1.getReg .x1 = BitVec.ofNat 64 r := by
    simpa only [s1, bne_getReg] using hb.x1
  have hs1_31 : s1.getReg .x31 = pack64 bits := by
    simpa only [s1, bne_getReg] using hx31
  have hs1_keep (reg : Reg) : s1.getReg reg = s.getReg reg := by
    exact bne_getReg s .x1 .x0 reg 32
  have hs1_mem : s1.mem = s.mem := bne_mem s .x1 .x0 32
  have hfinish (t : MachineState) (cc : Nat)
      (hcc : 1 + cc = if r = 0 then 4 else 6)
      (pt : t.pc = wordPC (startPC + 13))
      (hx1 : t.getReg .x1 = BitVec.ofNat 64 r)
      (h20 : t.getReg .x20 = BitVec.ofNat 64 (base + 8 * (q + 1)))
      (h4 : t.getReg .x4 = pack64 (bits.drop (64 - r)))
      (hm : ∀ a, t.getMem a =
        if a = BitVec.ofNat 64 (base + 8 * q) then
          pack64 (bs.drop (64 * q) ++ bits.take (64 - r)) else s.getMem a)
      (hkeep : ∀ reg, reg ≠ .x1 → reg ≠ .x4 → reg ≠ .x20 → reg ≠ .x28 → reg ≠ .x30 → reg ≠ .x31 →
        t.getReg reg = s.getReg reg)
      (hx30 : r = 0 ∨ t.getReg .x30 = BitVec.ofNat 64 (2^64 - r))
      (hrun : ∀ k, execute img (cc + k) s1 true =
        (do let z ← execute img k t true; return z.charge cc 0)) :
      ∃ t : MachineState, ∃ cyc : Nat, cyc = (if r = 0 then 4 else 6) ∧
        (∀ fuel, execute img (cyc + fuel) s true =
          (do let z ← execute img fuel t true; return z.charge cyc 0)) ∧
        BitBuf t base (bs ++ bits) ∧ t.pc = wordPC (startPC + 13) ∧
        (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x20 → q ≠ .x28 → q ≠ .x30 → q ≠ .x31 →
          t.getReg q = s.getReg q) ∧
        (∀ a : Word, (r + 64 < 64 ∨ a ≠ BitVec.ofNat 64 (base + 8 * q)) →
          t.getMem a = s.getMem a) ∧
        (r = 0 ∨ t.getReg .x30 = BitVec.ofNat 64 (2^64 - r)) := by
    have hdiv_new : (bs ++ bits).length / 64 = q + 1 := by rw [List.length_append, hlen]; omega
    have hmod_new : (bs ++ bits).length % 64 = r := by rw [List.length_append, hlen]; omega
    have hstep : ∀ k, execute img ((1 + cc) + k) s true =
        (do let z ← execute img k t true; return z.charge (1 + cc) 0) := by
      intro k
      rw [show 1 + cc + k = 1 + (cc + k) by omega,
        step1 (by simpa [pushBits64SavedInstrs] using hf 0 (by decide) s (by simpa using hpc))
          (ord_step trivial rfl) (cc + k),
        show execInstrBr s (.BNE .x1 .x0 32#13) = s1 from rfl, hrun]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
    refine ⟨t, 1 + cc, hcc, ?_, ?_, pt, hkeep, ?_, hx30⟩
    · intro fuel; rw [hstep]
    · refine ⟨hb.aligned, by rw [List.length_append, hlen]; exact hfit2, ?_, ?_, ?_, ?_⟩
      · rw [hdiv_new, h20]
      · rw [hmod_new, hx1]
      · rw [hdiv_new, show (bs ++ bits).drop (64 * (q + 1)) = bits.drop (64 - r) by
          rw [List.drop_append]
          have h1 : bs.length ≤ 64 * (q + 1) := by omega
          have h2 : 64 * (q + 1) - bs.length = 64 - r := by omega
          rw [List.drop_eq_nil_of_le h1, List.nil_append, h2], h4]
      · intro k hk; rw [hdiv_new] at hk
        rw [hm]
        by_cases hkq : k = q
        · subst hkq; rw [ite_eq_left rfl, List.drop_append_of_le_length (by omega)]
          congr 1
          rw [List.take_append (l₁ := bs.drop (64 * q)) (l₂ := bits) (i := 64)]
          congr 1
          · exact (List.take_of_length_le (by rw [List.length_drop]; omega)).symm
          · congr 1; rw [List.length_drop]; omega
        · have hne : BitVec.ofNat 64 (base + 8 * k) ≠ BitVec.ofNat 64 (base + 8 * q) := by
            intro eq; have he := congrArg BitVec.toNat eq
            have hf' := hb.fit
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf'; omega),
              Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hf'; omega)] at he
            omega
          have hk64 : 64 * (k + 1) ≤ bs.length := by omega
          rw [ite_eq_right hne, hb.mem k (by omega),
            List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · intro a ha
      rw [hm]
      rcases ha with hl | hne
      · omega
      · rw [ite_eq_right hne]
  by_cases hr0 : r = 0
  · have hz : s.getReg .x1 = 0#64 := by
      rw [hb.x1, show bs.length % 64 = 0 from hr0]
    have ps1 : s1.pc = wordPC (startPC + 1) := by
      simp only [s1, execInstrBr, hz, show s.getReg .x0 = 0#64 from rfl, bne_self_eq_false,
        Bool.false_eq_true, ite_false, pc_setPC, hpc, wordPC_add4]
    set s2 := execInstrBr s1 (.SD .x20 .x31 0)
    set s3 := execInstrBr s2 (.ADDI .x20 .x20 8)
    set t := execInstrBr s3 (.JAL .x0 40)
    have hsd_valid : accessValid (s1.getReg .x20 + signExtend12 0) 8 = true := by
      have ha := hb.aligned; have hf' := hb.fit
      rw [hs1_keep, hb.x20, show signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 0 from by decide,
        BitVec.add_zero]
      exact TwoPermutationPrototype.Opening.aligned_access _ (by omega) (by unfold MEMORY_BYTES at *; omega)
    have ps2 : s2.pc = wordPC (startPC + 2) := by rw [ord_pc_add trivial, ps1, wordPC_add4]
    have ps3 : s3.pc = wordPC (startPC + 3) := by rw [ord_pc_add trivial, ps2, wordPC_add4]
    have pt : t.pc = wordPC (startPC + 13) := by
      simp only [t, execInstrBr, pc_setPC, ps3]
      change wordPC (startPC + 3) + BitVec.ofNat 64 (4 * 10) = wordPC (startPC + 13)
      rw [wordPC_add_k]
    have h20 : t.getReg .x20 = BitVec.ofNat 64 (base + 8 * (q + 1)) := by
      simp only [t, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, hs1_keep, hb.x20,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, false_and, ite_true, ite_false]
      rw [show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, signExtend12_ofNat_lt 8 (by decide), ← BitVec.ofNat_add]
      congr 1
    have hm : ∀ a, t.getMem a =
        if a = BitVec.ofNat 64 (base + 8 * q) then
          pack64 (bs.drop (64 * q) ++ bits.take (64 - r)) else s.getMem a := by
      intro a
      simp only [t, s3, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      change s2.getMem a = _
      simp only [s2, execInstrBr, MachineState.getMem_setPC, hs1_keep, hb.x20,
        show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero, hs1_31, hx31]
      by_cases heq : a = BitVec.ofNat 64 (base + 8 * q)
      · subst heq; rw [ite_eq_left rfl, MachineState.getMem_setMem_eq]
        rw [hr0, Nat.sub_zero, List.take_of_length_le (by omega)]
        have hd : bs.drop (64 * q) = [] := by
          apply List.drop_eq_nil_of_le
          have hdm := Nat.mod_add_div bs.length 64
          dsimp [q] at *
          omega
        rw [hd, List.nil_append]
      · rw [ite_eq_right heq, MachineState.getMem_setMem_ne heq]
        exact congrFun hs1_mem a
    refine hfinish t 3 (by simp [hr0]) pt ?_ h20 ?_ hm ?_ ?_ ?_
    · rw [show t.getReg .x1 = s2.getReg .x1 by
        simp [t, s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any],
        show s2.getReg .x1 = s1.getReg .x1 from
          TwoPermutationPrototype.Opening.getReg_setMem s1
            (s1.getReg .x20 + signExtend12 0) (s1.getReg .x31) .x1]
      exact hs1_1
    · rw [hr0, Nat.sub_zero, List.drop_eq_nil_of_le (by omega)]
      have hz4 : s.getReg .x4 = 0 := by
        rw [hb.x4]
        have hd : bs.drop (64 * (bs.length / 64)) = [] := by
          apply List.drop_eq_nil_of_le
          have hdm := Nat.mod_add_div bs.length 64
          omega
        rw [hd]; rfl
      simp only [t, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, hs1_keep, hz4,
        ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false, pack64, pack64Nat]
      rfl
    · intro reg h1 h4 h20' h28 h30 h31
      simp only [t, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, h20', ne_eq, reduceCtorEq,
        not_false_eq_true, not_true, and_self, and_false, false_and, ite_false, hs1_keep]
    · exact Or.inl hr0
    · intro k
      have r1 := step1 (by simpa [pushBits64SavedInstrs] using hf 1 (by decide) s1 ps1)
        (ord_step trivial (by simpa [memoryArgumentsValid, memAccess] using hsd_valid)) (2 + k)
      have r2 := step1 (by simpa [pushBits64SavedInstrs] using hf 2 (by decide) s2 ps2) (ord_step trivial rfl) (1 + k)
      have r3 := step1 (by simpa [pushBits64SavedInstrs] using hf 3 (by decide) s3 ps3) (ord_step trivial rfl) k
      rw [show 3 + k = 1 + (2 + k) by omega, r1,
        show execInstrBr s1 (.SD .x20 .x31 0#12) = s2 from rfl,
        show 2 + k = 1 + (1 + k) by omega, r2,
        show execInstrBr s2 (.ADDI .x20 .x20 8#12) = s3 from rfl, r3]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
  · have hnz : s.getReg .x1 ≠ 0 := by
      rw [hb.x1]; intro h; have he := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2^64)] at he; exact hr0 he
    have ps1 : s1.pc = wordPC (startPC + 8) := by
      have hcond : (s.getReg .x1 != s.getReg .x0) = true := by
        rw [show s.getReg .x0 = 0#64 from rfl, bne_iff_ne]; exact hnz
      simp only [s1, execInstrBr, hcond, ite_true, pc_setPC, hpc,
        show signExtend13 32 = BitVec.ofNat 64 (4 * 8) from rfl, wordPC_add_k]
    set s2 := s1
    set s3 := execInstrBr s2 (.SLL .x28 .x31 .x1)
    set s4 := execInstrBr s3 (.OR .x4 .x4 .x28)
    set s5 := execInstrBr s4 (.SD .x20 .x4 0)
    set s6 := execInstrBr s5 (.ADDI .x20 .x20 8)
    set t := execInstrBr s6 (.SRL .x4 .x31 .x30)
    have ps2 : s2.pc = wordPC (startPC + 8) := by simpa only [s2] using ps1
    have ps3 : s3.pc = wordPC (startPC + 9) := by rw [ord_pc_add trivial, ps2, wordPC_add4]
    have ps4 : s4.pc = wordPC (startPC + 10) := by rw [ord_pc_add trivial, ps3, wordPC_add4]
    have ps5 : s5.pc = wordPC (startPC + 11) := by rw [ord_pc_add trivial, ps4, wordPC_add4]
    have ps6 : s6.pc = wordPC (startPC + 12) := by rw [ord_pc_add trivial, ps5, wordPC_add4]
    have pt : t.pc = wordPC (startPC + 13) := by rw [ord_pc_add trivial, ps6, wordPC_add4]
    have hs2_30 : s2.getReg .x30 = BitVec.ofNat 64 (2^64 - r) := by
      rw [show s2.getReg .x30 = s.getReg .x30 by simpa only [s2] using hs1_keep .x30]
      exact hx30in.resolve_left hr0
    have hs3_28 : s3.getReg .x28 = pack64 bits <<< r := by
      simp only [s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        show s2.getReg .x31 = s1.getReg .x31 by simpa only [s2] using hs1_31, hs1_31,
        show s2.getReg .x1 = s1.getReg .x1 by simpa only [s2] using hs1_1, hs1_1,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
      rw [hs1_31, hs1_1]
      change pack64 bits <<< ((BitVec.ofNat 64 r).toNat % 64) = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2^64), Nat.mod_eq_of_lt hr]
    have hs4_4 : s4.getReg .x4 = pack64 (bs.drop (64 * q)) ||| (pack64 bits <<< r) := by
      rw [show s4.getReg .x4 = s3.getReg .x4 ||| s3.getReg .x28 by
        simp only [s4, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true], hs3_28]
      simp only [s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs1_keep, hb.x4,
        ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
      rfl
    have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 (base + 8 * q) := by
      simp only [s4, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, hs1_keep, hb.x20,
        ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
      rfl
    have hsd_valid : accessValid (s4.getReg .x20 + signExtend12 0) 8 = true := by
      have ha := hb.aligned; have hf' := hb.fit
      rw [hs4_20, show signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 0 from by decide, BitVec.add_zero]
      exact TwoPermutationPrototype.Opening.aligned_access _ (by omega) (by unfold MEMORY_BYTES at *; omega)
    have h20 : t.getReg .x20 = BitVec.ofNat 64 (base + 8 * (q + 1)) := by
      simp only [t, s6, s5, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, hs4_20,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_true, ite_false]
      rw [show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, signExtend12_ofNat_lt 8 (by decide), ← BitVec.ofNat_add]
      congr 1
    have hm : ∀ a, t.getMem a =
        if a = BitVec.ofNat 64 (base + 8 * q) then
          pack64 (bs.drop (64 * q) ++ bits.take (64 - r)) else s.getMem a := by
      intro a
      simp only [t, s6, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
      change s5.getMem a = _
      simp only [s5, execInstrBr, MachineState.getMem_setPC, hs4_20, hs4_4,
        show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]
      by_cases heq : a = BitVec.ofNat 64 (base + 8 * q)
      · subst heq
        rw [ite_eq_left rfl, MachineState.getMem_setMem_eq]
        have ha : (bs.drop (64 * q)).length = r := by rw [List.length_drop]; omega
        rw [← ha]
        exact (pack64_append_lo64 _ _ (by omega) (by omega)).symm
      · rw [ite_eq_right heq, MachineState.getMem_setMem_ne heq]
        simp only [s4, s3, s2, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
        exact congrFun hs1_mem a
    refine hfinish t 5 (by simp [hr0]) pt ?_ h20 ?_ hm ?_ ?_ ?_
    · simp only [t, s6, s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, hs1_1,
        ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
    · have ht31 : s6.getReg .x31 = pack64 bits := by
        simp only [s6, s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          TwoPermutationPrototype.Opening.getReg_setMem, hs1_31,
          ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
      have ht30 : s6.getReg .x30 = BitVec.ofNat 64 (2^64 - r) := by
        simp only [s6, s5, s4, s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          TwoPermutationPrototype.Opening.getReg_setMem, hs2_30,
          ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]
      simp only [t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, ht31, ht30,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
      change pack64 bits >>> ((BitVec.ofNat 64 (2^64 - r)).toNat % 64) = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2^64 - r < 2^64),
        show (2^64 - r) % 64 = 64 - r by omega]
      have hhi := pack64_append_hi (bs.drop (64 * q)) bits (by rw [List.length_drop]; omega)
        (by rw [List.length_drop]; omega) (by omega)
      simpa [show (bs.drop (64 * q)).length = r by rw [List.length_drop]; omega] using hhi.symm
    · intro reg h1 h4 h20' h28 h30 h31
      simp only [t, s6, s5, s4, s3, s2, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
        TwoPermutationPrototype.Opening.getReg_setMem, h4, h20', h28, h30, and_false, ite_false, hs1_keep]
    · refine Or.inr ?_
      have ht30' : s6.getReg .x30 = BitVec.ofNat 64 (2^64 - r) := by
        simp only [s6, s5, s4, s3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
          TwoPermutationPrototype.Opening.getReg_setMem, hs2_30,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_false]
      simp only [t, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, ht30',
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, ite_false]
    · intro k
      have r3 := step1 (by simpa [pushBits64SavedInstrs] using hf 8 (by decide) s2 ps2) (ord_step trivial rfl) (4 + k)
      have r4 := step1 (by simpa [pushBits64SavedInstrs] using hf 9 (by decide) s3 ps3) (ord_step trivial rfl) (3 + k)
      have r5 := step1 (by simpa [pushBits64SavedInstrs] using hf 10 (by decide) s4 ps4)
        (ord_step trivial (by simpa [memoryArgumentsValid, memAccess] using hsd_valid)) (2 + k)
      have r6 := step1 (by simpa [pushBits64SavedInstrs] using hf 11 (by decide) s5 ps5) (ord_step trivial rfl) (1 + k)
      have r7 := step1 (by simpa [pushBits64SavedInstrs] using hf 12 (by decide) s6 ps6) (ord_step trivial rfl) k
      rw [show 5 + k = 1 + (4 + k) by omega, r3,
        show execInstrBr s2 (.SLL .x28 .x31 .x1) = s3 from rfl,
        show 4 + k = 1 + (3 + k) by omega, r4,
        show execInstrBr s3 (.OR .x4 .x4 .x28) = s4 from rfl,
        show 3 + k = 1 + (2 + k) by omega, r5,
        show execInstrBr s4 (.SD .x20 .x4 0#12) = s5 from rfl,
        show 2 + k = 1 + (1 + k) by omega, r6,
        show execInstrBr s5 (.ADDI .x20 .x20 8#12) = s6 from rfl, r7]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega

def capCostRow : Nat → List Nat
  | 0 => [0]
  | h + 1 =>
    let prev := capCostRow h
    let half := 2 ^ h
    (List.range (min 128 (2 ^ (h + 1)) + 1)).map fun k =>
      if k = 0 then 0
      else
        let lo := if k ≤ half then 0 else k - half
        let hi := min half k
        (List.range (hi + 1 - lo)).foldl (fun best off =>
          let l := lo + off
          let r := k - l
          let cl := if l > 0 then 5 else 61
          let cr := if r > 0 then 5 else 61
          max best (prev.getD l 0 + prev.getD r 0 + cl + cr)) 0

theorem capCostRow_le_9718 (k : Nat) (hk : k ≤ 128) : (capCostRow 8).getD k 0 ≤ 9718 := by
  have hall : (List.range 129).all (fun m => decide ((capCostRow 8).getD m 0 ≤ 9718)) = true := by
    decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp hall) k (List.mem_range.mpr (by omega)))

