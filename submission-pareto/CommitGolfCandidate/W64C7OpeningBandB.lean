import CommitGolfCandidate.W64C7OpeningLoops
import CommitGolfCandidate.W64C7FormatReal

/-! # `bandB` execution proof for `W64-C7+d14+d8`

Proves:
- `bandB_run`: `op[4235] (JAL → 4410) → bandB[4410..4620) → 4100` (if `ord + 1 < K`) or `4620` (if `ord + 1 = K`)
  - writes bytes `296..487` of record `ord` (`l = 6..13` low 24-byte bodies)
  - appends `bandBTailsBits heap pos` (`334` bits) to `BitBuf` at `outBase = proofBase + 488 * K`
  - sets `mark[256 + pos / 65536] = 1`
  - advances `x21 += 488`, `x8 += 8`
  - exact cycle count `bandBCyc (bs0.length % 64)` (`180..185` cycles/pos)
- `bandBTotal 0 128 = 23180` (kernel-verified exact sum across 128 positions starting at bit offset 0)
-/
namespace CommitGolfCandidate.W64C7.OpenBandB
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.OpenStream
open CommitGolfCandidate.W64C7.OpenLoops

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits

/-! ### Exact cycle counts -/

def bandBStepCyc (j r : Nat) : Nat :=
  10 + (if j % 2 == 1 then 1 else 0) + 2 + (if r + tailW.getD j 0 < 64 then 6 else 11)

def bandBCycFrom : Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | j, n + 1, r =>
    bandBStepCyc j r + bandBCycFrom (j + 1) n ((r + tailW.getD j 0) % 64)

/-- Total cycles from `op[4235]` (`JAL`) through `bandB` exit (`4100` or `4620`) for bit offset `r0`. -/
def bandBCyc (r0 : Nat) : Nat := 1 + bandBCycFrom 0 8 r0 + 6

def bandBTotal : Nat → Nat → Nat
  | _, 0 => 0
  | r, n + 1 => bandBCyc r + bandBTotal ((r + 334) % 64) n

theorem bandBTotal_128 : bandBTotal 0 128 = 23180 := by decide

theorem bandBCyc_le (r : Nat) (hr : r < 64) : bandBCyc r ≤ 185 := by
  have hall : (List.range 64).all (fun k => decide (bandBCyc k ≤ 185)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) r (List.mem_range.mpr hr))

theorem bandBCyc_mod_le (r : Nat) : bandBCyc (r % 64) ≤ 185 :=
  bandBCyc_le (r % 64) (Nat.mod_lt r (by decide))

theorem bandB_tail_sum (r : Nat) :
    (r + tailW.getD 0 0 + tailW.getD 1 0 + tailW.getD 2 0 + tailW.getD 3 0 +
     tailW.getD 4 0 + tailW.getD 5 0 + tailW.getD 6 0 + tailW.getD 7 0) % 64 = (r + 334) % 64 := by
  simp [tailW]

/-! ### Helper arithmetic for `bandB` heap addressing -/

theorem nat_xor_one (n : Nat) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  have h1 : ∀ t, (n ^^^ 1).testBit t = (if n % 2 = 0 then n + 1 else n - 1).testBit t := by
    intro t
    cases t with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero]
      by_cases h : n % 2 = 0
      · simp [h, show (n + 1) % 2 = 1 by omega]
      · simp [h, show n % 2 = 1 by omega, show (n - 1) % 2 = 0 by omega]
    | succ t =>
      rw [Nat.testBit_xor]
      have h10 : (1 : Nat).testBit (t + 1) = false := Nat.testBit_lt_two_pow (by
        have := Nat.one_lt_pow (Nat.succ_ne_zero t) (by decide : 1 < 2); omega)
      rw [h10, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      by_cases h : n % 2 = 0
      · simp [h, show (n + 1) / 2 = n / 2 by omega]
      · simp [h, show (n - 1) / 2 = n / 2 by omega]
  exact Nat.eq_of_testBit_eq h1

theorem bias_addr_eq (n bias off : Nat) (hbias : bias % 2 = 0) (_hn : n < 4194304)
    (hsum : 32 * bias + off = 4128) (hfit : 32 * (n + bias) < 2^32) :
    (BitVec.ofNat 64 (n + bias) <<< (5 : Nat) ^^^ (4294967328 : Word)) + BitVec.ofNat 64 off =
      BitVec.ofNat 64 (4294971424 + 32 * (n ^^^ 1)) := by
  have hxor : (n + bias) ^^^ 1 = (n ^^^ 1) + bias := by
    rw [nat_xor_one, nat_xor_one]
    by_cases h : n % 2 = 0 <;> simp [h, show (n + bias) % 2 = n % 2 by omega] <;> omega
  have h1 : (BitVec.ofNat 64 (n + bias) <<< (5 : Nat)).toNat = 32 * (n + bias) := by
    change ((BitVec.ofNat 64 (n + bias)).toNat <<< 5) % 2^64 = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + bias < 2^64), Nat.shiftLeft_eq]; omega
  have hxor_lt : (n + bias) ^^^ 1 < 2^27 := by
    rw [nat_xor_one]; split <;> omega
  have h2 : ((BitVec.ofNat 64 (n + bias) <<< (5 : Nat)) ^^^ (4294967328 : Word)).toNat =
      2^32 + 32 * ((n + bias) ^^^ 1) := by
    rw [BitVec.toNat_xor, h1, show (4294967328 : Word).toNat = 2^32 + 32 by decide]
    have htb_add32 : ∀ (x t : Nat), x < 2^32 →
        (2^32 + x).testBit t = (decide (t = 32) || x.testBit t) := by
      intro x t hx
      by_cases hlt : t < 32
      · have hp : 2^32 = 2 * 2^(31 - t) * 2^t := by
          rw [show (32 : Nat) = 1 + (31 - t) + t by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]
        have hd : (2^32 + x) / 2^t = x / 2^t + 2 * 2^(31 - t) := by
          rw [hp, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t)]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hd, Nat.and_comm 1, Nat.and_one_is_mod,
          Nat.add_mul_mod_self_left, show t ≠ 32 by omega, decide_false, Bool.false_or]
      · by_cases he : t = 32
        · subst he
          have h1' : (2^32 + x) / 2^32 = 1 := by
            rw [show 2^32 + x = x + 1 * 2^32 by omega, Nat.add_mul_div_right _ _ (by decide),
                Nat.div_eq_of_lt hx]
          have h2' : x / 2^32 = 0 := Nat.div_eq_of_lt hx
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, h1', h2', decide_true, Bool.true_or]
          decide
        · have hge : 2^33 ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
          have h233 : 2^33 = 2 * 2^32 := by decide
          have z1 : (2^32 + x).testBit t = false := Nat.testBit_lt_two_pow (by omega)
          have z2 : x.testBit t = false := Nat.testBit_lt_two_pow (by omega)
          simp only [z1, z2, he, decide_false, Bool.false_or]
    have htb_32m : ∀ (m t : Nat), (32 * m).testBit t = (decide (5 ≤ t) && m.testBit (t - 5)) := by
      intro m t
      rw [show 32 * m = m * 2^5 by omega, Nat.testBit_mul_two_pow]
    have hxor_lt' : 32 * ((n + bias) ^^^ 1) < 2^32 := by
      rw [nat_xor_one] at hxor_lt ⊢
      by_cases h : (n + bias) % 2 = 0 <;> simp [h] at hxor_lt ⊢ <;> omega
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_xor, htb_add32 32 t (by decide), htb_add32 _ t hxor_lt', htb_32m, htb_32m]
    have h5b : (32 : Nat).testBit t = decide (t = 5) := by
      rw [show (32 : Nat) = 1 * 2^5 by decide, Nat.testBit_mul_two_pow]
      by_cases h5 : t = 5
      · subst h5; simp
      · simp [h5]; intro hle
        exact Nat.testBit_lt_two_pow (by
          have := Nat.one_lt_pow (show t - 5 ≠ 0 by omega) (by decide : 1 < 2); omega)
    rw [h5b]
    by_cases ht32 : t = 32
    · subst ht32
      have z1 : (n + bias).testBit 27 = false := Nat.testBit_lt_two_pow (by omega)
      have z2 : ((n + bias) ^^^ 1).testBit 27 = false := Nat.testBit_lt_two_pow (by omega)
      simp [z1, z2]
    · simp only [ht32, decide_false, Bool.false_or]
      by_cases ht5 : t < 5
      · simp [show ¬ 5 ≤ t by omega, show t ≠ 5 by omega]
      · simp only [decide_eq_true (show 5 ≤ t by omega), Bool.true_and]
        rw [Nat.testBit_xor]
        by_cases h5eq : t = 5
        · subst h5eq; simp
        · have h1t : (1 : Nat).testBit (t - 5) = false := Nat.testBit_lt_two_pow (by
            have := Nat.one_lt_pow (show t - 5 ≠ 0 by omega) (by decide : 1 < 2); omega)
          simp [h5eq, h1t]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hxor,
      Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega : 4294971424 + 32 * (n ^^^ 1) < 2^64)]
  omega

theorem bias_addr_neg (n bias k : Nat) (hbias : bias % 2 = 0) (hn : n < 4194304)
    (hsum : 32 * bias - k = 4128) (hk : k < 2048) (hle : k ≤ 32 * bias) (hfit : 32 * (n + bias) < 2^32) :
    (BitVec.ofNat 64 (n + bias) <<< (5 : Nat) ^^^ (4294967328 : Word)) +
      signExtend12 (BitVec.ofNat 12 (4096 - k)) =
      BitVec.ofNat 64 (4294971424 + 32 * (n ^^^ 1)) := by
  have hxor : (n + bias) ^^^ 1 = (n ^^^ 1) + bias := by
    rw [nat_xor_one, nat_xor_one]
    by_cases h : n % 2 = 0 <;> simp [h, show (n + bias) % 2 = n % 2 by omega] <;> omega
  have h1 : (BitVec.ofNat 64 (n + bias) <<< (5 : Nat)).toNat = 32 * (n + bias) := by
    change ((BitVec.ofNat 64 (n + bias)).toNat <<< 5) % 2^64 = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + bias < 2^64), Nat.shiftLeft_eq]; omega
  have hbase' : ((BitVec.ofNat 64 (n + bias) <<< (5 : Nat)) ^^^ (4294967328 : Word)) =
      BitVec.ofNat 64 (4294971424 + 32 * (n ^^^ 1) + k) := by
    have hxor_lt : (n + bias) ^^^ 1 < 2^27 := by rw [nat_xor_one]; split <;> omega
    have htb_add32 : ∀ (x t : Nat), x < 2^32 →
        (2^32 + x).testBit t = (decide (t = 32) || x.testBit t) := by
      intro x t hx
      by_cases hlt : t < 32
      · have hp : 2^32 = 2 * 2^(31 - t) * 2^t := by
          rw [show (32 : Nat) = 1 + (31 - t) + t by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]
        have hd : (2^32 + x) / 2^t = x / 2^t + 2 * 2^(31 - t) := by
          rw [hp, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t)]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hd, Nat.and_comm 1, Nat.and_one_is_mod,
          Nat.add_mul_mod_self_left, show t ≠ 32 by omega, decide_false, Bool.false_or]
      · by_cases he : t = 32
        · subst he
          have h1' : (2^32 + x) / 2^32 = 1 := by
            rw [show 2^32 + x = x + 1 * 2^32 by omega, Nat.add_mul_div_right _ _ (by decide),
                Nat.div_eq_of_lt hx]
          have h2' : x / 2^32 = 0 := Nat.div_eq_of_lt hx
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, h1', h2', decide_true, Bool.true_or]
          decide
        · have hge : 2^33 ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
          have h233 : 2^33 = 2 * 2^32 := by decide
          have z1 : (2^32 + x).testBit t = false := Nat.testBit_lt_two_pow (by omega)
          have z2 : x.testBit t = false := Nat.testBit_lt_two_pow (by omega)
          simp only [z1, z2, he, decide_false, Bool.false_or]
    have htb_32m : ∀ (m t : Nat), (32 * m).testBit t = (decide (5 ≤ t) && m.testBit (t - 5)) := by
      intro m t; rw [show 32 * m = m * 2^5 by omega, Nat.testBit_mul_two_pow]
    have hxor_lt' : 32 * ((n + bias) ^^^ 1) < 2^32 := by
      rw [nat_xor_one] at hxor_lt ⊢
      by_cases h : (n + bias) % 2 = 0 <;> simp [h] at hxor_lt ⊢ <;> omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, h1, show (4294967328 : Word).toNat = 2^32 + 32 by decide,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [nat_xor_one]; split <;> omega : 4294971424 + 32 * (n ^^^ 1) + k < 2^64)]
    have h2 : (32 * (n + bias) ^^^ (2^32 + 32)) = 2^32 + 32 * ((n + bias) ^^^ 1) := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_xor, htb_add32 32 t (by decide), htb_add32 _ t hxor_lt', htb_32m, htb_32m]
      have h5b : (32 : Nat).testBit t = decide (t = 5) := by
        rw [show (32 : Nat) = 1 * 2^5 by decide, Nat.testBit_mul_two_pow]
        by_cases h5 : t = 5
        · subst h5; simp
        · simp [h5]; intro hle'
          exact Nat.testBit_lt_two_pow (by
            have := Nat.one_lt_pow (show t - 5 ≠ 0 by omega) (by decide : 1 < 2); omega)
      rw [h5b]
      by_cases ht32 : t = 32
      · subst ht32
        have z1 : (n + bias).testBit 27 = false := Nat.testBit_lt_two_pow (by omega)
        have z2 : ((n + bias) ^^^ 1).testBit 27 = false := Nat.testBit_lt_two_pow (by omega)
        simp [z1, z2]
      · simp only [ht32, decide_false, Bool.false_or]
        by_cases ht5 : t < 5
        · simp [show ¬ 5 ≤ t by omega, show t ≠ 5 by omega]
        · simp only [decide_eq_true (show 5 ≤ t by omega), Bool.true_and]
          rw [Nat.testBit_xor]
          by_cases h5eq : t = 5
          · subst h5eq; simp
          · have h1t : (1 : Nat).testBit (t - 5) = false := Nat.testBit_lt_two_pow (by
              have := Nat.one_lt_pow (show t - 5 ≠ 0 by omega) (by decide : 1 < 2); omega)
            simp [h5eq, h1t]
    rw [h2, hxor]; omega
  rw [hbase', signExtend12_neg k (by omega) (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ### Opaque step lemmas (no `let` chains across branches!) -/

private theorem setReg_mem (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  unfold MachineState.setReg; split <;> rfl

private theorem step_srli {pc : Nat} {s : MachineState} {rd rs : Reg} {sh : BitVec 6} {fuel : Nat}
    (hf : fetch img s = some (.base (.SRLI rd rs sh))) (hpc : s.pc = wordPC pc) :
    ∃ t : MachineState,
      execute img (1 + fuel) s true = (do let z ← execute img fuel t true; return z.charge 1 0) ∧
      t.pc = wordPC (pc + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = (if rd = .x0 then 0 else s.getReg rs >>> sh.toNat) ∧
      (∀ q : Reg, q ≠ rd → t.getReg q = s.getReg q) := by
  refine ⟨execInstrBr s (.SRLI rd rs sh), step1 hf (ord_step trivial rfl) fuel,
    by rw [ord_pc_add trivial, hpc, wordPC_add4], setReg_mem _ _ _, ?_, ?_⟩
  · by_cases h : rd = .x0
    · subst h; simp [execInstrBr, MachineState.setReg]; rfl
    · simp [execInstrBr, h, MachineState.getReg_setReg_eq]
  · intro q hq; simp [execInstrBr, getReg_setReg_any, hq]

private theorem step_slli {pc : Nat} {s : MachineState} {rd rs : Reg} {sh : BitVec 6} {fuel : Nat}
    (hf : fetch img s = some (.base (.SLLI rd rs sh))) (hpc : s.pc = wordPC pc) :
    ∃ t : MachineState,
      execute img (1 + fuel) s true = (do let z ← execute img fuel t true; return z.charge 1 0) ∧
      t.pc = wordPC (pc + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = (if rd = .x0 then 0 else s.getReg rs <<< sh.toNat) ∧
      (∀ q : Reg, q ≠ rd → t.getReg q = s.getReg q) := by
  refine ⟨execInstrBr s (.SLLI rd rs sh), step1 hf (ord_step trivial rfl) fuel,
    by rw [ord_pc_add trivial, hpc, wordPC_add4], setReg_mem _ _ _, ?_, ?_⟩
  · by_cases h : rd = .x0
    · subst h; simp [execInstrBr, MachineState.setReg]; rfl
    · simp [execInstrBr, h, MachineState.getReg_setReg_eq]
  · intro q hq; simp [execInstrBr, getReg_setReg_any, hq]

private theorem step_addi {pc : Nat} {s : MachineState} {rd rs : Reg} {imm : BitVec 12} {fuel : Nat}
    (hf : fetch img s = some (.base (.ADDI rd rs imm))) (hpc : s.pc = wordPC pc) :
    ∃ t : MachineState,
      execute img (1 + fuel) s true = (do let z ← execute img fuel t true; return z.charge 1 0) ∧
      t.pc = wordPC (pc + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = (if rd = .x0 then 0 else s.getReg rs + signExtend12 imm) ∧
      (∀ q : Reg, q ≠ rd → t.getReg q = s.getReg q) := by
  refine ⟨execInstrBr s (.ADDI rd rs imm), step1 hf (ord_step trivial rfl) fuel,
    by rw [ord_pc_add trivial, hpc, wordPC_add4], setReg_mem _ _ _, ?_, ?_⟩
  · by_cases h : rd = .x0
    · subst h; simp [execInstrBr, MachineState.setReg]; rfl
    · simp [execInstrBr, h, MachineState.getReg_setReg_eq]
  · intro q hq; simp [execInstrBr, getReg_setReg_any, hq]

private theorem step_xor {pc : Nat} {s : MachineState} {rd r1 r2 : Reg} {fuel : Nat}
    (hf : fetch img s = some (.base (.XOR rd r1 r2))) (hpc : s.pc = wordPC pc) :
    ∃ t : MachineState,
      execute img (1 + fuel) s true = (do let z ← execute img fuel t true; return z.charge 1 0) ∧
      t.pc = wordPC (pc + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = (if rd = .x0 then 0 else s.getReg r1 ^^^ s.getReg r2) ∧
      (∀ q : Reg, q ≠ rd → t.getReg q = s.getReg q) := by
  refine ⟨execInstrBr s (.XOR rd r1 r2), step1 hf (ord_step trivial rfl) fuel,
    by rw [ord_pc_add trivial, hpc, wordPC_add4], setReg_mem _ _ _, ?_, ?_⟩
  · by_cases h : rd = .x0
    · subst h; simp [execInstrBr, MachineState.setReg]; rfl
    · simp [execInstrBr, h, MachineState.getReg_setReg_eq]
  · intro q hq; simp [execInstrBr, getReg_setReg_any, hq]

private theorem step_add {pc : Nat} {s : MachineState} {rd r1 r2 : Reg} {fuel : Nat}
    (hf : fetch img s = some (.base (.ADD rd r1 r2))) (hpc : s.pc = wordPC pc) :
    ∃ t : MachineState,
      execute img (1 + fuel) s true = (do let z ← execute img fuel t true; return z.charge 1 0) ∧
      t.pc = wordPC (pc + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = (if rd = .x0 then 0 else s.getReg r1 + s.getReg r2) ∧
      (∀ q : Reg, q ≠ rd → t.getReg q = s.getReg q) := by
  refine ⟨execInstrBr s (.ADD rd r1 r2), step1 hf (ord_step trivial rfl) fuel,
    by rw [ord_pc_add trivial, hpc, wordPC_add4], setReg_mem _ _ _, ?_, ?_⟩
  · by_cases h : rd = .x0
    · subst h; simp [execInstrBr, MachineState.setReg]; rfl
    · simp [execInstrBr, h, MachineState.getReg_setReg_eq]
  · intro q hq; simp [execInstrBr, getReg_setReg_any, hq]

private theorem step_ld {pc : Nat} {s : MachineState} {rd rs : Reg} {imm : BitVec 12} {fuel : Nat}
    (hf : fetch img s = some (.base (.LD rd rs imm))) (hpc : s.pc = wordPC pc)
    (hvalid : accessValid (s.getReg rs + signExtend12 imm) 8 = true) :
    ∃ t : MachineState,
      execute img (1 + fuel) s true = (do let z ← execute img fuel t true; return z.charge 1 0) ∧
      t.pc = wordPC (pc + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = (if rd = .x0 then 0 else s.getMem (s.getReg rs + signExtend12 imm)) ∧
      (∀ q : Reg, q ≠ rd → t.getReg q = s.getReg q) := by
  have hv : memoryArgumentsValid s (.LD rd rs imm) = true := by
    simp only [memoryArgumentsValid, memAccess, hvalid]
  refine ⟨execInstrBr s (.LD rd rs imm), step1 hf (ord_step trivial hv) fuel,
    by rw [ord_pc_add trivial, hpc, wordPC_add4], setReg_mem _ _ _, ?_, ?_⟩
  · by_cases h : rd = .x0
    · subst h; simp [execInstrBr, MachineState.setReg]; rfl
    · simp [execInstrBr, h, MachineState.getReg_setReg_eq]
  · intro q hq; simp [execInstrBr, getReg_setReg_any, hq]

private theorem step_sd {pc : Nat} {s : MachineState} {rs1 rs2 : Reg} {imm : BitVec 12} {fuel : Nat}
    (hf : fetch img s = some (.base (.SD rs1 rs2 imm))) (hpc : s.pc = wordPC pc)
    (hvalid : accessValid (s.getReg rs1 + signExtend12 imm) 8 = true) :
    ∃ t : MachineState,
      execute img (1 + fuel) s true = (do let z ← execute img fuel t true; return z.charge 1 0) ∧
      t.pc = wordPC (pc + 1) ∧
      t.getMem (s.getReg rs1 + signExtend12 imm) = s.getReg rs2 ∧
      (∀ a : Word, a ≠ s.getReg rs1 + signExtend12 imm → t.getMem a = s.getMem a) ∧
      (∀ q : Reg, t.getReg q = s.getReg q) := by
  have hv : memoryArgumentsValid s (.SD rs1 rs2 imm) = true := by
    simp only [memoryArgumentsValid, memAccess, hvalid]
  refine ⟨execInstrBr s (.SD rs1 rs2 imm), step1 hf (ord_step trivial hv) fuel,
    by rw [ord_pc_add trivial, hpc, wordPC_add4], ?_, ?_, ?_⟩
  · simp [execInstrBr, MachineState.getMem_setMem_eq]
  · intro a ha; simp [execInstrBr, MachineState.getMem_setMem_ne ha]
  · intro q; exact Opening.getReg_setMem s (s.getReg rs1 + signExtend12 imm) (s.getReg rs2) q

private theorem step_sb {pc : Nat} {s : MachineState} {rs1 rs2 : Reg} {imm : BitVec 12} {fuel : Nat}
    (hf : fetch img s = some (.base (.SB rs1 rs2 imm))) (hpc : s.pc = wordPC pc)
    (hvalid : accessValid (s.getReg rs1 + signExtend12 imm) 1 = true) :
    ∃ t : MachineState,
      execute img (1 + fuel) s true = (do let z ← execute img fuel t true; return z.charge 1 0) ∧
      t.pc = wordPC (pc + 1) ∧
      t.mem = (s.setByte (s.getReg rs1 + signExtend12 imm) (BitVec.setWidth 8 (s.getReg rs2))).mem ∧
      (∀ q : Reg, t.getReg q = s.getReg q) := by
  have hv : memoryArgumentsValid s (.SB rs1 rs2 imm) = true := by
    simp only [memoryArgumentsValid, memAccess, hvalid]
  refine ⟨execInstrBr s (.SB rs1 rs2 imm), step1 hf (ord_step trivial hv) fuel,
    by rw [ord_pc_add trivial, hpc, wordPC_add4], by unfold execInstrBr; rfl, ?_⟩
  intro q; simp only [execInstrBr, MachineState.getReg_setPC, MachineState.setByte, Opening.getReg_setMem]

private theorem step_jal {pc tgt : Nat} {s : MachineState} {imm : BitVec 21} {fuel : Nat}
    (hf : fetch img s = some (.base (.JAL .x0 imm))) (hpc : s.pc = wordPC pc)
    (htgt : wordPC pc + signExtend21 imm = wordPC tgt) :
    ∃ t : MachineState,
      execute img (1 + fuel) s true = (do let z ← execute img fuel t true; return z.charge 1 0) ∧
      t.pc = wordPC tgt ∧ t.mem = s.mem ∧ (∀ q : Reg, t.getReg q = s.getReg q) := by
  refine ⟨execInstrBr s (.JAL .x0 imm), step1 hf (ord_step trivial rfl) fuel,
    by simp only [execInstrBr, MachineState.setReg, pc_setPC, hpc, htgt],
    by simp only [execInstrBr, MachineState.setReg, MachineState.setPC],
    fun q => by simp only [execInstrBr, MachineState.setReg, MachineState.getReg_setPC]⟩

private theorem step_bne {pc tgt : Nat} {s : MachineState} {r1 r2 : Reg} {imm : BitVec 13} {fuel : Nat}
    (hf : fetch img s = some (.base (.BNE r1 r2 imm))) (hpc : s.pc = wordPC pc)
    (htgt : wordPC pc + signExtend13 imm = wordPC tgt) :
    ∃ t : MachineState,
      execute img (1 + fuel) s true = (do let z ← execute img fuel t true; return z.charge 1 0) ∧
      t.pc = (if s.getReg r1 ≠ s.getReg r2 then wordPC tgt else wordPC (pc + 1)) ∧
      t.mem = s.mem ∧ (∀ q : Reg, t.getReg q = s.getReg q) := by
  refine ⟨execInstrBr s (.BNE r1 r2 imm), step1 hf (ord_step trivial rfl) fuel, ?_,
    bne_mem s r1 r2 imm, fun q => bne_getReg s r1 r2 q imm⟩
  simp only [execInstrBr]
  by_cases h : s.getReg r1 ≠ s.getReg r2
  · rw [if_pos (by simp [h]), ite_eq_left h, pc_setPC, hpc, htgt]
  · rw [if_neg (by simp [h]), ite_eq_right h, pc_setPC, hpc, wordPC_add4]

private theorem bind_charge_add
    {s : MachineState} {a b : Nat} {t1 t2 : MachineState} {fuel : Nat}
    (h1 : execute img (a + (b + fuel)) s true =
      (do let z ← execute img (b + fuel) t1 true; return z.charge a 0))
    (h2 : execute img (b + fuel) t1 true =
      (do let z ← execute img fuel t2 true; return z.charge b 0)) :
    execute img ((a + b) + fuel) s true =
      (do let z ← execute img fuel t2 true; return z.charge (a + b) 0) := by
  rw [show (a + b) + fuel = a + (b + fuel) by omega, h1, h2]
  simp only [bind_assoc, pure_bind]
  apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega

/-! ### Fetch helper for `bandB` steps -/

def bandBStepOff : Nat → Nat
  | 0 => 0
  | 1 => 25
  | 2 => 51
  | 3 => 76
  | 4 => 102
  | 5 => 127
  | 6 => 153
  | 7 => 178
  | _ => 204

theorem bandBStep_len (j : Nat) (hj : j < 8) :
    (bandBStepInstrs j).length = if j % 2 == 1 then 26 else 25 := by
  interval_cases j <;> decide

theorem bandB_step_fetch (j : Nat) (hj : j < 8) (i : Nat) (hi : i < (bandBStepInstrs j).length)
    (s : MachineState) (pc : s.pc = wordPC (4410 + bandBStepOff j + i)) :
    fetch img s = some (.base ((bandBStepInstrs j).getD i .EBREAK)) := by
  have hsub : (bandBInstrs.drop (bandBStepOff j)).take (bandBStepInstrs j).length = bandBStepInstrs j := by
    interval_cases j <;> decide +kernel
  have hbound : bandBStepOff j + (bandBStepInstrs j).length ≤ 210 := by
    interval_cases j <;> decide
  have f := fetch_bandB (bandBStepOff j + i) (by omega) s (by rw [show 4410 + (bandBStepOff j + i) = 4410 + bandBStepOff j + i by omega]; exact pc)
  have hget : bandBInstrs.getD (bandBStepOff j + i) .EBREAK = (bandBStepInstrs j).getD i .EBREAK := by
    have h1 := congrArg (fun l => l.getD i .EBREAK) hsub
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop]; rw [bandB_len]; omega),
        List.getElem_take, List.getElem_drop,
        ← List.getD_eq_getElem _ _ (by rw [bandB_len]; omega)] at h1
    exact h1
  rwa [hget] at f

theorem bandB_tail_fetch (i : Nat) (hi : i < 6) (s : MachineState) (pc : s.pc = wordPC (4614 + i)) :
    fetch img s = some (.base (([.ADDI .x21 .x21 488, .SRLI .x6 .x6 1, .ADD .x7 .x26 .x6,
      .SB .x7 .x23 4030, .ADDI .x8 .x8 8, .BNE .x8 .x17 6116] : List Instr).getD i .EBREAK)) := by
  have hsub : (bandBInstrs.drop 204).take 6 =
      [.ADDI .x21 .x21 488, .SRLI .x6 .x6 1, .ADD .x7 .x26 .x6,
       .SB .x7 .x23 4030, .ADDI .x8 .x8 8, .BNE .x8 .x17 6116] := by decide +kernel
  have f := fetch_bandB (204 + i) (by omega) s (by rw [show 4410 + (204 + i) = 4614 + i by omega]; exact pc)
  have hget : bandBInstrs.getD (204 + i) .EBREAK =
      ([.ADDI .x21 .x21 488, .SRLI .x6 .x6 1, .ADD .x7 .x26 .x6,
        .SB .x7 .x23 4030, .ADDI .x8 .x8 8, .BNE .x8 .x17 6116] : List Instr).getD i .EBREAK := by
    have h1 := congrArg (fun l => l.getD i .EBREAK) hsub
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, bandB_len]; omega),
        List.getElem_take, List.getElem_drop,
        ← List.getD_eq_getElem _ _ (by rw [bandB_len]; omega)] at h1
    exact h1
  rwa [hget] at f

/-! ### Single `bandB` step (`j = 0..7`) -/

private theorem bandB_step_run (j : Nat) (hj : j < 8)
    (pos recBase outBase : Nat) (hpos : pos < 16777216)
    (hrec_al : recBase % 8 = 0) (hrec_lo : 4294971424 + 32 * 131072 ≤ recBase)
    (hrec_hi : recBase + 488 ≤ outBase)
    (heap : Nat → BitVec 256) (bs : List Bool)
    (hfit2 : outBase + 8 * ((bs.length + tailW.getD j 0 + 63) / 64) + 64 ≤ MEMORY_BYTES)
    (s : MachineState) (hb : BitBuf s outBase bs)
    (hpc : s.pc = wordPC (4410 + bandBStepOff j))
    (h9 : s.getReg .x9 = 4294967328)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 recBase)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 ((4194304 + pos / 4) / 2^(5 + j) + (if j % 2 == 0 then 132 else 66)))
    (hheap : ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + pos / 4) / 2^(6 + j)) ^^^ 1) + 8 * k)) =
        (heap (((4194304 + pos / 4) / 2^(6 + j)) ^^^ 1)).extractLsb' (64 * k) 64) :
    ∃ t : MachineState,
      (∀ fuel, execute img (bandBStepCyc j (bs.length % 64) + fuel) s true =
        (do let z ← execute img fuel t true; return z.charge (bandBStepCyc j (bs.length % 64)) 0)) ∧
      BitBuf t outBase (bs ++ bitsOfNat (tailW.getD j 0)
        ((heap (((4194304 + pos / 4) / 2^(6 + j)) ^^^ 1)).toNat >>> 192)) ∧
      t.pc = wordPC (4410 + bandBStepOff (j + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 ((4194304 + pos / 4) / 2^(6 + j) + (if j % 2 == 0 then 66 else 132)) ∧
      (∀ k < 3, t.getMem (BitVec.ofNat 64 (recBase + 296 + 24 * j + 8 * k)) =
        (heap (((4194304 + pos / 4) / 2^(6 + j)) ^^^ 1)).extractLsb' (64 * k) 64) ∧
      (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x6 → q ≠ .x7 → q ≠ .x20 →
        q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → t.getReg q = s.getReg q) ∧
      (∀ a : Word, (a.toNat < recBase + 296 + 24 * j ∨ recBase + 296 + 24 * j + 24 ≤ a.toNat) →
        (bs.length % 64 + tailW.getD j 0 < 64 ∨ a ≠ BitVec.ofNat 64 (outBase + 8 * (bs.length / 64))) →
        t.getMem a = s.getMem a) := by
  let node := (4194304 + pos / 4) / 2^(6 + j)
  let sib := node ^^^ 1
  let w := tailW.getD j 0
  let bodyOff := 296 + 24 * j
  let bias' := if j % 2 == 0 then 66 else 132
  let evenOff : BitVec 12 := if j % 2 == 0 then 2016 else 4000
  let preLen := if j % 2 == 1 then 11 else 10
  have hnode_lt : node < 131072 := by
    have hpow : 2^6 ≤ 2^(6 + j) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : (4194304 + pos / 4) / 2^(6 + j) ≤ (4194304 + pos / 4) / 64 := Nat.div_le_div_left hpow (by decide)
    omega
  have hsib_lt : sib < 131072 := by
    change node ^^^ 1 < 131072; rw [nat_xor_one]; split <;> omega
  have hw_bounds : 1 ≤ w ∧ w < 64 := by
    dsimp only [w]; interval_cases j <;> simp [tailW]
  have hpre_off : bandBStepOff j + preLen + (pushBitsInstrs w).length = bandBStepOff (j + 1) := by
    dsimp only [preLen, w]; interval_cases j <;> simp [bandBStepOff, tailW, pushBits_len]
  have hfetch_pre (i : Nat) (hi : i < preLen) (x : MachineState)
      (px : x.pc = wordPC (4410 + bandBStepOff j + i)) :
      fetch img x = some (.base ((bandBStepInstrs j).getD i .EBREAK)) :=
    bandB_step_fetch j hj i (by rw [bandBStep_len j hj]; dsimp only [preLen] at hi; by_cases ho : j % 2 == 1 <;> simp_all <;> omega) x px
  have hfetch_pb (i : Nat) (hi : i < (pushBitsInstrs w).length) (x : MachineState)
      (px : x.pc = wordPC (4410 + bandBStepOff j + preLen + i)) :
      fetch img x = some (.base ((pushBitsInstrs w).getD i .EBREAK)) := by
    have hsub : ((bandBStepInstrs j).drop preLen).take (pushBitsInstrs w).length = pushBitsInstrs w := by
      dsimp only [preLen, w]; interval_cases j <;> rfl
    have hlenj : (bandBStepInstrs j).length = preLen + (pushBitsInstrs w).length := by
      rw [bandBStep_len j hj]; dsimp only [preLen, w]; interval_cases j <;> simp [tailW, pushBits_len]
    have f := bandB_step_fetch j hj (preLen + i) (by omega) x
      (by rw [show 4410 + bandBStepOff j + (preLen + i) = 4410 + bandBStepOff j + preLen + i by omega]; exact px)
    have hget : (bandBStepInstrs j).getD (preLen + i) .EBREAK = (pushBitsInstrs w).getD i .EBREAK := by
      have h1 := congrArg (fun l => l.getD i .EBREAK) hsub
      rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, hlenj]; omega),
          List.getElem_take, List.getElem_drop,
          ← List.getD_eq_getElem _ _ (by omega)] at h1
      exact h1
    rwa [hget] at f
  have hload_addr (k : Nat) (hk : k < 4) :
      (BitVec.ofNat 64 (node + bias') <<< (5 : Nat) ^^^ (4294967328 : Word)) +
        signExtend12 (evenOff + BitVec.ofNat 12 (8 * k)) =
      BitVec.ofNat 64 (4294971424 + 32 * sib + 8 * k) := by
    have hbias_ev : bias' % 2 = 0 := by simp [bias']; split <;> decide
    have hbase : (BitVec.ofNat 64 (node + bias') <<< (5 : Nat) ^^^ (4294967328 : Word)) +
        signExtend12 evenOff = BitVec.ofNat 64 (4294971424 + 32 * sib) := by
      by_cases hp : j % 2 == 0
      · simp only [bias', evenOff, hp, ite_true]
        rw [show (2016 : BitVec 12) = BitVec.ofNat 12 2016 from rfl, signExtend12_ofNat_lt 2016 (by decide)]
        exact bias_addr_eq node 66 2016 (by decide) (by omega) (by decide) (by omega)
      · simp only [bias', evenOff, hp, ite_false, Bool.false_eq_true]
        rw [show (4000 : BitVec 12) = BitVec.ofNat 12 (4096 - 96) from rfl]
        exact bias_addr_neg node 132 96 (by decide) (by omega) (by decide) (by decide) (by decide) (by omega)
    have hse : signExtend12 (evenOff + BitVec.ofNat 12 (8 * k)) =
        signExtend12 evenOff + BitVec.ofNat 64 (8 * k) := by
      by_cases hp : j % 2 == 0
      · simp only [evenOff, hp, ite_true]
        interval_cases k <;> decide
      · simp only [evenOff, hp, ite_false, Bool.false_eq_true]
        interval_cases k <;> decide
    rw [hse, ← BitVec.add_assoc, hbase, ← BitVec.ofNat_add]
  have hsd_addr (k : Nat) (hk : k < 3) :
      BitVec.ofNat 64 recBase + signExtend12 (BitVec.ofNat 12 (bodyOff + 8 * k)) =
        BitVec.ofNat 64 (recBase + bodyOff + 8 * k) := by
    have hlt : bodyOff + 8 * k < 2048 := by omega
    rw [signExtend12_ofNat_lt _ hlt, ← BitVec.ofNat_add]; congr 1; omega
  have hload_ok (k : Nat) (hk : k < 4) :
      accessValid (BitVec.ofNat 64 (4294971424 + 32 * sib + 8 * k)) 8 = true := by
    simp only [accessValid, rangeValid, BitVec.toNat_ofNat]
    have : (4294971424 + 32 * sib + 8 * k) % 2^64 = 4294971424 + 32 * sib + 8 * k :=
      Nat.mod_eq_of_lt (by omega)
    rw [this]; unfold MEMORY_BYTES; simp; omega
  have hsd_ok (k : Nat) (hk : k < 3) :
      accessValid (BitVec.ofNat 64 (recBase + bodyOff + 8 * k)) 8 = true := by
    simp only [accessValid, rangeValid, BitVec.toNat_ofNat]
    have : (recBase + bodyOff + 8 * k) % 2^64 = recBase + bodyOff + 8 * k :=
      Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hfit2; omega)
    rw [this]; unfold MEMORY_BYTES at *; simp; omega
  -- Execute prefix (10 insns if j even, 11 insns if j odd) using opaque `∃ u` states
  have hprefix : ∃ u : MachineState,
      (∀ fuel, execute img (preLen + fuel) s true =
        (do let z ← execute img fuel u true; return z.charge preLen 0)) ∧
      u.pc = wordPC (4410 + bandBStepOff j + preLen) ∧
      u.getReg .x6 = BitVec.ofNat 64 (node + bias') ∧
      u.getReg .x31 = BitVec.ofNat 64 ((heap sib).toNat >>> 192) ∧
      (∀ k < 3, u.getMem (BitVec.ofNat 64 (recBase + bodyOff + 8 * k)) = (heap sib).extractLsb' (64 * k) 64) ∧
      (∀ q : Reg, q ≠ .x6 → q ≠ .x7 → q ≠ .x31 → u.getReg q = s.getReg q) ∧
      (∀ a : Word, (a.toNat < recBase + bodyOff ∨ recBase + bodyOff + 24 ≤ a.toNat) →
        u.getMem a = s.getMem a) := by
    -- Stage A: update x6 to `node + bias'` (`1` step if even, `2` steps if odd)
    have hA : ∃ a : MachineState,
        (∀ f, execute img ((if j % 2 == 1 then 2 else 1) + f) s true =
          (do let z ← execute img f a true; return z.charge (if j % 2 == 1 then 2 else 1) 0)) ∧
        a.pc = wordPC (4410 + bandBStepOff j + (if j % 2 == 1 then 2 else 1)) ∧
        a.mem = s.mem ∧
        a.getReg .x6 = BitVec.ofNat 64 (node + bias') ∧
        (∀ q : Reg, q ≠ .x6 → a.getReg q = s.getReg q) := by
      have hsrli_val : BitVec.ofNat 64 ((4194304 + pos / 4) / 2^(5 + j) + (if j % 2 == 0 then 132 else 66)) >>> 1 =
          BitVec.ofNat 64 (node + (if j % 2 == 0 then 66 else 33)) := by
        apply BitVec.eq_of_toNat_eq
        change ((BitVec.ofNat 64 _).toNat >>> 1) = _
        have hdiv_le : (4194304 + pos / 4) / 2^(5 + j) ≤ 4194304 + pos / 4 := Nat.div_le_self _ _
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by split <;> omega : _ < 2^64), Nat.mod_eq_of_lt (by split <;> omega : _ < 2^64)]
        have hdiv : (4194304 + pos / 4) / 2^(5 + j) / 2 = node := by
          change _ = (4194304 + pos / 4) / 2^(6 + j)
          rw [show 6 + j = (5 + j) + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        by_cases hp : j % 2 == 0 <;> simp [hp, Nat.shiftRight_eq_div_pow] <;> omega
      by_cases hodd : j % 2 == 1
      · have hev : (j % 2 == 0) = false := by simp at hodd; simp [show j % 2 ≠ 0 by omega]
        let a := execInstrBr (execInstrBr s (.SRLI .x6 .x6 1)) (.ADDI .x6 .x6 99)
        refine ⟨a, fun f => ?_, ?_, by simp [a, execInstrBr, MachineState.setReg, MachineState.setPC], ?_, fun q hq => by simp [a, execInstrBr, getReg_setReg_any, hq]⟩
        · have r1 := step1 (by have := hfetch_pre 0 (by simp [preLen, hodd]) s hpc; simpa [bandBStepInstrs] using this) (ord_step trivial rfl) (1 + f)
          have p1 : (execInstrBr s (.SRLI .x6 .x6 1)).pc = wordPC (4410 + bandBStepOff j + 1) := by
            rw [ord_pc_add trivial, hpc, wordPC_add4]
          have r2 := step1 (by have := hfetch_pre 1 (by simp [preLen, hodd]) _ p1; simpa [bandBStepInstrs, hodd] using this) (ord_step trivial rfl) f
          have hc := bind_charge_add r1 r2
          simpa [a, hodd, show (1 : Nat) + 1 = 2 by rfl] using hc
        · simp only [a, hodd, ite_true]
          rw [ord_pc_add trivial, ord_pc_add trivial, hpc, wordPC_add4, wordPC_add4]
        · have g1 : (execInstrBr s (.SRLI .x6 .x6 1)).getReg .x6 = BitVec.ofNat 64 (node + 33) := by
            simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h6,
              ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
            simpa [hev] using hsrli_val
          simp only [a, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any,
            ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
          have hsub : (execInstrBr s (.SRLI .x6 .x6 1)).getReg .x6 = BitVec.ofNat 64 (node + 33) := g1
          change (execInstrBr s (.SRLI .x6 .x6 1)).getReg .x6 + signExtend12 99 = _
          rw [hsub, show (99 : BitVec 12) = BitVec.ofNat 12 99 from rfl,
              signExtend12_ofNat_lt 99 (by decide), ← BitVec.ofNat_add]
          simp [bias', hev]
      · have hev : (j % 2 == 0) = true := by simp at hodd; simp [show j % 2 = 0 by omega]
        let a := execInstrBr s (.SRLI .x6 .x6 1)
        refine ⟨a, fun f => by
          simpa [hodd] using step1 (by have := hfetch_pre 0 (by simp [preLen, hodd]) s hpc; simpa [bandBStepInstrs] using this) (ord_step trivial rfl) f,
          by simp only [a, hodd, Bool.false_eq_true, ite_false]; rw [ord_pc_add trivial, hpc, wordPC_add4],
          by simp [a, execInstrBr, MachineState.setReg, MachineState.setPC], ?_,
          fun q hq => by simp [a, execInstrBr, getReg_setReg_any, hq]⟩
        simp only [a, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, h6,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
        simpa [bias', hev] using hsrli_val
    obtain ⟨a, ha_run, ha_pc, ha_mem, ha_6, ha_keep⟩ := hA
    -- Stage B: remaining 9 instructions (`SLLI`, `XOR`, 4×`LD`, 3×`SD`)
    let k0 := if j % 2 == 1 then 2 else 1
    let p0 := 4410 + bandBStepOff j + k0
    have hpre_eq : preLen = k0 + 9 := by simp [preLen, k0]; split <;> omega
    have hfetch_b (i : Nat) (hi : i < 9) (x : MachineState) (px : x.pc = wordPC (p0 + i)) :
        fetch img x = some (.base (([.SLLI .x7 .x6 5, .XOR .x7 .x7 .x9,
          .LD .x31 .x7 evenOff, .SD .x21 .x31 (BitVec.ofNat 12 bodyOff),
          .LD .x31 .x7 (evenOff + 8), .SD .x21 .x31 (BitVec.ofNat 12 (bodyOff + 8)),
          .LD .x31 .x7 (evenOff + 16), .SD .x21 .x31 (BitVec.ofNat 12 (bodyOff + 16)),
          .LD .x31 .x7 (evenOff + 24)] : List Instr).getD i .EBREAK)) := by
      have f := hfetch_pre (k0 + i) (by omega) x (by rw [show 4410 + bandBStepOff j + (k0 + i) = p0 + i by omega]; exact px)
      have hget : (bandBStepInstrs j).getD (k0 + i) .EBREAK =
          ([.SLLI .x7 .x6 5, .XOR .x7 .x7 .x9,
            .LD .x31 .x7 evenOff, .SD .x21 .x31 (BitVec.ofNat 12 bodyOff),
            .LD .x31 .x7 (evenOff + 8), .SD .x21 .x31 (BitVec.ofNat 12 (bodyOff + 8)),
            .LD .x31 .x7 (evenOff + 16), .SD .x21 .x31 (BitVec.ofNat 12 (bodyOff + 16)),
            .LD .x31 .x7 (evenOff + 24)] : List Instr).getD i .EBREAK := by
        have hcheck : ∀ (jf : Fin 8) (if_ : Fin 9),
            let eo : BitVec 12 := if jf.val % 2 == 0 then 2016 else 4000
            let bo := 296 + 24 * jf.val
            let kk := if jf.val % 2 == 1 then 2 else 1
            (bandBStepInstrs jf.val).getD (kk + if_.val) .EBREAK =
              ([.SLLI .x7 .x6 5, .XOR .x7 .x7 .x9,
                .LD .x31 .x7 eo, .SD .x21 .x31 (BitVec.ofNat 12 bo),
                .LD .x31 .x7 (eo + 8), .SD .x21 .x31 (BitVec.ofNat 12 (bo + 8)),
                .LD .x31 .x7 (eo + 16), .SD .x21 .x31 (BitVec.ofNat 12 (bo + 16)),
                .LD .x31 .x7 (eo + 24)] : List Instr).getD if_.val .EBREAK := by decide
        exact hcheck ⟨j, hj⟩ ⟨i, hi⟩
      rwa [hget] at f
    let b1 := execInstrBr a (.SLLI .x7 .x6 5)
    let b2 := execInstrBr b1 (.XOR .x7 .x7 .x9)
    let b3 := execInstrBr b2 (.LD .x31 .x7 evenOff)
    let b4 := execInstrBr b3 (.SD .x21 .x31 (BitVec.ofNat 12 bodyOff))
    let b5 := execInstrBr b4 (.LD .x31 .x7 (evenOff + 8))
    let b6 := execInstrBr b5 (.SD .x21 .x31 (BitVec.ofNat 12 (bodyOff + 8)))
    let b7 := execInstrBr b6 (.LD .x31 .x7 (evenOff + 16))
    let b8 := execInstrBr b7 (.SD .x21 .x31 (BitVec.ofNat 12 (bodyOff + 16)))
    let u  := execInstrBr b8 (.LD .x31 .x7 (evenOff + 24))
    have ha_9 : a.getReg .x9 = 4294967328 := (ha_keep .x9 (by decide)).trans h9
    have ha_21 : a.getReg .x21 = BitVec.ofNat 64 recBase := (ha_keep .x21 (by decide)).trans h21
    have hb2_7 : b2.getReg .x7 = BitVec.ofNat 64 (node + bias') <<< (5 : Nat) ^^^ 4294967328 := by
      simp [b2, b1, execInstrBr, getReg_setReg_any, ha_6, ha_9]
    have hb2_21 : b2.getReg .x21 = BitVec.ofNat 64 recBase := by
      simp [b2, b1, execInstrBr, getReg_setReg_any, ha_21]
    have hb2_mem : b2.mem = s.mem := ha_mem
    have hld_eq (k : Nat) (hk : k < 4) :
        b2.getMem (b2.getReg .x7 + signExtend12 (evenOff + BitVec.ofNat 12 (8 * k))) =
          (heap sib).extractLsb' (64 * k) 64 := by
      rw [hb2_7, hload_addr k hk]
      exact (show b2.getMem _ = s.getMem _ by unfold MachineState.getMem; rw [hb2_mem]).trans (hheap k hk)
    have hrec_ne_heap (k1 k2 : Nat) (hk1 : k1 < 3) (hk2 : k2 < 4) :
        BitVec.ofNat 64 (4294971424 + 32 * sib + 8 * k2) ≠ BitVec.ofNat 64 (recBase + bodyOff + 8 * k1) := by
      intro eq; have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hfit2; omega)] at this
      omega
    have hrec_ne_rec (k1 k2 : Nat) (hk1 : k1 < 3) (hk2 : k2 < 3) (hne : k1 ≠ k2) :
        BitVec.ofNat 64 (recBase + bodyOff + 8 * k1) ≠ BitVec.ofNat 64 (recBase + bodyOff + 8 * k2) := by
      intro eq; have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hfit2; omega),
          Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hfit2; omega)] at this
      omega
    have hb3_21 : b3.getReg .x21 = BitVec.ofNat 64 recBase := by
      simp only [b3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]; exact hb2_21
    have hb4_7 : b4.getReg .x7 = BitVec.ofNat 64 (node + bias') <<< (5 : Nat) ^^^ 4294967328 := by
      simp only [b4, b3, execInstrBr, MachineState.getReg_setPC, Opening.getReg_setMem, getReg_setReg_any, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]; exact hb2_7
    have hb5_21 : b5.getReg .x21 = BitVec.ofNat 64 recBase := by
      simp only [b5, b4, b3, execInstrBr, MachineState.getReg_setPC, Opening.getReg_setMem, getReg_setReg_any, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]; exact hb2_21
    have hb6_7 : b6.getReg .x7 = BitVec.ofNat 64 (node + bias') <<< (5 : Nat) ^^^ 4294967328 := by
      simp only [b6, b5, b4, b3, execInstrBr, MachineState.getReg_setPC, Opening.getReg_setMem, getReg_setReg_any, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]; exact hb2_7
    have hb7_21 : b7.getReg .x21 = BitVec.ofNat 64 recBase := by
      simp only [b7, b6, b5, b4, b3, execInstrBr, MachineState.getReg_setPC, Opening.getReg_setMem, getReg_setReg_any, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]; exact hb2_21
    have hb8_7 : b8.getReg .x7 = BitVec.ofNat 64 (node + bias') <<< (5 : Nat) ^^^ 4294967328 := by
      simp only [b8, b7, b6, b5, b4, b3, execInstrBr, MachineState.getReg_setPC, Opening.getReg_setMem, getReg_setReg_any, ne_eq, reduceCtorEq, not_false_eq_true, and_false, ite_false]; exact hb2_7
    have hld0_addr : b2.getReg .x7 + signExtend12 evenOff = BitVec.ofNat 64 (4294971424 + 32 * sib + 8 * 0) := by
      rw [hb2_7, show evenOff = evenOff + BitVec.ofNat 12 (8 * 0) by simp, hload_addr 0 (by decide)]
    have hsd0_addr : b3.getReg .x21 + signExtend12 (BitVec.ofNat 12 bodyOff) = BitVec.ofNat 64 (recBase + bodyOff + 8 * 0) := by
      rw [hb3_21]; simpa using hsd_addr 0 (by decide)
    have hld1_addr : b4.getReg .x7 + signExtend12 (evenOff + 8) = BitVec.ofNat 64 (4294971424 + 32 * sib + 8 * 1) := by
      rw [hb4_7, show (8 : BitVec 12) = BitVec.ofNat 12 (8 * 1) from rfl, hload_addr 1 (by decide)]
    have hsd1_addr : b5.getReg .x21 + signExtend12 (BitVec.ofNat 12 (bodyOff + 8)) = BitVec.ofNat 64 (recBase + bodyOff + 8 * 1) := by
      rw [hb5_21, show bodyOff + 8 = bodyOff + 8 * 1 by omega, hsd_addr 1 (by decide)]
    have hld2_addr : b6.getReg .x7 + signExtend12 (evenOff + 16) = BitVec.ofNat 64 (4294971424 + 32 * sib + 8 * 2) := by
      rw [hb6_7, show (16 : BitVec 12) = BitVec.ofNat 12 (8 * 2) from rfl, hload_addr 2 (by decide)]
    have hsd2_addr : b7.getReg .x21 + signExtend12 (BitVec.ofNat 12 (bodyOff + 16)) = BitVec.ofNat 64 (recBase + bodyOff + 8 * 2) := by
      rw [hb7_21, show bodyOff + 16 = bodyOff + 8 * 2 by omega, hsd_addr 2 (by decide)]
    have hld3_addr : b8.getReg .x7 + signExtend12 (evenOff + 24) = BitVec.ofNat 64 (4294971424 + 32 * sib + 8 * 3) := by
      rw [hb8_7, show (24 : BitVec 12) = BitVec.ofNat 12 (8 * 3) from rfl, hload_addr 3 (by decide)]
    have hmem_b3 : ∀ w, b3.getMem w = b2.getMem w := fun w => by simp [b3, execInstrBr]
    have hmem_b4_eq : b4.getMem (BitVec.ofNat 64 (recBase + bodyOff + 8 * 0)) = b3.getReg .x31 := by
      simp only [b4, execInstrBr, MachineState.getMem_setPC, hsd0_addr, MachineState.getMem_setMem_eq]
    have hmem_b4_ne : ∀ w, w ≠ BitVec.ofNat 64 (recBase + bodyOff + 8 * 0) → b4.getMem w = b2.getMem w := fun w hw => by
      simp only [b4, execInstrBr, MachineState.getMem_setPC, hsd0_addr, MachineState.getMem_setMem_ne hw]; exact hmem_b3 w
    have hmem_b5 : ∀ w, b5.getMem w = b4.getMem w := fun w => by simp [b5, execInstrBr]
    have hmem_b6_eq : b6.getMem (BitVec.ofNat 64 (recBase + bodyOff + 8 * 1)) = b5.getReg .x31 := by
      simp only [b6, execInstrBr, MachineState.getMem_setPC, hsd1_addr, MachineState.getMem_setMem_eq]
    have hmem_b6_ne : ∀ w, w ≠ BitVec.ofNat 64 (recBase + bodyOff + 8 * 1) → b6.getMem w = b4.getMem w := fun w hw => by
      simp only [b6, execInstrBr, MachineState.getMem_setPC, hsd1_addr, MachineState.getMem_setMem_ne hw]; exact hmem_b5 w
    have hmem_b7 : ∀ w, b7.getMem w = b6.getMem w := fun w => by simp [b7, execInstrBr]
    have hmem_b8_eq : b8.getMem (BitVec.ofNat 64 (recBase + bodyOff + 8 * 2)) = b7.getReg .x31 := by
      simp only [b8, execInstrBr, MachineState.getMem_setPC, hsd2_addr, MachineState.getMem_setMem_eq]
    have hmem_b8_ne : ∀ w, w ≠ BitVec.ofNat 64 (recBase + bodyOff + 8 * 2) → b8.getMem w = b6.getMem w := fun w hw => by
      simp only [b8, execInstrBr, MachineState.getMem_setPC, hsd2_addr, MachineState.getMem_setMem_ne hw]; exact hmem_b7 w
    have hmem_u : ∀ w, u.getMem w = b8.getMem w := fun w => by simp [u, execInstrBr]
    have hget_b2 : ∀ k < 4, b2.getMem (BitVec.ofNat 64 (4294971424 + 32 * sib + 8 * k)) = (heap sib).extractLsb' (64 * k) 64 :=
      fun k hk => (show b2.getMem _ = s.getMem _ by unfold MachineState.getMem; rw [hb2_mem]).trans (hheap k hk)
    have hb3_31 : b3.getReg .x31 = (heap sib).extractLsb' 0 64 := by
      simp only [b3, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, reduceCtorEq, ne_eq, not_false_eq_true, and_self, ite_true, hld0_addr]
      exact hget_b2 0 (by decide)
    have hb5_31 : b5.getReg .x31 = (heap sib).extractLsb' 64 64 := by
      simp only [b5, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, reduceCtorEq, ne_eq, not_false_eq_true, and_self, ite_true, hld1_addr]
      rw [hmem_b4_ne _ (hrec_ne_heap 0 1 (by decide) (by decide))]; exact hget_b2 1 (by decide)
    have hb7_31 : b7.getReg .x31 = (heap sib).extractLsb' 128 64 := by
      simp only [b7, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, reduceCtorEq, ne_eq, not_false_eq_true, and_self, ite_true, hld2_addr]
      rw [hmem_b6_ne _ (hrec_ne_heap 1 2 (by decide) (by decide)),
          hmem_b4_ne _ (hrec_ne_heap 0 2 (by decide) (by decide))]
      exact hget_b2 2 (by decide)
    have hu_31_v : u.getReg .x31 = (heap sib).extractLsb' 192 64 := by
      simp only [u, execInstrBr, MachineState.getReg_setPC, getReg_setReg_any, reduceCtorEq, ne_eq, not_false_eq_true, and_self, ite_true, hld3_addr]
      rw [hmem_b8_ne _ (hrec_ne_heap 2 3 (by decide) (by decide)),
          hmem_b6_ne _ (hrec_ne_heap 1 3 (by decide) (by decide)),
          hmem_b4_ne _ (hrec_ne_heap 0 3 (by decide) (by decide))]
      exact hget_b2 3 (by decide)
    have pb1 : b1.pc = wordPC (p0 + 1) := by rw [ord_pc_add trivial, ha_pc, wordPC_add4]
    have pb2 : b2.pc = wordPC (p0 + 2) := by rw [ord_pc_add trivial, pb1, wordPC_add4]
    have pb3 : b3.pc = wordPC (p0 + 3) := by rw [ord_pc_add trivial, pb2, wordPC_add4]
    have pb4 : b4.pc = wordPC (p0 + 4) := by rw [ord_pc_add trivial, pb3, wordPC_add4]
    have pb5 : b5.pc = wordPC (p0 + 5) := by rw [ord_pc_add trivial, pb4, wordPC_add4]
    have pb6 : b6.pc = wordPC (p0 + 6) := by rw [ord_pc_add trivial, pb5, wordPC_add4]
    have pb7 : b7.pc = wordPC (p0 + 7) := by rw [ord_pc_add trivial, pb6, wordPC_add4]
    have pb8 : b8.pc = wordPC (p0 + 8) := by rw [ord_pc_add trivial, pb7, wordPC_add4]
    have pu_pc : u.pc = wordPC (p0 + 9) := by rw [ord_pc_add trivial, pb8, wordPC_add4]
    have hu_run (f : Nat) : execute img (preLen + f) s true =
        (do let z ← execute img f u true; return z.charge preLen 0) := by
      rw [hpre_eq, show k0 + 9 + f = k0 + (9 + f) by omega, ha_run (9 + f)]
      have r0 := step1 (by simpa using hfetch_b 0 (by decide) a (by rw [ha_pc]; rfl)) (ord_step trivial rfl) (8 + f)
      have r1 := step1 (by simpa using hfetch_b 1 (by decide) b1 pb1) (ord_step trivial rfl) (7 + f)
      have r2 := step1 (by simpa using hfetch_b 2 (by decide) b2 pb2) (ord_step trivial (by simp only [memoryArgumentsValid, memAccess, hld0_addr, hload_ok 0 (by decide)])) (6 + f)
      have r3 := step1 (by simpa using hfetch_b 3 (by decide) b3 pb3) (ord_step trivial (by simp only [memoryArgumentsValid, memAccess, hsd0_addr, hsd_ok 0 (by decide)])) (5 + f)
      have r4 := step1 (by simpa using hfetch_b 4 (by decide) b4 pb4) (ord_step trivial (by simp only [memoryArgumentsValid, memAccess]; rw [show (8#12 : BitVec 12) = 8 from rfl, hld1_addr]; exact hload_ok 1 (by decide))) (4 + f)
      have r5 := step1 (by simpa using hfetch_b 5 (by decide) b5 pb5) (ord_step trivial (by simp only [memoryArgumentsValid, memAccess]; rw [hsd1_addr]; exact hsd_ok 1 (by decide))) (3 + f)
      have r6 := step1 (by simpa using hfetch_b 6 (by decide) b6 pb6) (ord_step trivial (by simp only [memoryArgumentsValid, memAccess]; rw [show (16#12 : BitVec 12) = 16 from rfl, hld2_addr]; exact hload_ok 2 (by decide))) (2 + f)
      have r7 := step1 (by simpa using hfetch_b 7 (by decide) b7 pb7) (ord_step trivial (by simp only [memoryArgumentsValid, memAccess]; rw [hsd2_addr]; exact hsd_ok 2 (by decide))) (1 + f)
      have r8 := step1 (by simpa using hfetch_b 8 (by decide) b8 pb8) (ord_step trivial (by simp only [memoryArgumentsValid, memAccess]; rw [show (24#12 : BitVec 12) = 24 from rfl, hld3_addr]; exact hload_ok 3 (by decide))) f
      rw [show 9 + f = 1 + (8 + f) by omega, r0]
      rw [show execInstrBr a (.SLLI .x7 .x6 5#6) = b1 from rfl, show 8 + f = 1 + (7 + f) by omega, r1]
      rw [show execInstrBr b1 (.XOR .x7 .x7 .x9) = b2 from rfl, show 7 + f = 1 + (6 + f) by omega, r2]
      rw [show execInstrBr b2 (.LD .x31 .x7 evenOff) = b3 from rfl, show 6 + f = 1 + (5 + f) by omega, r3]
      rw [show execInstrBr b3 (.SD .x21 .x31 (BitVec.ofNat 12 bodyOff)) = b4 from rfl, show 5 + f = 1 + (4 + f) by omega, r4]
      rw [show execInstrBr b4 (.LD .x31 .x7 (evenOff + 8#12)) = b5 from rfl, show 4 + f = 1 + (3 + f) by omega, r5]
      rw [show execInstrBr b5 (.SD .x21 .x31 (BitVec.ofNat 12 (bodyOff + 8))) = b6 from rfl, show 3 + f = 1 + (2 + f) by omega, r6]
      rw [show execInstrBr b6 (.LD .x31 .x7 (evenOff + 16#12)) = b7 from rfl, show 2 + f = 1 + (1 + f) by omega, r7]
      rw [show execInstrBr b7 (.SD .x21 .x31 (BitVec.ofNat 12 (bodyOff + 16))) = b8 from rfl, r8]
      simp only [bind_assoc, pure_bind]
      apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; dsimp only [k0, preLen]; by_cases ho : j % 2 = 1 <;> simp [ho] <;> omega
    refine ⟨u, hu_run, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pu_pc]; congr 1; dsimp only [p0, k0, preLen]; by_cases ho : j % 2 = 1 <;> simp [ho] <;> omega
    · have kx6 : ∀ (st : MachineState) (rd : Reg) (v : Word), rd ≠ .x6 → (st.setReg rd v).getReg .x6 = st.getReg .x6 :=
        fun st rd v hrd => by simp [getReg_setReg_any, hrd, hrd.symm]
      exact (by simp only [u, b8, b7, b6, b5, b4, b3, b2, b1, execInstrBr, MachineState.getReg_setPC,
        Opening.getReg_setMem, kx6 _ _ _ (by decide : Reg.x31 ≠ .x6), kx6 _ _ _ (by decide : Reg.x7 ≠ .x6)] : u.getReg .x6 = a.getReg .x6).trans ha_6
    · rw [hu_31_v]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
      simp only [hi, decide_true, Bool.true_and, Nat.testBit_shiftRight]
      rfl
    · intro k hk
      rw [hmem_u]
      interval_cases k
      · rw [hmem_b8_ne _ (hrec_ne_rec 0 2 (by decide) (by decide) (by decide)),
            hmem_b6_ne _ (hrec_ne_rec 0 1 (by decide) (by decide) (by decide)), hmem_b4_eq, hb3_31]
      · rw [hmem_b8_ne _ (hrec_ne_rec 1 2 (by decide) (by decide) (by decide)), hmem_b6_eq, hb5_31]
      · rw [hmem_b8_eq, hb7_31]
    · intro q h6q h7q h31q
      simp only [u, b8, b7, b6, b5, b4, b3, b2, b1, execInstrBr, MachineState.getReg_setPC,
        getReg_setReg_any, Opening.getReg_setMem, h7q, h31q, and_false, ite_false]
      exact ha_keep q h6q
    · intro a_mem hdisj
      have hne (k : Nat) (hk : k < 3) : a_mem ≠ BitVec.ofNat 64 (recBase + bodyOff + 8 * k) := by
        intro eq; have hv := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hfit2; omega)] at hv
        omega
      rw [hmem_u, hmem_b8_ne _ (hne 2 (by decide)), hmem_b6_ne _ (hne 1 (by decide)),
          hmem_b4_ne _ (hne 0 (by decide))]
      unfold MachineState.getMem; rw [hb2_mem]
  obtain ⟨u, hu_run, hu_pc, hu_6, hu_31, hu_body, hu_keep, hu_mem⟩ := hprefix
  -- Apply `push_bits_run` (quantifies `∀ fuel`!)
  have hb_u : BitBuf u outBase bs :=
    ⟨hb.aligned, hb.fit, (hu_keep .x20 (by decide) (by decide) (by decide)).trans hb.x20,
     (hu_keep .x1 (by decide) (by decide) (by decide)).trans hb.x1,
     (hu_keep .x4 (by decide) (by decide) (by decide)).trans hb.x4,
     fun k hk => (hu_mem _ (Or.inr (by
       rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hb.fit; unfold MEMORY_BYTES at *; omega)]; omega))).trans (hb.mem k hk)⟩
  obtain ⟨t, cyc_pb, hcyc_pb, ht_run, hb_t, ht_pc, ht_keep, ht_mem⟩ :=
    push_bits_run (4410 + bandBStepOff j + preLen) w hw_bounds.1 (by omega)
      outBase bs ((heap sib).toNat >>> 192) u hb_u hfit2 hu_31 hu_pc hfetch_pb
  have htot_cyc : preLen + cyc_pb = bandBStepCyc j (bs.length % 64) := by
    rw [hcyc_pb, if_pos hw_bounds.2]
    by_cases ho : j % 2 == 1 <;> simp [preLen, bandBStepCyc, w, ho] <;> omega
  refine ⟨t, fun fuel => ?_, hb_t, by rw [ht_pc, show 4410 + bandBStepOff j + preLen + (pushBitsInstrs w).length = 4410 + bandBStepOff (j + 1) by omega],
    (ht_keep .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_6, ?_, ?_, ?_⟩
  · rw [← htot_cyc, show preLen + cyc_pb + fuel = preLen + (cyc_pb + fuel) by omega, hu_run, ht_run]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
  · intro k hk
    have hne : bs.length % 64 + w < 64 ∨
        BitVec.ofNat 64 (recBase + bodyOff + 8 * k) ≠ BitVec.ofNat 64 (outBase + 8 * (bs.length / 64)) := by
      right; intro eq; have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hfit2; omega),
          Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hfit2; omega)] at this
      omega
    have hres := (ht_mem _ hne).trans (hu_body k hk)
    rwa [show recBase + bodyOff + 8 * k = recBase + 296 + 24 * j + 8 * k by dsimp only [bodyOff]; omega] at hres
  · intro q h1 h4 h6q h7 h20 h28 h30 h31
    exact (ht_keep q h1 h4 h20 h28 h30 h31).trans (hu_keep q h6q h7 h31)
  · intro a ha hnb
    exact (ht_mem a hnb).trans (hu_mem a (by dsimp only [bodyOff]; omega))

/-! ### Full `bandB_run`: `op[4235] → bandB[4410..4620) → 4100` (or `4620`) -/

theorem bandB_run (pos ord K proofBase : Nat) (hpos : pos < 16777216) (hord : ord < K) (hK : K ≤ 16777216)
    (hpb : proofBase = 13824430176)
    (heap : Nat → BitVec 256) (bs0 : List Bool)
    (hfit : proofBase + 488 * K + 8 * ((bs0.length + 334 + 63) / 64) + 64 ≤ MEMORY_BYTES)
    (s : MachineState) (hb0 : BitBuf s (proofBase + 488 * K) bs0)
    (hpc : s.pc = wordPC 4235)
    (h9 : s.getReg .x9 = 4294967328)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (proofBase + 488 * ord))
    (h26 : s.getReg .x26 = 4096)
    (h23 : s.getReg .x23 = 1)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (9395245088 + 8 * ord))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 (9395245088 + 8 * K))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 ((4194304 + pos / 4) / 2^5 + 132))
    (hheap : ∀ j < 8, ∀ k < 4,
      s.getMem (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + pos / 4) / 2^(6 + j)) ^^^ 1) + 8 * k)) =
        (heap (((4194304 + pos / 4) / 2^(6 + j)) ^^^ 1)).extractLsb' (64 * k) 64)
    (fuel : Nat) :
    ∃ t : MachineState,
      execute img (bandBCyc (bs0.length % 64) + fuel) s true =
        (do let z ← execute img fuel t true; return z.charge (bandBCyc (bs0.length % 64)) 0) ∧
      BitBuf t (proofBase + 488 * K) (bs0 ++ bandBTailsBits heap ⟨pos, hpos⟩) ∧
      t.pc = (if ord + 1 < K then wordPC 4100 else wordPC 4620) ∧
      t.getReg .x21 = BitVec.ofNat 64 (proofBase + 488 * (ord + 1)) ∧
      t.getReg .x8 = BitVec.ofNat 64 (9395245088 + 8 * (ord + 1)) ∧
      (∀ j < 8, ∀ k < 3, t.getMem (BitVec.ofNat 64 (proofBase + 488 * ord + 296 + 24 * j + 8 * k)) =
        (heap (((4194304 + pos / 4) / 2^(6 + j)) ^^^ 1)).extractLsb' (64 * k) 64) ∧
      t.getByte (BitVec.ofNat 64 (4096 + 256 + pos / 65536)) = 1 ∧
      (∀ j < 256, j ≠ pos / 65536 →
        t.getByte (BitVec.ofNat 64 (4096 + 256 + j)) = s.getByte (BitVec.ofNat 64 (4096 + 256 + j))) ∧
      (∀ a : Word, (a.toNat < 4096 + 256 + pos / 65536 ∨ 4096 + 256 + pos / 65536 + 1 ≤ a.toNat) →
        a ≠ alignToDword (BitVec.ofNat 64 (4096 + 256 + pos / 65536)) →
        (a.toNat < proofBase + 488 * ord + 296 ∨ proofBase + 488 * ord + 488 ≤ a.toNat) →
        (a.toNat < proofBase + 488 * K ∨ proofBase + 488 * K + 8 * ((bs0.length + 334 + 63) / 64) ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧
      (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x6 → q ≠ .x7 → q ≠ .x8 → q ≠ .x20 →
        q ≠ .x21 → q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → t.getReg q = s.getReg q) := by
  let recBase := proofBase + 488 * ord
  let outBase := proofBase + 488 * K
  have hrec_al : recBase % 8 = 0 := by subst hpb; omega
  have hrec_lo : 4294971424 + 32 * 131072 ≤ recBase := by subst hpb; omega
  have hrec_hi : recBase + 488 ≤ outBase := by omega
  -- Step 0: JAL 4235 -> 4410
  have hjal_tgt : wordPC 4235 + signExtend21 700 = wordPC 4410 := by decide
  -- Induction over steps `j .. 7` (`n` steps remaining)
  have hsteps : ∀ (n j : Nat) (hsum : j + n = 8) (u : MachineState) (bs : List Bool),
      bs.length ≤ bs0.length + 334 →
      bs0.length ≤ bs.length →
      (bs.length + (List.range' j n).foldl (fun acc i => acc + tailW.getD i 0) 0 = bs0.length + 334) →
      BitBuf u outBase bs →
      u.pc = wordPC (4410 + bandBStepOff j) →
      u.getReg .x9 = 4294967328 →
      u.getReg .x21 = BitVec.ofNat 64 recBase →
      u.getReg .x6 = BitVec.ofNat 64 ((4194304 + pos / 4) / 2^(5 + j) + (if j % 2 == 0 then 132 else 66)) →
      (∀ i, j ≤ i → i < 8 → ∀ k < 4,
        u.getMem (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + pos / 4) / 2^(6 + i)) ^^^ 1) + 8 * k)) =
          (heap (((4194304 + pos / 4) / 2^(6 + i)) ^^^ 1)).extractLsb' (64 * k) 64) →
      ∃ v : MachineState,
        (∀ f, execute img (bandBCycFrom j n (bs.length % 64) + f) u true =
          (do let z ← execute img f v true; return z.charge (bandBCycFrom j n (bs.length % 64)) 0)) ∧
        BitBuf v outBase (bs ++ (List.range' j n).flatMap fun i =>
          bitsOfNat (tailW.getD i 0) ((heap (((4194304 + pos / 4) / 2^(6 + i)) ^^^ 1)).toNat >>> 192)) ∧
        v.pc = wordPC 4614 ∧
        v.getReg .x6 = BitVec.ofNat 64 ((4194304 + pos / 4) / 2^13 + 132) ∧
        (∀ i, j ≤ i → i < 8 → ∀ k < 3,
          v.getMem (BitVec.ofNat 64 (recBase + 296 + 24 * i + 8 * k)) =
            (heap (((4194304 + pos / 4) / 2^(6 + i)) ^^^ 1)).extractLsb' (64 * k) 64) ∧
        (∀ a : Word, (a.toNat < recBase + 296 + 24 * j ∨ recBase + 488 ≤ a.toNat) →
          (a.toNat < outBase ∨ outBase + 8 * ((bs0.length + 334 + 63) / 64) ≤ a.toNat) →
          v.getMem a = u.getMem a) ∧
        (∀ q : Reg, q ≠ .x1 → q ≠ .x4 → q ≠ .x6 → q ≠ .x7 → q ≠ .x20 →
          q ≠ .x28 → q ≠ .x30 → q ≠ .x31 → v.getReg q = u.getReg q) := by
    intro n
    induction n with
    | zero =>
      intro j hsum u bs _ _ _ hbu hpu _ _ h6u _
      have hj8 : j = 8 := by omega
      subst hj8
      refine ⟨u, fun f => by simp [bandBCycFrom, Execution.charge],
        by simpa using hbu, by simpa [bandBStepOff] using hpu,
        by simpa using h6u, by intro i h1 h2; omega,
        fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
    | succ n ih =>
      intro j hsum u bs hble hblen hrem hbu hpu h9u h21u h6u hhu
      have hj8 : j < 8 := by omega
      have hrem_split : (List.range' j (n + 1)).foldl (fun acc i => acc + tailW.getD i 0) 0 =
          tailW.getD j 0 + (List.range' (j + 1) n).foldl (fun acc i => acc + tailW.getD i 0) 0 := by
        have hshift : ∀ (l : List Nat) (a b : Nat),
            l.foldl (fun acc i => acc + tailW.getD i 0) (a + b) =
              a + l.foldl (fun acc i => acc + tailW.getD i 0) b := by
          intro l; induction l with
          | nil => intro a b; rfl
          | cons hd tl iht =>
            intro a b; simp only [List.foldl_cons, Nat.add_assoc]; exact iht a (b + tailW.getD hd 0)
        rw [List.range'_succ, List.foldl_cons, Nat.zero_add]
        simpa [Nat.add_zero] using hshift (List.range' (j + 1) n) (tailW.getD j 0) 0
      have hfit2 : outBase + 8 * ((bs.length + tailW.getD j 0 + 63) / 64) + 64 ≤ MEMORY_BYTES := by
        have hle : bs.length + tailW.getD j 0 ≤ bs0.length + 334 := by omega
        have := Nat.div_le_div_right (c := 64) (show bs.length + tailW.getD j 0 + 63 ≤ bs0.length + 334 + 63 by omega)
        omega
      obtain ⟨u1, hu1_run, hbu1, hpu1, hu1_6, hu1_body, hu1_keep, hu1_mem⟩ :=
        bandB_step_run j hj8 pos recBase outBase hpos hrec_al hrec_lo hrec_hi heap bs hfit2 u hbu hpu h9u h21u h6u
          (hhu j (le_refl _) hj8)
      have hblen1 : (bs ++ bitsOfNat (tailW.getD j 0) ((heap (((4194304 + pos / 4) / 2^(6 + j)) ^^^ 1)).toNat >>> 192)).length = bs.length + tailW.getD j 0 := by
        rw [List.length_append, bitsOfNat_length]
      have h6_next : u1.getReg .x6 = BitVec.ofNat 64 ((4194304 + pos / 4) / 2^(5 + (j + 1)) +
          (if (j + 1) % 2 == 0 then 132 else 66)) := by
        rw [hu1_6, show 5 + (j + 1) = 6 + j by omega]
        congr 1; congr 1
        interval_cases j <;> decide
      have hhu1 : ∀ i, j + 1 ≤ i → i < 8 → ∀ k < 4,
          u1.getMem (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + pos / 4) / 2^(6 + i)) ^^^ 1) + 8 * k)) =
            (heap (((4194304 + pos / 4) / 2^(6 + i)) ^^^ 1)).extractLsb' (64 * k) 64 := by
        intro i hi1 hi2 k hk
        have hlt_node : ((4194304 + pos / 4) / 2^(6 + i)) ^^^ 1 < 131072 := by
          have hp : 2^6 ≤ 2^(6 + i) := Nat.pow_le_pow_right (by decide) (by omega)
          have := Nat.div_le_div_left hp (by decide : 0 < 2^6) (a := 4194304 + pos / 4)
          rw [nat_xor_one]; split <;> omega
        have ha_lt : (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + pos / 4) / 2^(6 + i)) ^^^ 1) + 8 * k)).toNat <
            recBase + 296 + 24 * j := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hnb : bs.length % 64 + tailW.getD j 0 < 64 ∨
            BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + pos / 4) / 2^(6 + i)) ^^^ 1) + 8 * k) ≠
              BitVec.ofNat 64 (outBase + 8 * (bs.length / 64)) := by
          right; intro eq; have := congrArg BitVec.toNat eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hfit2; omega)] at this
          omega
        exact (hu1_mem _ (Or.inl ha_lt) hnb).trans (hhu i (by omega) hi2 k hk)
      obtain ⟨v, hv_run, hbv, hpv, h6v, hv_body, hv_mem, hv_keep⟩ :=
        ih (j + 1) (by omega) u1 (bs ++ bitsOfNat (tailW.getD j 0) ((heap (((4194304 + pos / 4) / 2^(6 + j)) ^^^ 1)).toNat >>> 192))
          (by omega) (by omega) (by omega) hbu1 hpu1
          ((hu1_keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9u)
          ((hu1_keep .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h21u)
          h6_next hhu1
      refine ⟨v, fun f => ?_, ?_, hpv, h6v, ?_, ?_, ?_⟩
      · have hmod : (bs ++ bitsOfNat (tailW.getD j 0) ((heap (((4194304 + pos / 4) / 2^(6 + j)) ^^^ 1)).toNat >>> 192)).length % 64 =
            (bs.length % 64 + tailW.getD j 0) % 64 := by rw [hblen1]; omega
        simp only [bandBCycFrom]
        rw [show bandBStepCyc j (bs.length % 64) + bandBCycFrom (j + 1) n ((bs.length % 64 + tailW.getD j 0) % 64) + f =
            bandBStepCyc j (bs.length % 64) + (bandBCycFrom (j + 1) n ((bs.length % 64 + tailW.getD j 0) % 64) + f) by omega,
            hu1_run, ← hmod, hv_run]
        simp only [bind_assoc, pure_bind]
        apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
      · simpa [List.range'_succ, List.flatMap_cons, List.append_assoc] using hbv
      · intro i hi1 hi2 k hk
        by_cases heq : i = j
        · subst heq
          have ha_lt : (BitVec.ofNat 64 (recBase + 296 + 24 * i + 8 * k)).toNat < recBase + 296 + 24 * (i + 1) := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hfit; omega)]; omega
          have ha_out : (BitVec.ofNat 64 (recBase + 296 + 24 * i + 8 * k)).toNat < outBase := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hfit; omega)]; omega
          exact (hv_mem _ (Or.inl ha_lt) (Or.inl ha_out)).trans (hu1_body k hk)
        · exact hv_body i (by omega) hi2 k hk
      · intro a har hao
        have hv1 := hv_mem a (by omega) hao
        have hnb : bs.length % 64 + tailW.getD j 0 < 64 ∨
            a ≠ BitVec.ofNat 64 (outBase + 8 * (bs.length / 64)) := by
          right; intro eq; have hv := congrArg BitVec.toNat eq
          have hdiv_lt : bs.length / 64 < (bs0.length + 334 + 63) / 64 := by
            have hw1 : 1 ≤ tailW.getD j 0 := by interval_cases j <;> simp [tailW]
            have hstep : bs.length / 64 + 1 = (bs.length + 64) / 64 := (Nat.add_div_right bs.length (by decide)).symm
            have hle : (bs.length + 64) / 64 ≤ (bs0.length + 334 + 63) / 64 := Nat.div_le_div_right (c := 64) (by omega)
            omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hfit2; omega)] at hv
          rcases hao with hlo | hhi <;> omega
        exact hv1.trans (hu1_mem a (by omega) hnb)
      · intro q h1 h4 h6q h7 h20 h28 h30 h31
        exact (hv_keep q h1 h4 h6q h7 h20 h28 h30 h31).trans (hu1_keep q h1 h4 h6q h7 h20 h28 h30 h31)
  -- Execute JAL 4235 -> 4410, then hsteps 8 0, then 6 tail instructions
  obtain ⟨s0, hs0_run, hs0_pc, hs0_mem, hs0_reg⟩ :=
    step_jal (pc := 4235) (tgt := 4410) (s := s) (imm := 700) (fuel := bandBCycFrom 0 8 (bs0.length % 64) + (6 + fuel))
      (fetch_4235 s hpc) hpc hjal_tgt
  have hbu0 : BitBuf s0 outBase bs0 :=
    ⟨hb0.aligned, hb0.fit, (hs0_reg .x20).trans hb0.x20, (hs0_reg .x1).trans hb0.x1,
     (hs0_reg .x4).trans hb0.x4, fun k hk => by
       have : s0.getMem (BitVec.ofNat 64 (outBase + 8 * k)) = s.getMem (BitVec.ofNat 64 (outBase + 8 * k)) := by
         unfold MachineState.getMem; rw [hs0_mem]
       exact this.trans (hb0.mem k hk)⟩
  obtain ⟨v, hv_run, hbv, hpv, h6v, hv_body, hv_mem, hv_keep⟩ :=
    hsteps 8 0 (by decide) s0 bs0 (by omega) (le_refl _)
      (by simp [List.range', List.foldl, tailW]) hbu0 (by simpa [bandBStepOff] using hs0_pc)
      ((hs0_reg .x9).trans h9) ((hs0_reg .x21).trans h21)
      (by simpa using (hs0_reg .x6).trans h6)
      (fun i _ hi k hk => by
        have : s0.getMem (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + pos / 4) / 2^(6 + i)) ^^^ 1) + 8 * k)) =
            s.getMem (BitVec.ofNat 64 (4294971424 + 32 * (((4194304 + pos / 4) / 2^(6 + i)) ^^^ 1) + 8 * k)) := by
          unfold MachineState.getMem; rw [hs0_mem]
        exact this.trans (hheap i hi k hk))
  -- Tail: 6 instructions at 4614..4619
  have h21v : v.getReg .x21 = BitVec.ofNat 64 recBase :=
    (hv_keep .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hs0_reg .x21).trans h21)
  have h26v : v.getReg .x26 = 4096 :=
    (hv_keep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hs0_reg .x26).trans h26)
  have h23v : v.getReg .x23 = 1 :=
    (hv_keep .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hs0_reg .x23).trans h23)
  have h8v : v.getReg .x8 = BitVec.ofNat 64 (9395245088 + 8 * ord) :=
    (hv_keep .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hs0_reg .x8).trans h8)
  have h17v : v.getReg .x17 = BitVec.ofNat 64 (9395245088 + 8 * K) :=
    (hv_keep .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hs0_reg .x17).trans h17)
  obtain ⟨t1, rt1, pt1, mt1, gt1, kt1⟩ :=
    step_addi (pc := 4614) (s := v) (rd := .x21) (rs := .x21) (imm := 488) (fuel := 5 + fuel)
      (by simpa using bandB_tail_fetch 0 (by decide) v hpv) hpv
  obtain ⟨t2, rt2, pt2, mt2, gt2, kt2⟩ :=
    step_srli (pc := 4615) (s := t1) (rd := .x6) (rs := .x6) (sh := 1) (fuel := 4 + fuel)
      (by simpa using bandB_tail_fetch 1 (by decide) t1 pt1) pt1
  obtain ⟨t3, rt3, pt3, mt3, gt3, kt3⟩ :=
    step_add (pc := 4616) (s := t2) (rd := .x7) (r1 := .x26) (r2 := .x6) (fuel := 3 + fuel)
      (by simpa using bandB_tail_fetch 2 (by decide) t2 pt2) pt2
  have ht3_7 : t3.getReg .x7 = BitVec.ofNat 64 (4096 + 322 + pos / 65536) := by
    have h6_t2 : t2.getReg .x6 = BitVec.ofNat 64 (322 + pos / 65536) := by
      simp only [reduceCtorEq, ite_false] at gt2
      rw [gt2, (kt1 .x6 (by decide)).trans h6v]
      apply BitVec.eq_of_toNat_eq
      change ((BitVec.ofNat 64 _).toNat >>> 1) = _
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : _ < 2^64), Nat.mod_eq_of_lt (by omega : _ < 2^64),
          Nat.shiftRight_eq_div_pow]; omega
    simp only [reduceCtorEq, ite_false] at gt3
    rw [gt3, (kt2 .x26 (by decide)).trans ((kt1 .x26 (by decide)).trans h26v), h6_t2,
        show (4096 : Word) = BitVec.ofNat 64 4096 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  have hsb_addr : t3.getReg .x7 + signExtend12 4030 = BitVec.ofNat 64 (4096 + 256 + pos / 65536) := by
    rw [ht3_7, show (4030 : BitVec 12) = BitVec.ofNat 12 (4096 - 66) from rfl,
        signExtend12_neg 66 (by decide) (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hsb_val : accessValid (t3.getReg .x7 + signExtend12 4030) 1 = true := by
    rw [hsb_addr]; simp only [accessValid, rangeValid, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; unfold MEMORY_BYTES; simp; omega
  obtain ⟨t4, rt4, pt4, mt4, kt4⟩ :=
    step_sb (pc := 4617) (s := t3) (rs1 := .x7) (rs2 := .x23) (imm := 4030) (fuel := 2 + fuel)
      (by simpa using bandB_tail_fetch 3 (by decide) t3 pt3) pt3 hsb_val
  obtain ⟨t5, rt5, pt5, mt5, gt5, kt5⟩ :=
    step_addi (pc := 4618) (s := t4) (rd := .x8) (rs := .x8) (imm := 8) (fuel := 1 + fuel)
      (by simpa using bandB_tail_fetch 4 (by decide) t4 pt4) pt4
  have hback : wordPC 4619 + signExtend13 6116 = wordPC 4100 := by decide
  obtain ⟨t, rt, pt, mt, kt⟩ :=
    step_bne (pc := 4619) (tgt := 4100) (s := t5) (r1 := .x8) (r2 := .x17) (imm := 6116) (fuel := fuel)
      (by simpa using bandB_tail_fetch 5 (by decide) t5 pt5) pt5 hback
  have ht5_8 : t5.getReg .x8 = BitVec.ofNat 64 (9395245088 + 8 * (ord + 1)) := by
    simp only [reduceCtorEq, ite_false] at gt5
    rw [gt5, (kt4 .x8).trans ((kt3 .x8 (by decide)).trans ((kt2 .x8 (by decide)).trans ((kt1 .x8 (by decide)).trans h8v))),
        show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, signExtend12_ofNat_lt 8 (by decide), ← BitVec.ofNat_add]
    congr 1
  have ht5_17 : t5.getReg .x17 = BitVec.ofNat 64 (9395245088 + 8 * K) :=
    (kt5 .x17 (by decide)).trans ((kt4 .x17).trans ((kt3 .x17 (by decide)).trans ((kt2 .x17 (by decide)).trans ((kt1 .x17 (by decide)).trans h17v))))
  have hmem_t_v : ∀ a : Word, a ≠ alignToDword (BitVec.ofNat 64 (4096 + 256 + pos / 65536)) →
      t.getMem a = v.getMem a := by
    intro a ha
    have h23_t3 : t3.getReg .x23 = 1 :=
      (kt3 .x23 (by decide)).trans ((kt2 .x23 (by decide)).trans ((kt1 .x23 (by decide)).trans h23v))
    have : t.mem = (v.setByte (BitVec.ofNat 64 (4096 + 256 + pos / 65536)) 1).mem := by
      have hm3 : t3.mem = v.mem := by rw [mt3, mt2, mt1]
      rw [mt, mt5, mt4, hsb_addr, h23_t3]
      unfold MachineState.setByte MachineState.setMem MachineState.getMem; simp only [hm3]; rfl
    rw [MachineState.getMem, this]
    change (v.setByte (BitVec.ofNat 64 (4096 + 256 + pos / 65536)) 1).getMem a = _
    simp [MachineState.setByte, MachineState.getMem_setMem_ne ha]
  have hpc_t : t.pc = (if ord + 1 < K then wordPC 4100 else wordPC 4620) := by
    rw [pt, ht5_8, ht5_17]
    by_cases hlt : ord + 1 < K
    · rw [ite_eq_left hlt, ite_eq_left (by
        intro eq; have := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega)]
    · have hge : ord + 1 = K := by omega
      rw [hge, ite_eq_right (Nat.lt_irrefl K), ite_eq_right (not_not.mpr rfl)]
  have hrun_full : execute img (bandBCyc (bs0.length % 64) + fuel) s true =
      (do let z ← execute img fuel t true; return z.charge (bandBCyc (bs0.length % 64)) 0) := by
    unfold bandBCyc
    rw [show 1 + bandBCycFrom 0 8 (bs0.length % 64) + 6 + fuel =
        1 + (bandBCycFrom 0 8 (bs0.length % 64) + (6 + fuel)) by omega,
        hs0_run, hv_run (6 + fuel),
        show 6 + fuel = 1 + (5 + fuel) by omega, rt1,
        show 5 + fuel = 1 + (4 + fuel) by omega, rt2,
        show 4 + fuel = 1 + (3 + fuel) by omega, rt3,
        show 3 + fuel = 1 + (2 + fuel) by omega, rt4,
        show 2 + fuel = 1 + (1 + fuel) by omega, rt5, rt]
    simp only [bind_assoc, pure_bind]
    apply bind_congr; intro z; apply congrArg Pure.pure; cases z; simp [Execution.charge]; omega
  have htails_eq : (List.range' 0 8).flatMap (fun i =>
      bitsOfNat (tailW.getD i 0) ((heap (((4194304 + pos / 4) / 2^(6 + i)) ^^^ 1)).toNat >>> 192)) =
      bandBTailsBits heap ⟨pos, hpos⟩ := by
    rfl
  have hdisj_mark (a : Nat) (ha : proofBase ≤ a) (ha_lt : a < 2^64) :
      BitVec.ofNat 64 a ≠ alignToDword (BitVec.ofNat 64 (4096 + 256 + pos / 65536)) := by
    intro eq; have hv := congrArg BitVec.toNat eq
    have hlt_m : 4096 + 256 + pos / 65536 < 2^64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt] at hv
    have hm : (alignToDword (BitVec.ofNat 64 (4096 + 256 + pos / 65536))).toNat ≤ 4096 + 256 + pos / 65536 := by
      change (BitVec.ofNat 64 _ &&& BitVec.ofNat 64 (2^64 - 8)).toNat ≤ _
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_m]
      exact Nat.and_le_left
    subst hpb; omega
  have hbt : BitBuf t outBase (bs0 ++ bandBTailsBits heap ⟨pos, hpos⟩) := by
    rw [← htails_eq]
    have hreg_t (q : Reg) (h1 : q ≠ .x21) (h2 : q ≠ .x6) (h3 : q ≠ .x7) (h4 : q ≠ .x8) :
        t.getReg q = v.getReg q :=
      (kt q).trans ((kt5 q h4).trans ((kt4 q).trans ((kt3 q h3).trans ((kt2 q h2).trans (kt1 q h1)))))
    exact ⟨hbv.aligned, hbv.fit, (hreg_t .x20 (by decide) (by decide) (by decide) (by decide)).trans hbv.x20,
      (hreg_t .x1 (by decide) (by decide) (by decide) (by decide)).trans hbv.x1,
      (hreg_t .x4 (by decide) (by decide) (by decide) (by decide)).trans hbv.x4,
      fun k hk => (hmem_t_v _ (hdisj_mark (outBase + 8 * k) (by omega) (by have := hbv.fit; unfold MEMORY_BYTES at this; omega))).trans (hbv.mem k hk)⟩
  refine ⟨t, hrun_full, hbt, hpc_t, ?_, (kt .x8).trans ht5_8, ?_, ?_, ?_, ?_, ?_⟩
  · have h21_t : t.getReg .x21 = t1.getReg .x21 :=
      (kt .x21).trans ((kt5 .x21 (by decide)).trans ((kt4 .x21).trans ((kt3 .x21 (by decide)).trans (kt2 .x21 (by decide)))))
    simp only [reduceCtorEq, ite_false] at gt1
    rw [h21_t, gt1, h21v, show (488 : BitVec 12) = BitVec.ofNat 12 488 from rfl,
        signExtend12_ofNat_lt 488 (by decide), ← BitVec.ofNat_add]
    congr 1
  · intro j hj k hk
    exact (hmem_t_v _ (hdisj_mark (recBase + 296 + 24 * j + 8 * k) (by omega) (by unfold MEMORY_BYTES at hfit; omega))).trans (hv_body j (by omega) hj k hk)
  · have h23_t3 : t3.getReg .x23 = 1 :=
      (kt3 .x23 (by decide)).trans ((kt2 .x23 (by decide)).trans ((kt1 .x23 (by decide)).trans h23v))
    have : t.mem = (v.setByte (BitVec.ofNat 64 (4096 + 256 + pos / 65536)) 1).mem := by
      have hm3 : t3.mem = v.mem := by rw [mt3, mt2, mt1]
      rw [mt, mt5, mt4, hsb_addr, h23_t3]
      unfold MachineState.setByte MachineState.setMem MachineState.getMem; simp only [hm3]; rfl
    change (t.getByte _) = _
    unfold MachineState.getByte MachineState.getMem; rw [this]
    change (v.setByte (BitVec.ofNat 64 (4096 + 256 + pos / 65536)) 1).getByte
      (BitVec.ofNat 64 (4096 + 256 + pos / 65536)) = 1
    simpa using CommitGolfCandidate.set_byte_read v
      (BitVec.ofNat 64 (4096 + 256 + pos / 65536)) (BitVec.ofNat 64 (4096 + 256 + pos / 65536)) 1
  · intro j hj hne
    have h23_t3 : t3.getReg .x23 = 1 :=
      (kt3 .x23 (by decide)).trans ((kt2 .x23 (by decide)).trans ((kt1 .x23 (by decide)).trans h23v))
    have htm : t.mem = (v.setByte (BitVec.ofNat 64 (4096 + 256 + pos / 65536)) 1).mem := by
      have hm3 : t3.mem = v.mem := by rw [mt3, mt2, mt1]
      rw [mt, mt5, mt4, hsb_addr, h23_t3]
      unfold MachineState.setByte MachineState.setMem MachineState.getMem; simp only [hm3]; rfl
    have hneq : BitVec.ofNat 64 (4096 + 256 + j) ≠ BitVec.ofNat 64 (4096 + 256 + pos / 65536) := by
      intro eq; have hv := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have hsb : (t.getByte (BitVec.ofNat 64 (4096 + 256 + j))) =
        (v.setByte (BitVec.ofNat 64 (4096 + 256 + pos / 65536)) 1).getByte (BitVec.ofNat 64 (4096 + 256 + j)) := by
      unfold MachineState.getByte MachineState.getMem; rw [htm]
    rw [hsb, CommitGolfCandidate.set_byte_read, if_neg hneq]
    unfold MachineState.getByte
    have halt : (alignToDword (BitVec.ofNat 64 (4096 + 256 + j))).toNat < proofBase := by
      have hm : (alignToDword (BitVec.ofNat 64 (4096 + 256 + j))).toNat ≤ 4096 + 256 + j := by
        change (BitVec.ofNat 64 _ &&& BitVec.ofNat 64 (2^64 - 8)).toNat ≤ _
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact Nat.and_le_left
      subst hpb; omega
    rw [hv_mem _ (Or.inl (by omega)) (Or.inl (by omega))]
    simp [MachineState.getMem, hs0_mem]
  · intro a _ hna hrec hao
    exact (hmem_t_v a hna).trans ((hv_mem a (by omega) hao).trans (by simp [MachineState.getMem, hs0_mem]))
  · intro q h1 h4 h6q h7 h8q h20 h21q h28 h30 h31
    exact (kt q).trans ((kt5 q h8q).trans ((kt4 q).trans ((kt3 q h7).trans ((kt2 q h6q).trans ((kt1 q h21q).trans
      ((hv_keep q h1 h4 h6q h7 h20 h28 h30 h31).trans (hs0_reg q)))))))

end CommitGolfCandidate.W64C7.OpenBandB
