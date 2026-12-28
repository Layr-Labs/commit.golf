import CommitGolfCandidate.CommitProof

/-! Complete functional, cycle, step, and proof-length proof for `submission.run .opening`.

Key unified theorem (`opening_exec_spec`):
For EVERY `(trapdoor, positions)` (honest OR arbitrary adversarial trapdoor),
`submission.run .opening (trapdoor, positions) = pure exec` where:
  - `exec.exit = .success`, `exec.oracleCalls = 0`
  - `(exec.state.getReg .x11).toNat = expectedProofLen positions.card (mLow active0) (mHigh active0) ≤ submission.sizes.proof`
  - `submission.readProof exec = specEncodeProof (sorted.map trapSalt) lowSibs capSibs`
  - If `positions.card = BATCH` (`128`), `exec.cycles ≤ 576000`.
  - If `HonestCommitted compress message salts committed.state` and
    `trapdoor = readBuffer committed.state COMMIT_TRAP_BASE submission.sizes.trapdoor`,
    then `submission.readProof exec = specOpen compress message salts positions`. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

/-! ### Address Constants (Disjoint 8-Byte Aligned Regions) -/

def OPEN_TRAP_BASE : Nat := 4294971424
def OPEN_SALT_BASE : Nat := OPEN_TRAP_BASE + 64 * LENGTH
def OPEN_IDX_BASE : Nat := 5637148704
def OPEN_PROOF_BASE : Nat := 10066333728
def OPEN_SCRATCH_IDX : Nat := 17179873280     -- 0x400001000
def OPEN_SCRATCH_LOW : Nat := 18253611008     -- 0x440000000
def OPEN_SCRATCH_5BIT : Nat := 18790481920    -- 0x460000000
def OPEN_SCRATCH_CAP : Nat := 19058917376     -- 0x470000000

/-! ### Pure Reachability With Budget Upper Bound (`OpenReachLe`) -/

def OpenReachLe (budget : Nat) (state : MachineState) (P : Execution → Prop) : Prop :=
  ∀ steps, budget ≤ steps →
    ∃ exec, execute (submission.image .opening) steps state true = pure exec ∧ P exec

theorem openReachLe_mono {b1 b2 : Nat} {state : MachineState} {P Q : Execution → Prop}
    (h : OpenReachLe b1 state P) (hb : b1 ≤ b2) (himp : ∀ e, P e → Q e) :
    OpenReachLe b2 state Q := by
  intro steps hsteps
  obtain ⟨e, he, hp⟩ := h steps (le_trans hb hsteps)
  exact ⟨e, he, himp e hp⟩

theorem openReachLe_linear {base b : Nat} (blk : List Instr)
    (hmatch : BlockMatches CommitGolf.Artifact.openingCode base blk)
    (hlin : blk.all isLinearInstr = true)
    (hbd : 0x1000 + 4 * (base + blk.length) < 2 ^ 64)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hval : ∀ (i : Nat) (hi : i < blk.length),
      memoryArgumentsValid ((blk.take i).foldl execInstrBr state) blk[i] = true)
    {P : Execution → Prop}
    (hnext : OpenReachLe b (blk.foldl execInstrBr state)
      (fun e => P (e.charge (blockCycles blk) 0))) :
    OpenReachLe (blk.length + b) state P := by
  intro steps hsteps
  obtain ⟨e, hrun, hp⟩ := hnext (steps - blk.length) (by omega)
  refine ⟨e.charge (blockCycles blk) 0, ?_, hp⟩
  have hsp : steps = blk.length + (steps - blk.length) := by omega
  rw [hsp]
  change execute ⟨decode 32 CommitGolf.Artifact.openingCode,
    decode 8 CommitGolf.Artifact.openingData⟩ (blk.length + (steps - blk.length)) state true = _
  rw [execute_linear_block CommitGolf.Artifact.openingCode _ base blk hmatch hlin hbd state hpc hval]
  change (execute (submission.image .opening) (steps - blk.length) (blk.foldl execInstrBr state) true) >>=
    (fun r => pure (r.charge (blockCycles blk) 0)) = _
  rw [hrun, pure_bind]

theorem openReachLe_single {idx b : Nat} (ins : Instr)
    (hi : idx < 474)
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨idx, hi⟩) = some (.base ins))
    (hnoE : ins ≠ .ECALL ∧ ins ≠ .EBREAK ∧ (∀ c r, ins ≠ .CSRS c r) ∧
      (∀ r w, ins ≠ .LI r w) ∧ (∀ r s, ins ≠ .MV r s) ∧ ins ≠ .NOP)
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hmem : memoryArgumentsValid state ins = true)
    {P : Execution → Prop}
    (hnext : OpenReachLe b (execInstrBr state ins)
      (fun e => P (e.charge (instructionCycles (.base ins)) 0))) :
    OpenReachLe (1 + b) state P := by
  intro steps hsteps
  obtain ⟨e, hrun, hp⟩ := hnext (steps - 1) (by omega)
  refine ⟨e.charge (instructionCycles (.base ins)) 0, ?_, hp⟩
  have hsp : steps = (steps - 1) + 1 := by omega
  rw [hsp]
  change execute ⟨decode 32 CommitGolf.Artifact.openingCode,
    decode 8 CommitGolf.Artifact.openingData⟩ ((steps - 1) + 1) state true = _
  rw [execute_single_base CommitGolf.Artifact.openingCode _ idx ins hi hdec hnoE (by omega) state hpc hmem]
  change (execute (submission.image .opening) (steps - 1) (execInstrBr state ins) true) >>=
    (fun r => pure (r.charge (instructionCycles (.base ins)) 0)) = _
  rw [hrun, pure_bind]

theorem open_fetch (state : MachineState) (idx : Nat) (ins : Instruction)
    (hi : idx < 474)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨idx, hi⟩) = some ins) :
    fetch (submission.image .opening) state = some ins :=
  opening_fetch state idx ins hi hpc (by rw [packed_get_eq_getDiv]; exact hdec)

theorem openReachLe_halt {idx : Nat} (hi : idx < 474)
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨idx, hi⟩) = some (.base .ECALL))
    (state : MachineState) (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hx5 : state.getReg .x5 = 1) (hx10 : state.getReg .x10 = 0)
    {P : Execution → Prop} (hp : P ⟨.success, state, 1, 0⟩) :
    OpenReachLe 1 state P := by
  intro steps hsteps
  have hsp : steps = (steps - 1) + 1 := by omega
  refine ⟨⟨.success, state, 1, 0⟩, ?_, hp⟩
  rw [hsp, execute_halt_ecall _ state (steps - 1) true (open_fetch state idx (.base .ECALL) hi hpc hdec) hx5]
  simp only [hx10, ↓reduceIte]

/-! ### Small Arithmetic, Byte/Word & Memory Helpers -/

theorem o_len_eq : LENGTH = 16777216 := rfl
theorem o_depth_eq : DEPTH = 24 := rfl
theorem o_cap_eq : CAP_START = 16 := rfl
theorem o_mem_eq : MEMORY_BYTES = 68719476736 := rfl
theorem o_sh1 : (1#6).toNat = 1 := rfl
theorem o_sh3 : (3#6).toNat = 3 := rfl
theorem o_sh4 : (4#6).toNat = 4 := rfl
theorem o_sh5 : (5#6).toNat = 5 := rfl
theorem o_sh8 : (8#6).toNat = 8 := rfl
theorem o_sh32 : (0x20#6).toNat = 32 := rfl
theorem o_sh37 : (0x25#6).toNat = 37 := rfl

theorem o_se12_0 : signExtend12 0#12 = 0 := by decide
theorem o_se12_1 : signExtend12 1#12 = BitVec.ofNat 64 1 := by decide
theorem o_se12_2 : signExtend12 2#12 = BitVec.ofNat 64 2 := by decide
theorem o_se12_3 : signExtend12 3#12 = BitVec.ofNat 64 3 := by decide
theorem o_se12_5 : signExtend12 5#12 = BitVec.ofNat 64 5 := by decide
theorem o_se12_8 : signExtend12 8#12 = BitVec.ofNat 64 8 := by decide
theorem o_se12_11 : signExtend12 0x00b#12 = BitVec.ofNat 64 11 := by decide
theorem o_se12_14 : signExtend12 0x00e#12 = BitVec.ofNat 64 14 := by decide
theorem o_se12_15 : signExtend12 0x00f#12 = BitVec.ofNat 64 15 := by decide
theorem o_se12_16 : signExtend12 0x010#12 = BitVec.ofNat 64 16 := by decide
theorem o_se12_17 : signExtend12 0x011#12 = BitVec.ofNat 64 17 := by decide
theorem o_se12_24 : signExtend12 0x018#12 = BitVec.ofNat 64 24 := by decide
theorem o_se12_28 : signExtend12 0x01c#12 = BitVec.ofNat 64 28 := by decide
theorem o_se12_31 : signExtend12 0x01f#12 = BitVec.ofNat 64 31 := by decide
theorem o_se12_32 : signExtend12 0x020#12 = BitVec.ofNat 64 32 := by decide
theorem o_se12_ff : signExtend12 0x0ff#12 = BitVec.ofNat 64 255 := by decide
theorem o_se12_m8 : signExtend12 0xff8#12 = BitVec.ofNat 64 (2 ^ 64 - 8) := by decide

theorem o_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add (n := 64) a b).symm

theorem o_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

theorem o_ofNat_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) :=
  (BitVec.ofNat_mul (n := 64) a b).symm

theorem o_ofNat_shl (a k : Nat) :
    (BitVec.ofNat 64 a) <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  exact Nat.mod_mul_mod a (2 ^ k) (2 ^ 64)

theorem o_ofNat_shr (a k : Nat) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a) >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem o_ofNat_and_pow2 (a k : Nat) (hk : k < 64) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (a % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem o_ofNat_or (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : a ||| b < 2 ^ 64 := Nat.or_lt_two_pow ha hb
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hlt]

theorem o_ofNat_xor1 (a : Nat) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 1 = BitVec.ofNat 64 (a ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : a ^^^ 1 < 2 ^ 64 := Nat.xor_lt_two_pow ha (by decide)
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt hlt]

theorem o_ult_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a < b) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_true_eq]; exact h

theorem o_ult_of_ge {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : b ≤ a) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_false_iff_not]; omega

theorem o_bv64_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h; have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hn; omega

theorem o_bv64_add_zero (x : Word) : x + 0 = x := BitVec.add_zero x

theorem o_mem_subset {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hall : l1.all (fun x => decide (x ∈ l2)) = true) {x : α} (hx : x ∈ l1) : x ∈ l2 := by
  rw [List.all_eq_true] at hall; exact of_decide_eq_true (hall x hx)

theorem o_truncate8_zeroExtend64 (b : Byte) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt b.isLt,
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 64))]

theorem o_truncate8_ofNat (v : Nat) : (BitVec.ofNat 64 v).truncate 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd v (by decide : 2 ^ 8 ∣ 2 ^ 64)]

theorem o_zeroExtend64_ofNat (b : Byte) : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 64))]

theorem o_accessValid_1 (a : Nat) (hlt : a + 1 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 1 = true := by
  unfold accessValid rangeValid
  have ha : a < 2 ^ 64 := by have := o_mem_eq; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_one, decide_true, Bool.and_true,
    decide_eq_true_eq]
  exact hlt

theorem o_accessValid_8 (a : Nat) (hal : a % 8 = 0) (hlt : a + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 8 = true := by
  unfold accessValid rangeValid
  have ha : a < 2 ^ 64 := by have := o_mem_eq; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, hal, decide_true, Bool.and_true,
    decide_eq_true_eq]
  exact hlt

theorem o_alignToDword_ofNat (a : Nat) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 (8 * (a / 8)) := by
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
  have hpow : 8 * (a / 8) = (a >>> 3) <<< 3 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [hpow, Nat.testBit_shiftLeft]
  by_cases h3 : k < 3
  · interval_cases k
    · simp [show Nat.testBit 7 0 = true by decide]
    · simp [show Nat.testBit 7 1 = true by decide]
    · simp [show Nat.testBit 7 2 = true by decide]
  · have h7k : Nat.testBit 7 k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [h7k, Bool.not_false, Bool.and_true, show 3 ≤ k by omega, decide_true, Bool.true_and,
      Nat.testBit_shiftRight]
    congr 1; omega

theorem o_list_sum_const {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ rest _ => simp [Nat.succ_mul, Nat.add_comm]

theorem o_getReg_jal_x0 (s : MachineState) (off : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 off)).getReg r = s.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_if]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem o_setMem_getMem_congr {s1 s2 : MachineState} (h : ∀ a, s1.getMem a = s2.getMem a)
    (addr val a : Word) : (s1.setMem addr val).getMem a = (s2.setMem addr val).getMem a := by
  by_cases ha : a = addr
  · subst ha; simp [MachineState.getMem_setMem_eq]
  · simp [MachineState.getMem_setMem_ne ha, h a]

theorem o_setByte_getMem_congr {s1 s2 : MachineState} (h : ∀ a, s1.getMem a = s2.getMem a)
    (addr : Word) (v : Byte) (a : Word) :
    (s1.setByte addr v).getMem a = (s2.setByte addr v).getMem a := by
  simp only [MachineState.setByte, MachineState.getMem] at h ⊢
  rw [h (alignToDword addr)]
  exact o_setMem_getMem_congr h _ _ a

theorem o_xor_one (u : Nat) :
    u ^^^ 1 = if u % 2 = 0 then u + 1 else u - 1 := by
  by_cases he : u % 2 = 0
  · simp only [he, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_xor]
    cases k with
    | zero =>
      simp [Nat.testBit_zero, show (u + 1) % 2 = 1 by omega, he]
    | succ k' =>
      have h1 : Nat.testBit 1 (k' + 1) = false := Nat.testBit_lt_two_pow (by
        have : 2 ≤ 2 ^ (k' + 1) := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k' + 1 by omega); simpa using this
        omega)
      rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, show (u + 1) / 2 = u / 2 by omega]
  · simp only [he, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_xor]
    cases k with
    | zero =>
      simp [Nat.testBit_zero, show u % 2 = 1 by omega, show (u - 1) % 2 = 0 by omega]
    | succ k' =>
      have h1 : Nat.testBit 1 (k' + 1) = false := Nat.testBit_lt_two_pow (by
        have : 2 ≤ 2 ^ (k' + 1) := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k' + 1 by omega); simpa using this
        omega)
      rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, show (u - 1) / 2 = u / 2 by omega]

theorem o_setByte_getMem_of_region_disj (state : MachineState) (a b rLo rHi : Nat)
    (v : Byte) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hrlo : rLo % 8 = 0)
    (hbin : rLo ≤ b ∧ b < rHi) (hdisj : a < rLo ∨ rHi ≤ a) :
    (state.setByte (BitVec.ofNat 64 b) v).getMem (BitVec.ofNat 64 a) =
      state.getMem (BitVec.ofNat 64 a) := by
  unfold MachineState.setByte
  rw [MachineState.getMem_setMem_ne]
  rw [o_alignToDword_ofNat]
  exact o_bv64_ne ha (by omega) (by omega)

theorem o_setByte_getByte_of_ne (state : MachineState) (a b : Nat) (v : Byte)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    (state.setByte (BitVec.ofNat 64 b) v).getByte (BitVec.ofNat 64 a) =
      state.getByte (BitVec.ofNat 64 a) := by
  simp only [set_byte_read, o_bv64_ne ha hb hne, ↓reduceIte]

theorem o_setByte_getByte_eq (state : MachineState) (a : Nat) (v : Byte) :
    (state.setByte (BitVec.ofNat 64 a) v).getByte (BitVec.ofNat 64 a) = v := by
  simp only [set_byte_read, ↓reduceIte]

theorem o_getByte_of_getMem_eq (s1 s2 : MachineState) (a : Nat)
    (h : s1.getMem (BitVec.ofNat 64 (8 * (a / 8))) = s2.getMem (BitVec.ofNat 64 (8 * (a / 8)))) :
    s1.getByte (BitVec.ofNat 64 a) = s2.getByte (BitVec.ofNat 64 a) := by
  simp only [MachineState.getByte, o_alignToDword_ofNat, h]

theorem o_readBuffer_32_byte (state : MachineState) (ptr b : Nat) (hb : b < 32) :
    state.getByte (BitVec.ofNat 64 (ptr + b)) = (readBuffer state ptr 32).extractLsb' (8 * b) 8 :=
  (read_buffer_byte state ptr 32 b hb).symm

theorem o_readBuffer_15_byte (state : MachineState) (ptr b : Nat) (hb : b < 15) :
    state.getByte (BitVec.ofNat 64 (ptr + b)) = (readBuffer state ptr 15).extractLsb' (8 * b) 8 :=
  (read_buffer_byte state ptr 15 b hb).symm

theorem o_byte_and31 (b : Byte) :
    (b.zeroExtend 64 &&& BitVec.ofNat 64 31).truncate 8 = BitVec.ofNat 8 (b.toNat % 32) := by
  rw [o_zeroExtend64_ofNat]
  change (BitVec.ofNat 64 b.toNat &&& BitVec.ofNat 64 (2 ^ 5 - 1)).truncate 8 = _
  rw [o_ofNat_and_pow2 _ 5 (by decide), o_truncate8_ofNat]; rfl

theorem o_readBuffer_salt117_byte (state : MachineState) (ptr b : Nat) (hb : b < 14) :
    state.getByte (BitVec.ofNat 64 (ptr + b)) =
      ((readBuffer state ptr 15).truncate 117).extractLsb' (8 * b) 8 := by
  rw [← read_buffer_byte state ptr 15 b (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.truncate, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ 117 = (256 * 2 ^ (117 - 8 - 8 * b)) * 2 ^ (8 * b) := by
    have : 256 = 2 ^ 8 := rfl
    rw [this, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have h256 : (2 ^ 8 : Nat) = 256 := rfl
  rw [h256, hpow, Nat.mod_mul_left_div_self, Nat.mod_mul_right_mod]

theorem o_readBuffer_salt117_hi5 (state : MachineState) (ptr : Nat) :
    (state.getByte (BitVec.ofNat 64 (ptr + 14))).toNat % 32 =
      (((readBuffer state ptr 15).truncate 117).toNat / 2 ^ 112) % 32 := by
  rw [← read_buffer_byte state ptr 15 14 (by decide)]
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.truncate, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have h1 : 2 ^ 117 = 32 * 2 ^ 112 := rfl
  have h2 : (2 ^ 8 : Nat) = 32 * 8 := rfl
  have h3 : (8 * 14 : Nat) = 112 := rfl
  rw [h3, h1, Nat.mod_mul_left_div_self, Nat.mod_mod, h2, Nat.mod_mul_right_mod]

theorem o_extractLsb_eq_natToBytesLE {w : Nat} (x : BitVec w) (b : Nat) :
    x.extractLsb' (8 * b) 8 = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * b)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

theorem o_word3_bits_224 (d : Digest) :
    ((d.extractLsb' 192 64) >>> 32 &&& BitVec.ofNat 64 31) = BitVec.ofNat 64 ((d.toNat / 2 ^ 224) % 32) := by
  have hw : (d.extractLsb' 192 64).toNat = (d.toNat / 2 ^ 192) % 2 ^ 64 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hlt : d.toNat / 2 ^ 192 < 2 ^ 64 := by
    have hd := d.isLt
    exact Nat.div_lt_of_lt_mul (by simpa [← Nat.pow_add] using hd)
  have h1 : d.extractLsb' 192 64 = BitVec.ofNat 64 (d.toNat / 2 ^ 192) := by
    apply BitVec.eq_of_toNat_eq; rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [h1, o_ofNat_shr _ 32 hlt]
  change BitVec.ofNat 64 (d.toNat / 2 ^ 192 / 2 ^ 32) &&& BitVec.ofNat 64 (2 ^ 5 - 1) = _
  rw [o_ofNat_and_pow2 _ 5 (by decide)]
  congr 1
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; rfl

theorem o_word3_bits_229 (d : Digest) :
    ((d.extractLsb' 192 64) >>> 37 &&& BitVec.ofNat 64 31) = BitVec.ofNat 64 ((d.toNat / 2 ^ 229) % 32) := by
  have hw : (d.extractLsb' 192 64).toNat = (d.toNat / 2 ^ 192) % 2 ^ 64 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hlt : d.toNat / 2 ^ 192 < 2 ^ 64 := by
    have hd := d.isLt
    exact Nat.div_lt_of_lt_mul (by simpa [← Nat.pow_add] using hd)
  have h1 : d.extractLsb' 192 64 = BitVec.ofNat 64 (d.toNat / 2 ^ 192) := by
    apply BitVec.eq_of_toNat_eq; rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [h1, o_ofNat_shr _ 37 hlt]
  change BitVec.ofNat 64 (d.toNat / 2 ^ 192 / 2 ^ 37) &&& BitVec.ofNat 64 (2 ^ 5 - 1) = _
  rw [o_ofNat_and_pow2 _ 5 (by decide)]
  congr 1
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; rfl

/-! D1: 3-bit remainder (bits 224..226) and 7-bit digit field (bits 227..233) of word 3. -/
theorem o_word3_bits_224_w3 (d : Digest) :
    ((d.extractLsb' 192 64) >>> 32 &&& BitVec.ofNat 64 7) = BitVec.ofNat 64 ((d.toNat / 2 ^ 224) % 8) := by
  have hw : (d.extractLsb' 192 64).toNat = (d.toNat / 2 ^ 192) % 2 ^ 64 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hlt : d.toNat / 2 ^ 192 < 2 ^ 64 := by
    have hd := d.isLt
    exact Nat.div_lt_of_lt_mul (by simpa [← Nat.pow_add] using hd)
  have h1 : d.extractLsb' 192 64 = BitVec.ofNat 64 (d.toNat / 2 ^ 192) := by
    apply BitVec.eq_of_toNat_eq; rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [h1, o_ofNat_shr _ 32 hlt]
  change BitVec.ofNat 64 (d.toNat / 2 ^ 192 / 2 ^ 32) &&& BitVec.ofNat 64 (2 ^ 3 - 1) = _
  rw [o_ofNat_and_pow2 _ 3 (by decide)]
  congr 1
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; rfl

theorem o_word3_bits_227_w7 (d : Digest) :
    ((d.extractLsb' 192 64) >>> 35 &&& BitVec.ofNat 64 127) = BitVec.ofNat 64 ((d.toNat / 2 ^ 227) % 128) := by
  have hw : (d.extractLsb' 192 64).toNat = (d.toNat / 2 ^ 192) % 2 ^ 64 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hlt : d.toNat / 2 ^ 192 < 2 ^ 64 := by
    have hd := d.isLt
    exact Nat.div_lt_of_lt_mul (by simpa [← Nat.pow_add] using hd)
  have h1 : d.extractLsb' 192 64 = BitVec.ofNat 64 (d.toNat / 2 ^ 192) := by
    apply BitVec.eq_of_toNat_eq; rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [h1, o_ofNat_shr _ 35 hlt]
  change BitVec.ofNat 64 (d.toNat / 2 ^ 192 / 2 ^ 35) &&& BitVec.ofNat 64 (2 ^ 7 - 1) = _
  rw [o_ofNat_and_pow2 _ 7 (by decide)]
  congr 1
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; rfl

theorem o_sh35 : (0x23#6).toNat = 35 := rfl
theorem o_se12_7 : signExtend12 7#12 = BitVec.ofNat 64 7 := by decide
theorem o_se12_127 : signExtend12 0x07f#12 = BitVec.ofNat 64 127 := by decide

theorem o_setByte_getReg (s : MachineState) (a : Word) (b : Byte) (r : Reg) :
    (s.setByte a b).getReg r = s.getReg r := by
  unfold MachineState.setByte; exact setMem_getReg _ _ _ _

theorem o_setByte_pc (s : MachineState) (a : Word) (b : Byte) :
    (s.setByte a b).pc = s.pc := rfl

theorem o_setPC_getByte (s : MachineState) (pc a : Word) :
    (s.setPC pc).getByte a = s.getByte a := rfl

theorem o_setReg_getByte (s : MachineState) (r : Reg) (v a : Word) :
    (s.setReg r v).getByte a = s.getByte a := by
  simp only [MachineState.getByte, setReg_getMem]


theorem o_sh2 : (2#6).toNat = 2 := rfl
theorem o_sh11 : (0x0b#6).toNat = 11 := rfl
theorem o_sh56 : (0x38#6).toNat = 56 := rfl
theorem o_se12_4 : signExtend12 4#12 = BitVec.ofNat 64 4 := by decide
theorem o_se12_9 : signExtend12 9#12 = BitVec.ofNat 64 9 := by decide
theorem o_se12_10 : signExtend12 0x00a#12 = BitVec.ofNat 64 10 := by decide
theorem o_se12_12 : signExtend12 0x00c#12 = BitVec.ofNat 64 12 := by decide
theorem o_se12_21 : signExtend12 0x015#12 = BitVec.ofNat 64 21 := by decide
theorem o_se12_47 : signExtend12 0x02f#12 = BitVec.ofNat 64 47 := by decide
theorem o_se12_67 : signExtend12 0x043#12 = BitVec.ofNat 64 67 := by decide
theorem o_se12_288 : signExtend12 0x120#12 = BitVec.ofNat 64 288 := by decide
theorem o_se12_320 : signExtend12 0x140#12 = BitVec.ofNat 64 320 := by decide
theorem o_se12_480 : signExtend12 0x1e0#12 = BitVec.ofNat 64 480 := by decide

theorem o_se12_neg (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ 2048) :
    signExtend12 (BitVec.ofNat 12 (4096 - k)) = BitVec.ofNat 64 (2 ^ 64 - k) := by
  apply BitVec.eq_of_toInt_eq
  unfold signExtend12
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 4096 - k < 2 ^ 12),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64)]
  split_ifs <;> omega

theorem o_se13_neg (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ 4096) :
    signExtend13 (BitVec.ofNat 13 (8192 - k)) = BitVec.ofNat 64 (2 ^ 64 - k) := by
  apply BitVec.eq_of_toInt_eq
  unfold signExtend13
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8192 - k < 2 ^ 13),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64)]
  split_ifs <;> omega

theorem o_se21_neg (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ 1048576) :
    signExtend21 (BitVec.ofNat 21 (2097152 - k)) = BitVec.ofNat 64 (2 ^ 64 - k) := by
  apply BitVec.eq_of_toInt_eq
  unfold signExtend21
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2097152 - k < 2 ^ 21),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64)]
  split_ifs <;> omega

theorem o_se12_m1 : signExtend12 0xfff#12 = BitVec.ofNat 64 (2 ^ 64 - 1) :=
  o_se12_neg 1 (by decide) (by decide)
theorem o_se12_m32 : signExtend12 0xfe0#12 = BitVec.ofNat 64 (2 ^ 64 - 32) :=
  o_se12_neg 32 (by decide) (by decide)

theorem o_add_neg (a c : Nat) (hc : c ≤ 2 ^ 64) :
    BitVec.ofNat 64 (a + c) + BitVec.ofNat 64 (2 ^ 64 - c) = BitVec.ofNat 64 a := by
  rw [o_ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show a + c + (2 ^ 64 - c) = a + 2 ^ 64 by omega, Nat.add_mod_right]

theorem o_ofNat_mod (n : Nat) : BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

theorem o_mulhu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    rv64_mulhu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b / 2 ^ 64) := by
  have hab : a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  apply BitVec.eq_of_toNat_eq
  simp only [rv64_mulhu, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (show a < 2 ^ 128 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 128 by omega)]
  generalize a * b = p at *
  omega

theorem o_d1_carry (p g : Nat) (hg : g < 2 ^ 64) :
    BitVec.ofNat 64 (p / 2 ^ 64) +
      (if BitVec.ult (BitVec.ofNat 64 p + BitVec.ofNat 64 g) (BitVec.ofNat 64 p) then 1 else 0) =
      BitVec.ofNat 64 ((g + p) / 2 ^ 64) := by
  have hult : BitVec.ult (BitVec.ofNat 64 p + BitVec.ofNat 64 g) (BitVec.ofNat 64 p) =
      decide ((p + g) % 2 ^ 64 < p % 2 ^ 64) := by
    rw [o_ofNat_add]; simp only [BitVec.ult, BitVec.toNat_ofNat]
  rw [hult]
  by_cases c : (p + g) % 2 ^ 64 < p % 2 ^ 64
  · rw [if_pos (by simpa using c), show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, o_ofNat_add]
    congr 1; omega
  · rw [if_neg (by simpa using c), show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, o_ofNat_add]
    congr 1; omega

theorem o_low_byte (v : Nat) :
    (BitVec.ofNat 64 (v % 2 ^ 64) &&& BitVec.ofNat 64 255).truncate 8 = BitVec.ofNat 8 v := by
  change (BitVec.ofNat 64 (v % 2 ^ 64) &&& BitVec.ofNat 64 (2 ^ 8 - 1)).truncate 8 = _
  rw [o_ofNat_and_pow2 _ 8 (by decide), o_truncate8_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem o_limb_shift8 (v : Nat) :
    (BitVec.ofNat 64 (v % 2 ^ 64) >>> 8) ||| (BitVec.ofNat 64 (v / 2 ^ 64) <<< 56) =
      BitVec.ofNat 64 (v / 2 ^ 8 % 2 ^ 64) := by
  rw [o_ofNat_shr _ 8 (Nat.mod_lt _ (by norm_num)), o_ofNat_shl]
  have h1 : BitVec.ofNat 64 (v / 2 ^ 64 * 2 ^ 56) = BitVec.ofNat 64 ((v / 2 ^ 64 % 2 ^ 8) <<< 56) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [h1, o_ofNat_or _ _ (by omega) (by rw [Nat.shiftLeft_eq]; omega)]
  congr 1
  have h2 := Nat.shiftLeft_add_eq_or_of_lt (show v % 2 ^ 64 / 2 ^ 8 < 2 ^ 56 by omega) (v / 2 ^ 64 % 2 ^ 8)
  rw [Nat.or_comm, ← h2, Nat.shiftLeft_eq]
  omega

theorem o_sub_rem (n M : Nat) (hM : 0 < M) (hM64 : M < 2 ^ 64) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 M) = BitVec.ofNat 64 (M * (n / M)) := by
  have hM0 : (BitVec.ofNat 64 M == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM64] at this
    omega
  simp only [rv64_remu, hM0, Bool.false_eq_true, ↓reduceIte]
  have hr : BitVec.ofNat 64 n % BitVec.ofNat 64 M = BitVec.ofNat 64 (n % M) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hM64]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt n hM) (Nat.le_of_lt hM64))).symm
  rw [hr, o_ofNat_sub (Nat.mod_le n M) hn]
  congr 1
  have := Nat.div_add_mod n M
  omega


/-! ### Code Blocks of `opening` (`0..473`) Matched Against `CommitGolf.Artifact.openingCode` -/

def openPrologueBlock : List Instr :=
  [.ADDI .x9 .x12 0#12, .ADDI .x24 .x13 0#12, .ADDI .x25 .x15 0#12,
   .ADDI .x26 .x15 0#12, .ADDI .x27 .x16 0#12]

def openEmptyHaltBlock : List Instr :=
  [.ADDI .x11 .x0 0#12, .ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12]

def openPhase1InitBlock : List Instr :=
  [.ADDI .x6 .x0 0x100#12, .SLLI .x6 .x6 0x0b#6, .SLLI .x6 .x6 0x0b#6, .ADD .x18 .x9 .x6,
   .ADDI .x19 .x0 2#12, .SLLI .x19 .x19 0x0b#6, .SLLI .x19 .x19 0x0b#6,
   .ADDI .x19 .x19 2#12, .SLLI .x19 .x19 0x0b#6,
   .ADDI .x23 .x0 2#12, .SLLI .x23 .x23 0x0b#6, .ADDI .x23 .x23 0x180#12,
   .SLLI .x23 .x23 0x0b#6, .SLLI .x23 .x23 0x0b#6,
   .ADDI .x20 .x0 0#12]

def openPhase1PreBlock : List Instr :=
  [.SLLI .x6 .x20 3#6, .ADD .x7 .x24 .x6, .LD .x10 .x7 0#12,
   .ADD .x7 .x19 .x6, .SD .x7 .x10 0#12,
   .SLLI .x10 .x10 4#6, .ADD .x10 .x18 .x10,
   .ADDI .x11 .x0 0#12, .ADDI .x12 .x0 0x00e#12]

def openPhase1Salt5Block : List Instr :=
  [.LBU .x6 .x10 0#12, .ANDI .x6 .x6 0x01f#12, .ADD .x7 .x23 .x20, .SB .x7 .x6 0#12]

def openCopyByteBody : List Instr :=
  [.LBU .x6 .x10 0#12, .SB .x25 .x6 0#12,
   .ADDI .x10 .x10 1#12, .ADDI .x25 .x25 1#12, .ADDI .x11 .x11 1#12]

def openPhase2InitBlock : List Instr :=
  [.ADDI .x20 .x0 0#12,
   .ADDI .x21 .x0 4#12, .SLLI .x21 .x21 0x0b#6, .SLLI .x21 .x21 0x0b#6,
   .ADDI .x22 .x27 0#12,
   .ADDI .x28 .x0 2#12, .SLLI .x28 .x28 0x0b#6, .ADDI .x28 .x28 0x100#12,
   .SLLI .x28 .x28 0x0b#6, .SLLI .x28 .x28 0x0b#6, .ADDI .x29 .x0 0#12,
   .ADDI .x30 .x0 2#12, .SLLI .x30 .x30 0x0b#6, .ADDI .x30 .x30 0x1c0#12,
   .SLLI .x30 .x30 0x0b#6, .SLLI .x30 .x30 0x0b#6, .ADDI .x31 .x0 0#12]

def openPhase2LevelStartBlock : List Instr :=
  [.ADDI .x10 .x0 0#12, .ADDI .x11 .x0 0#12]

def openPhase2LoadBlock : List Instr :=
  [.SLLI .x6 .x10 3#6, .ADD .x6 .x19 .x6, .LD .x12 .x6 0#12, .ANDI .x7 .x12 1#12]

def openPhase2PairCheckBlock : List Instr :=
  [.LD .x14 .x6 8#12, .ADDI .x15 .x12 1#12]

def openPhase2SibAddrBlock : List Instr :=
  [.XORI .x13 .x12 1#12, .ADD .x13 .x21 .x13, .SLLI .x13 .x13 5#6,
   .ADD .x13 .x9 .x13, .ADDI .x14 .x0 0x011#12]

def openCopy32Block10 (dst cnt : Reg) : List Instr :=
  [.LD .x6 .x13 0#12, .SD dst .x6 0#12,
   .LD .x6 .x13 8#12, .SD dst .x6 8#12,
   .LD .x6 .x13 0x010#12, .SD dst .x6 0x010#12,
   .LD .x6 .x13 0x018#12, .SD dst .x6 0x018#12,
   .ADDI dst dst 0x020#12, .ADDI cnt cnt 1#12]

def openCopy32Block (dst cnt : Reg) : List Instr :=
  openCopy32Block10 dst cnt ++ [.ADDI .x10 .x10 1#12]

def openPhase2PushParentBlock : List Instr :=
  [.SRLI .x12 .x12 1#6, .SLLI .x6 .x11 3#6, .ADD .x6 .x19 .x6,
   .SD .x6 .x12 0#12, .ADDI .x11 .x11 1#12]

def openPhase2LevelEndBlock : List Instr :=
  [.ADDI .x22 .x11 0#12, .SRLI .x21 .x21 1#6, .ADDI .x20 .x20 1#12]

def openCap4GrpBlock : List Instr :=
  [.SLLI .x6 .x10 3#6, .ADD .x6 .x19 .x6, .LD .x12 .x6 0#12,
   .SRLI .x12 .x12 2#6, .SLLI .x15 .x12 2#6, .ADDI .x16 .x0 0#12]

def openCap4ChkBlock : List Instr :=
  [.SLLI .x6 .x10 3#6, .ADD .x6 .x19 .x6, .LD .x7 .x6 0#12]

def openCap4SibAddrBlock : List Instr :=
  [.ADD .x13 .x21 .x14, .SLLI .x13 .x13 5#6, .ADD .x13 .x9 .x13]

def openCap4CNextBlock : List Instr :=
  [.ADDI .x16 .x16 1#12, .ADDI .x6 .x0 4#12]

def openCap4PushBlock : List Instr :=
  [.SLLI .x6 .x11 3#6, .ADD .x6 .x19 .x6, .SD .x6 .x12 0#12, .ADDI .x11 .x11 1#12]

def openCap4EndLvlBlock : List Instr :=
  [.ADDI .x22 .x11 0#12, .SRLI .x21 .x21 2#6, .ADDI .x20 .x20 1#12]

def openPhase3InitBlock : List Instr :=
  [.ADDI .x28 .x0 2#12, .SLLI .x28 .x28 0x0b#6, .ADDI .x28 .x28 0x100#12,
   .SLLI .x28 .x28 0x0b#6, .SLLI .x28 .x28 0x0b#6,
   .ADD .x24 .x23 .x27, .ADDI .x20 .x0 0#12]

def openPhase3PreCopyBlock : List Instr :=
  [.SLLI .x6 .x20 5#6, .ADD .x10 .x28 .x6, .ADDI .x11 .x0 0#12, .ADDI .x12 .x0 0x01c#12]

def openPhase3PostCopyBlock : List Instr :=
  [.SLLI .x6 .x20 5#6, .ADD .x10 .x28 .x6, .LD .x6 .x10 0x018#12,
   .SRLI .x6 .x6 0x20#6, .ANDI .x6 .x6 0x007#12, .SB .x24 .x6 0#12,
   .ADDI .x24 .x24 1#12, .ADDI .x20 .x20 1#12]

def openO21InitBlock : List Instr :=
  [.ADDI .x22 .x0 0x015#12, .ADDI .x20 .x0 0#12, .ADDI .x6 .x0 9#12,
   .REMU .x7 .x8 .x6, .SUB .x21 .x8 .x7]

def openO21PreBlock : List Instr :=
  [.SLLI .x6 .x20 5#6, .ADD .x14 .x28 .x6, .ADDI .x14 .x14 0x120#12,
   .ADDI .x10 .x0 0#12, .ADDI .x12 .x0 9#12]

def openO21EmitInitBlock : List Instr :=
  [.ADDI .x12 .x0 0#12, .ADDI .x13 .x0 5#12]

def openO67InitBlock : List Instr :=
  [.ADDI .x22 .x0 0x043#12, .ADDI .x16 .x0 0x141#12, .SLLI .x16 .x16 0x0b#6, .ADDI .x16 .x16 0x728#12,
   .SLLI .x16 .x16 0x0b#6, .ADDI .x16 .x16 0x633#12, .ADDI .x20 .x8 0#12,
   .SUB .x7 .x17 .x8, .ADDI .x6 .x0 0x00f#12, .REMU .x7 .x7 .x6, .SUB .x21 .x17 .x7]

def openO47InitBlock : List Instr :=
  [.ADDI .x22 .x0 0x02f#12, .ADDI .x20 .x17 0#12, .SUB .x7 .x29 .x17,
   .ADDI .x6 .x0 0x00a#12, .REMU .x7 .x7 .x6, .SUB .x21 .x29 .x7]

def openO47PreBlock : List Instr :=
  [.SLLI .x6 .x20 5#6, .ADD .x14 .x28 .x6, .ADDI .x14 .x14 0x140#12,
   .ADDI .x10 .x0 0#12, .ADDI .x12 .x0 0x00a#12]

def openO47EmitInitBlock : List Instr :=
  [.ADDI .x12 .x0 0#12, .ADDI .x13 .x0 7#12]

def openPhase4Emit5BodyBlock : List Instr :=
  [.ANDI .x6 .x10 0x0ff#12, .SB .x25 .x6 0#12, .SRLI .x10 .x10 8#6,
   .ADDI .x25 .x25 1#12, .ADDI .x12 .x12 1#12]

def openPhase5aLoadBlock : List Instr :=
  [.LBU .x6 .x20 0#12, .SLL .x6 .x6 .x11, .OR .x10 .x10 .x6, .ADDI .x11 .x11 5#12]

def openPhase5a3LoadBlock : List Instr :=
  [.LBU .x6 .x20 0#12, .SLL .x6 .x6 .x11, .OR .x10 .x10 .x6, .ADDI .x11 .x11 3#12]

def openD1TailBodyBlock : List Instr :=
  [.SLLI .x6 .x20 5#6, .ADD .x6 .x28 .x6, .LD .x6 .x6 0x018#12, .SRLI .x6 .x6 0x23#6, .ANDI .x6 .x6 0x07f#12,
   .SB .x25 .x6 0#12, .ADDI .x25 .x25 1#12, .ADDI .x20 .x20 1#12]

def openD1StreamInitBlock : List Instr :=
  [.ADDI .x20 .x23 0#12, .ADD .x21 .x23 .x27, .ADDI .x10 .x0 0#12, .ADDI .x11 .x0 0#12, .ADDI .x12 .x0 8#12]

def openD1HornerBody : List Instr :=
  [.LD .x6 .x14 0xff8#12, .ADDI .x14 .x14 0xfe0#12, .SRLI .x6 .x6 0x23#6, .ANDI .x6 .x6 0x07f#12,
   .MUL .x10 .x10 .x22, .ADD .x10 .x10 .x6, .ADDI .x12 .x12 0xfff#12]

def openD1Emit11Body : List Instr :=
  [.ANDI .x6 .x10 0x0ff#12, .SB .x25 .x6 0#12, .SRLI .x10 .x10 8#6, .SLLI .x6 .x11 0x38#6,
   .OR .x10 .x10 .x6, .SRLI .x11 .x11 8#6, .ADDI .x25 .x25 1#12, .ADDI .x12 .x12 1#12]

def openD1ChunkPreBlock : List Instr :=
  [.SLLI .x6 .x20 5#6, .ADD .x14 .x28 .x6, .ADDI .x14 .x14 0x1e0#12, .ADDI .x10 .x0 0#12, .ADDI .x12 .x0 0x00a#12]

def openD1ChunkMidBlock : List Instr :=
  [.ADDI .x15 .x10 0#12, .ADDI .x10 .x0 0#12, .ADDI .x12 .x0 5#12]

def openD1CombineBlock : List Instr :=
  [.MUL .x6 .x16 .x15, .MULHU .x7 .x16 .x15, .ADD .x10 .x6 .x10, .SLTU .x6 .x10 .x6, .ADD .x11 .x7 .x6,
   .ADDI .x12 .x0 0#12, .ADDI .x13 .x0 0x00b#12]

def openD1ChunkEndBlock : List Instr :=
  [.SB .x24 .x10 0#12, .ADDI .x24 .x24 1#12, .ADDI .x20 .x20 0x00f#12]

def openPhase5aEmitBlock : List Instr :=
  [.ANDI .x6 .x10 0x0ff#12, .SB .x25 .x6 0#12, .SRLI .x10 .x10 8#6,
   .ADDI .x11 .x11 0xff8#12, .ADDI .x25 .x25 1#12]

def openPhase5aFlushBlock : List Instr :=
  [.ANDI .x6 .x10 0x0ff#12, .SB .x25 .x6 0#12, .ADDI .x25 .x25 1#12]

def openPhase5bInitBlock : List Instr :=
  [.ADDI .x30 .x0 2#12, .SLLI .x30 .x30 0x0b#6, .ADDI .x30 .x30 0x1c0#12,
   .SLLI .x30 .x30 0x0b#6, .SLLI .x30 .x30 0x0b#6, .ADDI .x20 .x0 0#12]

def openPhase5bPreCopyBlock : List Instr :=
  [.SLLI .x6 .x20 5#6, .ADD .x10 .x30 .x6, .ADDI .x11 .x0 0#12, .ADDI .x12 .x0 0x020#12]

def openFinalHaltBlock : List Instr :=
  [.SUB .x11 .x25 .x26, .ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12]

theorem open_block_matches (base : Nat) (blk : List Instr)
    (h : base + blk.length ≤ 474)
    (hall : ∀ i : Fin blk.length,
      decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨base + i.val, by omega⟩) =
        some (.base blk[i.val])) :
    BlockMatches CommitGolf.Artifact.openingCode base blk := ⟨h, hall⟩

section OpenDecode
set_option exponentiation.threshold 2048
set_option maxRecDepth 8000

theorem obm_prologue : BlockMatches CommitGolf.Artifact.openingCode 0 openPrologueBlock :=
  open_block_matches 0 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_5_bne : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨5, by decide⟩) = some (.base (.BNE .x27 .x0 0x0014#13)) := rfl
theorem obm_empty_halt : BlockMatches CommitGolf.Artifact.openingCode 6 openEmptyHaltBlock :=
  open_block_matches 6 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_9_ecall : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨9, by decide⟩) = some (.base .ECALL) := rfl
theorem obm_p1_init : BlockMatches CommitGolf.Artifact.openingCode 10 openPhase1InitBlock :=
  open_block_matches 10 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem obm_p1_pre : BlockMatches CommitGolf.Artifact.openingCode 25 openPhase1PreBlock :=
  open_block_matches 25 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem obm_p1_copy : BlockMatches CommitGolf.Artifact.openingCode 34 openCopyByteBody :=
  open_block_matches 34 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_34_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨39, by decide⟩) = some (.base (.BLTU .x11 .x12 0x1fec#13)) := rfl
theorem obm_p1_salt5 : BlockMatches CommitGolf.Artifact.openingCode 40 openPhase1Salt5Block :=
  open_block_matches 40 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_35_inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨44, by decide⟩) = some (.base (.ADDI .x20 .x20 1#12)) := rfl
theorem odm_36_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨45, by decide⟩) = some (.base (.BLTU .x20 .x27 0x1fb0#13)) := rfl
theorem obm_p2_init : BlockMatches CommitGolf.Artifact.openingCode 46 openPhase2InitBlock :=
  open_block_matches 46 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_54_x6 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨63, by decide⟩) = some (.base (.ADDI .x6 .x0 0x010#12)) := rfl
theorem odm_55_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨64, by decide⟩) = some (.base (.BGEU .x20 .x6 0x0298#13)) := rfl
theorem obm_p2_lvl_start : BlockMatches CommitGolf.Artifact.openingCode 65 openPhase2LevelStartBlock :=
  open_block_matches 65 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_58_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨67, by decide⟩) = some (.base (.BGEU .x10 .x22 0x00c0#13)) := rfl
theorem obm_p2_load : BlockMatches CommitGolf.Artifact.openingCode 68 openPhase2LoadBlock :=
  open_block_matches 68 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_63_bne : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨72, by decide⟩) = some (.base (.BNE .x7 .x0 0x0020#13)) := rfl
theorem odm_64_inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨73, by decide⟩) = some (.base (.ADDI .x13 .x10 1#12)) := rfl
theorem odm_65_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨74, by decide⟩) = some (.base (.BGEU .x13 .x22 0x0018#13)) := rfl
theorem obm_p2_pairchk : BlockMatches CommitGolf.Artifact.openingCode 75 openPhase2PairCheckBlock :=
  open_block_matches 75 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_68_bne : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨77, by decide⟩) = some (.base (.BNE .x14 .x15 0x000c#13)) := rfl
theorem odm_69_inc2 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨78, by decide⟩) = some (.base (.ADDI .x10 .x10 2#12)) := rfl
theorem odm_70_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨79, by decide⟩) = some (.base (.JAL .x0 0x000078#21)) := rfl
theorem obm_p2_sibaddr : BlockMatches CommitGolf.Artifact.openingCode 80 openPhase2SibAddrBlock :=
  open_block_matches 80 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_76_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨85, by decide⟩) = some (.base (.BGEU .x20 .x14 0x0034#13)) := rfl
theorem obm_p2_copy_low : BlockMatches CommitGolf.Artifact.openingCode 86 (openCopy32Block .x28 .x29) :=
  open_block_matches 86 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_88_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨97, by decide⟩) = some (.base (.JAL .x0 0x000030#21)) := rfl
theorem obm_p2_copy_cap : BlockMatches CommitGolf.Artifact.openingCode 98 (openCopy32Block .x30 .x31) :=
  open_block_matches 98 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem obm_p2_push : BlockMatches CommitGolf.Artifact.openingCode 109 openPhase2PushParentBlock :=
  open_block_matches 109 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_105_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨114, by decide⟩) = some (.base (.JAL .x0 0x1fff44#21)) := rfl
theorem obm_p2_lvl_end : BlockMatches CommitGolf.Artifact.openingCode 115 openPhase2LevelEndBlock :=
  open_block_matches 115 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_118_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨118, by decide⟩) = some (.base (.JAL .x0 0x0001a0#21)) := rfl

theorem obm_p3_init : BlockMatches CommitGolf.Artifact.openingCode 119 openPhase3InitBlock :=
  open_block_matches 119 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_122_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨126, by decide⟩) = some (.base (.BGEU .x20 .x29 0x0050#13)) := rfl
theorem obm_p3_pre : BlockMatches CommitGolf.Artifact.openingCode 127 openPhase3PreCopyBlock :=
  open_block_matches 127 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem obm_p3_copy : BlockMatches CommitGolf.Artifact.openingCode 131 openCopyByteBody :=
  open_block_matches 131 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_132_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨136, by decide⟩) = some (.base (.BLTU .x11 .x12 0x1fec#13)) := rfl
theorem obm_p3_post : BlockMatches CommitGolf.Artifact.openingCode 137 openPhase3PostCopyBlock :=
  open_block_matches 137 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_141_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨145, by decide⟩) = some (.base (.JAL .x0 0x1fffb4#21)) := rfl
theorem odm_146_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨146, by decide⟩) = some (.base (.JAL .x0 0x000234#21)) := rfl

theorem obm_p5b_init : BlockMatches CommitGolf.Artifact.openingCode 199 openPhase5bInitBlock :=
  open_block_matches 199 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_201_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨205, by decide⟩) = some (.base (.BGEU .x20 .x31 0x0034#13)) := rfl
theorem obm_p5b_pre : BlockMatches CommitGolf.Artifact.openingCode 206 openPhase5bPreCopyBlock :=
  open_block_matches 206 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem obm_p5b_copy : BlockMatches CommitGolf.Artifact.openingCode 210 openCopyByteBody :=
  open_block_matches 210 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_211_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨215, by decide⟩) = some (.base (.BLTU .x11 .x12 0x1fec#13)) := rfl
theorem odm_212_inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨216, by decide⟩) = some (.base (.ADDI .x20 .x20 1#12)) := rfl
theorem odm_213_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨217, by decide⟩) = some (.base (.JAL .x0 0x1fffd0#21)) := rfl
theorem obm_final_halt : BlockMatches CommitGolf.Artifact.openingCode 218 openFinalHaltBlock :=
  open_block_matches 218 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem odm_217_ecall : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨221, by decide⟩) = some (.base .ECALL) := rfl

-- open_h_hook (222..229)
theorem od_222 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨222, by decide⟩) = some (.base (.ADDI .x6 .x0 0x1#12)) := rfl
theorem od_223 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨223, by decide⟩) = some (.base (.BNE .x20 .x6 0xc#13)) := rfl
theorem od_224 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨224, by decide⟩) = some (.base (.ADDI .x8 .x29 0x0#12)) := rfl
theorem od_225 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨225, by decide⟩) = some (.base (.JAL .x0 0x1ffd78#21)) := rfl
theorem od_226 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨226, by decide⟩) = some (.base (.ADDI .x6 .x0 0xc#12)) := rfl
theorem od_227 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨227, by decide⟩) = some (.base (.BNE .x20 .x6 0x1d70#13)) := rfl
theorem od_228 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨228, by decide⟩) = some (.base (.ADDI .x17 .x29 0x0#12)) := rfl
theorem od_229 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨229, by decide⟩) = some (.base (.JAL .x0 0x1ffd68#21)) := rfl

-- open_cap4 (230..286)
theorem od_230 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨230, by decide⟩) = some (.base (.ADDI .x20 .x0 0x0#12)) := rfl
theorem od_231 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨231, by decide⟩) = some (.base (.ADDI .x6 .x0 0x4#12)) := rfl
theorem od_232 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨232, by decide⟩) = some (.base (.BGEU .x20 .x6 0x1e3c#13)) := rfl
theorem ob_cap4_lvl : BlockMatches CommitGolf.Artifact.openingCode 233 openPhase2LevelStartBlock :=
  open_block_matches 233 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_235 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨235, by decide⟩) = some (.base (.BGEU .x10 .x22 0xc0#13)) := rfl
theorem ob_cap4_grp : BlockMatches CommitGolf.Artifact.openingCode 236 openCap4GrpBlock :=
  open_block_matches 236 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_242 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨242, by decide⟩) = some (.base (.ADD .x14 .x15 .x16)) := rfl
theorem od_243 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨243, by decide⟩) = some (.base (.BGEU .x10 .x22 0x1c#13)) := rfl
theorem ob_cap4_chk : BlockMatches CommitGolf.Artifact.openingCode 244 openCap4ChkBlock :=
  open_block_matches 244 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_247 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨247, by decide⟩) = some (.base (.BNE .x7 .x14 0xc#13)) := rfl
theorem od_248 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨248, by decide⟩) = some (.base (.ADDI .x10 .x10 0x1#12)) := rfl
theorem od_249 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨249, by decide⟩) = some (.base (.JAL .x0 0x68#21)) := rfl
theorem ob_cap4_sibaddr : BlockMatches CommitGolf.Artifact.openingCode 250 openCap4SibAddrBlock :=
  open_block_matches 250 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_253 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨253, by decide⟩) = some (.base (.BNE .x20 .x0 0x30#13)) := rfl
theorem ob_cap4_copy_low : BlockMatches CommitGolf.Artifact.openingCode 254 (openCopy32Block10 .x28 .x29) :=
  open_block_matches 254 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_264 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨264, by decide⟩) = some (.base (.JAL .x0 0x2c#21)) := rfl
theorem ob_cap4_copy_cap : BlockMatches CommitGolf.Artifact.openingCode 265 (openCopy32Block10 .x30 .x31) :=
  open_block_matches 265 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ob_cap4_cnext : BlockMatches CommitGolf.Artifact.openingCode 275 openCap4CNextBlock :=
  open_block_matches 275 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_277 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨277, by decide⟩) = some (.base (.BLTU .x16 .x6 0x1f74#13)) := rfl
theorem ob_cap4_push : BlockMatches CommitGolf.Artifact.openingCode 278 openCap4PushBlock :=
  open_block_matches 278 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_282 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨282, by decide⟩) = some (.base (.JAL .x0 0x1fff44#21)) := rfl
theorem ob_cap4_endlvl : BlockMatches CommitGolf.Artifact.openingCode 283 openCap4EndLvlBlock :=
  open_block_matches 283 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_286 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨286, by decide⟩) = some (.base (.JAL .x0 0x1fff24#21)) := rfl

-- o21 (287..325)
theorem ob_o21_init : BlockMatches CommitGolf.Artifact.openingCode 287 openO21InitBlock :=
  open_block_matches 287 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_292 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨292, by decide⟩) = some (.base (.BGEU .x20 .x21 0x60#13)) := rfl
theorem ob_o21_pre : BlockMatches CommitGolf.Artifact.openingCode 293 openO21PreBlock :=
  open_block_matches 293 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ob_o21_horner : BlockMatches CommitGolf.Artifact.openingCode 298 openD1HornerBody :=
  open_block_matches 298 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_305 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨305, by decide⟩) = some (.base (.BNE .x12 .x0 0x1fe4#13)) := rfl
theorem ob_o21_einit : BlockMatches CommitGolf.Artifact.openingCode 306 openO21EmitInitBlock :=
  open_block_matches 306 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ob_o21_emit : BlockMatches CommitGolf.Artifact.openingCode 308 openPhase4Emit5BodyBlock :=
  open_block_matches 308 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_313 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨313, by decide⟩) = some (.base (.BLTU .x12 .x13 0x1fec#13)) := rfl
theorem od_314 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨314, by decide⟩) = some (.base (.ADDI .x20 .x20 9#12)) := rfl
theorem od_315 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨315, by decide⟩) = some (.base (.JAL .x0 0x1fffa4#21)) := rfl
theorem od_316 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨316, by decide⟩) = some (.base (.BGEU .x20 .x8 0x28#13)) := rfl
theorem ob_o21_tail : BlockMatches CommitGolf.Artifact.openingCode 317 openD1TailBodyBlock :=
  open_block_matches 317 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_325 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨325, by decide⟩) = some (.base (.JAL .x0 0x1fffdc#21)) := rfl

-- o67 (326..391)
theorem ob_o67_init : BlockMatches CommitGolf.Artifact.openingCode 326 openO67InitBlock :=
  open_block_matches 326 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_337 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨337, by decide⟩) = some (.base (.BGEU .x20 .x21 0xb4#13)) := rfl
theorem ob_o67_pre : BlockMatches CommitGolf.Artifact.openingCode 338 openD1ChunkPreBlock :=
  open_block_matches 338 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ob_o67_h10 : BlockMatches CommitGolf.Artifact.openingCode 343 openD1HornerBody :=
  open_block_matches 343 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_350 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨350, by decide⟩) = some (.base (.BNE .x12 .x0 0x1fe4#13)) := rfl
theorem ob_o67_mid : BlockMatches CommitGolf.Artifact.openingCode 351 openD1ChunkMidBlock :=
  open_block_matches 351 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ob_o67_h5 : BlockMatches CommitGolf.Artifact.openingCode 354 openD1HornerBody :=
  open_block_matches 354 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_361 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨361, by decide⟩) = some (.base (.BNE .x12 .x0 0x1fe4#13)) := rfl
theorem ob_o67_comb : BlockMatches CommitGolf.Artifact.openingCode 362 openD1CombineBlock :=
  open_block_matches 362 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ob_o67_emit : BlockMatches CommitGolf.Artifact.openingCode 369 openD1Emit11Body :=
  open_block_matches 369 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_377 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨377, by decide⟩) = some (.base (.BLTU .x12 .x13 0x1fe0#13)) := rfl
theorem ob_o67_end : BlockMatches CommitGolf.Artifact.openingCode 378 openD1ChunkEndBlock :=
  open_block_matches 378 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_381 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨381, by decide⟩) = some (.base (.JAL .x0 0x1fff50#21)) := rfl
theorem od_382 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨382, by decide⟩) = some (.base (.BGEU .x20 .x17 0x28#13)) := rfl
theorem ob_o67_tail : BlockMatches CommitGolf.Artifact.openingCode 383 openD1TailBodyBlock :=
  open_block_matches 383 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_391 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨391, by decide⟩) = some (.base (.JAL .x0 0x1fffdc#21)) := rfl

-- o47 (392..431)
theorem ob_o47_init : BlockMatches CommitGolf.Artifact.openingCode 392 openO47InitBlock :=
  open_block_matches 392 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_398 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨398, by decide⟩) = some (.base (.BGEU .x20 .x21 0x60#13)) := rfl
theorem ob_o47_pre : BlockMatches CommitGolf.Artifact.openingCode 399 openO47PreBlock :=
  open_block_matches 399 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ob_o47_horner : BlockMatches CommitGolf.Artifact.openingCode 404 openD1HornerBody :=
  open_block_matches 404 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_411 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨411, by decide⟩) = some (.base (.BNE .x12 .x0 0x1fe4#13)) := rfl
theorem ob_o47_einit : BlockMatches CommitGolf.Artifact.openingCode 412 openO47EmitInitBlock :=
  open_block_matches 412 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem ob_o47_emit : BlockMatches CommitGolf.Artifact.openingCode 414 openPhase4Emit5BodyBlock :=
  open_block_matches 414 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_419 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨419, by decide⟩) = some (.base (.BLTU .x12 .x13 0x1fec#13)) := rfl
theorem od_420 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨420, by decide⟩) = some (.base (.ADDI .x20 .x20 0xa#12)) := rfl
theorem od_421 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨421, by decide⟩) = some (.base (.JAL .x0 0x1fffa4#21)) := rfl
theorem od_422 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨422, by decide⟩) = some (.base (.BGEU .x20 .x29 0x28#13)) := rfl
theorem ob_o47_tail : BlockMatches CommitGolf.Artifact.openingCode 423 openD1TailBodyBlock :=
  open_block_matches 423 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od_431 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨431, by decide⟩) = some (.base (.JAL .x0 0x1fffdc#21)) := rfl

-- o_pack5 & o_pack3 (432..473)
theorem obt_init : BlockMatches CommitGolf.Artifact.openingCode 432 openD1StreamInitBlock :=
  open_block_matches 432 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od5_437_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨437, by decide⟩) = some (.base (.BGEU .x20 .x21 0x0034#13)) := rfl
theorem ob5_load : BlockMatches CommitGolf.Artifact.openingCode 438 openPhase5aLoadBlock :=
  open_block_matches 438 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od5_442_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨442, by decide⟩) = some (.base (.BLTU .x11 .x12 0x0018#13)) := rfl
theorem ob5_emit : BlockMatches CommitGolf.Artifact.openingCode 443 openPhase5aEmitBlock :=
  open_block_matches 443 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od5_448_inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨448, by decide⟩) = some (.base (.ADDI .x20 .x20 1#12)) := rfl
theorem od5_449_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨449, by decide⟩) = some (.base (.JAL .x0 0x1fffd0#21)) := rfl
theorem od5_450_beq : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨450, by decide⟩) = some (.base (.BEQ .x11 .x0 0x0010#13)) := rfl
theorem ob5_flush : BlockMatches CommitGolf.Artifact.openingCode 451 openPhase5aFlushBlock :=
  open_block_matches 451 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od5_454_li : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨454, by decide⟩) = some (.base (.ADDI .x10 .x0 0#12)) := rfl
theorem od5_455_li : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨455, by decide⟩) = some (.base (.ADDI .x11 .x0 0#12)) := rfl

theorem od3_456_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨456, by decide⟩) = some (.base (.BGEU .x20 .x24 0x0034#13)) := rfl
theorem ob3_load : BlockMatches CommitGolf.Artifact.openingCode 457 openPhase5a3LoadBlock :=
  open_block_matches 457 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od3_461_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨461, by decide⟩) = some (.base (.BLTU .x11 .x12 0x0018#13)) := rfl
theorem ob3_emit : BlockMatches CommitGolf.Artifact.openingCode 462 openPhase5aEmitBlock :=
  open_block_matches 462 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od3_467_inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨467, by decide⟩) = some (.base (.ADDI .x20 .x20 1#12)) := rfl
theorem od3_468_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨468, by decide⟩) = some (.base (.JAL .x0 0x1fffd0#21)) := rfl
theorem od3_469_beq : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨469, by decide⟩) = some (.base (.BEQ .x11 .x0 0x1bc8#13)) := rfl
theorem ob3_flush : BlockMatches CommitGolf.Artifact.openingCode 470 openPhase5aFlushBlock :=
  open_block_matches 470 _ (by decide) (fun i => by fin_cases i <;> rfl)
theorem od3_473_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨473, by decide⟩) = some (.base (.JAL .x0 0x1ffbb8#21)) := rfl

end OpenDecode

attribute [local irreducible] CommitGolf.Artifact.openingCode CommitGolf.Artifact.openingData

/-! ### Reusable Byte-Copy Loop Spec (Shared by Phases 1, 3, and 5b) -/

theorem open_copy_bytes_loop {base b : Nat}
    (hbm : BlockMatches CommitGolf.Artifact.openingCode base openCopyByteBody)
    (hbltu_lt : base + 5 < 474)
    (hbltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨base + 5, hbltu_lt⟩) =
      some (.base (.BLTU .x11 .x12 0x1fec#13)))
    (srcBase dstBase rem i n : Nat) (hrem : 1 ≤ rem) (hsum : i + rem = n)
    (hsrc_mem : srcBase + n ≤ MEMORY_BYTES)
    (hdst_mem : dstBase + n ≤ MEMORY_BYTES)
    (hdisj : srcBase + n ≤ dstBase ∨ dstBase + n ≤ srcBase)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 (srcBase + i))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (dstBase + i))
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 i)
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 n)
    {P : Execution → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 6)) →
      s'.getReg .x10 = BitVec.ofNat 64 (srcBase + n) →
      s'.getReg .x25 = BitVec.ofNat 64 (dstBase + n) →
      (∀ r, r ∉ [.x6, .x10, .x11, .x25] → s'.getReg r = state.getReg r) →
      (∀ j < rem, s'.getByte (BitVec.ofNat 64 (dstBase + i + j)) =
        state.getByte (BitVec.ofNat 64 (srcBase + i + j))) →
      (∀ a, a < 2 ^ 64 → (a < dstBase + i ∨ dstBase + n ≤ a) →
        s'.getByte (BitVec.ofNat 64 a) = state.getByte (BitVec.ofNat 64 a)) →
      (∀ a rLo rHi, a < 2 ^ 64 → rLo % 8 = 0 → rLo ≤ dstBase + i → dstBase + n ≤ rHi →
        (a < rLo ∨ rHi ≤ a) → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s' (fun e => P (e.charge (6 * rem) 0))) :
    OpenReachLe (6 * rem + b) state P := by
  induction rem generalizing i state P with
  | zero => omega
  | succ rem' ih =>
    have hM := o_mem_eq
    have hs_lt : srcBase + i < 2 ^ 64 := by omega
    have hd_lt : dstBase + i < 2 ^ 64 := by omega
    have hn_lt : n < 2 ^ 64 := by omega
    let bVal : Byte := state.getByte (BitVec.ofNat 64 (srcBase + i))
    let sBody := openCopyByteBody.foldl execInstrBr state
    let sEnd := execInstrBr sBody (.BLTU .x11 .x12 0x1fec#13)
    have hval : ∀ (k : Nat) (hk : k < openCopyByteBody.length),
        memoryArgumentsValid ((openCopyByteBody.take k).foldl execInstrBr state) openCopyByteBody[k] = true := by
      intro k hk
      simp only [openCopyByteBody, List.length_cons, List.length_nil] at hk
      interval_cases k
      · simp only [List.take_zero, List.foldl_nil, openCopyByteBody, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hx10, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by omega)
      · simp only [openCopyByteBody, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx25, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by omega)
      · rfl
      · rfl
      · rfl
    have hBody_pc : sBody.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 5)) := by
      rw [pc_foldl_linear openCopyByteBody state (by decide), hpc, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by change 0x1000 + 4 * base + 4 * 5 = _; omega)
    have hBody_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x25] → sBody.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openCopyByteBody state r
        (reg_not_in_block openCopyByteBody [.x6, .x10, .x11, .x25] (by decide) r hr)
    have hBody_x10 : sBody.getReg .x10 = BitVec.ofNat 64 (srcBase + (i + 1)) := by
      simp only [sBody, openCopyByteBody, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx10, o_se12_1, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hBody_x25 : sBody.getReg .x25 = BitVec.ofNat 64 (dstBase + (i + 1)) := by
      simp only [sBody, openCopyByteBody, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx25, o_se12_1, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hBody_x11 : sBody.getReg .x11 = BitVec.ofNat 64 (i + 1) := by
      simp only [sBody, openCopyByteBody, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx11, o_se12_1, o_ofNat_add]
    have hBody_x12 : sBody.getReg .x12 = BitVec.ofNat 64 n :=
      (hBody_reg .x12 (by decide)).trans hx12
    have hBody_mem : ∀ q, sBody.getMem q = (state.setByte (BitVec.ofNat 64 (dstBase + i)) bVal).getMem q := by
      intro q
      simp only [sBody, openCopyByteBody, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx10, hx25, o_se12_0, o_bv64_add_zero, o_truncate8_zeroExtend64]
      rfl
    have hEnd_mem : ∀ q, sEnd.getMem q = (state.setByte (BitVec.ofNat 64 (dstBase + i)) bVal).getMem q := fun q =>
      (getMem_execInstrBr_of_no_write sBody _ q rfl).trans (hBody_mem q)
    have hEnd_byte : ∀ q, sEnd.getByte q = (state.setByte (BitVec.ofNat 64 (dstBase + i)) bVal).getByte q := fun q => by
      simp only [MachineState.getByte, hEnd_mem]
    have hEnd_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x25] → sEnd.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne sBody _ r (by simp [instrDestReg])).trans (hBody_reg r hr)
    have hEnd_x10 : sEnd.getReg .x10 = BitVec.ofNat 64 (srcBase + (i + 1)) :=
      (getReg_execInstrBr_of_ne sBody _ .x10 (by decide)).trans hBody_x10
    have hEnd_x25 : sEnd.getReg .x25 = BitVec.ofNat 64 (dstBase + (i + 1)) :=
      (getReg_execInstrBr_of_ne sBody _ .x25 (by decide)).trans hBody_x25
    have hEnd_x11 : sEnd.getReg .x11 = BitVec.ofNat 64 (i + 1) :=
      (getReg_execInstrBr_of_ne sBody _ .x11 (by decide)).trans hBody_x11
    have hEnd_x12 : sEnd.getReg .x12 = BitVec.ofNat 64 n :=
      (getReg_execInstrBr_of_ne sBody _ .x12 (by decide)).trans hBody_x12
    rw [show 6 * (rem' + 1) + b = openCopyByteBody.length + (1 + (6 * rem' + b)) by
      change 6 * (rem' + 1) + b = 5 + (1 + (6 * rem' + b)); omega]
    apply openReachLe_linear openCopyByteBody hbm (by decide) (by change 0x1000 + 4 * (base + 5) < 2 ^ 64; omega) state hpc hval
    apply openReachLe_single (.BLTU .x11 .x12 0x1fec#13) hbltu_lt hbltu (by simp) sBody hBody_pc rfl
    cases rem' with
    | zero =>
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 6)) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 n) = false :=
          o_ult_of_ge (by omega) hn_lt (by omega)
        simp only [sEnd, execInstrBr, hBody_x11, hBody_x12, hBody_pc, hult, Bool.false_eq_true,
          ↓reduceIte, setPC_pc, pc_add_4]
        exact congrArg (BitVec.ofNat 64) (by omega)
      simp only [Nat.mul_zero, Nat.zero_add]
      refine openReachLe_mono (hcont sEnd hEnd_pc
        (by rw [hEnd_x10]; exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [hEnd_x25]; exact congrArg (BitVec.ofNat 64) (by omega))
        hEnd_reg
        (fun j hj => by
          have hj0 : j = 0 := by omega
          subst hj0
          simp only [Nat.add_zero, hEnd_byte, o_setByte_getByte_eq, bVal])
        (fun a ha hout => by
          rw [hEnd_byte, o_setByte_getByte_of_ne _ a (dstBase + i) bVal ha hd_lt (by omega)])
        (fun a rLo rHi ha hrlo hlo hhi hreg => by
          rw [hEnd_mem, o_setByte_getMem_of_region_disj _ a (dstBase + i) rLo rHi bVal ha hd_lt hrlo (by omega) hreg]))
        le_rfl ?_
      intro e hp
      have hcy : blockCycles openCopyByteBody = 5 := rfl
      simpa only [charge_charge, hcy, instructionCycles] using hp
    | succ rem'' =>
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * base) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 n) = true :=
          o_ult_of_lt (by omega) hn_lt (by omega)
        simp only [sEnd, execInstrBr, hBody_x11, hBody_x12, hBody_pc, hult, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x1fec#13 = BitVec.ofNat 64 (2 ^ 64 - 20) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [show 0x1000 + 4 * (base + 5) + (2 ^ 64 - 20) = (0x1000 + 4 * base) + 2 ^ 64 by omega,
          Nat.add_mod_right]
      exact ih (i + 1) (by omega) (by omega) sEnd hEnd_pc hEnd_x10 hEnd_x25 hEnd_x11 hEnd_x12
        (fun s' hpc' hx10' hx25' hreg' hbytes' hout' hmem' => by
          refine openReachLe_mono (hcont s' hpc' hx10' hx25'
            (fun r hr => (hreg' r hr).trans (hEnd_reg r hr))
            (fun j hj => by
              cases j with
              | zero =>
                simp only [Nat.add_zero]
                rw [hout' (dstBase + i) hd_lt (Or.inl (by omega)), hEnd_byte, o_setByte_getByte_eq]
              | succ j' =>
                have h1 := hbytes' j' (by omega)
                rw [show dstBase + (i + 1) + j' = dstBase + i + (j' + 1) by omega,
                    show srcBase + (i + 1) + j' = srcBase + i + (j' + 1) by omega] at h1
                rw [h1, hEnd_byte, o_setByte_getByte_of_ne _ (srcBase + i + (j' + 1)) (dstBase + i) bVal
                  (by omega) hd_lt (by rcases hdisj with h | h <;> omega)])
            (fun a ha hout => (hout' a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr h])).trans
              (by rw [hEnd_byte, o_setByte_getByte_of_ne _ a (dstBase + i) bVal ha hd_lt (by omega)]))
            (fun a rLo rHi ha hrlo hlo hhi hreg =>
              (hmem' a rLo rHi ha hrlo (by omega) hhi hreg).trans
                (by rw [hEnd_mem, o_setByte_getMem_of_region_disj _ a (dstBase + i) rLo rHi bVal ha hd_lt hrlo (by omega) hreg])))
            le_rfl ?_
          intro e hp
          have hcy : blockCycles openCopyByteBody = 5 := rfl
          simp only [charge_charge, hcy, instructionCycles, Nat.zero_add]
          simpa only [show 6 * (rem'' + 1) + 1 + 5 = 6 * (rem'' + 1 + 1) by omega] using hp)

/-! ### Reusable 32-Byte Sibling Copy Block Spec (`openCopy32Block`, Phase 2) -/

theorem open_copy32_spec (dst cnt : Reg) (hdc : (dst = .x28 ∧ cnt = .x29) ∨ (dst = .x30 ∧ cnt = .x31))
    (state : MachineState) (srcPtr dstPtr cntVal posVal : Nat)
    (hsrc_al : srcPtr % 8 = 0) (hsrc_mem : srcPtr + 32 ≤ MEMORY_BYTES)
    (hdst_al : dstPtr % 8 = 0) (hdst_mem : dstPtr + 32 ≤ MEMORY_BYTES)
    (hdisj : srcPtr + 32 ≤ dstPtr ∨ dstPtr + 32 ≤ srcPtr)
    (hx13 : state.getReg .x13 = BitVec.ofNat 64 srcPtr)
    (hxdst : state.getReg dst = BitVec.ofNat 64 dstPtr)
    (hxcnt : state.getReg cnt = BitVec.ofNat 64 cntVal)
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 posVal) :
    let s' := (openCopy32Block dst cnt).foldl execInstrBr state
    (∀ (i : Nat) (hi : i < (openCopy32Block dst cnt).length),
      memoryArgumentsValid (((openCopy32Block dst cnt).take i).foldl execInstrBr state)
        (openCopy32Block dst cnt)[i] = true) ∧
    readBuffer s' dstPtr 32 = readBuffer state srcPtr 32 ∧
    (∀ j < 4, s'.getMem (BitVec.ofNat 64 (dstPtr + 8 * j)) = state.getMem (BitVec.ofNat 64 (srcPtr + 8 * j))) ∧
    (∀ addr, (∀ j < 4, addr ≠ BitVec.ofNat 64 (dstPtr + 8 * j)) → s'.getMem addr = state.getMem addr) ∧
    s'.getReg dst = BitVec.ofNat 64 (dstPtr + 32) ∧
    s'.getReg cnt = BitVec.ofNat 64 (cntVal + 1) ∧
    s'.getReg .x10 = BitVec.ofNat 64 (posVal + 1) ∧
    (∀ r, r ∉ [.x6, dst, cnt, .x10] → s'.getReg r = state.getReg r) := by
  have hM := o_mem_eq
  have hd_ne0 : dst ≠ .x0 := by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hc_ne0 : cnt ≠ .x0 := by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hd_ne6 : dst ≠ .x6 := by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hd_ne13 : dst ≠ .x13 := by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hc_ne6 : cnt ≠ .x6 := by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hc_ned : cnt ≠ dst := by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h10_ned : .x10 ≠ dst := by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h10_nec : .x10 ≠ cnt := by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Split the 11-instruction block into the 8-instruction 4-word copy prefix + 3-instruction advance suffix
  let cp8 : List Instr :=
    [.LD .x6 .x13 0#12, .SD dst .x6 0#12,
     .LD .x6 .x13 8#12, .SD dst .x6 8#12,
     .LD .x6 .x13 0x010#12, .SD dst .x6 0x010#12,
     .LD .x6 .x13 0x018#12, .SD dst .x6 0x018#12]
  let adv3 : List Instr := [.ADDI dst dst 0x020#12, .ADDI cnt cnt 1#12, .ADDI .x10 .x10 1#12]
  have hsplit : openCopy32Block dst cnt = cp8 ++ adv3 := rfl
  have hval : ∀ (i : Nat) (hi : i < (openCopy32Block dst cnt).length),
      memoryArgumentsValid (((openCopy32Block dst cnt).take i).foldl execInstrBr state)
        (openCopy32Block dst cnt)[i] = true := by
    intro i hi
    have h8_pres13 : ∀ k ≤ 8, (((openCopy32Block dst cnt).take k).foldl execInstrBr state).getReg .x13 =
        BitVec.ofNat 64 srcPtr := fun k hk => by
      have hall : ((openCopy32Block dst cnt).take k).all (fun ins => decide (instrDestReg ins ≠ some .x13)) = true := by
        rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (interval_cases k <;> decide)
      exact (foldl_execInstrBr_getReg_preserved _ state .x13 hall).trans hx13
    have h8_presd : ∀ k ≤ 8, (((openCopy32Block dst cnt).take k).foldl execInstrBr state).getReg dst =
        BitVec.ofNat 64 dstPtr := fun k hk => by
      have hall : ((openCopy32Block dst cnt).take k).all (fun ins => decide (instrDestReg ins ≠ some dst)) = true := by
        rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (interval_cases k <;> decide)
      exact (foldl_execInstrBr_getReg_preserved _ state dst hall).trans hxdst
    simp only [openCopy32Block, openCopy32Block10, List.append_assoc, List.cons_append, List.nil_append, openCopy32Block10, List.length_cons, List.length_nil] at hi
    interval_cases i
    · have hg := h8_pres13 0 (by decide)
      change memoryArgumentsValid (((openCopy32Block dst cnt).take 0).foldl execInstrBr state) (.LD .x6 .x13 0#12) = true
      simp only [memoryArgumentsValid, memAccess, hg, o_se12_0, o_bv64_add_zero]
      exact o_accessValid_8 _ hsrc_al (by omega)
    · have hg := h8_presd 1 (by decide)
      change memoryArgumentsValid (((openCopy32Block dst cnt).take 1).foldl execInstrBr state) (.SD dst .x6 0#12) = true
      simp only [memoryArgumentsValid, memAccess, hg, o_se12_0, o_bv64_add_zero]
      exact o_accessValid_8 _ hdst_al (by omega)
    · have hg := h8_pres13 2 (by decide)
      change memoryArgumentsValid (((openCopy32Block dst cnt).take 2).foldl execInstrBr state) (.LD .x6 .x13 8#12) = true
      simp only [memoryArgumentsValid, memAccess, hg, o_se12_8, o_ofNat_add]
      exact o_accessValid_8 _ (by omega) (by omega)
    · have hg := h8_presd 3 (by decide)
      change memoryArgumentsValid (((openCopy32Block dst cnt).take 3).foldl execInstrBr state) (.SD dst .x6 8#12) = true
      simp only [memoryArgumentsValid, memAccess, hg, o_se12_8, o_ofNat_add]
      exact o_accessValid_8 _ (by omega) (by omega)
    · have hg := h8_pres13 4 (by decide)
      change memoryArgumentsValid (((openCopy32Block dst cnt).take 4).foldl execInstrBr state) (.LD .x6 .x13 0x010#12) = true
      simp only [memoryArgumentsValid, memAccess, hg, o_se12_16, o_ofNat_add]
      exact o_accessValid_8 _ (by omega) (by omega)
    · have hg := h8_presd 5 (by decide)
      change memoryArgumentsValid (((openCopy32Block dst cnt).take 5).foldl execInstrBr state) (.SD dst .x6 0x010#12) = true
      simp only [memoryArgumentsValid, memAccess, hg, o_se12_16, o_ofNat_add]
      exact o_accessValid_8 _ (by omega) (by omega)
    · have hg := h8_pres13 6 (by decide)
      change memoryArgumentsValid (((openCopy32Block dst cnt).take 6).foldl execInstrBr state) (.LD .x6 .x13 0x018#12) = true
      simp only [memoryArgumentsValid, memAccess, hg, o_se12_24, o_ofNat_add]
      exact o_accessValid_8 _ (by omega) (by omega)
    · have hg := h8_presd 7 (by decide)
      change memoryArgumentsValid (((openCopy32Block dst cnt).take 7).foldl execInstrBr state) (.SD dst .x6 0x018#12) = true
      simp only [memoryArgumentsValid, memAccess, hg, o_se12_24, o_ofNat_add]
      exact o_accessValid_8 _ (by omega) (by omega)
    · rfl
    · rfl
    · rfl
  let s8 := cp8.foldl execInstrBr state
  have h8_reg : ∀ r, r ≠ .x6 → s8.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved cp8 state r
      (reg_not_in_block cp8 [.x6] (by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) r (by simpa using hr))
  have hs_eq : (openCopy32Block dst cnt).foldl execInstrBr state = adv3.foldl execInstrBr s8 := by
    rw [hsplit, List.foldl_append]
  have hadv_mem : ∀ a, (adv3.foldl execInstrBr s8).getMem a = s8.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] adv3 s8 a (by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) (by simp)
  -- Track the 4 stores of `cp8` step by step
  let p0 : List Instr := [.LD .x6 .x13 0#12, .SD dst .x6 0#12]
  let p1 : List Instr := [.LD .x6 .x13 8#12, .SD dst .x6 8#12]
  let p2 : List Instr := [.LD .x6 .x13 0x010#12, .SD dst .x6 0x010#12]
  let p3 : List Instr := [.LD .x6 .x13 0x018#12, .SD dst .x6 0x018#12]
  let t0 := p0.foldl execInstrBr state
  let t1 := p1.foldl execInstrBr t0
  let t2 := p2.foldl execInstrBr t1
  let t3 := p3.foldl execInstrBr t2
  have hs8_eq : s8 = t3 := rfl
  have hne_dst : ∀ a b, a < 4 → b < 4 → a ≠ b →
      BitVec.ofNat 64 (dstPtr + 8 * a) ≠ BitVec.ofNat 64 (dstPtr + 8 * b) := fun a b ha hb hne =>
    o_bv64_ne (by omega) (by omega) (by omega)
  have hne_sd : ∀ a b, a < 4 → b < 4 →
      BitVec.ofNat 64 (srcPtr + 8 * a) ≠ BitVec.ofNat 64 (dstPtr + 8 * b) := fun a b ha hb =>
    o_bv64_ne (by omega) (by omega) (by rcases hdisj with h | h <;> omega)
  have hreg_p : ∀ (p : List Instr) (s : MachineState) (r : Reg),
      p ∈ [p0, p1, p2, p3] → r ≠ .x6 → (p.foldl execInstrBr s).getReg r = s.getReg r := by
    intro p s r hp hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      exact foldl_execInstrBr_getReg_preserved _ s r
        (reg_not_in_block _ [.x6] (by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) r (by simpa using hr))
  have ht0_13 : t0.getReg .x13 = BitVec.ofNat 64 srcPtr := (hreg_p p0 state .x13 (by simp) (by decide)).trans hx13
  have ht0_d : t0.getReg dst = BitVec.ofNat 64 dstPtr := (hreg_p p0 state dst (by simp) hd_ne6).trans hxdst
  have ht1_13 : t1.getReg .x13 = BitVec.ofNat 64 srcPtr := (hreg_p p1 t0 .x13 (by simp) (by decide)).trans ht0_13
  have ht1_d : t1.getReg dst = BitVec.ofNat 64 dstPtr := (hreg_p p1 t0 dst (by simp) hd_ne6).trans ht0_d
  have ht2_13 : t2.getReg .x13 = BitVec.ofNat 64 srcPtr := (hreg_p p2 t1 .x13 (by simp) (by decide)).trans ht1_13
  have ht2_d : t2.getReg dst = BitVec.ofNat 64 dstPtr := (hreg_p p2 t1 dst (by simp) hd_ne6).trans ht1_d
  have hm0 : ∀ a, a ≠ BitVec.ofNat 64 dstPtr → t0.getMem a = state.getMem a := fun a ha => by
    simp only [t0, p0, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, hd_ne6, ↓reduceIte, hxdst, o_se12_0, o_bv64_add_zero]
    exact MachineState.getMem_setMem_ne ha
  have hm1 : ∀ a, a ≠ BitVec.ofNat 64 (dstPtr + 8) → t1.getMem a = t0.getMem a := fun a ha => by
    simp only [t1, p1, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, hd_ne6, ↓reduceIte, ht0_d, o_se12_8, o_ofNat_add]
    exact MachineState.getMem_setMem_ne ha
  have hm2 : ∀ a, a ≠ BitVec.ofNat 64 (dstPtr + 16) → t2.getMem a = t1.getMem a := fun a ha => by
    simp only [t2, p2, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, hd_ne6, ↓reduceIte, ht1_d, o_se12_16, o_ofNat_add]
    exact MachineState.getMem_setMem_ne ha
  have hm3 : ∀ a, a ≠ BitVec.ofNat 64 (dstPtr + 24) → t3.getMem a = t2.getMem a := fun a ha => by
    simp only [t3, p3, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, hd_ne6, ↓reduceIte, ht2_d, o_se12_24, o_ofNat_add]
    exact MachineState.getMem_setMem_ne ha
  have hw0 : t0.getMem (BitVec.ofNat 64 dstPtr) = state.getMem (BitVec.ofNat 64 srcPtr) := by
    simp only [t0, p0, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, hd_ne6, reduceCtorEq, ↓reduceIte, hx13, hxdst,
      o_se12_0, o_bv64_add_zero, MachineState.getMem_setMem_eq]
  have hw1 : t1.getMem (BitVec.ofNat 64 (dstPtr + 8)) = state.getMem (BitVec.ofNat 64 (srcPtr + 8)) := by
    simp only [t1, p1, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, hd_ne6, reduceCtorEq, ↓reduceIte, ht0_13, ht0_d,
      o_se12_8, o_ofNat_add, MachineState.getMem_setMem_eq]
    exact hm0 _ (by simpa using hne_sd 1 0 (by decide) (by decide))
  have hw2 : t2.getMem (BitVec.ofNat 64 (dstPtr + 16)) = state.getMem (BitVec.ofNat 64 (srcPtr + 16)) := by
    simp only [t2, p2, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, hd_ne6, reduceCtorEq, ↓reduceIte, ht1_13, ht1_d,
      o_se12_16, o_ofNat_add, MachineState.getMem_setMem_eq]
    rw [hm1 _ (hne_sd 2 1 (by decide) (by decide)), hm0 _ (by simpa using hne_sd 2 0 (by decide) (by decide))]
  have hw3 : t3.getMem (BitVec.ofNat 64 (dstPtr + 24)) = state.getMem (BitVec.ofNat 64 (srcPtr + 24)) := by
    simp only [t3, p3, List.foldl_cons, List.foldl_nil, execInstrBr, setPC_getMem,
      MachineState.getReg_setPC, getReg_setReg_if, hd_ne6, reduceCtorEq, ↓reduceIte, ht2_13, ht2_d,
      o_se12_24, o_ofNat_add, MachineState.getMem_setMem_eq]
    rw [hm2 _ (hne_sd 3 2 (by decide) (by decide)), hm1 _ (hne_sd 3 1 (by decide) (by decide)),
      hm0 _ (by simpa using hne_sd 3 0 (by decide) (by decide))]
  have hwords : ∀ j < 4, t3.getMem (BitVec.ofNat 64 (dstPtr + 8 * j)) =
      state.getMem (BitVec.ofNat 64 (srcPtr + 8 * j)) := by
    intro j hj
    interval_cases j
    · simp only [Nat.mul_zero, Nat.add_zero]
      rw [hm3 _ (by simpa using hne_dst 0 3 (by decide) (by decide) (by decide)),
          hm2 _ (by simpa using hne_dst 0 2 (by decide) (by decide) (by decide)),
          hm1 _ (by simpa using hne_dst 0 1 (by decide) (by decide) (by decide)), hw0]
    · rw [hm3 _ (hne_dst 1 3 (by decide) (by decide) (by decide)),
          hm2 _ (hne_dst 1 2 (by decide) (by decide) (by decide)), hw1]
    · rw [hm3 _ (hne_dst 2 3 (by decide) (by decide) (by decide)), hw2]
    · exact hw3
  have hout : ∀ a, (∀ j < 4, a ≠ BitVec.ofNat 64 (dstPtr + 8 * j)) → t3.getMem a = state.getMem a := fun a h => by
    rw [hm3 a (h 3 (by decide)), hm2 a (h 2 (by decide)), hm1 a (h 1 (by decide)),
      hm0 a (by simpa using h 0 (by decide))]
  refine ⟨hval, ?_, fun j hj => by rw [hs_eq, hadv_mem, hs8_eq]; exact hwords j hj,
    fun a ha => by rw [hs_eq, hadv_mem, hs8_eq]; exact hout a ha, ?_, ?_, ?_, ?_⟩
  · rw [read_digest_eq_iff _ _ dstPtr srcPtr hdst_al hsrc_al]
    intro j hj; rw [hs_eq, hadv_mem, hs8_eq]; exact hwords j hj
  · rw [hs_eq]
    simp only [adv3, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, h10_ned.symm, hc_ned.symm, hd_ne0, ↓reduceIte, h8_reg dst hd_ne6, hxdst, o_se12_32, o_ofNat_add]
  · rw [hs_eq]
    simp only [adv3, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, h10_nec.symm, hc_ned, hc_ne0, ↓reduceIte, h8_reg cnt hc_ne6, hxcnt, o_se12_1, o_ofNat_add]
  · rw [hs_eq]
    simp only [adv3, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.getReg_setPC,
      getReg_setReg_if, reduceCtorEq, ↓reduceIte, h10_nec, h10_ned, h8_reg .x10 (by decide), hx10, o_se12_1, o_ofNat_add]
  · intro r hr
    exact foldl_execInstrBr_getReg_preserved (openCopy32Block dst cnt) state r
      (reg_not_in_block (openCopy32Block dst cnt) [.x6, dst, cnt, .x10]
        (by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) r hr)


/-- 10-instruction 32-byte sibling copy block (`openCopy32Block10`, used by `open_cap4`). -/
theorem open_copy32_10_spec (dst cnt : Reg) (hdc : (dst = .x28 ∧ cnt = .x29) ∨ (dst = .x30 ∧ cnt = .x31))
    (srcPtr dstPtr cntVal : Nat) (d : Digest) (state : MachineState)
    (hx13 : state.getReg .x13 = BitVec.ofNat 64 srcPtr)
    (hdst : state.getReg dst = BitVec.ofNat 64 dstPtr)
    (hcnt : state.getReg cnt = BitVec.ofNat 64 cntVal)
    (hsrc_al : srcPtr % 8 = 0) (hsrc_bd : srcPtr + 32 ≤ MEMORY_BYTES)
    (hdst_al : dstPtr % 8 = 0) (hdst_bd : dstPtr + 32 ≤ MEMORY_BYTES)
    (hdisj : srcPtr + 32 ≤ dstPtr ∨ dstPtr + 32 ≤ srcPtr)
    (hread : readBuffer state srcPtr 32 = d) :
    let blk := openCopy32Block10 dst cnt
    let s' := blk.foldl execInstrBr state
    (∀ (i : Nat) (hi : i < blk.length), memoryArgumentsValid ((blk.take i).foldl execInstrBr state) blk[i] = true) ∧
    readBuffer s' dstPtr 32 = d ∧
    s'.getReg dst = BitVec.ofNat 64 (dstPtr + 32) ∧
    s'.getReg cnt = BitVec.ofNat 64 (cntVal + 1) ∧
    (∀ r, r ∉ ([.x6, dst, cnt] : List Reg) → s'.getReg r = state.getReg r) ∧
    (∀ a, (∀ j < 4, a ≠ BitVec.ofNat 64 (dstPtr + 8 * j)) → s'.getMem a = state.getMem a) := by
  have hM := o_mem_eq
  have hx10_eq : state.getReg .x10 = BitVec.ofNat 64 (state.getReg .x10).toNat := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have hfull := open_copy32_spec dst cnt hdc state srcPtr dstPtr cntVal (state.getReg .x10).toNat
    hsrc_al hsrc_bd hdst_al hdst_bd hdisj hx13 hdst hcnt hx10_eq
  -- Note: openCopy32Block = openCopy32Block10 ++ [.ADDI .x10 .x10 1#12], and ADDI doesn't change mem or regs != x10
  have hfold : (openCopy32Block dst cnt).foldl execInstrBr state =
      execInstrBr ((openCopy32Block10 dst cnt).foldl execInstrBr state) (.ADDI .x10 .x10 1#12) := by
    simp only [openCopy32Block, List.foldl_append, List.foldl_cons, List.foldl_nil]
  let s10 := (openCopy32Block10 dst cnt).foldl execInstrBr state
  let s11 := (openCopy32Block dst cnt).foldl execInstrBr state
  have hmem11 : ∀ a, s11.getMem a = s10.getMem a := fun a => by
    change ((openCopy32Block dst cnt).foldl execInstrBr state).getMem a = _
    rw [hfold]; exact getMem_execInstrBr_of_no_write s10 _ a rfl
  have hreg11 : ∀ r, r ≠ .x10 → s11.getReg r = s10.getReg r := fun r hr => by
    change ((openCopy32Block dst cnt).foldl execInstrBr state).getReg r = _
    rw [hfold]; exact getReg_execInstrBr_of_ne s10 (.ADDI .x10 .x10 1#12) r (by simp [instrDestReg, hr.symm])
  have hdst_ne10 : dst ≠ .x10 := by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hcnt_ne10 : cnt ≠ .x10 := by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi11 : i < (openCopy32Block dst cnt).length := by
      simp only [openCopy32Block, List.length_append, List.length_cons, List.length_nil]; omega
    have htake : (openCopy32Block dst cnt).take i = (openCopy32Block10 dst cnt).take i := by
      simp only [openCopy32Block, List.take_append_of_le_length (Nat.le_of_lt hi)]
    have hget : (openCopy32Block dst cnt)[i]'hi11 = (openCopy32Block10 dst cnt)[i]'hi := by
      simp only [openCopy32Block, List.getElem_append_left hi]
    have hv := hfull.1 i hi11
    rw [htake, hget] at hv
    exact hv
  · rw [read_digest_congr s10 s11 dstPtr hdst_al (fun j _ => (hmem11 _).symm), hfull.2.1, hread]
  · rw [← hreg11 dst hdst_ne10]; exact hfull.2.2.2.2.1
  · rw [← hreg11 cnt hcnt_ne10]; exact hfull.2.2.2.2.2.1
  · intro r hr
    by_cases hr10 : r = .x10
    · subst hr10
      exact foldl_execInstrBr_getReg_preserved (openCopy32Block10 dst cnt) state .x10
        (by rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    · rw [← hreg11 r hr10]
      exact hfull.2.2.2.2.2.2.2 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢
        exact ⟨hr.1, hr.2.1, hr.2.2, hr10⟩)
  · intro a ha
    rw [← hmem11 a]; exact hfull.2.2.2.1 a ha

end CommitGolfCandidate
