import CommitGolfCandidate.CommitProof

/-! Complete functional, cycle, step, and proof-length proof for `submission.run .opening`.

Key unified theorem (`opening_exec_spec`):
For EVERY `(trapdoor, positions)` (honest OR arbitrary adversarial trapdoor),
`submission.run .opening (trapdoor, positions) = pure exec` where:
  - `exec.exit = .success`, `exec.oracleCalls = 0`
  - `(exec.state.getReg .x11).toNat = expectedProofLen positions.card (mLow active0) (mHigh active0) ≤ submission.sizes.proof`
  - `submission.readProof exec = specEncodeProof (sorted.map trapSalt) lowSibs capSibs`
  - If `positions.card = BATCH` (`128`), `exec.cycles ≤ 553993`.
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

private def OpenReachLe (budget : Nat) (state : MachineState) (P : Execution → Prop) : Prop :=
  ∀ steps, budget ≤ steps →
    ∃ exec, execute (submission.image .opening) steps state true = pure exec ∧ P exec

private theorem openReachLe_mono {b1 b2 : Nat} {state : MachineState} {P Q : Execution → Prop}
    (h : OpenReachLe b1 state P) (hb : b1 ≤ b2) (himp : ∀ e, P e → Q e) :
    OpenReachLe b2 state Q := by
  intro steps hsteps
  obtain ⟨e, he, hp⟩ := h steps (le_trans hb hsteps)
  exact ⟨e, he, himp e hp⟩

private theorem openReachLe_linear {base b : Nat} (blk : List Instr)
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

private theorem openReachLe_single {idx b : Nat} (ins : Instr)
    (hi : idx < 329)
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

private theorem open_fetch (state : MachineState) (idx : Nat) (ins : Instruction)
    (hi : idx < 329)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hdec : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨idx, hi⟩) = some ins) :
    fetch (submission.image .opening) state = some ins :=
  opening_fetch state idx ins hi hpc (by rw [packed_get_eq_getDiv]; exact hdec)

private theorem openReachLe_halt {idx : Nat} (hi : idx < 329)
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

private theorem o_len_eq : LENGTH = 16777216 := rfl
private theorem o_depth_eq : DEPTH = 24 := rfl
private theorem o_cap_eq : CAP_START = 17 := rfl
private theorem o_mem_eq : MEMORY_BYTES = 68719476736 := rfl
private theorem o_sh1 : (1#6).toNat = 1 := rfl
private theorem o_sh3 : (3#6).toNat = 3 := rfl
private theorem o_sh4 : (4#6).toNat = 4 := rfl
private theorem o_sh5 : (5#6).toNat = 5 := rfl
private theorem o_sh8 : (8#6).toNat = 8 := rfl
private theorem o_sh32 : (0x20#6).toNat = 32 := rfl
private theorem o_sh37 : (0x25#6).toNat = 37 := rfl

private theorem o_se12_0 : signExtend12 0#12 = 0 := by decide
private theorem o_se12_1 : signExtend12 1#12 = BitVec.ofNat 64 1 := by decide
private theorem o_se12_2 : signExtend12 2#12 = BitVec.ofNat 64 2 := by decide
private theorem o_se12_3 : signExtend12 3#12 = BitVec.ofNat 64 3 := by decide
private theorem o_se12_5 : signExtend12 5#12 = BitVec.ofNat 64 5 := by decide
private theorem o_se12_8 : signExtend12 8#12 = BitVec.ofNat 64 8 := by decide
private theorem o_se12_11 : signExtend12 0x00b#12 = BitVec.ofNat 64 11 := by decide
private theorem o_se12_14 : signExtend12 0x00e#12 = BitVec.ofNat 64 14 := by decide
private theorem o_se12_15 : signExtend12 0x00f#12 = BitVec.ofNat 64 15 := by decide
private theorem o_se12_16 : signExtend12 0x010#12 = BitVec.ofNat 64 16 := by decide
private theorem o_se12_17 : signExtend12 0x011#12 = BitVec.ofNat 64 17 := by decide
private theorem o_se12_24 : signExtend12 0x018#12 = BitVec.ofNat 64 24 := by decide
private theorem o_se12_28 : signExtend12 0x01c#12 = BitVec.ofNat 64 28 := by decide
private theorem o_se12_31 : signExtend12 0x01f#12 = BitVec.ofNat 64 31 := by decide
private theorem o_se12_32 : signExtend12 0x020#12 = BitVec.ofNat 64 32 := by decide
private theorem o_se12_ff : signExtend12 0x0ff#12 = BitVec.ofNat 64 255 := by decide
private theorem o_se12_m8 : signExtend12 0xff8#12 = BitVec.ofNat 64 (2 ^ 64 - 8) := by decide

private theorem o_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add (n := 64) a b).symm

private theorem o_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

private theorem o_ofNat_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) :=
  (BitVec.ofNat_mul (n := 64) a b).symm

private theorem o_ofNat_shl (a k : Nat) :
    (BitVec.ofNat 64 a) <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  exact Nat.mod_mul_mod a (2 ^ k) (2 ^ 64)

private theorem o_ofNat_shr (a k : Nat) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a) >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

private theorem o_ofNat_and_pow2 (a k : Nat) (hk : k < 64) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (a % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem o_ofNat_or (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : a ||| b < 2 ^ 64 := Nat.or_lt_two_pow ha hb
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hlt]

private theorem o_ofNat_xor1 (a : Nat) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 1 = BitVec.ofNat 64 (a ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : a ^^^ 1 < 2 ^ 64 := Nat.xor_lt_two_pow ha (by decide)
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt hlt]

private theorem o_ult_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a < b) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_true_eq]; exact h

private theorem o_ult_of_ge {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : b ≤ a) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    decide_eq_false_iff_not]; omega

private theorem o_bv64_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h; have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hn; omega

private theorem o_bv64_add_zero (x : Word) : x + 0 = x := BitVec.add_zero x

private theorem o_mem_subset {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hall : l1.all (fun x => decide (x ∈ l2)) = true) {x : α} (hx : x ∈ l1) : x ∈ l2 := by
  rw [List.all_eq_true] at hall; exact of_decide_eq_true (hall x hx)

private theorem o_truncate8_zeroExtend64 (b : Byte) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt b.isLt,
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 64))]

private theorem o_truncate8_ofNat (v : Nat) : (BitVec.ofNat 64 v).truncate 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd v (by decide : 2 ^ 8 ∣ 2 ^ 64)]

private theorem o_zeroExtend64_ofNat (b : Byte) : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 64))]

private theorem o_accessValid_1 (a : Nat) (hlt : a + 1 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 1 = true := by
  unfold accessValid rangeValid
  have ha : a < 2 ^ 64 := by have := o_mem_eq; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_one, decide_true, Bool.and_true,
    decide_eq_true_eq]
  exact hlt

private theorem o_accessValid_8 (a : Nat) (hal : a % 8 = 0) (hlt : a + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 8 = true := by
  unfold accessValid rangeValid
  have ha : a < 2 ^ 64 := by have := o_mem_eq; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, hal, decide_true, Bool.and_true,
    decide_eq_true_eq]
  exact hlt

private theorem o_alignToDword_ofNat (a : Nat) :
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

private theorem o_list_sum_const {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ rest _ => simp [Nat.succ_mul, Nat.add_comm]

private theorem o_getReg_jal_x0 (s : MachineState) (off : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 off)).getReg r = s.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, getReg_setReg_if]
  split_ifs with h
  · subst h; rfl
  · rfl

private theorem o_setMem_getMem_congr {s1 s2 : MachineState} (h : ∀ a, s1.getMem a = s2.getMem a)
    (addr val a : Word) : (s1.setMem addr val).getMem a = (s2.setMem addr val).getMem a := by
  by_cases ha : a = addr
  · subst ha; simp [MachineState.getMem_setMem_eq]
  · simp [MachineState.getMem_setMem_ne ha, h a]

private theorem o_setByte_getMem_congr {s1 s2 : MachineState} (h : ∀ a, s1.getMem a = s2.getMem a)
    (addr : Word) (v : Byte) (a : Word) :
    (s1.setByte addr v).getMem a = (s2.setByte addr v).getMem a := by
  simp only [MachineState.setByte, MachineState.getMem] at h ⊢
  rw [h (alignToDword addr)]
  exact o_setMem_getMem_congr h _ _ a

private theorem o_xor_one (u : Nat) :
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

private theorem o_setByte_getMem_of_region_disj (state : MachineState) (a b rLo rHi : Nat)
    (v : Byte) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hrlo : rLo % 8 = 0)
    (hbin : rLo ≤ b ∧ b < rHi) (hdisj : a < rLo ∨ rHi ≤ a) :
    (state.setByte (BitVec.ofNat 64 b) v).getMem (BitVec.ofNat 64 a) =
      state.getMem (BitVec.ofNat 64 a) := by
  unfold MachineState.setByte
  rw [MachineState.getMem_setMem_ne]
  rw [o_alignToDword_ofNat]
  exact o_bv64_ne ha (by omega) (by omega)

private theorem o_setByte_getByte_of_ne (state : MachineState) (a b : Nat) (v : Byte)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    (state.setByte (BitVec.ofNat 64 b) v).getByte (BitVec.ofNat 64 a) =
      state.getByte (BitVec.ofNat 64 a) := by
  simp only [set_byte_read, o_bv64_ne ha hb hne, ↓reduceIte]

private theorem o_setByte_getByte_eq (state : MachineState) (a : Nat) (v : Byte) :
    (state.setByte (BitVec.ofNat 64 a) v).getByte (BitVec.ofNat 64 a) = v := by
  simp only [set_byte_read, ↓reduceIte]

private theorem o_getByte_of_getMem_eq (s1 s2 : MachineState) (a : Nat)
    (h : s1.getMem (BitVec.ofNat 64 (8 * (a / 8))) = s2.getMem (BitVec.ofNat 64 (8 * (a / 8)))) :
    s1.getByte (BitVec.ofNat 64 a) = s2.getByte (BitVec.ofNat 64 a) := by
  simp only [MachineState.getByte, o_alignToDword_ofNat, h]

private theorem o_readBuffer_32_byte (state : MachineState) (ptr b : Nat) (hb : b < 32) :
    state.getByte (BitVec.ofNat 64 (ptr + b)) = (readBuffer state ptr 32).extractLsb' (8 * b) 8 :=
  (read_buffer_byte state ptr 32 b hb).symm

private theorem o_readBuffer_15_byte (state : MachineState) (ptr b : Nat) (hb : b < 15) :
    state.getByte (BitVec.ofNat 64 (ptr + b)) = (readBuffer state ptr 15).extractLsb' (8 * b) 8 :=
  (read_buffer_byte state ptr 15 b hb).symm

private theorem o_byte_and31 (b : Byte) :
    (b.zeroExtend 64 &&& BitVec.ofNat 64 31).truncate 8 = BitVec.ofNat 8 (b.toNat % 32) := by
  rw [o_zeroExtend64_ofNat]
  change (BitVec.ofNat 64 b.toNat &&& BitVec.ofNat 64 (2 ^ 5 - 1)).truncate 8 = _
  rw [o_ofNat_and_pow2 _ 5 (by decide), o_truncate8_ofNat]; rfl

private theorem o_readBuffer_salt117_byte (state : MachineState) (ptr b : Nat) (hb : b < 14) :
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

private theorem o_readBuffer_salt117_hi5 (state : MachineState) (ptr : Nat) :
    (state.getByte (BitVec.ofNat 64 (ptr + 14))).toNat % 32 =
      (((readBuffer state ptr 15).truncate 117).toNat / 2 ^ 112) % 32 := by
  rw [← read_buffer_byte state ptr 15 14 (by decide)]
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.truncate, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have h1 : 2 ^ 117 = 32 * 2 ^ 112 := rfl
  have h2 : (2 ^ 8 : Nat) = 32 * 8 := rfl
  have h3 : (8 * 14 : Nat) = 112 := rfl
  rw [h3, h1, Nat.mod_mul_left_div_self, Nat.mod_mod, h2, Nat.mod_mul_right_mod]

private theorem o_extractLsb_eq_natToBytesLE {w : Nat} (x : BitVec w) (b : Nat) :
    x.extractLsb' (8 * b) 8 = BitVec.ofNat 8 (x.toNat / 2 ^ (8 * b)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

private theorem o_word3_bits_224 (d : Digest) :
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

private theorem o_word3_bits_229 (d : Digest) :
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
private theorem o_word3_bits_224_w3 (d : Digest) :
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

private theorem o_word3_bits_227_w7 (d : Digest) :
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

private theorem o_sh35 : (0x23#6).toNat = 35 := rfl
private theorem o_se12_7 : signExtend12 7#12 = BitVec.ofNat 64 7 := by decide
private theorem o_se12_127 : signExtend12 0x07f#12 = BitVec.ofNat 64 127 := by decide

private theorem o_setByte_getReg (s : MachineState) (a : Word) (b : Byte) (r : Reg) :
    (s.setByte a b).getReg r = s.getReg r := by
  unfold MachineState.setByte; exact setMem_getReg _ _ _ _

private theorem o_setByte_pc (s : MachineState) (a : Word) (b : Byte) :
    (s.setByte a b).pc = s.pc := rfl

private theorem o_setPC_getByte (s : MachineState) (pc a : Word) :
    (s.setPC pc).getByte a = s.getByte a := rfl

private theorem o_setReg_getByte (s : MachineState) (r : Reg) (v a : Word) :
    (s.setReg r v).getByte a = s.getByte a := by
  simp only [MachineState.getByte, setReg_getMem]

/-! ### Code Blocks of `opening` (`0..217`) Matched Against `CommitGolf.Artifact.openingCode` -/

private def openPrologueBlock : List Instr :=
  [.ADDI .x9 .x12 0#12, .ADDI .x24 .x13 0#12, .ADDI .x25 .x15 0#12,
   .ADDI .x26 .x15 0#12, .ADDI .x27 .x16 0#12]

private def openEmptyHaltBlock : List Instr :=
  [.ADDI .x11 .x0 0#12, .ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12]

private def openPhase1InitBlock : List Instr :=
  [.ADDI .x6 .x0 0x100#12, .SLLI .x6 .x6 0x0b#6, .SLLI .x6 .x6 0x0b#6, .ADD .x18 .x9 .x6,
   .ADDI .x19 .x0 2#12, .SLLI .x19 .x19 0x0b#6, .SLLI .x19 .x19 0x0b#6,
   .ADDI .x19 .x19 2#12, .SLLI .x19 .x19 0x0b#6,
   .ADDI .x23 .x0 2#12, .SLLI .x23 .x23 0x0b#6, .ADDI .x23 .x23 0x180#12,
   .SLLI .x23 .x23 0x0b#6, .SLLI .x23 .x23 0x0b#6,
   .ADDI .x20 .x0 0#12]

private def openPhase1PreBlock : List Instr :=
  [.SLLI .x6 .x20 3#6, .ADD .x7 .x24 .x6, .LD .x10 .x7 0#12,
   .ADD .x7 .x19 .x6, .SD .x7 .x10 0#12,
   .SLLI .x10 .x10 4#6, .ADD .x10 .x18 .x10,
   .ADDI .x11 .x0 0#12, .ADDI .x12 .x0 0x00e#12]

private def openPhase1Salt5Block : List Instr :=
  [.LBU .x6 .x10 0#12, .ANDI .x6 .x6 0x01f#12, .ADD .x7 .x23 .x20, .SB .x7 .x6 0#12]

private def openCopyByteBody : List Instr :=
  [.LBU .x6 .x10 0#12, .SB .x25 .x6 0#12,
   .ADDI .x10 .x10 1#12, .ADDI .x25 .x25 1#12, .ADDI .x11 .x11 1#12]

private def openPhase2InitBlock : List Instr :=
  [.ADDI .x20 .x0 0#12,
   .ADDI .x21 .x0 4#12, .SLLI .x21 .x21 0x0b#6, .SLLI .x21 .x21 0x0b#6,
   .ADDI .x22 .x27 0#12,
   .ADDI .x28 .x0 2#12, .SLLI .x28 .x28 0x0b#6, .ADDI .x28 .x28 0x100#12,
   .SLLI .x28 .x28 0x0b#6, .SLLI .x28 .x28 0x0b#6, .ADDI .x29 .x0 0#12,
   .ADDI .x30 .x0 2#12, .SLLI .x30 .x30 0x0b#6, .ADDI .x30 .x30 0x1c0#12,
   .SLLI .x30 .x30 0x0b#6, .SLLI .x30 .x30 0x0b#6, .ADDI .x31 .x0 0#12]

private def openPhase2LevelStartBlock : List Instr :=
  [.ADDI .x10 .x0 0#12, .ADDI .x11 .x0 0#12]

private def openPhase2LoadBlock : List Instr :=
  [.SLLI .x6 .x10 3#6, .ADD .x6 .x19 .x6, .LD .x12 .x6 0#12, .ANDI .x7 .x12 1#12]

private def openPhase2PairCheckBlock : List Instr :=
  [.LD .x14 .x6 8#12, .ADDI .x15 .x12 1#12]

private def openPhase2SibAddrBlock : List Instr :=
  [.XORI .x13 .x12 1#12, .ADD .x13 .x21 .x13, .SLLI .x13 .x13 5#6,
   .ADD .x13 .x9 .x13, .ADDI .x14 .x0 0x011#12]

private def openCopy32Block (dst cnt : Reg) : List Instr :=
  [.LD .x6 .x13 0#12, .SD dst .x6 0#12,
   .LD .x6 .x13 8#12, .SD dst .x6 8#12,
   .LD .x6 .x13 0x010#12, .SD dst .x6 0x010#12,
   .LD .x6 .x13 0x018#12, .SD dst .x6 0x018#12,
   .ADDI dst dst 0x020#12, .ADDI cnt cnt 1#12, .ADDI .x10 .x10 1#12]

private def openPhase2PushParentBlock : List Instr :=
  [.SRLI .x12 .x12 1#6, .SLLI .x6 .x11 3#6, .ADD .x6 .x19 .x6,
   .SD .x6 .x12 0#12, .ADDI .x11 .x11 1#12]

private def openPhase2LevelEndBlock : List Instr :=
  [.ADDI .x22 .x11 0#12, .SRLI .x21 .x21 1#6, .ADDI .x20 .x20 1#12]

private def openPhase3InitBlock : List Instr :=
  [.ADDI .x28 .x0 2#12, .SLLI .x28 .x28 0x0b#6, .ADDI .x28 .x28 0x100#12,
   .SLLI .x28 .x28 0x0b#6, .SLLI .x28 .x28 0x0b#6,
   .ADD .x24 .x23 .x27, .ADDI .x20 .x0 0#12]

private def openPhase3PreCopyBlock : List Instr :=
  [.SLLI .x6 .x20 5#6, .ADD .x10 .x28 .x6, .ADDI .x11 .x0 0#12, .ADDI .x12 .x0 0x01c#12]

private def openPhase3PostCopyBlock : List Instr :=
  [.SLLI .x6 .x20 5#6, .ADD .x10 .x28 .x6, .LD .x6 .x10 0x018#12,
   .SRLI .x6 .x6 0x20#6, .ANDI .x6 .x6 0x007#12, .SB .x24 .x6 0#12,
   .ADDI .x24 .x24 1#12, .ADDI .x20 .x20 1#12]

private def openPhase4InitBlock : List Instr :=
  [.ADDI .x22 .x0 0x011#12, .ADDI .x20 .x0 0#12]

private def openPhase4ChunkInitBlock : List Instr :=
  [.ADDI .x10 .x0 0#12, .ADDI .x11 .x0 1#12, .ADDI .x12 .x0 0#12, .ADDI .x13 .x0 0x00b#12]

private def openPhase4DigitBodyBlock : List Instr :=
  [.SLLI .x6 .x14 5#6, .ADD .x6 .x28 .x6, .LD .x6 .x6 0x018#12,
   .SRLI .x6 .x6 0x25#6, .ANDI .x6 .x6 0x01f#12,
   .MUL .x6 .x6 .x11, .ADD .x10 .x10 .x6, .MUL .x11 .x11 .x22, .ADDI .x12 .x12 1#12]

private def openPhase4Emit5InitBlock : List Instr :=
  [.SLTIU .x12 .x12 10#12, .ADDI .x13 .x0 5#12]

private def openPhase4Emit5BodyBlock : List Instr :=
  [.ANDI .x6 .x10 0x0ff#12, .SB .x25 .x6 0#12, .SRLI .x10 .x10 8#6,
   .ADDI .x25 .x25 1#12, .ADDI .x12 .x12 1#12]

private def openPhase4ChunkEndBlock : List Instr :=
  [.SB .x24 .x10 0#12, .ADDI .x24 .x24 1#12, .ADDI .x20 .x20 0x00b#12]

private def openPhase5aInitBlock : List Instr :=
  [.ADDI .x20 .x23 0#12, .ADDI .x10 .x0 0#12, .ADDI .x11 .x0 0#12, .ADDI .x12 .x0 8#12]

private def openPhase5aLoadBlock : List Instr :=
  [.LBU .x6 .x20 0#12, .SLL .x6 .x6 .x11, .OR .x10 .x10 .x6, .ADDI .x11 .x11 5#12]

private def openPhase5a3LoadBlock : List Instr :=
  [.LBU .x6 .x20 0#12, .SLL .x6 .x6 .x11, .OR .x10 .x10 .x6, .ADDI .x11 .x11 3#12]

private def openD1TailBodyBlock : List Instr :=
  [.SLLI .x6 .x20 5#6, .ADD .x6 .x28 .x6, .LD .x6 .x6 0x018#12, .SRLI .x6 .x6 0x23#6, .ANDI .x6 .x6 0x07f#12,
   .SB .x25 .x6 0#12, .ADDI .x25 .x25 1#12, .ADDI .x20 .x20 1#12]

private def openD1StreamInitBlock : List Instr :=
  [.ADDI .x20 .x23 0#12, .ADD .x21 .x23 .x27, .ADDI .x10 .x0 0#12, .ADDI .x11 .x0 0#12, .ADDI .x12 .x0 8#12]

private def openD1HornerBody : List Instr :=
  [.LD .x6 .x14 0xff8#12, .ADDI .x14 .x14 0xfe0#12, .SRLI .x6 .x6 0x23#6, .ANDI .x6 .x6 0x07f#12,
   .MUL .x10 .x10 .x22, .ADD .x10 .x10 .x6, .ADDI .x12 .x12 0xfff#12]

private def openD1Emit11Body : List Instr :=
  [.ANDI .x6 .x10 0x0ff#12, .SB .x25 .x6 0#12, .SRLI .x10 .x10 8#6, .SLLI .x6 .x11 0x38#6,
   .OR .x10 .x10 .x6, .SRLI .x11 .x11 8#6, .ADDI .x25 .x25 1#12, .ADDI .x12 .x12 1#12]

private def openD1ChunkPreBlock : List Instr :=
  [.SLLI .x6 .x20 5#6, .ADD .x14 .x28 .x6, .ADDI .x14 .x14 0x1e0#12, .ADDI .x10 .x0 0#12, .ADDI .x12 .x0 0x00a#12]

private def openD1ChunkMidBlock : List Instr :=
  [.ADDI .x15 .x10 0#12, .ADDI .x10 .x0 0#12, .ADDI .x12 .x0 5#12]

private def openD1CombineBlock : List Instr :=
  [.MUL .x6 .x16 .x15, .MULHU .x7 .x16 .x15, .ADD .x10 .x6 .x10, .SLTU .x6 .x10 .x6, .ADD .x11 .x7 .x6,
   .ADDI .x12 .x0 0#12, .ADDI .x13 .x0 0x00b#12]

private def openD1ChunkEndBlock : List Instr :=
  [.SB .x24 .x10 0#12, .ADDI .x24 .x24 1#12, .ADDI .x20 .x20 0x00f#12]

private def openD1InitBlock : List Instr :=
  [.ADDI .x22 .x0 0x043#12, .ADDI .x16 .x0 0x141#12, .SLLI .x16 .x16 0x0b#6, .ADDI .x16 .x16 0x728#12,
   .SLLI .x16 .x16 0x0b#6, .ADDI .x16 .x16 0x633#12, .ADDI .x20 .x0 0#12, .ADDI .x6 .x0 0x00f#12,
   .REMU .x7 .x29 .x6, .SUB .x21 .x29 .x7]

private def openPhase5aEmitBlock : List Instr :=
  [.ANDI .x6 .x10 0x0ff#12, .SB .x25 .x6 0#12, .SRLI .x10 .x10 8#6,
   .ADDI .x11 .x11 0xff8#12, .ADDI .x25 .x25 1#12]

private def openPhase5aFlushBlock : List Instr :=
  [.ANDI .x6 .x10 0x0ff#12, .SB .x25 .x6 0#12, .ADDI .x25 .x25 1#12]

private def openPhase5bInitBlock : List Instr :=
  [.ADDI .x30 .x0 2#12, .SLLI .x30 .x30 0x0b#6, .ADDI .x30 .x30 0x1c0#12,
   .SLLI .x30 .x30 0x0b#6, .SLLI .x30 .x30 0x0b#6, .ADDI .x20 .x0 0#12]

private def openPhase5bPreCopyBlock : List Instr :=
  [.SLLI .x6 .x20 5#6, .ADD .x10 .x30 .x6, .ADDI .x11 .x0 0#12, .ADDI .x12 .x0 0x01f#12]

private def openFinalHaltBlock : List Instr :=
  [.SUB .x11 .x25 .x26, .ADDI .x5 .x0 1#12, .ADDI .x10 .x0 0#12]

private theorem open_block_matches (base : Nat) (blk : List Instr)
    (h : base + blk.length ≤ 329)
    (hall : ∀ i : Fin blk.length,
      decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨base + i.val, by omega⟩) =
        some (.base blk[i.val])) :
    BlockMatches CommitGolf.Artifact.openingCode base blk := ⟨h, hall⟩

section OpenDecode
set_option exponentiation.threshold 2048
set_option maxRecDepth 8000

private theorem obm_prologue : BlockMatches CommitGolf.Artifact.openingCode 0 openPrologueBlock :=
  open_block_matches 0 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_5_bne : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨5, by decide⟩) = some (.base (.BNE .x27 .x0 0x0014#13)) := rfl
private theorem obm_empty_halt : BlockMatches CommitGolf.Artifact.openingCode 6 openEmptyHaltBlock :=
  open_block_matches 6 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_9_ecall : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨9, by decide⟩) = some (.base .ECALL) := rfl
private theorem obm_p1_init : BlockMatches CommitGolf.Artifact.openingCode 10 openPhase1InitBlock :=
  open_block_matches 10 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem obm_p1_pre : BlockMatches CommitGolf.Artifact.openingCode 25 openPhase1PreBlock :=
  open_block_matches 25 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem obm_p1_copy : BlockMatches CommitGolf.Artifact.openingCode 34 openCopyByteBody :=
  open_block_matches 34 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_34_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨39, by decide⟩) = some (.base (.BLTU .x11 .x12 0x1fec#13)) := rfl
private theorem obm_p1_salt5 : BlockMatches CommitGolf.Artifact.openingCode 40 openPhase1Salt5Block :=
  open_block_matches 40 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_35_inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨44, by decide⟩) = some (.base (.ADDI .x20 .x20 1#12)) := rfl
private theorem odm_36_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨45, by decide⟩) = some (.base (.BLTU .x20 .x27 0x1fb0#13)) := rfl
private theorem obm_p2_init : BlockMatches CommitGolf.Artifact.openingCode 46 openPhase2InitBlock :=
  open_block_matches 46 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_54_x6 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨63, by decide⟩) = some (.base (.ADDI .x6 .x0 0x018#12)) := rfl
private theorem odm_55_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨64, by decide⟩) = some (.base (.BGEU .x20 .x6 0x00dc#13)) := rfl
private theorem obm_p2_lvl_start : BlockMatches CommitGolf.Artifact.openingCode 65 openPhase2LevelStartBlock :=
  open_block_matches 65 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_58_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨67, by decide⟩) = some (.base (.BGEU .x10 .x22 0x00c0#13)) := rfl
private theorem obm_p2_load : BlockMatches CommitGolf.Artifact.openingCode 68 openPhase2LoadBlock :=
  open_block_matches 68 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_63_bne : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨72, by decide⟩) = some (.base (.BNE .x7 .x0 0x0020#13)) := rfl
private theorem odm_64_inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨73, by decide⟩) = some (.base (.ADDI .x13 .x10 1#12)) := rfl
private theorem odm_65_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨74, by decide⟩) = some (.base (.BGEU .x13 .x22 0x0018#13)) := rfl
private theorem obm_p2_pairchk : BlockMatches CommitGolf.Artifact.openingCode 75 openPhase2PairCheckBlock :=
  open_block_matches 75 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_68_bne : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨77, by decide⟩) = some (.base (.BNE .x14 .x15 0x000c#13)) := rfl
private theorem odm_69_inc2 : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨78, by decide⟩) = some (.base (.ADDI .x10 .x10 2#12)) := rfl
private theorem odm_70_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨79, by decide⟩) = some (.base (.JAL .x0 0x000078#21)) := rfl
private theorem obm_p2_sibaddr : BlockMatches CommitGolf.Artifact.openingCode 80 openPhase2SibAddrBlock :=
  open_block_matches 80 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_76_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨85, by decide⟩) = some (.base (.BGEU .x20 .x14 0x0034#13)) := rfl
private theorem obm_p2_copy_low : BlockMatches CommitGolf.Artifact.openingCode 86 (openCopy32Block .x28 .x29) :=
  open_block_matches 86 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_88_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨97, by decide⟩) = some (.base (.JAL .x0 0x000030#21)) := rfl
private theorem obm_p2_copy_cap : BlockMatches CommitGolf.Artifact.openingCode 98 (openCopy32Block .x30 .x31) :=
  open_block_matches 98 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem obm_p2_push : BlockMatches CommitGolf.Artifact.openingCode 109 openPhase2PushParentBlock :=
  open_block_matches 109 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_105_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨114, by decide⟩) = some (.base (.JAL .x0 0x1fff44#21)) := rfl
private theorem obm_p2_lvl_end : BlockMatches CommitGolf.Artifact.openingCode 115 openPhase2LevelEndBlock :=
  open_block_matches 115 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_109_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨118, by decide⟩) = some (.base (.JAL .x0 0x1fff24#21)) := rfl
private theorem obm_p3_init : BlockMatches CommitGolf.Artifact.openingCode 119 openPhase3InitBlock :=
  open_block_matches 119 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_122_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨126, by decide⟩) = some (.base (.BGEU .x20 .x29 0x0050#13)) := rfl
private theorem obm_p3_pre : BlockMatches CommitGolf.Artifact.openingCode 127 openPhase3PreCopyBlock :=
  open_block_matches 127 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem obm_p3_copy : BlockMatches CommitGolf.Artifact.openingCode 131 openCopyByteBody :=
  open_block_matches 131 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_132_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨136, by decide⟩) = some (.base (.BLTU .x11 .x12 0x1fec#13)) := rfl
private theorem obm_p3_post : BlockMatches CommitGolf.Artifact.openingCode 137 openPhase3PostCopyBlock :=
  open_block_matches 137 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_141_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨145, by decide⟩) = some (.base (.JAL .x0 0x1fffb4#21)) := rfl
private theorem odm_146_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨146, by decide⟩) = some (.base (.JAL .x0 0x000130#21)) := rfl
private theorem obm_d1_init : BlockMatches CommitGolf.Artifact.openingCode 222 openD1InitBlock :=
  open_block_matches 222 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_144_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨148, by decide⟩) = some (.base (.BGEU .x20 .x29 0x0078#13)) := rfl
private theorem obm_p4_cinit : BlockMatches CommitGolf.Artifact.openingCode 149 openPhase4ChunkInitBlock :=
  open_block_matches 149 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_149_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨153, by decide⟩) = some (.base (.BGEU .x12 .x13 0x0034#13)) := rfl
private theorem odm_150_add : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨154, by decide⟩) = some (.base (.ADD .x14 .x20 .x12)) := rfl
private theorem odm_151_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨155, by decide⟩) = some (.base (.BGEU .x14 .x29 0x002c#13)) := rfl
private theorem obm_p4_digit : BlockMatches CommitGolf.Artifact.openingCode 156 openPhase4DigitBodyBlock :=
  open_block_matches 156 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_161_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨165, by decide⟩) = some (.base (.JAL .x0 0x1fffd0#21)) := rfl
private theorem obm_p4_e5init : BlockMatches CommitGolf.Artifact.openingCode 166 openPhase4Emit5InitBlock :=
  open_block_matches 166 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem obm_p4_e5body : BlockMatches CommitGolf.Artifact.openingCode 168 openPhase4Emit5BodyBlock :=
  open_block_matches 168 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_169_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨173, by decide⟩) = some (.base (.BLTU .x12 .x13 0x1fec#13)) := rfl
private theorem obm_p4_cend : BlockMatches CommitGolf.Artifact.openingCode 174 openPhase4ChunkEndBlock :=
  open_block_matches 174 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_173_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨177, by decide⟩) = some (.base (.JAL .x0 0x1fff8c#21)) := rfl
private theorem obm_p5a_init : BlockMatches CommitGolf.Artifact.openingCode 178 openPhase5aInitBlock :=
  open_block_matches 178 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_178_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨182, by decide⟩) = some (.base (.BGEU .x20 .x24 0x0034#13)) := rfl
private theorem obm_p5a_load : BlockMatches CommitGolf.Artifact.openingCode 183 openPhase5aLoadBlock :=
  open_block_matches 183 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_183_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨187, by decide⟩) = some (.base (.BLTU .x11 .x12 0x0018#13)) := rfl
private theorem obm_p5a_emit : BlockMatches CommitGolf.Artifact.openingCode 188 openPhase5aEmitBlock :=
  open_block_matches 188 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_189_inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨193, by decide⟩) = some (.base (.ADDI .x20 .x20 1#12)) := rfl
private theorem odm_190_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨194, by decide⟩) = some (.base (.JAL .x0 0x1fffd0#21)) := rfl
private theorem odm_191_beq : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨195, by decide⟩) = some (.base (.BEQ .x11 .x0 0x0010#13)) := rfl
private theorem obm_p5a_flush : BlockMatches CommitGolf.Artifact.openingCode 196 openPhase5aFlushBlock :=
  open_block_matches 196 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem obm_p5b_init : BlockMatches CommitGolf.Artifact.openingCode 199 openPhase5bInitBlock :=
  open_block_matches 199 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_201_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨205, by decide⟩) = some (.base (.BGEU .x20 .x31 0x0034#13)) := rfl
private theorem obm_p5b_pre : BlockMatches CommitGolf.Artifact.openingCode 206 openPhase5bPreCopyBlock :=
  open_block_matches 206 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem obm_p5b_copy : BlockMatches CommitGolf.Artifact.openingCode 210 openCopyByteBody :=
  open_block_matches 210 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_211_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨215, by decide⟩) = some (.base (.BLTU .x11 .x12 0x1fec#13)) := rfl
private theorem odm_212_inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨216, by decide⟩) = some (.base (.ADDI .x20 .x20 1#12)) := rfl
private theorem odm_213_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨217, by decide⟩) = some (.base (.JAL .x0 0x1fffd0#21)) := rfl
private theorem obm_final_halt : BlockMatches CommitGolf.Artifact.openingCode 218 openFinalHaltBlock :=
  open_block_matches 218 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odm_217_ecall : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨221, by decide⟩) = some (.base .ECALL) := rfl

private theorem od3_311_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨311, by decide⟩) = some (.base (.BGEU .x20 .x24 0x0034#13)) := rfl
private theorem ob3_load : BlockMatches CommitGolf.Artifact.openingCode 312 openPhase5a3LoadBlock :=
  open_block_matches 312 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem od3_316_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨316, by decide⟩) = some (.base (.BLTU .x11 .x12 0x0018#13)) := rfl
private theorem ob3_emit : BlockMatches CommitGolf.Artifact.openingCode 317 openPhase5aEmitBlock :=
  open_block_matches 317 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem od3_322_inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨322, by decide⟩) = some (.base (.ADDI .x20 .x20 1#12)) := rfl
private theorem od3_323_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨323, by decide⟩) = some (.base (.JAL .x0 0x1fffd0#21)) := rfl
private theorem od3_324_beq : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨324, by decide⟩) = some (.base (.BEQ .x11 .x0 0x0010#13)) := rfl
private theorem ob3_flush : BlockMatches CommitGolf.Artifact.openingCode 325 openPhase5aFlushBlock :=
  open_block_matches 325 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem od3_328_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨328, by decide⟩) = some (.base (.JAL .x0 0x1ffdfc#21)) := rfl

private theorem od5_292_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨292, by decide⟩) = some (.base (.BGEU .x20 .x21 0x0034#13)) := rfl
private theorem ob5_load : BlockMatches CommitGolf.Artifact.openingCode 293 openPhase5aLoadBlock :=
  open_block_matches 293 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem od5_297_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨297, by decide⟩) = some (.base (.BLTU .x11 .x12 0x0018#13)) := rfl
private theorem ob5_emit : BlockMatches CommitGolf.Artifact.openingCode 298 openPhase5aEmitBlock :=
  open_block_matches 298 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem od5_303_inc : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨303, by decide⟩) = some (.base (.ADDI .x20 .x20 1#12)) := rfl
private theorem od5_304_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨304, by decide⟩) = some (.base (.JAL .x0 0x1fffd0#21)) := rfl
private theorem od5_305_beq : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨305, by decide⟩) = some (.base (.BEQ .x11 .x0 0x0010#13)) := rfl
private theorem ob5_flush : BlockMatches CommitGolf.Artifact.openingCode 306 openPhase5aFlushBlock :=
  open_block_matches 306 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem od5_309_li : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨309, by decide⟩) = some (.base (.ADDI .x10 .x0 0#12)) := rfl
private theorem od5_310_li : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨310, by decide⟩) = some (.base (.ADDI .x11 .x0 0#12)) := rfl

private theorem odt_277_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨277, by decide⟩) = some (.base (.BGEU .x20 .x29 0x0028#13)) := rfl
private theorem obt_body : BlockMatches CommitGolf.Artifact.openingCode 278 openD1TailBodyBlock :=
  open_block_matches 278 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odt_286_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨286, by decide⟩) = some (.base (.JAL .x0 0x1fffdc#21)) := rfl
private theorem obt_init : BlockMatches CommitGolf.Artifact.openingCode 287 openD1StreamInitBlock :=
  open_block_matches 287 _ (by decide) (fun i => by fin_cases i <;> rfl)

private theorem obh_238 : BlockMatches CommitGolf.Artifact.openingCode 238 openD1HornerBody :=
  open_block_matches 238 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odh_245_bne : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨238 + 7, by decide⟩) = some (.base (.BNE .x12 .x0 0x1fe4#13)) := rfl
private theorem obh_249 : BlockMatches CommitGolf.Artifact.openingCode 249 openD1HornerBody :=
  open_block_matches 249 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odh_256_bne : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨249 + 7, by decide⟩) = some (.base (.BNE .x12 .x0 0x1fe4#13)) := rfl

private theorem obe_body : BlockMatches CommitGolf.Artifact.openingCode 264 openD1Emit11Body :=
  open_block_matches 264 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem ode_272_bltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨272, by decide⟩) = some (.base (.BLTU .x12 .x13 0x1fe0#13)) := rfl

private theorem odc_232_bgeu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨232, by decide⟩) = some (.base (.BGEU .x20 .x21 0x00b4#13)) := rfl
private theorem obc_pre : BlockMatches CommitGolf.Artifact.openingCode 233 openD1ChunkPreBlock :=
  open_block_matches 233 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem obc_mid : BlockMatches CommitGolf.Artifact.openingCode 246 openD1ChunkMidBlock :=
  open_block_matches 246 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem obc_comb : BlockMatches CommitGolf.Artifact.openingCode 257 openD1CombineBlock :=
  open_block_matches 257 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem obc_end : BlockMatches CommitGolf.Artifact.openingCode 273 openD1ChunkEndBlock :=
  open_block_matches 273 _ (by decide) (fun i => by fin_cases i <;> rfl)
private theorem odc_276_jal : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨276, by decide⟩) = some (.base (.JAL .x0 0x1fff50#21)) := rfl

end OpenDecode

attribute [local irreducible] CommitGolf.Artifact.openingCode CommitGolf.Artifact.openingData

/-! ### Reusable Byte-Copy Loop Spec (Shared by Phases 1, 3, and 5b) -/

private theorem open_copy_bytes_loop {base b : Nat}
    (hbm : BlockMatches CommitGolf.Artifact.openingCode base openCopyByteBody)
    (hbltu_lt : base + 5 < 329)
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

private theorem open_copy32_spec (dst cnt : Reg) (hdc : (dst = .x28 ∧ cnt = .x29) ∨ (dst = .x30 ∧ cnt = .x31))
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
    simp only [openCopy32Block, List.length_cons, List.length_nil] at hi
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

/-! ### Phase 5b & Phase 6: Emit `31 * mHigh` Cap Sibling Bytes and Halt (`195..217`) -/

private theorem open_phase5b_loop (capSibs : List Digest) (preBytes : List Byte)
    (t rem : Nat) (hsum : t + rem = capSibs.length)
    (hcap_len : capSibs.length < 128)
    (hpre_len : preBytes.length + 31 * capSibs.length ≤ 48 * LENGTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 205))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 t)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length + 31 * t))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 OPEN_SCRATCH_CAP)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 capSibs.length)
    (hpre : ∀ j (hj : j < preBytes.length),
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j])
    (hdone : ∀ s (hs : s < t), ∀ b < 31,
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length + 31 * s + b)) =
        (capSibs[s]'(by omega)).extractLsb' (8 * b) 8)
    (hcap : ∀ s (hs : s < capSibs.length),
      readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) :
    OpenReachLe (193 * rem + 5) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧ e.cycles ≤ 193 * rem + 5 ∧
      (e.state.getReg .x11).toNat = preBytes.length + 31 * capSibs.length ∧
      (∀ j (hj : j < (preBytes ++ capSibs.flatMap (digestToBytes 31)).length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
          (preBytes ++ capSibs.flatMap (digestToBytes 31))[j])) := by
  have hM := o_mem_eq; have hL := o_len_eq
  induction rem generalizing t state with
  | zero =>
    have ht_eq : t = capSibs.length := by omega
    let sBr := execInstrBr state (.BGEU .x20 .x31 0x0034#13)
    let sHt := openFinalHaltBlock.foldl execInstrBr sBr
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 218) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 capSibs.length) = false :=
        o_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx31, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0034#13 = BitVec.ofNat 64 52 by decide, o_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hHt_pc : sHt.pc = BitVec.ofNat 64 (0x1000 + 4 * 221) := by
      rw [pc_foldl_linear openFinalHaltBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hHt_mem : ∀ a, sHt.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openFinalHaltBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hHt_x5 : sHt.getReg .x5 = 1 := by
      simp only [sHt, openFinalHaltBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_1, BitVec.zero_add]; rfl
    have hHt_x10 : sHt.getReg .x10 = 0 := by
      simp only [sHt, openFinalHaltBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]
    have hHt_x11 : sHt.getReg .x11 = BitVec.ofNat 64 (preBytes.length + 31 * capSibs.length) := by
      have hx25' : sBr.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length + 31 * capSibs.length) := by
        rw [getReg_execInstrBr_of_ne state _ .x25 (by decide), hx25, ht_eq]
      have hx26' : sBr.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE :=
        (getReg_execInstrBr_of_ne state _ .x26 (by decide)).trans hx26
      simp only [sHt, openFinalHaltBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx25', hx26']
      rw [o_ofNat_sub (by omega) (by unfold OPEN_PROOF_BASE; omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    rw [show 193 * 0 + 5 = 1 + (openFinalHaltBlock.length + 1) by rfl]
    apply openReachLe_single (.BGEU .x20 .x31 0x0034#13) (by decide) odm_201_bgeu (by simp) state hpc rfl
    apply openReachLe_linear openFinalHaltBlock obm_final_halt (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [openFinalHaltBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply openReachLe_halt (by decide) odm_217_ecall sHt hHt_pc hHt_x5 hHt_x10
    have hcy : blockCycles openFinalHaltBlock = 3 := rfl
    simp only [hcy, instructionCycles, Execution.charge, Nat.zero_add]
    refine ⟨trivial, trivial, by decide, ?_, ?_⟩
    · rw [hHt_x11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · intro j hj
      have hcap_bytes_len : (capSibs.flatMap (digestToBytes 31)).length = 31 * capSibs.length := by
        rw [List.length_flatMap]
        have hm : (capSibs.map fun d => (digestToBytes 31 d).length) = capSibs.map (fun _ => 31) :=
          List.map_congr_left fun _ _ => by simp [digestToBytes]
        rw [hm, o_list_sum_const]; omega
      by_cases hlt : j < preBytes.length
      · rw [List.getElem_append_left hlt, o_getByte_of_getMem_eq sHt state _ (hHt_mem _)]
        exact hpre j hlt
      · have hj2 : j - preBytes.length < (capSibs.flatMap (digestToBytes 31)).length := by
          rw [List.length_append] at hj; omega
        rw [List.getElem_append_right (by omega)]
        let s := (j - preBytes.length) / 31
        let b := (j - preBytes.length) % 31
        have hs : s < capSibs.length := by rw [hcap_bytes_len] at hj2; omega
        have hb : b < 31 := Nat.mod_lt _ (by decide)
        have hfm_elem : (capSibs.flatMap (digestToBytes 31))[j - preBytes.length]'hj2 =
            (capSibs[s]'hs).extractLsb' (8 * b) 8 := by
          -- Flatmap indexing over uniform 31-byte chunks
          have hgen : ∀ (ds : List Digest) (idx : Nat) (hidx : idx < (ds.flatMap (digestToBytes 31)).length),
              (ds.flatMap (digestToBytes 31))[idx]'hidx =
                (ds[idx / 31]'(by
                  rw [List.length_flatMap] at hidx
                  have hm : (ds.map fun d => (digestToBytes 31 d).length) = ds.map (fun _ => 31) :=
                    List.map_congr_left fun _ _ => by simp [digestToBytes]
                  rw [hm, o_list_sum_const] at hidx; omega)).extractLsb' (8 * (idx % 31)) 8 := by
            intro ds
            induction ds with
            | nil => intro idx hidx; simp at hidx
            | cons d rest ihds =>
              intro idx hidx
              simp only [List.flatMap_cons]
              by_cases h31 : idx < 31
              · rw [List.getElem_append_left (by simpa [digestToBytes] using h31)]
                simp only [digestToBytes, List.getElem_map, List.getElem_range,
                  Nat.div_eq_of_lt h31, List.getElem_cons_zero, Nat.mod_eq_of_lt h31]
              · rw [List.getElem_append_right (by simp [digestToBytes]; omega)]
                have hlen31 : (digestToBytes 31 d).length = 31 := by simp [digestToBytes]
                have hidx' : idx - 31 < (rest.flatMap (digestToBytes 31)).length := by
                  simp only [List.flatMap_cons, List.length_append, hlen31] at hidx; omega
                have hres := ihds (idx - 31) hidx'
                simp only [hlen31]
                rw [hres]
                have hdiv : idx / 31 = (idx - 31) / 31 + 1 := by omega
                have hmod : idx % 31 = (idx - 31) % 31 := by omega
                simp only [hdiv, hmod, List.getElem_cons_succ]
          exact hgen capSibs (j - preBytes.length) hj2
        rw [hfm_elem, o_getByte_of_getMem_eq sHt state _ (hHt_mem _)]
        have haddr : OPEN_PROOF_BASE + j = OPEN_PROOF_BASE + preBytes.length + 31 * s + b := by omega
        rw [haddr]
        exact hdone s (by omega) b hb
  | succ rem' ih =>
    let sBr := execInstrBr state (.BGEU .x20 .x31 0x0034#13)
    let sPre := openPhase5bPreCopyBlock.foldl execInstrBr sBr
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 206) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 capSibs.length) = true :=
        o_ult_of_lt (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx31, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * 210) := by
      rw [pc_foldl_linear openPhase5bPreCopyBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hPre_mem : ∀ a, sPre.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase5bPreCopyBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hPre_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x12] → sPre.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openPhase5bPreCopyBlock sBr r
        (reg_not_in_block openPhase5bPreCopyBlock [.x6, .x10, .x11, .x12] (by decide) r hr)).trans
        (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg]))
    have hPre_x10 : sPre.getReg .x10 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * t) := by
      have hx20' : sBr.getReg .x20 = BitVec.ofNat 64 t := (getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20
      have hx30' : sBr.getReg .x30 = BitVec.ofNat 64 OPEN_SCRATCH_CAP := (getReg_execInstrBr_of_ne state _ .x30 (by decide)).trans hx30
      simp only [sPre, openPhase5bPreCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx20', hx30',
        o_sh5, o_ofNat_shl, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hPre_x11 : sPre.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [sPre, openPhase5bPreCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hPre_x12 : sPre.getReg .x12 = BitVec.ofNat 64 31 := by
      simp only [sPre, openPhase5bPreCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_31, BitVec.zero_add]
    rw [show 193 * (rem' + 1) + 5 = 1 + (openPhase5bPreCopyBlock.length + (6 * 31 + (1 + (1 + (193 * rem' + 5))))) by
      change 193 * (rem' + 1) + 5 = 1 + (4 + (186 + (1 + (1 + (193 * rem' + 5))))); omega]
    apply openReachLe_single (.BGEU .x20 .x31 0x0034#13) (by decide) odm_201_bgeu (by simp) state hpc rfl
    apply openReachLe_linear openPhase5bPreCopyBlock obm_p5b_pre (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [openPhase5bPreCopyBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply open_copy_bytes_loop obm_p5b_copy (by decide) odm_211_bltu
      (OPEN_SCRATCH_CAP + 32 * t) (OPEN_PROOF_BASE + preBytes.length + 31 * t) 31 0 31
      (by decide) (by decide)
      (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_PROOF_BASE; omega)
      (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))
      sPre hPre_pc (by simpa using hPre_x10)
      (by simpa using (hPre_reg .x25 (by decide)).trans hx25) hPre_x11 hPre_x12
    intro sCp hCp_pc _hCp_x10 hCp_x25 hCp_reg hCp_bytes hCp_out hCp_mem
    let sInc := execInstrBr sCp (.ADDI .x20 .x20 1#12)
    let sJ := execInstrBr sInc (.JAL .x0 0x1fffd0#21)
    apply openReachLe_single (.ADDI .x20 .x20 1#12) (by decide) odm_212_inc (by simp) sCp hCp_pc rfl
    have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 217) := by
      simp only [sInc, execInstrBr, setPC_pc, hCp_pc, pc_add_4]
    apply openReachLe_single (.JAL .x0 0x1fffd0#21) (by decide) odm_213_jal (by simp) sInc hInc_pc rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 205) := by
      simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
      rw [show signExtend21 0x1fffd0#21 = BitVec.ofNat 64 (2 ^ 64 - 48) by decide, o_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hJ_mem : ∀ a, sJ.getMem a = sCp.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sInc _ a rfl).trans (getMem_execInstrBr_of_no_write sCp _ a rfl)
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (t + 1) := by
      rw [getReg_execInstrBr_of_ne sInc _ .x20 (by decide)]
      simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hCp_reg .x20 (by decide), hPre_reg .x20 (by decide), hx20, o_se12_1, o_ofNat_add]
    have hJ_x25 : sJ.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length + 31 * (t + 1)) := by
      rw [getReg_execInstrBr_of_ne sInc _ .x25 (by decide), getReg_execInstrBr_of_ne sCp _ .x25 (by decide), hCp_x25]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hJ_x26 : sJ.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE :=
      (getReg_execInstrBr_of_ne sInc _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sCp _ .x26 (by decide)).trans
        ((hCp_reg .x26 (by decide)).trans ((hPre_reg .x26 (by decide)).trans hx26)))
    have hJ_x30 : sJ.getReg .x30 = BitVec.ofNat 64 OPEN_SCRATCH_CAP :=
      (getReg_execInstrBr_of_ne sInc _ .x30 (by decide)).trans ((getReg_execInstrBr_of_ne sCp _ .x30 (by decide)).trans
        ((hCp_reg .x30 (by decide)).trans ((hPre_reg .x30 (by decide)).trans hx30)))
    have hJ_x31 : sJ.getReg .x31 = BitVec.ofNat 64 capSibs.length :=
      (getReg_execInstrBr_of_ne sInc _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sCp _ .x31 (by decide)).trans
        ((hCp_reg .x31 (by decide)).trans ((hPre_reg .x31 (by decide)).trans hx31)))
    refine openReachLe_mono (ih (t + 1) (by omega) sJ hJ_pc hJ_x20 hJ_x25 hJ_x26 hJ_x30 hJ_x31
      (fun j hj => by
        rw [o_getByte_of_getMem_eq sJ sCp _ (hJ_mem _),
            hCp_out (OPEN_PROOF_BASE + j) (by unfold OPEN_PROOF_BASE; omega) (Or.inl (by omega)),
            o_getByte_of_getMem_eq sPre state _ (hPre_mem _)]
        exact hpre j hj)
      (fun s hs b hb => by
        rw [o_getByte_of_getMem_eq sJ sCp _ (hJ_mem _)]
        by_cases hst : s = t
        · subst hst
          have hcb := hCp_bytes b hb
          simp only [Nat.add_zero] at hcb
          rw [hcb, o_getByte_of_getMem_eq sPre state _ (hPre_mem _),
              o_readBuffer_32_byte state (OPEN_SCRATCH_CAP + 32 * s) b (by omega), hcap s (by omega)]
        · rw [hCp_out (OPEN_PROOF_BASE + preBytes.length + 31 * s + b) (by unfold OPEN_PROOF_BASE; omega) (Or.inl (by omega)),
              o_getByte_of_getMem_eq sPre state _ (hPre_mem _)]
          exact hdone s (by omega) b hb)
      (fun s hs => by
        rw [read_digest_congr sJ state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
          (fun j hj => (hJ_mem _).trans ((hCp_mem (OPEN_SCRATCH_CAP + 32 * s + 8 * j) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH)
            (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_PROOF_BASE; omega)
            (by omega) (by omega) (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))).trans (hPre_mem _)))]
        exact hcap s hs)) le_rfl ?_
    intro e ⟨h1, h2, h3, h4, h5⟩
    have hcy : blockCycles openPhase5bPreCopyBlock = 4 := rfl
    have hlen_p : openPhase5bPreCopyBlock.length = 4 := rfl
    simp only [hcy, hlen_p, instructionCycles, Execution.charge, Nat.zero_add]
    exact ⟨h1, h2, by omega, h4, h5⟩

/-! ### Phase 5a: `pack5` Loop (`174..194`) -/

private theorem open_phase5a_loop (vals : List Nat) (hvals : ∀ v ∈ vals, v < 256)
    (capSibs : List Digest) (preBytes : List Byte)
    (hcap_len : capSibs.length < 128)
    (h5_len : vals.length ≤ 3 * LENGTH)
    (pos : Nat) (buf bits : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ 16)
    (hpos : pos ≤ vals.length)
    (hbuf_bound : preBytes.length + (pack5Loop (vals.drop pos) buf bits).length + 31 * capSibs.length ≤ 48 * LENGTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 182))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 buf)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 bits)
    (hx12 : state.getReg .x12 = 8#64)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos))
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 capSibs.length)
    (hpre : ∀ j (hj : j < preBytes.length),
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j])
    (h5bit : ∀ i (hi : i < vals.length),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i])
    (hcap : ∀ s (hs : s < capSibs.length),
      readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) :
    OpenReachLe (13 * (vals.length - pos) + 11 + (193 * capSibs.length + 5)) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles ≤ 8 * (vals.length - pos) + 5 * (pack5Loop (vals.drop pos) buf bits).length + 11 + (193 * capSibs.length + 5) ∧
      (e.state.getReg .x11).toNat =
        preBytes.length + (pack5Loop (vals.drop pos) buf bits).length + 31 * capSibs.length ∧
      (∀ j (hj : j < ((preBytes ++ pack5Loop (vals.drop pos) buf bits) ++ capSibs.flatMap (digestToBytes 31)).length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
          ((preBytes ++ pack5Loop (vals.drop pos) buf bits) ++ capSibs.flatMap (digestToBytes 31))[j])) := by
  have hM := o_mem_eq; have hL := o_len_eq
  -- Induct on `rem = vals.length - pos`
  suffices hgen : ∀ rem pos buf bits preBytes state,
      pos + rem = vals.length → bits < 8 → buf < 2 ^ 16 →
      preBytes.length + (pack5Loop (vals.drop pos) buf bits).length + 31 * capSibs.length ≤ 48 * LENGTH →
      state.pc = BitVec.ofNat 64 (0x1000 + 4 * 182) →
      state.getReg .x10 = BitVec.ofNat 64 buf →
      state.getReg .x11 = BitVec.ofNat 64 bits →
      state.getReg .x12 = 8#64 →
      state.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) →
      state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length) →
      state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) →
      state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE →
      state.getReg .x31 = BitVec.ofNat 64 capSibs.length →
      (∀ j (hj : j < preBytes.length), state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j]) →
      (∀ i (hi : i < vals.length), state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i]) →
      (∀ s (hs : s < capSibs.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) →
      OpenReachLe (13 * rem + 11 + (193 * capSibs.length + 5)) state (fun e =>
        e.exit = .success ∧ e.oracleCalls = 0 ∧
        e.cycles ≤ 8 * rem + 5 * (pack5Loop (vals.drop pos) buf bits).length + 11 + (193 * capSibs.length + 5) ∧
        (e.state.getReg .x11).toNat =
          preBytes.length + (pack5Loop (vals.drop pos) buf bits).length + 31 * capSibs.length ∧
        (∀ j (hj : j < ((preBytes ++ pack5Loop (vals.drop pos) buf bits) ++ capSibs.flatMap (digestToBytes 31)).length),
          e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
            ((preBytes ++ pack5Loop (vals.drop pos) buf bits) ++ capSibs.flatMap (digestToBytes 31))[j])) by
    exact hgen (vals.length - pos) pos buf bits preBytes state (by omega) hbits hbuf hbuf_bound
      hpc hx10 hx11 hx12 hx20 hx24 hx25 hx26 hx31 hpre h5bit hcap
  intro rem
  induction rem with
  | zero =>
    intro pos buf bits preBytes state hsum hbits hbuf hbd hpc hx10 hx11 hx12 hx20 hx24 hx25 hx26 hx31 hpre h5bit hcap
    have hdrop : vals.drop pos = [] := List.drop_eq_nil_of_le (by omega)
    let sBr := execInstrBr state (.BGEU .x20 .x24 0x0034#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 195) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos)) (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length)) = false :=
        o_ult_of_ge (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx24, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0034#13 = BitVec.ofNat 64 52 by decide, o_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    let sEq := execInstrBr sBr (.BEQ .x11 .x0 0x0010#13)
    have hEq_mem : ∀ a, sEq.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sBr _ a rfl).trans (hBr_mem a)
    -- Helper to finish Phase 5b from pc = 195
    have hgo5b : ∀ (s195 : MachineState) (outBytes : List Byte),
        s195.pc = BitVec.ofNat 64 (0x1000 + 4 * 199) →
        s195.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + outBytes.length) →
        s195.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE →
        s195.getReg .x31 = BitVec.ofNat 64 capSibs.length →
        outBytes.length + 31 * capSibs.length ≤ 48 * LENGTH →
        (∀ j (hj : j < outBytes.length), s195.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = outBytes[j]) →
        (∀ s (hs : s < capSibs.length), readBuffer s195 (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) →
        OpenReachLe (6 + (193 * capSibs.length + 5)) s195 (fun e =>
          e.exit = .success ∧ e.oracleCalls = 0 ∧
          e.cycles ≤ 6 + (193 * capSibs.length + 5) ∧
          (e.state.getReg .x11).toNat = outBytes.length + 31 * capSibs.length ∧
          (∀ j (hj : j < (outBytes ++ capSibs.flatMap (digestToBytes 31)).length),
            e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
              (outBytes ++ capSibs.flatMap (digestToBytes 31))[j])) := by
      intro s195 outBytes hpc195 hx25_195 hx26_195 hx31_195 hout_bd hout_bytes hcap195
      let sI := openPhase5bInitBlock.foldl execInstrBr s195
      have hI_pc : sI.pc = BitVec.ofNat 64 (0x1000 + 4 * 205) := by
        rw [pc_foldl_linear openPhase5bInitBlock s195 (by decide), hpc195, ← BitVec.ofNat_add]; rfl
      have hI_mem : ∀ a, sI.getMem a = s195.getMem a := fun a =>
        foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase5bInitBlock s195 a (by decide) (by simp)
      have hI_reg : ∀ r, r ∉ [.x20, .x30] → sI.getReg r = s195.getReg r := fun r hr =>
        foldl_execInstrBr_getReg_preserved openPhase5bInitBlock s195 r
          (reg_not_in_block openPhase5bInitBlock [.x20, .x30] (by decide) r hr)
      have hI_x20 : sI.getReg .x20 = BitVec.ofNat 64 0 := by
        simp only [sI, openPhase5bInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
      have hI_x30 : sI.getReg .x30 = BitVec.ofNat 64 OPEN_SCRATCH_CAP := by
        simp only [sI, openPhase5bInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
      rw [show 6 + (193 * capSibs.length + 5) = openPhase5bInitBlock.length + (193 * capSibs.length + 5) by rfl]
      apply openReachLe_linear openPhase5bInitBlock obm_p5b_init (by decide) (by decide) s195 hpc195
        (fun i hi => by simp only [openPhase5bInitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      refine openReachLe_mono (open_phase5b_loop capSibs outBytes 0 capSibs.length (by omega) hcap_len hout_bd
        sI hI_pc hI_x20 (by simpa using (hI_reg .x25 (by decide)).trans hx25_195)
        ((hI_reg .x26 (by decide)).trans hx26_195) hI_x30 ((hI_reg .x31 (by decide)).trans hx31_195)
        (fun j hj => (o_getByte_of_getMem_eq sI s195 _ (hI_mem _)).trans (hout_bytes j hj))
        (fun _ hs => absurd hs (Nat.not_lt_zero _))
        (fun s hs => (read_digest_congr sI s195 _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hI_mem _)).trans (hcap195 s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy : blockCycles openPhase5bInitBlock = 6 := rfl
      have hlen_i : openPhase5bInitBlock.length = 6 := rfl
      simp only [hcy, hlen_i, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩
    by_cases hbz : bits = 0
    · subst hbz
      have hEq_pc : sEq.pc = BitVec.ofNat 64 (0x1000 + 4 * 199) := by
        have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 0 := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
        simp only [sEq, execInstrBr, hx11', getReg_x0, hBr_pc]
        have heq0 : (BitVec.ofNat 64 0 == 0#64) = true := by decide
        simp only [heq0, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0010#13 = BitVec.ofNat 64 16 by decide, o_ofNat_add]
      refine openReachLe_mono (b1 := 1 + (1 + (6 + (193 * capSibs.length + 5)))) ?_ (by omega) (fun e hp => hp)
      apply openReachLe_single (.BGEU .x20 .x24 0x0034#13) (by decide) odm_178_bgeu (by simp) state hpc rfl
      apply openReachLe_single (.BEQ .x11 .x0 0x0010#13) (by decide) odm_191_beq (by simp) sBr hBr_pc rfl
      have hp5 : pack5Loop (vals.drop pos) buf 0 = [] := by rw [hdrop]; simp [pack5Loop]
      refine openReachLe_mono (hgo5b sEq preBytes hEq_pc
        ((getReg_execInstrBr_of_ne sBr _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x25 (by decide)).trans hx25))
        ((getReg_execInstrBr_of_ne sBr _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x26 (by decide)).trans hx26))
        ((getReg_execInstrBr_of_ne sBr _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x31 (by decide)).trans hx31))
        (by rw [hp5, List.length_nil, Nat.add_zero] at hbd; exact hbd)
        (fun j hj => (o_getByte_of_getMem_eq sEq state _ (hEq_mem _)).trans (hpre j hj))
        (fun s hs => (read_digest_congr sEq state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hEq_mem _)).trans (hcap s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      simp only [hp5, List.length_nil, Nat.add_zero, List.append_nil, instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩
    · have hEq_pc : sEq.pc = BitVec.ofNat 64 (0x1000 + 4 * 196) := by
        have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
        have hne0 : (BitVec.ofNat 64 bits == 0#64) = false := by
          simp only [beq_eq_false_iff_ne]
          exact o_bv64_ne (by omega) (by decide) hbz
        simp only [sEq, execInstrBr, hx11', getReg_x0, hBr_pc, hne0, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let sFl := openPhase5aFlushBlock.foldl execInstrBr sEq
      have hEq_x10 : sEq.getReg .x10 = BitVec.ofNat 64 buf :=
        (getReg_execInstrBr_of_ne sBr _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x10 (by decide)).trans hx10)
      have hEq_x25 : sEq.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) :=
        (getReg_execInstrBr_of_ne sBr _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x25 (by decide)).trans hx25)
      have hhp5 : pack5Loop (vals.drop pos) buf bits = [BitVec.ofNat 8 buf] := by rw [hdrop]; simp [pack5Loop, hbz]
      have hFl_val : ∀ (i : Nat) (hi : i < openPhase5aFlushBlock.length),
          memoryArgumentsValid ((openPhase5aFlushBlock.take i).foldl execInstrBr sEq) openPhase5aFlushBlock[i] = true := by
        intro i hi
        simp only [openPhase5aFlushBlock, List.length_cons, List.length_nil] at hi
        interval_cases i
        · rfl
        · simp only [openPhase5aFlushBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hEq_x25, o_se12_0, o_bv64_add_zero]
          exact o_accessValid_1 _ (by rw [hhp5, List.length_singleton] at hbd; unfold OPEN_PROOF_BASE; omega)
        · rfl
      have hFl_pc : sFl.pc = BitVec.ofNat 64 (0x1000 + 4 * 199) := by
        rw [pc_foldl_linear openPhase5aFlushBlock sEq (by decide), hEq_pc, ← BitVec.ofNat_add]; rfl
      have hFl_reg : ∀ r, r ∉ [.x6, .x25] → sFl.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved openPhase5aFlushBlock sEq r
          (reg_not_in_block openPhase5aFlushBlock [.x6, .x25] (by decide) r hr)).trans
          ((getReg_execInstrBr_of_ne sBr _ r (by simp [instrDestReg])).trans (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])))
      have hFl_x25 : sFl.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + (preBytes ++ [BitVec.ofNat 8 buf]).length) := by
        simp only [sFl, openPhase5aFlushBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEq_x25, o_se12_1, o_ofNat_add, List.length_append, List.length_singleton]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hFl_mem : ∀ a, sFl.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf)).getMem a := by
        intro a
        have htrunc : (BitVec.ofNat 64 buf &&& BitVec.ofNat 64 255).truncate 8 = BitVec.ofNat 8 buf := by
          change (BitVec.ofNat 64 buf &&& BitVec.ofNat 64 (2 ^ 8 - 1)).truncate 8 = _
          rw [o_ofNat_and_pow2 buf 8 (by decide), o_truncate8_ofNat]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
        simp only [sFl, openPhase5aFlushBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEq_x10, hEq_x25, o_se12_0, o_se12_ff, o_bv64_add_zero, htrunc]
        exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hEq_mem]) _ _ a
      rw [show 13 * 0 + 11 + (193 * capSibs.length + 5) = 1 + (1 + (openPhase5aFlushBlock.length + (6 + (193 * capSibs.length + 5)))) by
        change 11 + (193 * capSibs.length + 5) = 1 + (1 + (3 + (6 + (193 * capSibs.length + 5)))); omega]
      apply openReachLe_single (.BGEU .x20 .x24 0x0034#13) (by decide) odm_178_bgeu (by simp) state hpc rfl
      apply openReachLe_single (.BEQ .x11 .x0 0x0010#13) (by decide) odm_191_beq (by simp) sBr hBr_pc rfl
      apply openReachLe_linear openPhase5aFlushBlock obm_p5a_flush (by decide) (by decide) sEq hEq_pc hFl_val
      refine openReachLe_mono (hgo5b sFl (preBytes ++ [BitVec.ofNat 8 buf]) hFl_pc hFl_x25
        ((hFl_reg .x26 (by decide)).trans hx26) ((hFl_reg .x31 (by decide)).trans hx31)
        (by rw [hhp5, List.length_singleton] at hbd; simp only [List.length_append, List.length_singleton]; exact hbd)
        (fun j hj => by
          rw [o_getByte_of_getMem_eq sFl _ _ (hFl_mem _)]
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < preBytes.length
          · rw [List.getElem_append_left hlt, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + j) (OPEN_PROOF_BASE + preBytes.length) _
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hhp5, List.length_singleton] at hbd; unfold OPEN_PROOF_BASE; omega) (by omega)]
            exact hpre j hlt
          · have hjeq : j = preBytes.length := by omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, o_setByte_getByte_eq])
        (fun s hs => by
          rw [read_digest_congr sFl state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
            (fun j hj => (hFl_mem _).trans (o_setByte_getMem_of_region_disj state (OPEN_SCRATCH_CAP + 32 * s + 8 * j)
              (OPEN_PROOF_BASE + preBytes.length) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH) _
              (by unfold OPEN_SCRATCH_CAP; omega) (by rw [hhp5, List.length_singleton] at hbd; unfold OPEN_PROOF_BASE; omega)
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hhp5, List.length_singleton] at hbd; omega)
              (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))))]
          exact hcap s hs)) le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy : blockCycles openPhase5aFlushBlock = 3 := rfl
      have hlen_f : openPhase5aFlushBlock.length = 3 := rfl
      simp only [List.length_append, List.length_singleton] at h4
      simp only [hcy, hlen_f, instructionCycles, Execution.charge, Nat.zero_add]
      refine ⟨h1, h2, by omega, ?_, ?_⟩
      · rw [hhp5, List.length_singleton]; exact h4
      · simpa only [hhp5] using h5
  | succ rem' ih =>
    intro pos buf bits preBytes state hsum hbits hbuf hbd hpc hx10 hx11 hx12 hx20 hx24 hx25 hx26 hx31 hpre h5bit hcap
    have hpos_lt : pos < vals.length := by omega
    have hdrop : vals.drop pos = vals[pos] :: vals.drop (pos + 1) := List.drop_eq_getElem_cons hpos_lt
    have hv_lt : vals[pos] < 256 := hvals vals[pos] (List.getElem_mem hpos_lt)
    let buf' := buf ||| (vals[pos] <<< bits)
    let bits' := bits + 5
    have hsh_lt : vals[pos] <<< bits < 2 ^ 16 := by
      rw [Nat.shiftLeft_eq]
      have hp : 2 ^ bits ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul (show vals[pos] ≤ 255 by omega) hp
      omega
    have hbuf'_lt : buf' < 2 ^ 16 := Nat.or_lt_two_pow hbuf hsh_lt
    let sBr := execInstrBr state (.BGEU .x20 .x24 0x0034#13)
    let sLd := openPhase5aLoadBlock.foldl execInstrBr sBr
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 183) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos)) (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length)) = true :=
        o_ult_of_lt (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx24, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hLd_val : ∀ (i : Nat) (hi : i < openPhase5aLoadBlock.length),
        memoryArgumentsValid ((openPhase5aLoadBlock.take i).foldl execInstrBr sBr) openPhase5aLoadBlock[i] = true := by
      intro i hi
      simp only [openPhase5aLoadBlock, List.length_cons, List.length_nil] at hi
      interval_cases i
      · have hx20_br : sBr.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) :=
          (getReg_execInstrBr_of_ne state (.BGEU .x20 .x24 0x0034#13) .x20 (by decide)).trans hx20
        simp only [List.take_zero, List.foldl_nil, openPhase5aLoadBlock, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hx20_br, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by unfold OPEN_SCRATCH_5BIT; omega)
      · rfl
      · rfl
      · rfl
    have hLd_pc : sLd.pc = BitVec.ofNat 64 (0x1000 + 4 * 187) := by
      rw [pc_foldl_linear openPhase5aLoadBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hLd_mem : ∀ a, sLd.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase5aLoadBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hLd_reg : ∀ r, r ∉ [.x6, .x10, .x11] → sLd.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openPhase5aLoadBlock sBr r
        (reg_not_in_block openPhase5aLoadBlock [.x6, .x10, .x11] (by decide) r hr)).trans
        (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg]))
    have hLd_x10 : sLd.getReg .x10 = BitVec.ofNat 64 buf' := by
      have hx10' : sBr.getReg .x10 = BitVec.ofNat 64 buf := (getReg_execInstrBr_of_ne state _ .x10 (by decide)).trans hx10
      have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
      have hx20' : sBr.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) := (getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20
      have hgb : sBr.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos)) = BitVec.ofNat 8 vals[pos] :=
        (o_getByte_of_getMem_eq sBr state _ (hBr_mem _)).trans (h5bit pos hpos_lt)
      simp only [sLd, openPhase5aLoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx10', hx11', hx20', o_se12_0, o_bv64_add_zero, hgb, o_zeroExtend64_ofNat]
      have hb_nat : (BitVec.ofNat 8 vals[pos]).toNat = vals[pos] := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt]
      have hbits_nat : (BitVec.ofNat 64 bits).toNat % 64 = bits := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 64), Nat.mod_eq_of_lt (by omega : bits < 64)]
      rw [hb_nat, hbits_nat, o_ofNat_shl, ← Nat.shiftLeft_eq, o_ofNat_or buf (vals[pos] <<< bits) (by omega) (by omega)]
    have hLd_x11 : sLd.getReg .x11 = BitVec.ofNat 64 bits' := by
      have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
      simp only [sLd, openPhase5aLoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx11', o_se12_5, o_ofNat_add, bits']
    have hLd_x12 : sLd.getReg .x12 = 8#64 := (hLd_reg .x12 (by decide)).trans hx12
    let sB2 := execInstrBr sLd (.BLTU .x11 .x12 0x0018#13)
    by_cases hge : bits' ≥ 8
    · have hB2_pc : sB2.pc = BitVec.ofNat 64 (0x1000 + 4 * 188) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits') 8#64 = false := o_ult_of_ge (by omega) (by decide) hge
        simp only [sB2, execInstrBr, hLd_x11, hLd_x12, hLd_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      have hp5_step : pack5Loop (vals.drop pos) buf bits =
          BitVec.ofNat 8 buf' :: pack5Loop (vals.drop (pos + 1)) (buf' >>> 8) (bits' - 8) := by
        rw [hdrop]; dsimp only [pack5Loop, buf', bits']
        split_ifs
        · rfl
        · omega
      let sEm := openPhase5aEmitBlock.foldl execInstrBr sB2
      let sInc := execInstrBr sEm (.ADDI .x20 .x20 1#12)
      let sJ := execInstrBr sInc (.JAL .x0 0x1fffd0#21)
      have hB2_x10 : sB2.getReg .x10 = BitVec.ofNat 64 buf' := (getReg_execInstrBr_of_ne sLd _ .x10 (by decide)).trans hLd_x10
      have hB2_x11 : sB2.getReg .x11 = BitVec.ofNat 64 bits' := (getReg_execInstrBr_of_ne sLd _ .x11 (by decide)).trans hLd_x11
      have hB2_x25 : sB2.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) :=
        (getReg_execInstrBr_of_ne sLd _ .x25 (by decide)).trans ((hLd_reg .x25 (by decide)).trans hx25)
      have hB2_mem : ∀ a, sB2.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sLd _ a rfl).trans (hLd_mem a)
      have hEm_val : ∀ (i : Nat) (hi : i < openPhase5aEmitBlock.length),
          memoryArgumentsValid ((openPhase5aEmitBlock.take i).foldl execInstrBr sB2) openPhase5aEmitBlock[i] = true := by
        intro i hi
        simp only [openPhase5aEmitBlock, List.length_cons, List.length_nil] at hi
        interval_cases i
        · rfl
        · simp only [openPhase5aEmitBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hB2_x25, o_se12_0, o_bv64_add_zero]
          exact o_accessValid_1 _ (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
        · rfl
        · rfl
        · rfl
      have hEm_pc : sEm.pc = BitVec.ofNat 64 (0x1000 + 4 * 193) := by
        rw [pc_foldl_linear openPhase5aEmitBlock sB2 (by decide), hB2_pc, ← BitVec.ofNat_add]; rfl
      have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 194) := by
        simp only [sInc, execInstrBr, setPC_pc, hEm_pc, pc_add_4]
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 182) := by
        simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
        rw [show signExtend21 0x1fffd0#21 = BitVec.ofNat 64 (2 ^ 64 - 48) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hEm_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x25] → sEm.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved openPhase5aEmitBlock sB2 r
          (reg_not_in_block openPhase5aEmitBlock [.x6, .x10, .x11, .x25] (by decide) r hr)).trans
          ((getReg_execInstrBr_of_ne sLd _ r (by simp [instrDestReg])).trans
            (hLd_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))))
      have hEm_mem : ∀ a, sEm.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf')).getMem a := by
        intro a
        have htrunc : (BitVec.ofNat 64 buf' &&& BitVec.ofNat 64 255).truncate 8 = BitVec.ofNat 8 buf' := by
          change (BitVec.ofNat 64 buf' &&& BitVec.ofNat 64 (2 ^ 8 - 1)).truncate 8 = _
          rw [o_ofNat_and_pow2 buf' 8 (by decide), o_truncate8_ofNat]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x10, hB2_x25, o_se12_0, o_se12_ff, o_bv64_add_zero, htrunc]
        exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hB2_mem]) _ _ a
      have hJ_mem : ∀ a, sJ.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf')).getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sInc _ a rfl).trans ((getMem_execInstrBr_of_no_write sEm _ a rfl).trans (hEm_mem a))
      have hEm_x10 : sEm.getReg .x10 = BitVec.ofNat 64 (buf' >>> 8) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x10, o_sh8, o_ofNat_shr _ 8 (by omega : buf' < 2 ^ 64), Nat.shiftRight_eq_div_pow]
      have hEm_x11 : sEm.getReg .x11 = BitVec.ofNat 64 (bits' - 8) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x11, o_se12_m8, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [show bits' + (2 ^ 64 - 8) = (bits' - 8) + 2 ^ 64 by omega, Nat.add_mod_right]
      have hEm_x25 : sEm.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + (preBytes ++ [BitVec.ofNat 8 buf']).length) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x25, o_se12_1, o_ofNat_add, List.length_append, List.length_singleton]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + (pos + 1)) := by
        rw [getReg_execInstrBr_of_ne sInc _ .x20 (by decide)]
        simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEm_reg .x20 (by decide), hx20, o_se12_1, o_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      rw [show 13 * (rem' + 1) + 11 + (193 * capSibs.length + 5) =
        1 + (openPhase5aLoadBlock.length + (1 + (openPhase5aEmitBlock.length + (1 + (1 + (13 * rem' + 11 + (193 * capSibs.length + 5))))))) by
        change 13 * (rem' + 1) + 11 + (193 * capSibs.length + 5) = 1 + (4 + (1 + (5 + (1 + (1 + (13 * rem' + 11 + (193 * capSibs.length + 5))))))); omega]
      apply openReachLe_single (.BGEU .x20 .x24 0x0034#13) (by decide) odm_178_bgeu (by simp) state hpc rfl
      apply openReachLe_linear openPhase5aLoadBlock obm_p5a_load (by decide) (by decide) sBr hBr_pc hLd_val
      apply openReachLe_single (.BLTU .x11 .x12 0x0018#13) (by decide) odm_183_bltu (by simp) sLd hLd_pc rfl
      apply openReachLe_linear openPhase5aEmitBlock obm_p5a_emit (by decide) (by decide) sB2 hB2_pc hEm_val
      apply openReachLe_single (.ADDI .x20 .x20 1#12) (by decide) odm_189_inc (by simp) sEm hEm_pc rfl
      apply openReachLe_single (.JAL .x0 0x1fffd0#21) (by decide) odm_190_jal (by simp) sInc hInc_pc rfl
      refine openReachLe_mono (ih (pos + 1) (buf' >>> 8) (bits' - 8) (preBytes ++ [BitVec.ofNat 8 buf']) sJ
        (by omega) (by omega) (by rw [Nat.shiftRight_eq_div_pow]; omega)
        (by rw [hp5_step, List.length_cons] at hbd; simp only [List.length_append, List.length_singleton]; omega)
        hJ_pc
        ((getReg_execInstrBr_of_ne sInc _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x10 (by decide)).trans hEm_x10))
        ((getReg_execInstrBr_of_ne sInc _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x11 (by decide)).trans hEm_x11))
        ((getReg_execInstrBr_of_ne sInc _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x12 (by decide)).trans ((hEm_reg .x12 (by decide)).trans hx12)))
        hJ_x20
        ((getReg_execInstrBr_of_ne sInc _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x24 (by decide)).trans ((hEm_reg .x24 (by decide)).trans hx24)))
        ((getReg_execInstrBr_of_ne sInc _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x25 (by decide)).trans hEm_x25))
        ((getReg_execInstrBr_of_ne sInc _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x26 (by decide)).trans ((hEm_reg .x26 (by decide)).trans hx26)))
        ((getReg_execInstrBr_of_ne sInc _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x31 (by decide)).trans ((hEm_reg .x31 (by decide)).trans hx31)))
        (fun j hj => by
          rw [o_getByte_of_getMem_eq sJ _ _ (hJ_mem _)]
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < preBytes.length
          · rw [List.getElem_append_left hlt, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + j) (OPEN_PROOF_BASE + preBytes.length) _
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega) (by omega)]
            exact hpre j hlt
          · have hjeq : j = preBytes.length := by omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, o_setByte_getByte_eq])
        (fun i hi => by
          rw [o_getByte_of_getMem_eq sJ _ _ (hJ_mem _),
              o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + i) (OPEN_PROOF_BASE + preBytes.length) _
                (by unfold OPEN_SCRATCH_5BIT; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
                (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)]
          exact h5bit i hi)
        (fun s hs => by
          rw [read_digest_congr sJ state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
            (fun j hj => (hJ_mem _).trans (o_setByte_getMem_of_region_disj state (OPEN_SCRATCH_CAP + 32 * s + 8 * j)
              (OPEN_PROOF_BASE + preBytes.length) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH) _
              (by unfold OPEN_SCRATCH_CAP; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hp5_step, List.length_cons] at hbd; omega)
              (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))))]
          exact hcap s hs)) le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy1 : blockCycles openPhase5aLoadBlock = 4 := rfl
      have hcy2 : blockCycles openPhase5aEmitBlock = 5 := rfl
      have hlen1 : openPhase5aLoadBlock.length = 4 := rfl
      have hlen2 : openPhase5aEmitBlock.length = 5 := rfl
      have hlist : (preBytes ++ [BitVec.ofNat 8 buf']) ++ pack5Loop (vals.drop (pos + 1)) (buf' >>> 8) (bits' - 8) =
          preBytes ++ pack5Loop (vals.drop pos) buf bits := by
        rw [hp5_step, List.append_assoc, List.singleton_append]
      rw [hlist] at h5
      simp only [List.length_append, List.length_singleton] at h4
      simp only [hcy1, hcy2, hlen1, hlen2, instructionCycles, Execution.charge, Nat.zero_add]
      refine ⟨h1, h2, ?_, ?_, h5⟩
      · rw [hp5_step, List.length_cons]; omega
      · rw [hp5_step, List.length_cons]; omega
    · have hB2_pc : sB2.pc = BitVec.ofNat 64 (0x1000 + 4 * 193) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits') 8#64 = true := o_ult_of_lt (by omega) (by decide) (by omega)
        simp only [sB2, execInstrBr, hLd_x11, hLd_x12, hLd_pc, hult, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0018#13 = BitVec.ofNat 64 24 by decide, o_ofNat_add]
      have hp5_step : pack5Loop (vals.drop pos) buf bits = pack5Loop (vals.drop (pos + 1)) buf' bits' := by
        rw [hdrop]; dsimp only [pack5Loop, buf', bits']
        split_ifs
        · omega
        · rfl
      let sInc := execInstrBr sB2 (.ADDI .x20 .x20 1#12)
      let sJ := execInstrBr sInc (.JAL .x0 0x1fffd0#21)
      have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 194) := by
        simp only [sInc, execInstrBr, setPC_pc, hB2_pc, pc_add_4]
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 182) := by
        simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
        rw [show signExtend21 0x1fffd0#21 = BitVec.ofNat 64 (2 ^ 64 - 48) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hJ_mem : ∀ a, sJ.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sInc _ a rfl).trans
          ((getMem_execInstrBr_of_no_write sB2 _ a rfl).trans
            ((getMem_execInstrBr_of_no_write sLd _ a rfl).trans (hLd_mem a)))
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + (pos + 1)) := by
        have hB2_x20 : sB2.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) :=
          (getReg_execInstrBr_of_ne sLd (.BLTU .x11 .x12 0x0018#13) .x20 (by decide)).trans ((hLd_reg .x20 (by decide)).trans hx20)
        rw [getReg_execInstrBr_of_ne sInc _ .x20 (by decide)]
        simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x20, o_se12_1, o_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      refine openReachLe_mono (b1 := 1 + (openPhase5aLoadBlock.length + (1 + (1 + (1 + (13 * rem' + 11 + (193 * capSibs.length + 5)))))))
        ?_ (by change 1 + (4 + (1 + (1 + (1 + _)))) ≤ _; omega) (fun e hp => hp)
      apply openReachLe_single (.BGEU .x20 .x24 0x0034#13) (by decide) odm_178_bgeu (by simp) state hpc rfl
      apply openReachLe_linear openPhase5aLoadBlock obm_p5a_load (by decide) (by decide) sBr hBr_pc hLd_val
      apply openReachLe_single (.BLTU .x11 .x12 0x0018#13) (by decide) odm_183_bltu (by simp) sLd hLd_pc rfl
      apply openReachLe_single (.ADDI .x20 .x20 1#12) (by decide) odm_189_inc (by simp) sB2 hB2_pc rfl
      apply openReachLe_single (.JAL .x0 0x1fffd0#21) (by decide) odm_190_jal (by simp) sInc hInc_pc rfl
      refine openReachLe_mono (ih (pos + 1) buf' bits' preBytes sJ
        (by omega) (by omega) hbuf'_lt (by rw [← hp5_step]; exact hbd) hJ_pc
        ((getReg_execInstrBr_of_ne sInc _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x10 (by decide)).trans hLd_x10)))
        ((getReg_execInstrBr_of_ne sInc _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x11 (by decide)).trans hLd_x11)))
        ((getReg_execInstrBr_of_ne sInc _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x12 (by decide)).trans hLd_x12)))
        hJ_x20
        ((getReg_execInstrBr_of_ne sInc _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x24 (by decide)).trans ((hLd_reg .x24 (by decide)).trans hx24))))
        ((getReg_execInstrBr_of_ne sInc _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x25 (by decide)).trans ((hLd_reg .x25 (by decide)).trans hx25))))
        ((getReg_execInstrBr_of_ne sInc _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x26 (by decide)).trans ((hLd_reg .x26 (by decide)).trans hx26))))
        ((getReg_execInstrBr_of_ne sInc _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x31 (by decide)).trans ((hLd_reg .x31 (by decide)).trans hx31))))
        (fun j hj => (o_getByte_of_getMem_eq sJ state _ (hJ_mem _)).trans (hpre j hj))
        (fun i hi => (o_getByte_of_getMem_eq sJ state _ (hJ_mem _)).trans (h5bit i hi))
        (fun s hs => (read_digest_congr sJ state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hJ_mem _)).trans (hcap s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy1 : blockCycles openPhase5aLoadBlock = 4 := rfl
      rw [← hp5_step] at h3 h4 h5
      simp only [hcy1, instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩

/-! ### D1 Phase 5a, second stream: `pack3` loop (`311..328`), then `jal` to Phase 5b (`199`) -/

private theorem open_phase5a3_loop (vals : List Nat) (hvals : ∀ v ∈ vals, v < 256)
    (capSibs : List Digest) (preBytes : List Byte)
    (hcap_len : capSibs.length < 128)
    (h5_len : vals.length ≤ 3 * LENGTH)
    (pos : Nat) (buf bits : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ 16)
    (hpos : pos ≤ vals.length)
    (hbuf_bound : preBytes.length + (pack3Loop (vals.drop pos) buf bits).length + 31 * capSibs.length ≤ 48 * LENGTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 311))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 buf)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 bits)
    (hx12 : state.getReg .x12 = 8#64)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos))
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 capSibs.length)
    (hpre : ∀ j (hj : j < preBytes.length),
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j])
    (h5bit : ∀ i (hi : i < vals.length),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i])
    (hcap : ∀ s (hs : s < capSibs.length),
      readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) :
    OpenReachLe (13 * (vals.length - pos) + 12 + (193 * capSibs.length + 5)) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles ≤ 8 * (vals.length - pos) + 5 * (pack3Loop (vals.drop pos) buf bits).length + 12 + (193 * capSibs.length + 5) ∧
      (e.state.getReg .x11).toNat =
        preBytes.length + (pack3Loop (vals.drop pos) buf bits).length + 31 * capSibs.length ∧
      (∀ j (hj : j < ((preBytes ++ pack3Loop (vals.drop pos) buf bits) ++ capSibs.flatMap (digestToBytes 31)).length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
          ((preBytes ++ pack3Loop (vals.drop pos) buf bits) ++ capSibs.flatMap (digestToBytes 31))[j])) := by
  have hM := o_mem_eq; have hL := o_len_eq
  -- Induct on `rem = vals.length - pos`
  suffices hgen : ∀ rem pos buf bits preBytes state,
      pos + rem = vals.length → bits < 8 → buf < 2 ^ 16 →
      preBytes.length + (pack3Loop (vals.drop pos) buf bits).length + 31 * capSibs.length ≤ 48 * LENGTH →
      state.pc = BitVec.ofNat 64 (0x1000 + 4 * 311) →
      state.getReg .x10 = BitVec.ofNat 64 buf →
      state.getReg .x11 = BitVec.ofNat 64 bits →
      state.getReg .x12 = 8#64 →
      state.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) →
      state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length) →
      state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) →
      state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE →
      state.getReg .x31 = BitVec.ofNat 64 capSibs.length →
      (∀ j (hj : j < preBytes.length), state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j]) →
      (∀ i (hi : i < vals.length), state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i]) →
      (∀ s (hs : s < capSibs.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) →
      OpenReachLe (13 * rem + 12 + (193 * capSibs.length + 5)) state (fun e =>
        e.exit = .success ∧ e.oracleCalls = 0 ∧
        e.cycles ≤ 8 * rem + 5 * (pack3Loop (vals.drop pos) buf bits).length + 12 + (193 * capSibs.length + 5) ∧
        (e.state.getReg .x11).toNat =
          preBytes.length + (pack3Loop (vals.drop pos) buf bits).length + 31 * capSibs.length ∧
        (∀ j (hj : j < ((preBytes ++ pack3Loop (vals.drop pos) buf bits) ++ capSibs.flatMap (digestToBytes 31)).length),
          e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
            ((preBytes ++ pack3Loop (vals.drop pos) buf bits) ++ capSibs.flatMap (digestToBytes 31))[j])) by
    exact hgen (vals.length - pos) pos buf bits preBytes state (by omega) hbits hbuf hbuf_bound
      hpc hx10 hx11 hx12 hx20 hx24 hx25 hx26 hx31 hpre h5bit hcap
  intro rem
  induction rem with
  | zero =>
    intro pos buf bits preBytes state hsum hbits hbuf hbd hpc hx10 hx11 hx12 hx20 hx24 hx25 hx26 hx31 hpre h5bit hcap
    have hdrop : vals.drop pos = [] := List.drop_eq_nil_of_le (by omega)
    let sBr := execInstrBr state (.BGEU .x20 .x24 0x0034#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 324) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos)) (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length)) = false :=
        o_ult_of_ge (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx24, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0034#13 = BitVec.ofNat 64 52 by decide, o_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    let sEq := execInstrBr sBr (.BEQ .x11 .x0 0x0010#13)
    have hEq_mem : ∀ a, sEq.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sBr _ a rfl).trans (hBr_mem a)
    -- Helper to finish Phase 5b from pc = 195
    have hgo5b : ∀ (s195 : MachineState) (outBytes : List Byte),
        s195.pc = BitVec.ofNat 64 (0x1000 + 4 * 199) →
        s195.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + outBytes.length) →
        s195.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE →
        s195.getReg .x31 = BitVec.ofNat 64 capSibs.length →
        outBytes.length + 31 * capSibs.length ≤ 48 * LENGTH →
        (∀ j (hj : j < outBytes.length), s195.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = outBytes[j]) →
        (∀ s (hs : s < capSibs.length), readBuffer s195 (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) →
        OpenReachLe (6 + (193 * capSibs.length + 5)) s195 (fun e =>
          e.exit = .success ∧ e.oracleCalls = 0 ∧
          e.cycles ≤ 6 + (193 * capSibs.length + 5) ∧
          (e.state.getReg .x11).toNat = outBytes.length + 31 * capSibs.length ∧
          (∀ j (hj : j < (outBytes ++ capSibs.flatMap (digestToBytes 31)).length),
            e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
              (outBytes ++ capSibs.flatMap (digestToBytes 31))[j])) := by
      intro s195 outBytes hpc195 hx25_195 hx26_195 hx31_195 hout_bd hout_bytes hcap195
      let sI := openPhase5bInitBlock.foldl execInstrBr s195
      have hI_pc : sI.pc = BitVec.ofNat 64 (0x1000 + 4 * 205) := by
        rw [pc_foldl_linear openPhase5bInitBlock s195 (by decide), hpc195, ← BitVec.ofNat_add]; rfl
      have hI_mem : ∀ a, sI.getMem a = s195.getMem a := fun a =>
        foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase5bInitBlock s195 a (by decide) (by simp)
      have hI_reg : ∀ r, r ∉ [.x20, .x30] → sI.getReg r = s195.getReg r := fun r hr =>
        foldl_execInstrBr_getReg_preserved openPhase5bInitBlock s195 r
          (reg_not_in_block openPhase5bInitBlock [.x20, .x30] (by decide) r hr)
      have hI_x20 : sI.getReg .x20 = BitVec.ofNat 64 0 := by
        simp only [sI, openPhase5bInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
      have hI_x30 : sI.getReg .x30 = BitVec.ofNat 64 OPEN_SCRATCH_CAP := by
        simp only [sI, openPhase5bInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
      rw [show 6 + (193 * capSibs.length + 5) = openPhase5bInitBlock.length + (193 * capSibs.length + 5) by rfl]
      apply openReachLe_linear openPhase5bInitBlock obm_p5b_init (by decide) (by decide) s195 hpc195
        (fun i hi => by simp only [openPhase5bInitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      refine openReachLe_mono (open_phase5b_loop capSibs outBytes 0 capSibs.length (by omega) hcap_len hout_bd
        sI hI_pc hI_x20 (by simpa using (hI_reg .x25 (by decide)).trans hx25_195)
        ((hI_reg .x26 (by decide)).trans hx26_195) hI_x30 ((hI_reg .x31 (by decide)).trans hx31_195)
        (fun j hj => (o_getByte_of_getMem_eq sI s195 _ (hI_mem _)).trans (hout_bytes j hj))
        (fun _ hs => absurd hs (Nat.not_lt_zero _))
        (fun s hs => (read_digest_congr sI s195 _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hI_mem _)).trans (hcap195 s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy : blockCycles openPhase5bInitBlock = 6 := rfl
      have hlen_i : openPhase5bInitBlock.length = 6 := rfl
      simp only [hcy, hlen_i, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩
    have hgo328 : ∀ (s328 : MachineState) (outBytes : List Byte),
        s328.pc = BitVec.ofNat 64 (0x1000 + 4 * 328) →
        s328.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + outBytes.length) →
        s328.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE →
        s328.getReg .x31 = BitVec.ofNat 64 capSibs.length →
        outBytes.length + 31 * capSibs.length ≤ 48 * LENGTH →
        (∀ j (hj : j < outBytes.length), s328.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = outBytes[j]) →
        (∀ s (hs : s < capSibs.length), readBuffer s328 (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) →
        OpenReachLe (1 + (6 + (193 * capSibs.length + 5))) s328 (fun e =>
          e.exit = .success ∧ e.oracleCalls = 0 ∧
          e.cycles ≤ 1 + (6 + (193 * capSibs.length + 5)) ∧
          (e.state.getReg .x11).toNat = outBytes.length + 31 * capSibs.length ∧
          (∀ j (hj : j < (outBytes ++ capSibs.flatMap (digestToBytes 31)).length),
            e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
              (outBytes ++ capSibs.flatMap (digestToBytes 31))[j])) := by
      intro s328 outBytes hpc328 hx25_328 hx26_328 hx31_328 hout_bd hout_bytes hcap328
      let sJ0 := execInstrBr s328 (.JAL .x0 0x1ffdfc#21)
      have hJ0_pc : sJ0.pc = BitVec.ofNat 64 (0x1000 + 4 * 199) := by
        simp only [sJ0, execInstrBr, setPC_pc, hpc328]
        rw [show signExtend21 0x1ffdfc#21 = BitVec.ofNat 64 (2 ^ 64 - 516) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hJ0_mem : ∀ a, sJ0.getMem a = s328.getMem a := fun a => getMem_execInstrBr_of_no_write s328 _ a rfl
      apply openReachLe_single (.JAL .x0 0x1ffdfc#21) (by decide) od3_328_jal (by simp) s328 hpc328 rfl
      refine openReachLe_mono (hgo5b sJ0 outBytes hJ0_pc
        ((getReg_execInstrBr_of_ne s328 _ .x25 (by decide)).trans hx25_328)
        ((getReg_execInstrBr_of_ne s328 _ .x26 (by decide)).trans hx26_328)
        ((getReg_execInstrBr_of_ne s328 _ .x31 (by decide)).trans hx31_328)
        hout_bd
        (fun j hj => (o_getByte_of_getMem_eq sJ0 s328 _ (hJ0_mem _)).trans (hout_bytes j hj))
        (fun s hs => (read_digest_congr sJ0 s328 _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hJ0_mem _)).trans (hcap328 s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      simp only [instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩
    by_cases hbz : bits = 0
    · subst hbz
      have hEq_pc : sEq.pc = BitVec.ofNat 64 (0x1000 + 4 * 328) := by
        have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 0 := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
        simp only [sEq, execInstrBr, hx11', getReg_x0, hBr_pc]
        have heq0 : (BitVec.ofNat 64 0 == 0#64) = true := by decide
        simp only [heq0, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0010#13 = BitVec.ofNat 64 16 by decide, o_ofNat_add]
      refine openReachLe_mono (b1 := 1 + (1 + (1 + (6 + (193 * capSibs.length + 5))))) ?_ (by omega) (fun e hp => hp)
      apply openReachLe_single (.BGEU .x20 .x24 0x0034#13) (by decide) od3_311_bgeu (by simp) state hpc rfl
      apply openReachLe_single (.BEQ .x11 .x0 0x0010#13) (by decide) od3_324_beq (by simp) sBr hBr_pc rfl
      have hp5 : pack3Loop (vals.drop pos) buf 0 = [] := by rw [hdrop]; simp [pack3Loop]
      refine openReachLe_mono (hgo328 sEq preBytes hEq_pc
        ((getReg_execInstrBr_of_ne sBr _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x25 (by decide)).trans hx25))
        ((getReg_execInstrBr_of_ne sBr _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x26 (by decide)).trans hx26))
        ((getReg_execInstrBr_of_ne sBr _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x31 (by decide)).trans hx31))
        (by rw [hp5, List.length_nil, Nat.add_zero] at hbd; exact hbd)
        (fun j hj => (o_getByte_of_getMem_eq sEq state _ (hEq_mem _)).trans (hpre j hj))
        (fun s hs => (read_digest_congr sEq state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hEq_mem _)).trans (hcap s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      simp only [hp5, List.length_nil, Nat.add_zero, List.append_nil, instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩
    · have hEq_pc : sEq.pc = BitVec.ofNat 64 (0x1000 + 4 * 325) := by
        have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
        have hne0 : (BitVec.ofNat 64 bits == 0#64) = false := by
          simp only [beq_eq_false_iff_ne]
          exact o_bv64_ne (by omega) (by decide) hbz
        simp only [sEq, execInstrBr, hx11', getReg_x0, hBr_pc, hne0, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let sFl := openPhase5aFlushBlock.foldl execInstrBr sEq
      have hEq_x10 : sEq.getReg .x10 = BitVec.ofNat 64 buf :=
        (getReg_execInstrBr_of_ne sBr _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x10 (by decide)).trans hx10)
      have hEq_x25 : sEq.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) :=
        (getReg_execInstrBr_of_ne sBr _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x25 (by decide)).trans hx25)
      have hhp5 : pack3Loop (vals.drop pos) buf bits = [BitVec.ofNat 8 buf] := by rw [hdrop]; simp [pack3Loop, hbz]
      have hFl_val : ∀ (i : Nat) (hi : i < openPhase5aFlushBlock.length),
          memoryArgumentsValid ((openPhase5aFlushBlock.take i).foldl execInstrBr sEq) openPhase5aFlushBlock[i] = true := by
        intro i hi
        simp only [openPhase5aFlushBlock, List.length_cons, List.length_nil] at hi
        interval_cases i
        · rfl
        · simp only [openPhase5aFlushBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hEq_x25, o_se12_0, o_bv64_add_zero]
          exact o_accessValid_1 _ (by rw [hhp5, List.length_singleton] at hbd; unfold OPEN_PROOF_BASE; omega)
        · rfl
      have hFl_pc : sFl.pc = BitVec.ofNat 64 (0x1000 + 4 * 328) := by
        rw [pc_foldl_linear openPhase5aFlushBlock sEq (by decide), hEq_pc, ← BitVec.ofNat_add]; rfl
      have hFl_reg : ∀ r, r ∉ [.x6, .x25] → sFl.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved openPhase5aFlushBlock sEq r
          (reg_not_in_block openPhase5aFlushBlock [.x6, .x25] (by decide) r hr)).trans
          ((getReg_execInstrBr_of_ne sBr _ r (by simp [instrDestReg])).trans (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])))
      have hFl_x25 : sFl.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + (preBytes ++ [BitVec.ofNat 8 buf]).length) := by
        simp only [sFl, openPhase5aFlushBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEq_x25, o_se12_1, o_ofNat_add, List.length_append, List.length_singleton]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hFl_mem : ∀ a, sFl.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf)).getMem a := by
        intro a
        have htrunc : (BitVec.ofNat 64 buf &&& BitVec.ofNat 64 255).truncate 8 = BitVec.ofNat 8 buf := by
          change (BitVec.ofNat 64 buf &&& BitVec.ofNat 64 (2 ^ 8 - 1)).truncate 8 = _
          rw [o_ofNat_and_pow2 buf 8 (by decide), o_truncate8_ofNat]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
        simp only [sFl, openPhase5aFlushBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEq_x10, hEq_x25, o_se12_0, o_se12_ff, o_bv64_add_zero, htrunc]
        exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hEq_mem]) _ _ a
      rw [show 13 * 0 + 12 + (193 * capSibs.length + 5) = 1 + (1 + (openPhase5aFlushBlock.length + (1 + (6 + (193 * capSibs.length + 5))))) by
        change 12 + (193 * capSibs.length + 5) = 1 + (1 + (3 + (1 + (6 + (193 * capSibs.length + 5))))); omega]
      apply openReachLe_single (.BGEU .x20 .x24 0x0034#13) (by decide) od3_311_bgeu (by simp) state hpc rfl
      apply openReachLe_single (.BEQ .x11 .x0 0x0010#13) (by decide) od3_324_beq (by simp) sBr hBr_pc rfl
      apply openReachLe_linear openPhase5aFlushBlock ob3_flush (by decide) (by decide) sEq hEq_pc hFl_val
      refine openReachLe_mono (hgo328 sFl (preBytes ++ [BitVec.ofNat 8 buf]) hFl_pc hFl_x25
        ((hFl_reg .x26 (by decide)).trans hx26) ((hFl_reg .x31 (by decide)).trans hx31)
        (by rw [hhp5, List.length_singleton] at hbd; simp only [List.length_append, List.length_singleton]; exact hbd)
        (fun j hj => by
          rw [o_getByte_of_getMem_eq sFl _ _ (hFl_mem _)]
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < preBytes.length
          · rw [List.getElem_append_left hlt, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + j) (OPEN_PROOF_BASE + preBytes.length) _
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hhp5, List.length_singleton] at hbd; unfold OPEN_PROOF_BASE; omega) (by omega)]
            exact hpre j hlt
          · have hjeq : j = preBytes.length := by omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, o_setByte_getByte_eq])
        (fun s hs => by
          rw [read_digest_congr sFl state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
            (fun j hj => (hFl_mem _).trans (o_setByte_getMem_of_region_disj state (OPEN_SCRATCH_CAP + 32 * s + 8 * j)
              (OPEN_PROOF_BASE + preBytes.length) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH) _
              (by unfold OPEN_SCRATCH_CAP; omega) (by rw [hhp5, List.length_singleton] at hbd; unfold OPEN_PROOF_BASE; omega)
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hhp5, List.length_singleton] at hbd; omega)
              (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))))]
          exact hcap s hs)) le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy : blockCycles openPhase5aFlushBlock = 3 := rfl
      have hlen_f : openPhase5aFlushBlock.length = 3 := rfl
      simp only [List.length_append, List.length_singleton] at h4
      simp only [hcy, hlen_f, instructionCycles, Execution.charge, Nat.zero_add]
      refine ⟨h1, h2, by omega, ?_, ?_⟩
      · rw [hhp5, List.length_singleton]; exact h4
      · simpa only [hhp5] using h5
  | succ rem' ih =>
    intro pos buf bits preBytes state hsum hbits hbuf hbd hpc hx10 hx11 hx12 hx20 hx24 hx25 hx26 hx31 hpre h5bit hcap
    have hpos_lt : pos < vals.length := by omega
    have hdrop : vals.drop pos = vals[pos] :: vals.drop (pos + 1) := List.drop_eq_getElem_cons hpos_lt
    have hv_lt : vals[pos] < 256 := hvals vals[pos] (List.getElem_mem hpos_lt)
    let buf' := buf ||| (vals[pos] <<< bits)
    let bits' := bits + 3
    have hsh_lt : vals[pos] <<< bits < 2 ^ 16 := by
      rw [Nat.shiftLeft_eq]
      have hp : 2 ^ bits ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul (show vals[pos] ≤ 255 by omega) hp
      omega
    have hbuf'_lt : buf' < 2 ^ 16 := Nat.or_lt_two_pow hbuf hsh_lt
    let sBr := execInstrBr state (.BGEU .x20 .x24 0x0034#13)
    let sLd := openPhase5a3LoadBlock.foldl execInstrBr sBr
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 312) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos)) (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length)) = true :=
        o_ult_of_lt (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx24, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hLd_val : ∀ (i : Nat) (hi : i < openPhase5a3LoadBlock.length),
        memoryArgumentsValid ((openPhase5a3LoadBlock.take i).foldl execInstrBr sBr) openPhase5a3LoadBlock[i] = true := by
      intro i hi
      simp only [openPhase5a3LoadBlock, List.length_cons, List.length_nil] at hi
      interval_cases i
      · have hx20_br : sBr.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) :=
          (getReg_execInstrBr_of_ne state (.BGEU .x20 .x24 0x0034#13) .x20 (by decide)).trans hx20
        simp only [List.take_zero, List.foldl_nil, openPhase5a3LoadBlock, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hx20_br, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by unfold OPEN_SCRATCH_5BIT; omega)
      · rfl
      · rfl
      · rfl
    have hLd_pc : sLd.pc = BitVec.ofNat 64 (0x1000 + 4 * 316) := by
      rw [pc_foldl_linear openPhase5a3LoadBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hLd_mem : ∀ a, sLd.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase5a3LoadBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hLd_reg : ∀ r, r ∉ [.x6, .x10, .x11] → sLd.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openPhase5a3LoadBlock sBr r
        (reg_not_in_block openPhase5a3LoadBlock [.x6, .x10, .x11] (by decide) r hr)).trans
        (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg]))
    have hLd_x10 : sLd.getReg .x10 = BitVec.ofNat 64 buf' := by
      have hx10' : sBr.getReg .x10 = BitVec.ofNat 64 buf := (getReg_execInstrBr_of_ne state _ .x10 (by decide)).trans hx10
      have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
      have hx20' : sBr.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) := (getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20
      have hgb : sBr.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos)) = BitVec.ofNat 8 vals[pos] :=
        (o_getByte_of_getMem_eq sBr state _ (hBr_mem _)).trans (h5bit pos hpos_lt)
      simp only [sLd, openPhase5a3LoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx10', hx11', hx20', o_se12_0, o_bv64_add_zero, hgb, o_zeroExtend64_ofNat]
      have hb_nat : (BitVec.ofNat 8 vals[pos]).toNat = vals[pos] := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt]
      have hbits_nat : (BitVec.ofNat 64 bits).toNat % 64 = bits := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 64), Nat.mod_eq_of_lt (by omega : bits < 64)]
      rw [hb_nat, hbits_nat, o_ofNat_shl, ← Nat.shiftLeft_eq, o_ofNat_or buf (vals[pos] <<< bits) (by omega) (by omega)]
    have hLd_x11 : sLd.getReg .x11 = BitVec.ofNat 64 bits' := by
      have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
      simp only [sLd, openPhase5a3LoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx11', o_se12_3, o_ofNat_add, bits']
    have hLd_x12 : sLd.getReg .x12 = 8#64 := (hLd_reg .x12 (by decide)).trans hx12
    let sB2 := execInstrBr sLd (.BLTU .x11 .x12 0x0018#13)
    by_cases hge : bits' ≥ 8
    · have hB2_pc : sB2.pc = BitVec.ofNat 64 (0x1000 + 4 * 317) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits') 8#64 = false := o_ult_of_ge (by omega) (by decide) hge
        simp only [sB2, execInstrBr, hLd_x11, hLd_x12, hLd_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      have hp5_step : pack3Loop (vals.drop pos) buf bits =
          BitVec.ofNat 8 buf' :: pack3Loop (vals.drop (pos + 1)) (buf' >>> 8) (bits' - 8) := by
        rw [hdrop]; dsimp only [pack3Loop, buf', bits']
        split_ifs
        · rfl
        · omega
      let sEm := openPhase5aEmitBlock.foldl execInstrBr sB2
      let sInc := execInstrBr sEm (.ADDI .x20 .x20 1#12)
      let sJ := execInstrBr sInc (.JAL .x0 0x1fffd0#21)
      have hB2_x10 : sB2.getReg .x10 = BitVec.ofNat 64 buf' := (getReg_execInstrBr_of_ne sLd _ .x10 (by decide)).trans hLd_x10
      have hB2_x11 : sB2.getReg .x11 = BitVec.ofNat 64 bits' := (getReg_execInstrBr_of_ne sLd _ .x11 (by decide)).trans hLd_x11
      have hB2_x25 : sB2.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) :=
        (getReg_execInstrBr_of_ne sLd _ .x25 (by decide)).trans ((hLd_reg .x25 (by decide)).trans hx25)
      have hB2_mem : ∀ a, sB2.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sLd _ a rfl).trans (hLd_mem a)
      have hEm_val : ∀ (i : Nat) (hi : i < openPhase5aEmitBlock.length),
          memoryArgumentsValid ((openPhase5aEmitBlock.take i).foldl execInstrBr sB2) openPhase5aEmitBlock[i] = true := by
        intro i hi
        simp only [openPhase5aEmitBlock, List.length_cons, List.length_nil] at hi
        interval_cases i
        · rfl
        · simp only [openPhase5aEmitBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hB2_x25, o_se12_0, o_bv64_add_zero]
          exact o_accessValid_1 _ (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
        · rfl
        · rfl
        · rfl
      have hEm_pc : sEm.pc = BitVec.ofNat 64 (0x1000 + 4 * 322) := by
        rw [pc_foldl_linear openPhase5aEmitBlock sB2 (by decide), hB2_pc, ← BitVec.ofNat_add]; rfl
      have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 323) := by
        simp only [sInc, execInstrBr, setPC_pc, hEm_pc, pc_add_4]
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 311) := by
        simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
        rw [show signExtend21 0x1fffd0#21 = BitVec.ofNat 64 (2 ^ 64 - 48) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hEm_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x25] → sEm.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved openPhase5aEmitBlock sB2 r
          (reg_not_in_block openPhase5aEmitBlock [.x6, .x10, .x11, .x25] (by decide) r hr)).trans
          ((getReg_execInstrBr_of_ne sLd _ r (by simp [instrDestReg])).trans
            (hLd_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))))
      have hEm_mem : ∀ a, sEm.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf')).getMem a := by
        intro a
        have htrunc : (BitVec.ofNat 64 buf' &&& BitVec.ofNat 64 255).truncate 8 = BitVec.ofNat 8 buf' := by
          change (BitVec.ofNat 64 buf' &&& BitVec.ofNat 64 (2 ^ 8 - 1)).truncate 8 = _
          rw [o_ofNat_and_pow2 buf' 8 (by decide), o_truncate8_ofNat]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x10, hB2_x25, o_se12_0, o_se12_ff, o_bv64_add_zero, htrunc]
        exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hB2_mem]) _ _ a
      have hJ_mem : ∀ a, sJ.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf')).getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sInc _ a rfl).trans ((getMem_execInstrBr_of_no_write sEm _ a rfl).trans (hEm_mem a))
      have hEm_x10 : sEm.getReg .x10 = BitVec.ofNat 64 (buf' >>> 8) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x10, o_sh8, o_ofNat_shr _ 8 (by omega : buf' < 2 ^ 64), Nat.shiftRight_eq_div_pow]
      have hEm_x11 : sEm.getReg .x11 = BitVec.ofNat 64 (bits' - 8) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x11, o_se12_m8, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [show bits' + (2 ^ 64 - 8) = (bits' - 8) + 2 ^ 64 by omega, Nat.add_mod_right]
      have hEm_x25 : sEm.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + (preBytes ++ [BitVec.ofNat 8 buf']).length) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x25, o_se12_1, o_ofNat_add, List.length_append, List.length_singleton]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + (pos + 1)) := by
        rw [getReg_execInstrBr_of_ne sInc _ .x20 (by decide)]
        simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEm_reg .x20 (by decide), hx20, o_se12_1, o_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      rw [show 13 * (rem' + 1) + 12 + (193 * capSibs.length + 5) =
        1 + (openPhase5a3LoadBlock.length + (1 + (openPhase5aEmitBlock.length + (1 + (1 + (13 * rem' + 12 + (193 * capSibs.length + 5))))))) by
        change 13 * (rem' + 1) + 12 + (193 * capSibs.length + 5) = 1 + (4 + (1 + (5 + (1 + (1 + (13 * rem' + 12 + (193 * capSibs.length + 5))))))); omega]
      apply openReachLe_single (.BGEU .x20 .x24 0x0034#13) (by decide) od3_311_bgeu (by simp) state hpc rfl
      apply openReachLe_linear openPhase5a3LoadBlock ob3_load (by decide) (by decide) sBr hBr_pc hLd_val
      apply openReachLe_single (.BLTU .x11 .x12 0x0018#13) (by decide) od3_316_bltu (by simp) sLd hLd_pc rfl
      apply openReachLe_linear openPhase5aEmitBlock ob3_emit (by decide) (by decide) sB2 hB2_pc hEm_val
      apply openReachLe_single (.ADDI .x20 .x20 1#12) (by decide) od3_322_inc (by simp) sEm hEm_pc rfl
      apply openReachLe_single (.JAL .x0 0x1fffd0#21) (by decide) od3_323_jal (by simp) sInc hInc_pc rfl
      refine openReachLe_mono (ih (pos + 1) (buf' >>> 8) (bits' - 8) (preBytes ++ [BitVec.ofNat 8 buf']) sJ
        (by omega) (by omega) (by rw [Nat.shiftRight_eq_div_pow]; omega)
        (by rw [hp5_step, List.length_cons] at hbd; simp only [List.length_append, List.length_singleton]; omega)
        hJ_pc
        ((getReg_execInstrBr_of_ne sInc _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x10 (by decide)).trans hEm_x10))
        ((getReg_execInstrBr_of_ne sInc _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x11 (by decide)).trans hEm_x11))
        ((getReg_execInstrBr_of_ne sInc _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x12 (by decide)).trans ((hEm_reg .x12 (by decide)).trans hx12)))
        hJ_x20
        ((getReg_execInstrBr_of_ne sInc _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x24 (by decide)).trans ((hEm_reg .x24 (by decide)).trans hx24)))
        ((getReg_execInstrBr_of_ne sInc _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x25 (by decide)).trans hEm_x25))
        ((getReg_execInstrBr_of_ne sInc _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x26 (by decide)).trans ((hEm_reg .x26 (by decide)).trans hx26)))
        ((getReg_execInstrBr_of_ne sInc _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x31 (by decide)).trans ((hEm_reg .x31 (by decide)).trans hx31)))
        (fun j hj => by
          rw [o_getByte_of_getMem_eq sJ _ _ (hJ_mem _)]
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < preBytes.length
          · rw [List.getElem_append_left hlt, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + j) (OPEN_PROOF_BASE + preBytes.length) _
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega) (by omega)]
            exact hpre j hlt
          · have hjeq : j = preBytes.length := by omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, o_setByte_getByte_eq])
        (fun i hi => by
          rw [o_getByte_of_getMem_eq sJ _ _ (hJ_mem _),
              o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + i) (OPEN_PROOF_BASE + preBytes.length) _
                (by unfold OPEN_SCRATCH_5BIT; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
                (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)]
          exact h5bit i hi)
        (fun s hs => by
          rw [read_digest_congr sJ state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
            (fun j hj => (hJ_mem _).trans (o_setByte_getMem_of_region_disj state (OPEN_SCRATCH_CAP + 32 * s + 8 * j)
              (OPEN_PROOF_BASE + preBytes.length) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH) _
              (by unfold OPEN_SCRATCH_CAP; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hp5_step, List.length_cons] at hbd; omega)
              (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))))]
          exact hcap s hs)) le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy1 : blockCycles openPhase5a3LoadBlock = 4 := rfl
      have hcy2 : blockCycles openPhase5aEmitBlock = 5 := rfl
      have hlen1 : openPhase5a3LoadBlock.length = 4 := rfl
      have hlen2 : openPhase5aEmitBlock.length = 5 := rfl
      have hlist : (preBytes ++ [BitVec.ofNat 8 buf']) ++ pack3Loop (vals.drop (pos + 1)) (buf' >>> 8) (bits' - 8) =
          preBytes ++ pack3Loop (vals.drop pos) buf bits := by
        rw [hp5_step, List.append_assoc, List.singleton_append]
      rw [hlist] at h5
      simp only [List.length_append, List.length_singleton] at h4
      simp only [hcy1, hcy2, hlen1, hlen2, instructionCycles, Execution.charge, Nat.zero_add]
      refine ⟨h1, h2, ?_, ?_, h5⟩
      · rw [hp5_step, List.length_cons]; omega
      · rw [hp5_step, List.length_cons]; omega
    · have hB2_pc : sB2.pc = BitVec.ofNat 64 (0x1000 + 4 * 322) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits') 8#64 = true := o_ult_of_lt (by omega) (by decide) (by omega)
        simp only [sB2, execInstrBr, hLd_x11, hLd_x12, hLd_pc, hult, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0018#13 = BitVec.ofNat 64 24 by decide, o_ofNat_add]
      have hp5_step : pack3Loop (vals.drop pos) buf bits = pack3Loop (vals.drop (pos + 1)) buf' bits' := by
        rw [hdrop]; dsimp only [pack3Loop, buf', bits']
        split_ifs
        · omega
        · rfl
      let sInc := execInstrBr sB2 (.ADDI .x20 .x20 1#12)
      let sJ := execInstrBr sInc (.JAL .x0 0x1fffd0#21)
      have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 323) := by
        simp only [sInc, execInstrBr, setPC_pc, hB2_pc, pc_add_4]
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 311) := by
        simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
        rw [show signExtend21 0x1fffd0#21 = BitVec.ofNat 64 (2 ^ 64 - 48) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hJ_mem : ∀ a, sJ.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sInc _ a rfl).trans
          ((getMem_execInstrBr_of_no_write sB2 _ a rfl).trans
            ((getMem_execInstrBr_of_no_write sLd _ a rfl).trans (hLd_mem a)))
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + (pos + 1)) := by
        have hB2_x20 : sB2.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) :=
          (getReg_execInstrBr_of_ne sLd (.BLTU .x11 .x12 0x0018#13) .x20 (by decide)).trans ((hLd_reg .x20 (by decide)).trans hx20)
        rw [getReg_execInstrBr_of_ne sInc _ .x20 (by decide)]
        simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x20, o_se12_1, o_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      refine openReachLe_mono (b1 := 1 + (openPhase5a3LoadBlock.length + (1 + (1 + (1 + (13 * rem' + 12 + (193 * capSibs.length + 5)))))))
        ?_ (by change 1 + (4 + (1 + (1 + (1 + _)))) ≤ _; omega) (fun e hp => hp)
      apply openReachLe_single (.BGEU .x20 .x24 0x0034#13) (by decide) od3_311_bgeu (by simp) state hpc rfl
      apply openReachLe_linear openPhase5a3LoadBlock ob3_load (by decide) (by decide) sBr hBr_pc hLd_val
      apply openReachLe_single (.BLTU .x11 .x12 0x0018#13) (by decide) od3_316_bltu (by simp) sLd hLd_pc rfl
      apply openReachLe_single (.ADDI .x20 .x20 1#12) (by decide) od3_322_inc (by simp) sB2 hB2_pc rfl
      apply openReachLe_single (.JAL .x0 0x1fffd0#21) (by decide) od3_323_jal (by simp) sInc hInc_pc rfl
      refine openReachLe_mono (ih (pos + 1) buf' bits' preBytes sJ
        (by omega) (by omega) hbuf'_lt (by rw [← hp5_step]; exact hbd) hJ_pc
        ((getReg_execInstrBr_of_ne sInc _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x10 (by decide)).trans hLd_x10)))
        ((getReg_execInstrBr_of_ne sInc _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x11 (by decide)).trans hLd_x11)))
        ((getReg_execInstrBr_of_ne sInc _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x12 (by decide)).trans hLd_x12)))
        hJ_x20
        ((getReg_execInstrBr_of_ne sInc _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x24 (by decide)).trans ((hLd_reg .x24 (by decide)).trans hx24))))
        ((getReg_execInstrBr_of_ne sInc _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x25 (by decide)).trans ((hLd_reg .x25 (by decide)).trans hx25))))
        ((getReg_execInstrBr_of_ne sInc _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x26 (by decide)).trans ((hLd_reg .x26 (by decide)).trans hx26))))
        ((getReg_execInstrBr_of_ne sInc _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x31 (by decide)).trans ((hLd_reg .x31 (by decide)).trans hx31))))
        (fun j hj => (o_getByte_of_getMem_eq sJ state _ (hJ_mem _)).trans (hpre j hj))
        (fun i hi => (o_getByte_of_getMem_eq sJ state _ (hJ_mem _)).trans (h5bit i hi))
        (fun s hs => (read_digest_congr sJ state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hJ_mem _)).trans (hcap s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy1 : blockCycles openPhase5a3LoadBlock = 4 := rfl
      rw [← hp5_step] at h3 h4 h5
      simp only [hcy1, instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩

/-! ### D1 Phase 5a, first stream: `pack5` loop over `[x23, x21)` (`292..310`), then the `pack3` loop -/

private theorem open_phase5a5_loop (vals : List Nat) (hvals : ∀ v ∈ vals, v < 256)
    (capSibs : List Digest) (preBytes : List Byte)
    (hcap_len : capSibs.length < 128)
    (h5_len : vals.length ≤ 3 * LENGTH)
    (stop : Nat) (hstop : stop ≤ vals.length)
    (pos : Nat) (buf bits : Nat) (hbits : bits < 8) (hbuf : buf < 2 ^ 16)
    (hpos : pos ≤ stop)
    (hbuf_bound : preBytes.length + (pack5Loop ((vals.take stop).drop pos) buf bits).length + (pack3Loop (vals.drop stop) 0 0).length + 31 * capSibs.length ≤ 48 * LENGTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 292))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 buf)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 bits)
    (hx12 : state.getReg .x12 = 8#64)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + stop))
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 capSibs.length)
    (hpre : ∀ j (hj : j < preBytes.length),
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j])
    (h5bit : ∀ i (hi : i < vals.length),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i])
    (hcap : ∀ s (hs : s < capSibs.length),
      readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) :
    OpenReachLe (13 * (stop - pos) + 7 + (13 * (vals.length - stop) + 12 + (193 * capSibs.length + 5))) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles ≤ 8 * (stop - pos) + 5 * (pack5Loop ((vals.take stop).drop pos) buf bits).length + 7 + (8 * (vals.length - stop) + 5 * (pack3Loop (vals.drop stop) 0 0).length + 12 + (193 * capSibs.length + 5)) ∧
      (e.state.getReg .x11).toNat =
        preBytes.length + (pack5Loop ((vals.take stop).drop pos) buf bits).length + (pack3Loop (vals.drop stop) 0 0).length + 31 * capSibs.length ∧
      (∀ j (hj : j < (((preBytes ++ pack5Loop ((vals.take stop).drop pos) buf bits) ++ pack3Loop (vals.drop stop) 0 0) ++ capSibs.flatMap (digestToBytes 31)).length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
          (((preBytes ++ pack5Loop ((vals.take stop).drop pos) buf bits) ++ pack3Loop (vals.drop stop) 0 0) ++ capSibs.flatMap (digestToBytes 31))[j])) := by
  have hM := o_mem_eq; have hL := o_len_eq
  -- Induct on `rem = vals.length - pos`
  suffices hgen : ∀ rem pos buf bits preBytes state,
      pos + rem = stop → bits < 8 → buf < 2 ^ 16 →
      preBytes.length + (pack5Loop ((vals.take stop).drop pos) buf bits).length + (pack3Loop (vals.drop stop) 0 0).length + 31 * capSibs.length ≤ 48 * LENGTH →
      state.pc = BitVec.ofNat 64 (0x1000 + 4 * 292) →
      state.getReg .x10 = BitVec.ofNat 64 buf →
      state.getReg .x11 = BitVec.ofNat 64 bits →
      state.getReg .x12 = 8#64 →
      state.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) →
      state.getReg .x21 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + stop) →
      state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length) →
      state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) →
      state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE →
      state.getReg .x31 = BitVec.ofNat 64 capSibs.length →
      (∀ j (hj : j < preBytes.length), state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j]) →
      (∀ i (hi : i < vals.length), state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i]) →
      (∀ s (hs : s < capSibs.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) →
      OpenReachLe (13 * rem + 7 + (13 * (vals.length - stop) + 12 + (193 * capSibs.length + 5))) state (fun e =>
        e.exit = .success ∧ e.oracleCalls = 0 ∧
        e.cycles ≤ 8 * rem + 5 * (pack5Loop ((vals.take stop).drop pos) buf bits).length + 7 + (8 * (vals.length - stop) + 5 * (pack3Loop (vals.drop stop) 0 0).length + 12 + (193 * capSibs.length + 5)) ∧
        (e.state.getReg .x11).toNat =
          preBytes.length + (pack5Loop ((vals.take stop).drop pos) buf bits).length + (pack3Loop (vals.drop stop) 0 0).length + 31 * capSibs.length ∧
        (∀ j (hj : j < (((preBytes ++ pack5Loop ((vals.take stop).drop pos) buf bits) ++ pack3Loop (vals.drop stop) 0 0) ++ capSibs.flatMap (digestToBytes 31)).length),
          e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
            (((preBytes ++ pack5Loop ((vals.take stop).drop pos) buf bits) ++ pack3Loop (vals.drop stop) 0 0) ++ capSibs.flatMap (digestToBytes 31))[j])) by
    exact hgen (stop - pos) pos buf bits preBytes state (by omega) hbits hbuf hbuf_bound
      hpc hx10 hx11 hx12 hx20 hx21 hx24 hx25 hx26 hx31 hpre h5bit hcap
  intro rem
  induction rem with
  | zero =>
    intro pos buf bits preBytes state hsum hbits hbuf hbd hpc hx10 hx11 hx12 hx20 hx21 hx24 hx25 hx26 hx31 hpre h5bit hcap
    have hps : pos = stop := by omega
    rw [hps] at hx20
    have hdrop : (vals.take stop).drop pos = [] := List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    let sBr := execInstrBr state (.BGEU .x20 .x21 0x0034#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 305) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + stop)) (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + stop)) = false :=
        o_ult_of_ge (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx21, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0034#13 = BitVec.ofNat 64 52 by decide, o_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    let sEq := execInstrBr sBr (.BEQ .x11 .x0 0x0010#13)
    have hEq_mem : ∀ a, sEq.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sBr _ a rfl).trans (hBr_mem a)
    -- Re-init (309, 310), then the width-3 loop
    have hgoB : ∀ (s309 : MachineState) (outBytes : List Byte),
        s309.pc = BitVec.ofNat 64 (0x1000 + 4 * 309) →
        s309.getReg .x12 = 8#64 →
        s309.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + stop) →
        s309.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length) →
        s309.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + outBytes.length) →
        s309.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE →
        s309.getReg .x31 = BitVec.ofNat 64 capSibs.length →
        outBytes.length + (pack3Loop (vals.drop stop) 0 0).length + 31 * capSibs.length ≤ 48 * LENGTH →
        (∀ j (hj : j < outBytes.length), s309.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = outBytes[j]) →
        (∀ i (hi : i < vals.length), s309.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i]) →
        (∀ s (hs : s < capSibs.length), readBuffer s309 (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) →
        OpenReachLe (2 + (13 * (vals.length - stop) + 12 + (193 * capSibs.length + 5))) s309 (fun e =>
          e.exit = .success ∧ e.oracleCalls = 0 ∧
          e.cycles ≤ 2 + (8 * (vals.length - stop) + 5 * (pack3Loop (vals.drop stop) 0 0).length + 12 + (193 * capSibs.length + 5)) ∧
          (e.state.getReg .x11).toNat = outBytes.length + (pack3Loop (vals.drop stop) 0 0).length + 31 * capSibs.length ∧
          (∀ j (hj : j < ((outBytes ++ pack3Loop (vals.drop stop) 0 0) ++ capSibs.flatMap (digestToBytes 31)).length),
            e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
              ((outBytes ++ pack3Loop (vals.drop stop) 0 0) ++ capSibs.flatMap (digestToBytes 31))[j])) := by
      intro s309 outBytes hpc309 hx12_ hx20_ hx24_ hx25_ hx26_ hx31_ hbd_ hpre_ h5_ hcap_
      let sA := execInstrBr s309 (.ADDI .x10 .x0 0#12)
      let sB := execInstrBr sA (.ADDI .x11 .x0 0#12)
      have hA_pc : sA.pc = BitVec.ofNat 64 (0x1000 + 4 * 310) := by
        simp only [sA, execInstrBr, setPC_pc, hpc309, pc_add_4]
      have hB_pc : sB.pc = BitVec.ofNat 64 (0x1000 + 4 * 311) := by
        simp only [sB, execInstrBr, setPC_pc, hA_pc, pc_add_4]
      have hB_mem : ∀ a, sB.getMem a = s309.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sA _ a rfl).trans (getMem_execInstrBr_of_no_write s309 _ a rfl)
      have hB_x10 : sB.getReg .x10 = BitVec.ofNat 64 0 := by
        rw [getReg_execInstrBr_of_ne sA _ .x10 (by decide)]
        (simp only [sA, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
          o_se12_0, BitVec.zero_add]) <;> rfl
      have hB_x11 : sB.getReg .x11 = BitVec.ofNat 64 0 := by
        (simp only [sB, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
          o_se12_0, BitVec.zero_add]) <;> rfl
      have hB_reg : ∀ r, r ≠ .x10 → r ≠ .x11 → sB.getReg r = s309.getReg r := fun r h10 h11 =>
        (getReg_execInstrBr_of_ne sA _ r (by simpa [instrDestReg] using (Ne.symm h11))).trans
          (getReg_execInstrBr_of_ne s309 _ r (by simpa [instrDestReg] using (Ne.symm h10)))
      refine openReachLe_mono (b1 := 1 + (1 + (13 * (vals.length - stop) + 12 + (193 * capSibs.length + 5)))) ?_ (by omega) (fun e hp => hp)
      apply openReachLe_single (.ADDI .x10 .x0 0#12) (by decide) od5_309_li (by simp) s309 hpc309 rfl
      apply openReachLe_single (.ADDI .x11 .x0 0#12) (by decide) od5_310_li (by simp) sA hA_pc rfl
      refine openReachLe_mono (open_phase5a3_loop vals hvals capSibs outBytes hcap_len h5_len stop 0 0 (by decide) (by norm_num) hstop
        hbd_ sB hB_pc hB_x10 hB_x11
        ((hB_reg .x12 (by decide) (by decide)).trans hx12_) ((hB_reg .x20 (by decide) (by decide)).trans hx20_)
        ((hB_reg .x24 (by decide) (by decide)).trans hx24_) ((hB_reg .x25 (by decide) (by decide)).trans hx25_)
        ((hB_reg .x26 (by decide) (by decide)).trans hx26_) ((hB_reg .x31 (by decide) (by decide)).trans hx31_)
        (fun j hj => (o_getByte_of_getMem_eq sB s309 _ (hB_mem _)).trans (hpre_ j hj))
        (fun i hi => (o_getByte_of_getMem_eq sB s309 _ (hB_mem _)).trans (h5_ i hi))
        (fun s hs => (read_digest_congr sB s309 _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hB_mem _)).trans (hcap_ s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      simp only [instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩
    by_cases hbz : bits = 0
    · subst hbz
      have hEq_pc : sEq.pc = BitVec.ofNat 64 (0x1000 + 4 * 309) := by
        have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 0 := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
        simp only [sEq, execInstrBr, hx11', getReg_x0, hBr_pc]
        have heq0 : (BitVec.ofNat 64 0 == 0#64) = true := by decide
        simp only [heq0, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0010#13 = BitVec.ofNat 64 16 by decide, o_ofNat_add]
      refine openReachLe_mono (b1 := 1 + (1 + (2 + (13 * (vals.length - stop) + 12 + (193 * capSibs.length + 5))))) ?_ (by omega) (fun e hp => hp)
      apply openReachLe_single (.BGEU .x20 .x21 0x0034#13) (by decide) od5_292_bgeu (by simp) state hpc rfl
      apply openReachLe_single (.BEQ .x11 .x0 0x0010#13) (by decide) od5_305_beq (by simp) sBr hBr_pc rfl
      have hp5 : pack5Loop ((vals.take stop).drop pos) buf 0 = [] := by rw [hdrop]; simp [pack5Loop]
      refine openReachLe_mono (hgoB sEq preBytes hEq_pc
        ((getReg_execInstrBr_of_ne sBr _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x12 (by decide)).trans hx12)) ((getReg_execInstrBr_of_ne sBr _ .x20 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20))
        ((getReg_execInstrBr_of_ne sBr _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x24 (by decide)).trans hx24)) ((getReg_execInstrBr_of_ne sBr _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x25 (by decide)).trans hx25))
        ((getReg_execInstrBr_of_ne sBr _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x26 (by decide)).trans hx26)) ((getReg_execInstrBr_of_ne sBr _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x31 (by decide)).trans hx31))
        (by rw [hp5, List.length_nil, Nat.add_zero] at hbd; exact hbd)
        (fun j hj => (o_getByte_of_getMem_eq sEq state _ (hEq_mem _)).trans (hpre j hj))
        (fun i hi => (o_getByte_of_getMem_eq sEq state _ (hEq_mem _)).trans (h5bit i hi))
        (fun s hs => (read_digest_congr sEq state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hEq_mem _)).trans (hcap s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      simp only [hp5, List.length_nil, Nat.add_zero, List.append_nil, instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩
    · have hEq_pc : sEq.pc = BitVec.ofNat 64 (0x1000 + 4 * 306) := by
        have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
        have hne0 : (BitVec.ofNat 64 bits == 0#64) = false := by
          simp only [beq_eq_false_iff_ne]
          exact o_bv64_ne (by omega) (by decide) hbz
        simp only [sEq, execInstrBr, hx11', getReg_x0, hBr_pc, hne0, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let sFl := openPhase5aFlushBlock.foldl execInstrBr sEq
      have hEq_x10 : sEq.getReg .x10 = BitVec.ofNat 64 buf :=
        (getReg_execInstrBr_of_ne sBr _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x10 (by decide)).trans hx10)
      have hEq_x25 : sEq.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) :=
        (getReg_execInstrBr_of_ne sBr _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x25 (by decide)).trans hx25)
      have hhp5 : pack5Loop ((vals.take stop).drop pos) buf bits = [BitVec.ofNat 8 buf] := by rw [hdrop]; simp [pack5Loop, hbz]
      rw [hhp5, List.length_singleton] at hbd
      have hFl_val : ∀ (i : Nat) (hi : i < openPhase5aFlushBlock.length),
          memoryArgumentsValid ((openPhase5aFlushBlock.take i).foldl execInstrBr sEq) openPhase5aFlushBlock[i] = true := by
        intro i hi
        simp only [openPhase5aFlushBlock, List.length_cons, List.length_nil] at hi
        interval_cases i
        · rfl
        · simp only [openPhase5aFlushBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hEq_x25, o_se12_0, o_bv64_add_zero]
          exact o_accessValid_1 _ (by unfold OPEN_PROOF_BASE; omega)
        · rfl
      have hFl_pc : sFl.pc = BitVec.ofNat 64 (0x1000 + 4 * 309) := by
        rw [pc_foldl_linear openPhase5aFlushBlock sEq (by decide), hEq_pc, ← BitVec.ofNat_add]; rfl
      have hFl_reg : ∀ r, r ∉ [.x6, .x25] → sFl.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved openPhase5aFlushBlock sEq r
          (reg_not_in_block openPhase5aFlushBlock [.x6, .x25] (by decide) r hr)).trans
          ((getReg_execInstrBr_of_ne sBr _ r (by simp [instrDestReg])).trans (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])))
      have hFl_x25 : sFl.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + (preBytes ++ [BitVec.ofNat 8 buf]).length) := by
        simp only [sFl, openPhase5aFlushBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEq_x25, o_se12_1, o_ofNat_add, List.length_append, List.length_singleton]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hFl_mem : ∀ a, sFl.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf)).getMem a := by
        intro a
        have htrunc : (BitVec.ofNat 64 buf &&& BitVec.ofNat 64 255).truncate 8 = BitVec.ofNat 8 buf := by
          change (BitVec.ofNat 64 buf &&& BitVec.ofNat 64 (2 ^ 8 - 1)).truncate 8 = _
          rw [o_ofNat_and_pow2 buf 8 (by decide), o_truncate8_ofNat]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
        simp only [sFl, openPhase5aFlushBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEq_x10, hEq_x25, o_se12_0, o_se12_ff, o_bv64_add_zero, htrunc]
        exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hEq_mem]) _ _ a
      refine openReachLe_mono (b1 := 1 + (1 + (openPhase5aFlushBlock.length + (2 + (13 * (vals.length - stop) + 12 + (193 * capSibs.length + 5)))))) ?_
        (by change 1 + (1 + (3 + (2 + _))) ≤ _; omega) (fun e hp => hp)
      apply openReachLe_single (.BGEU .x20 .x21 0x0034#13) (by decide) od5_292_bgeu (by simp) state hpc rfl
      apply openReachLe_single (.BEQ .x11 .x0 0x0010#13) (by decide) od5_305_beq (by simp) sBr hBr_pc rfl
      apply openReachLe_linear openPhase5aFlushBlock ob5_flush (by decide) (by decide) sEq hEq_pc hFl_val
      refine openReachLe_mono (hgoB sFl (preBytes ++ [BitVec.ofNat 8 buf]) hFl_pc
        ((hFl_reg .x12 (by decide)).trans hx12) ((hFl_reg .x20 (by decide)).trans hx20)
        ((hFl_reg .x24 (by decide)).trans hx24) hFl_x25
        ((hFl_reg .x26 (by decide)).trans hx26) ((hFl_reg .x31 (by decide)).trans hx31)
        (by simp only [List.length_append, List.length_singleton]; exact hbd)
        (fun j hj => by
          rw [o_getByte_of_getMem_eq sFl _ _ (hFl_mem _)]
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < preBytes.length
          · rw [List.getElem_append_left hlt, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + j) (OPEN_PROOF_BASE + preBytes.length) _
              (by unfold OPEN_PROOF_BASE; omega) (by unfold OPEN_PROOF_BASE; omega) (by omega)]
            exact hpre j hlt
          · have hjeq : j = preBytes.length := by omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, o_setByte_getByte_eq])
        (fun i hi => by
          rw [o_getByte_of_getMem_eq sFl _ _ (hFl_mem _),
              o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + i) (OPEN_PROOF_BASE + preBytes.length) _
                (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_PROOF_BASE; omega)
                (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)]
          exact h5bit i hi)
        (fun s hs => by
          rw [read_digest_congr sFl state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
            (fun j hj => (hFl_mem _).trans (o_setByte_getMem_of_region_disj state (OPEN_SCRATCH_CAP + 32 * s + 8 * j)
              (OPEN_PROOF_BASE + preBytes.length) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH) _
              (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_PROOF_BASE; omega)
              (by unfold OPEN_PROOF_BASE; omega) (by omega)
              (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))))]
          exact hcap s hs)) le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy : blockCycles openPhase5aFlushBlock = 3 := rfl
      have hlen_f : openPhase5aFlushBlock.length = 3 := rfl
      simp only [List.length_append, List.length_singleton] at h4
      simp only [hcy, hlen_f, instructionCycles, Execution.charge, Nat.zero_add]
      refine ⟨h1, h2, by rw [hhp5, List.length_singleton]; omega, ?_, ?_⟩
      · rw [hhp5, List.length_singleton]; exact h4
      · simpa only [hhp5] using h5
  | succ rem' ih =>
    intro pos buf bits preBytes state hsum hbits hbuf hbd hpc hx10 hx11 hx12 hx20 hx21 hx24 hx25 hx26 hx31 hpre h5bit hcap
    have hpos_lt : pos < vals.length := by omega
    have hdrop : (vals.take stop).drop pos = vals[pos] :: (vals.take stop).drop (pos + 1) := by
      have hl : pos < (vals.take stop).length := by rw [List.length_take]; omega
      rw [List.drop_eq_getElem_cons hl, List.getElem_take]
    have hv_lt : vals[pos] < 256 := hvals vals[pos] (List.getElem_mem hpos_lt)
    let buf' := buf ||| (vals[pos] <<< bits)
    let bits' := bits + 5
    have hsh_lt : vals[pos] <<< bits < 2 ^ 16 := by
      rw [Nat.shiftLeft_eq]
      have hp : 2 ^ bits ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul (show vals[pos] ≤ 255 by omega) hp
      omega
    have hbuf'_lt : buf' < 2 ^ 16 := Nat.or_lt_two_pow hbuf hsh_lt
    let sBr := execInstrBr state (.BGEU .x20 .x21 0x0034#13)
    let sLd := openPhase5aLoadBlock.foldl execInstrBr sBr
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 293) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos)) (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + stop)) = true :=
        o_ult_of_lt (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx21, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hLd_val : ∀ (i : Nat) (hi : i < openPhase5aLoadBlock.length),
        memoryArgumentsValid ((openPhase5aLoadBlock.take i).foldl execInstrBr sBr) openPhase5aLoadBlock[i] = true := by
      intro i hi
      simp only [openPhase5aLoadBlock, List.length_cons, List.length_nil] at hi
      interval_cases i
      · have hx20_br : sBr.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) :=
          (getReg_execInstrBr_of_ne state (.BGEU .x20 .x21 0x0034#13) .x20 (by decide)).trans hx20
        simp only [List.take_zero, List.foldl_nil, openPhase5aLoadBlock, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hx20_br, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by unfold OPEN_SCRATCH_5BIT; omega)
      · rfl
      · rfl
      · rfl
    have hLd_pc : sLd.pc = BitVec.ofNat 64 (0x1000 + 4 * 297) := by
      rw [pc_foldl_linear openPhase5aLoadBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hLd_mem : ∀ a, sLd.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase5aLoadBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hLd_reg : ∀ r, r ∉ [.x6, .x10, .x11] → sLd.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openPhase5aLoadBlock sBr r
        (reg_not_in_block openPhase5aLoadBlock [.x6, .x10, .x11] (by decide) r hr)).trans
        (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg]))
    have hLd_x10 : sLd.getReg .x10 = BitVec.ofNat 64 buf' := by
      have hx10' : sBr.getReg .x10 = BitVec.ofNat 64 buf := (getReg_execInstrBr_of_ne state _ .x10 (by decide)).trans hx10
      have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
      have hx20' : sBr.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) := (getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20
      have hgb : sBr.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos)) = BitVec.ofNat 8 vals[pos] :=
        (o_getByte_of_getMem_eq sBr state _ (hBr_mem _)).trans (h5bit pos hpos_lt)
      simp only [sLd, openPhase5aLoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx10', hx11', hx20', o_se12_0, o_bv64_add_zero, hgb, o_zeroExtend64_ofNat]
      have hb_nat : (BitVec.ofNat 8 vals[pos]).toNat = vals[pos] := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt]
      have hbits_nat : (BitVec.ofNat 64 bits).toNat % 64 = bits := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bits < 2 ^ 64), Nat.mod_eq_of_lt (by omega : bits < 64)]
      rw [hb_nat, hbits_nat, o_ofNat_shl, ← Nat.shiftLeft_eq, o_ofNat_or buf (vals[pos] <<< bits) (by omega) (by omega)]
    have hLd_x11 : sLd.getReg .x11 = BitVec.ofNat 64 bits' := by
      have hx11' : sBr.getReg .x11 = BitVec.ofNat 64 bits := (getReg_execInstrBr_of_ne state _ .x11 (by decide)).trans hx11
      simp only [sLd, openPhase5aLoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx11', o_se12_5, o_ofNat_add, bits']
    have hLd_x12 : sLd.getReg .x12 = 8#64 := (hLd_reg .x12 (by decide)).trans hx12
    let sB2 := execInstrBr sLd (.BLTU .x11 .x12 0x0018#13)
    by_cases hge : bits' ≥ 8
    · have hB2_pc : sB2.pc = BitVec.ofNat 64 (0x1000 + 4 * 298) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits') 8#64 = false := o_ult_of_ge (by omega) (by decide) hge
        simp only [sB2, execInstrBr, hLd_x11, hLd_x12, hLd_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      have hp5_step : pack5Loop ((vals.take stop).drop pos) buf bits =
          BitVec.ofNat 8 buf' :: pack5Loop ((vals.take stop).drop (pos + 1)) (buf' >>> 8) (bits' - 8) := by
        rw [hdrop]; dsimp only [pack5Loop, buf', bits']
        split_ifs
        · rfl
        · omega
      let sEm := openPhase5aEmitBlock.foldl execInstrBr sB2
      let sInc := execInstrBr sEm (.ADDI .x20 .x20 1#12)
      let sJ := execInstrBr sInc (.JAL .x0 0x1fffd0#21)
      have hB2_x10 : sB2.getReg .x10 = BitVec.ofNat 64 buf' := (getReg_execInstrBr_of_ne sLd _ .x10 (by decide)).trans hLd_x10
      have hB2_x11 : sB2.getReg .x11 = BitVec.ofNat 64 bits' := (getReg_execInstrBr_of_ne sLd _ .x11 (by decide)).trans hLd_x11
      have hB2_x25 : sB2.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) :=
        (getReg_execInstrBr_of_ne sLd _ .x25 (by decide)).trans ((hLd_reg .x25 (by decide)).trans hx25)
      have hB2_mem : ∀ a, sB2.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sLd _ a rfl).trans (hLd_mem a)
      have hEm_val : ∀ (i : Nat) (hi : i < openPhase5aEmitBlock.length),
          memoryArgumentsValid ((openPhase5aEmitBlock.take i).foldl execInstrBr sB2) openPhase5aEmitBlock[i] = true := by
        intro i hi
        simp only [openPhase5aEmitBlock, List.length_cons, List.length_nil] at hi
        interval_cases i
        · rfl
        · simp only [openPhase5aEmitBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hB2_x25, o_se12_0, o_bv64_add_zero]
          exact o_accessValid_1 _ (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
        · rfl
        · rfl
        · rfl
      have hEm_pc : sEm.pc = BitVec.ofNat 64 (0x1000 + 4 * 303) := by
        rw [pc_foldl_linear openPhase5aEmitBlock sB2 (by decide), hB2_pc, ← BitVec.ofNat_add]; rfl
      have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 304) := by
        simp only [sInc, execInstrBr, setPC_pc, hEm_pc, pc_add_4]
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 292) := by
        simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
        rw [show signExtend21 0x1fffd0#21 = BitVec.ofNat 64 (2 ^ 64 - 48) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hEm_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x25] → sEm.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved openPhase5aEmitBlock sB2 r
          (reg_not_in_block openPhase5aEmitBlock [.x6, .x10, .x11, .x25] (by decide) r hr)).trans
          ((getReg_execInstrBr_of_ne sLd _ r (by simp [instrDestReg])).trans
            (hLd_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))))
      have hEm_mem : ∀ a, sEm.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf')).getMem a := by
        intro a
        have htrunc : (BitVec.ofNat 64 buf' &&& BitVec.ofNat 64 255).truncate 8 = BitVec.ofNat 8 buf' := by
          change (BitVec.ofNat 64 buf' &&& BitVec.ofNat 64 (2 ^ 8 - 1)).truncate 8 = _
          rw [o_ofNat_and_pow2 buf' 8 (by decide), o_truncate8_ofNat]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x10, hB2_x25, o_se12_0, o_se12_ff, o_bv64_add_zero, htrunc]
        exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hB2_mem]) _ _ a
      have hJ_mem : ∀ a, sJ.getMem a = (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 buf')).getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sInc _ a rfl).trans ((getMem_execInstrBr_of_no_write sEm _ a rfl).trans (hEm_mem a))
      have hEm_x10 : sEm.getReg .x10 = BitVec.ofNat 64 (buf' >>> 8) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x10, o_sh8, o_ofNat_shr _ 8 (by omega : buf' < 2 ^ 64), Nat.shiftRight_eq_div_pow]
      have hEm_x11 : sEm.getReg .x11 = BitVec.ofNat 64 (bits' - 8) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x11, o_se12_m8, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [show bits' + (2 ^ 64 - 8) = (bits' - 8) + 2 ^ 64 by omega, Nat.add_mod_right]
      have hEm_x25 : sEm.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + (preBytes ++ [BitVec.ofNat 8 buf']).length) := by
        simp only [sEm, openPhase5aEmitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x25, o_se12_1, o_ofNat_add, List.length_append, List.length_singleton]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + (pos + 1)) := by
        rw [getReg_execInstrBr_of_ne sInc _ .x20 (by decide)]
        simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hEm_reg .x20 (by decide), hx20, o_se12_1, o_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      rw [show 13 * (rem' + 1) + 7 + (13 * (vals.length - stop) + 12 + (193 * capSibs.length + 5)) =
        1 + (openPhase5aLoadBlock.length + (1 + (openPhase5aEmitBlock.length + (1 + (1 + (13 * rem' + 7 + (13 * (vals.length - stop) + 12 + (193 * capSibs.length + 5)))))))) by
        change 13 * (rem' + 1) + 7 + (13 * (vals.length - stop) + 12 + (193 * capSibs.length + 5)) = 1 + (4 + (1 + (5 + (1 + (1 + (13 * rem' + 7 + (13 * (vals.length - stop) + 12 + (193 * capSibs.length + 5)))))))); omega]
      apply openReachLe_single (.BGEU .x20 .x21 0x0034#13) (by decide) od5_292_bgeu (by simp) state hpc rfl
      apply openReachLe_linear openPhase5aLoadBlock ob5_load (by decide) (by decide) sBr hBr_pc hLd_val
      apply openReachLe_single (.BLTU .x11 .x12 0x0018#13) (by decide) od5_297_bltu (by simp) sLd hLd_pc rfl
      apply openReachLe_linear openPhase5aEmitBlock ob5_emit (by decide) (by decide) sB2 hB2_pc hEm_val
      apply openReachLe_single (.ADDI .x20 .x20 1#12) (by decide) od5_303_inc (by simp) sEm hEm_pc rfl
      apply openReachLe_single (.JAL .x0 0x1fffd0#21) (by decide) od5_304_jal (by simp) sInc hInc_pc rfl
      refine openReachLe_mono (ih (pos + 1) (buf' >>> 8) (bits' - 8) (preBytes ++ [BitVec.ofNat 8 buf']) sJ
        (by omega) (by omega) (by rw [Nat.shiftRight_eq_div_pow]; omega)
        (by rw [hp5_step, List.length_cons] at hbd; simp only [List.length_append, List.length_singleton]; omega)
        hJ_pc
        ((getReg_execInstrBr_of_ne sInc _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x10 (by decide)).trans hEm_x10))
        ((getReg_execInstrBr_of_ne sInc _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x11 (by decide)).trans hEm_x11))
        ((getReg_execInstrBr_of_ne sInc _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x12 (by decide)).trans ((hEm_reg .x12 (by decide)).trans hx12)))
        hJ_x20
        ((getReg_execInstrBr_of_ne sInc _ .x21 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x21 (by decide)).trans ((hEm_reg .x21 (by decide)).trans hx21)))
        ((getReg_execInstrBr_of_ne sInc _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x24 (by decide)).trans ((hEm_reg .x24 (by decide)).trans hx24)))
        ((getReg_execInstrBr_of_ne sInc _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x25 (by decide)).trans hEm_x25))
        ((getReg_execInstrBr_of_ne sInc _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x26 (by decide)).trans ((hEm_reg .x26 (by decide)).trans hx26)))
        ((getReg_execInstrBr_of_ne sInc _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sEm _ .x31 (by decide)).trans ((hEm_reg .x31 (by decide)).trans hx31)))
        (fun j hj => by
          rw [o_getByte_of_getMem_eq sJ _ _ (hJ_mem _)]
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < preBytes.length
          · rw [List.getElem_append_left hlt, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + j) (OPEN_PROOF_BASE + preBytes.length) _
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega) (by omega)]
            exact hpre j hlt
          · have hjeq : j = preBytes.length := by omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, o_setByte_getByte_eq])
        (fun i hi => by
          rw [o_getByte_of_getMem_eq sJ _ _ (hJ_mem _),
              o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + i) (OPEN_PROOF_BASE + preBytes.length) _
                (by unfold OPEN_SCRATCH_5BIT; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
                (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)]
          exact h5bit i hi)
        (fun s hs => by
          rw [read_digest_congr sJ state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
            (fun j hj => (hJ_mem _).trans (o_setByte_getMem_of_region_disj state (OPEN_SCRATCH_CAP + 32 * s + 8 * j)
              (OPEN_PROOF_BASE + preBytes.length) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH) _
              (by unfold OPEN_SCRATCH_CAP; omega) (by rw [hp5_step, List.length_cons] at hbd; unfold OPEN_PROOF_BASE; omega)
              (by unfold OPEN_PROOF_BASE; omega) (by rw [hp5_step, List.length_cons] at hbd; omega)
              (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))))]
          exact hcap s hs)) le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy1 : blockCycles openPhase5aLoadBlock = 4 := rfl
      have hcy2 : blockCycles openPhase5aEmitBlock = 5 := rfl
      have hlen1 : openPhase5aLoadBlock.length = 4 := rfl
      have hlen2 : openPhase5aEmitBlock.length = 5 := rfl
      have hlist : (preBytes ++ [BitVec.ofNat 8 buf']) ++ pack5Loop ((vals.take stop).drop (pos + 1)) (buf' >>> 8) (bits' - 8) =
          preBytes ++ pack5Loop ((vals.take stop).drop pos) buf bits := by
        rw [hp5_step, List.append_assoc, List.singleton_append]
      rw [hlist] at h5
      simp only [List.length_append, List.length_singleton] at h4
      simp only [hcy1, hcy2, hlen1, hlen2, instructionCycles, Execution.charge, Nat.zero_add]
      refine ⟨h1, h2, ?_, ?_, h5⟩
      · rw [hp5_step, List.length_cons]; omega
      · rw [hp5_step, List.length_cons]; omega
    · have hB2_pc : sB2.pc = BitVec.ofNat 64 (0x1000 + 4 * 303) := by
        have hult : BitVec.ult (BitVec.ofNat 64 bits') 8#64 = true := o_ult_of_lt (by omega) (by decide) (by omega)
        simp only [sB2, execInstrBr, hLd_x11, hLd_x12, hLd_pc, hult, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0018#13 = BitVec.ofNat 64 24 by decide, o_ofNat_add]
      have hp5_step : pack5Loop ((vals.take stop).drop pos) buf bits = pack5Loop ((vals.take stop).drop (pos + 1)) buf' bits' := by
        rw [hdrop]; dsimp only [pack5Loop, buf', bits']
        split_ifs
        · omega
        · rfl
      let sInc := execInstrBr sB2 (.ADDI .x20 .x20 1#12)
      let sJ := execInstrBr sInc (.JAL .x0 0x1fffd0#21)
      have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 304) := by
        simp only [sInc, execInstrBr, setPC_pc, hB2_pc, pc_add_4]
      have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 292) := by
        simp only [sJ, execInstrBr, setPC_pc, hInc_pc]
        rw [show signExtend21 0x1fffd0#21 = BitVec.ofNat 64 (2 ^ 64 - 48) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      have hJ_mem : ∀ a, sJ.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sInc _ a rfl).trans
          ((getMem_execInstrBr_of_no_write sB2 _ a rfl).trans
            ((getMem_execInstrBr_of_no_write sLd _ a rfl).trans (hLd_mem a)))
      have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + (pos + 1)) := by
        have hB2_x20 : sB2.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + pos) :=
          (getReg_execInstrBr_of_ne sLd (.BLTU .x11 .x12 0x0018#13) .x20 (by decide)).trans ((hLd_reg .x20 (by decide)).trans hx20)
        rw [getReg_execInstrBr_of_ne sInc _ .x20 (by decide)]
        simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hB2_x20, o_se12_1, o_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      refine openReachLe_mono (b1 := 1 + (openPhase5aLoadBlock.length + (1 + (1 + (1 + (13 * rem' + 7 + (13 * (vals.length - stop) + 12 + (193 * capSibs.length + 5))))))))
        ?_ (by change 1 + (4 + (1 + (1 + (1 + _)))) ≤ _; omega) (fun e hp => hp)
      apply openReachLe_single (.BGEU .x20 .x21 0x0034#13) (by decide) od5_292_bgeu (by simp) state hpc rfl
      apply openReachLe_linear openPhase5aLoadBlock ob5_load (by decide) (by decide) sBr hBr_pc hLd_val
      apply openReachLe_single (.BLTU .x11 .x12 0x0018#13) (by decide) od5_297_bltu (by simp) sLd hLd_pc rfl
      apply openReachLe_single (.ADDI .x20 .x20 1#12) (by decide) od5_303_inc (by simp) sB2 hB2_pc rfl
      apply openReachLe_single (.JAL .x0 0x1fffd0#21) (by decide) od5_304_jal (by simp) sInc hInc_pc rfl
      refine openReachLe_mono (ih (pos + 1) buf' bits' preBytes sJ
        (by omega) (by omega) hbuf'_lt (by rw [← hp5_step]; exact hbd) hJ_pc
        ((getReg_execInstrBr_of_ne sInc _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x10 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x10 (by decide)).trans hLd_x10)))
        ((getReg_execInstrBr_of_ne sInc _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x11 (by decide)).trans hLd_x11)))
        ((getReg_execInstrBr_of_ne sInc _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x12 (by decide)).trans hLd_x12)))
        hJ_x20
        ((getReg_execInstrBr_of_ne sInc _ .x21 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x21 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x21 (by decide)).trans ((hLd_reg .x21 (by decide)).trans hx21))))
        ((getReg_execInstrBr_of_ne sInc _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x24 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x24 (by decide)).trans ((hLd_reg .x24 (by decide)).trans hx24))))
        ((getReg_execInstrBr_of_ne sInc _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x25 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x25 (by decide)).trans ((hLd_reg .x25 (by decide)).trans hx25))))
        ((getReg_execInstrBr_of_ne sInc _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x26 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x26 (by decide)).trans ((hLd_reg .x26 (by decide)).trans hx26))))
        ((getReg_execInstrBr_of_ne sInc _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sB2 _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x31 (by decide)).trans ((hLd_reg .x31 (by decide)).trans hx31))))
        (fun j hj => (o_getByte_of_getMem_eq sJ state _ (hJ_mem _)).trans (hpre j hj))
        (fun i hi => (o_getByte_of_getMem_eq sJ state _ (hJ_mem _)).trans (h5bit i hi))
        (fun s hs => (read_digest_congr sJ state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hJ_mem _)).trans (hcap s hs)))
        le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy1 : blockCycles openPhase5aLoadBlock = 4 := rfl
      rw [← hp5_step] at h3 h4 h5
      simp only [hcy1, instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩

/-! ### D1 tail digits (`277..286`), stream init (`287..291`), then the two pack loops -/

private theorem open_d1_tail_loop (lowSibs capSibs : List Digest) (vals : List Nat) (hvals : ∀ v ∈ vals, v < 256)
    (hlow_len : lowSibs.length < LENGTH) (hcap_len : capSibs.length < 128)
    (h5_len : vals.length ≤ 3 * LENGTH) (k : Nat) (hk : k ≤ vals.length)
    (preBytes : List Byte) (pos : Nat) (hpos : pos ≤ lowSibs.length)
    (hbd : preBytes.length + (lowSibs.length - pos) + (pack5Loop ((vals.take k).drop 0) 0 0).length + (pack3Loop (vals.drop k) 0 0).length + 31 * capSibs.length ≤ 48 * LENGTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 277))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 pos)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 k)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 lowSibs.length)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 capSibs.length)
    (hpre : (∀ j (hj : j < preBytes.length), state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j]))
    (hlow : (∀ t (ht : t < lowSibs.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * t) 32 = lowSibs[t]))
    (h5bit : (∀ i (hi : i < vals.length), state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i]))
    (hcap : (∀ s (hs : s < capSibs.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]))
    :
    OpenReachLe (10 * (lowSibs.length - pos) + 6 + (13 * (k - 0) + 7 + (13 * (vals.length - k) + 12 + (193 * capSibs.length + 5)))) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles ≤ 10 * (lowSibs.length - pos) + 6 + (8 * (k - 0) + 5 * (pack5Loop ((vals.take k).drop 0) 0 0).length + 7 + (8 * (vals.length - k) + 5 * (pack3Loop (vals.drop k) 0 0).length + 12 + (193 * capSibs.length + 5))) ∧
      (e.state.getReg .x11).toNat =
        preBytes.length + (lowSibs.length - pos) + (pack5Loop ((vals.take k).drop 0) 0 0).length + (pack3Loop (vals.drop k) 0 0).length + 31 * capSibs.length ∧
      (∀ j (hj : j < ((((preBytes ++ (lowSibs.drop pos).map (fun d : Digest => BitVec.ofNat 8 ((d.toNat / 2 ^ 227) % 128))) ++ pack5Loop ((vals.take k).drop 0) 0 0) ++ pack3Loop (vals.drop k) 0 0) ++ capSibs.flatMap (digestToBytes 31)).length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
          ((((preBytes ++ (lowSibs.drop pos).map (fun d : Digest => BitVec.ofNat 8 ((d.toNat / 2 ^ 227) % 128))) ++ pack5Loop ((vals.take k).drop 0) 0 0) ++ pack3Loop (vals.drop k) 0 0) ++ capSibs.flatMap (digestToBytes 31))[j])) := by
  have hM := o_mem_eq; have hL := o_len_eq
  suffices hgen : ∀ rem pos preBytes state,
      pos + rem = lowSibs.length →
      preBytes.length + (lowSibs.length - pos) + (pack5Loop ((vals.take k).drop 0) 0 0).length + (pack3Loop (vals.drop k) 0 0).length + 31 * capSibs.length ≤ 48 * LENGTH →
      state.pc = BitVec.ofNat 64 (0x1000 + 4 * 277) →
      state.getReg .x20 = BitVec.ofNat 64 pos →
      state.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT →
      state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + vals.length) →
      state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) →
      state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE →
      state.getReg .x27 = BitVec.ofNat 64 k →
      state.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW →
      state.getReg .x29 = BitVec.ofNat 64 lowSibs.length →
      state.getReg .x31 = BitVec.ofNat 64 capSibs.length →
      (∀ j (hj : j < preBytes.length), state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j]) →
      (∀ t (ht : t < lowSibs.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * t) 32 = lowSibs[t]) →
      (∀ i (hi : i < vals.length), state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 vals[i]) →
      (∀ s (hs : s < capSibs.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) →
      OpenReachLe (10 * rem + 6 + (13 * (k - 0) + 7 + (13 * (vals.length - k) + 12 + (193 * capSibs.length + 5)))) state (fun e =>
        e.exit = .success ∧ e.oracleCalls = 0 ∧
        e.cycles ≤ 10 * rem + 6 + (8 * (k - 0) + 5 * (pack5Loop ((vals.take k).drop 0) 0 0).length + 7 + (8 * (vals.length - k) + 5 * (pack3Loop (vals.drop k) 0 0).length + 12 + (193 * capSibs.length + 5))) ∧
        (e.state.getReg .x11).toNat =
          preBytes.length + (lowSibs.length - pos) + (pack5Loop ((vals.take k).drop 0) 0 0).length + (pack3Loop (vals.drop k) 0 0).length + 31 * capSibs.length ∧
        (∀ j (hj : j < ((((preBytes ++ (lowSibs.drop pos).map (fun d : Digest => BitVec.ofNat 8 ((d.toNat / 2 ^ 227) % 128))) ++ pack5Loop ((vals.take k).drop 0) 0 0) ++ pack3Loop (vals.drop k) 0 0) ++ capSibs.flatMap (digestToBytes 31)).length),
          e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) =
            ((((preBytes ++ (lowSibs.drop pos).map (fun d : Digest => BitVec.ofNat 8 ((d.toNat / 2 ^ 227) % 128))) ++ pack5Loop ((vals.take k).drop 0) 0 0) ++ pack3Loop (vals.drop k) 0 0) ++ capSibs.flatMap (digestToBytes 31))[j])) by
    exact hgen (lowSibs.length - pos) pos preBytes state (by omega) hbd hpc hx20 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hx31 hpre hlow h5bit hcap
  intro rem
  induction rem with
  | zero =>
    intro pos preBytes state hsum hbd hpc hx20 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hx31 hpre hlow h5bit hcap
    have hd : lowSibs.drop pos = [] := List.drop_eq_nil_of_le (by omega)
    have h0 : lowSibs.length - pos = 0 := by omega
    let sBr := execInstrBr state (.BGEU .x20 .x29 0x0028#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 287) := by
      have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 lowSibs.length) = false :=
        o_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx29, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0028#13 = BitVec.ofNat 64 40 by decide, o_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r =>
      getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    let sI := openD1StreamInitBlock.foldl execInstrBr sBr
    have hI_pc : sI.pc = BitVec.ofNat 64 (0x1000 + 4 * 292) := by
      rw [pc_foldl_linear openD1StreamInitBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hI_mem : ∀ a, sI.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openD1StreamInitBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hI_reg : ∀ r, r ∉ [.x20, .x21, .x10, .x11, .x12] → sI.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openD1StreamInitBlock sBr r
        (reg_not_in_block openD1StreamInitBlock [.x20, .x21, .x10, .x11, .x12] (by decide) r hr)).trans (hBr_reg r)
    have hI_x20 : sI.getReg .x20 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + 0) := by
      simp only [sI, openD1StreamInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hBr_reg, hx23, o_se12_0,
        o_bv64_add_zero, Nat.add_zero]
    have hI_x21 : sI.getReg .x21 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + k) := by
      simp only [sI, openD1StreamInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hBr_reg, hx23, hx27, o_ofNat_add]
    have hI_x10 : sI.getReg .x10 = BitVec.ofNat 64 0 := by
      simp only [sI, openD1StreamInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hI_x11 : sI.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [sI, openD1StreamInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hI_x12 : sI.getReg .x12 = 8#64 := by
      simp only [sI, openD1StreamInitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_8, BitVec.zero_add]
    refine openReachLe_mono (b1 := 1 + (openD1StreamInitBlock.length + (13 * (k - 0) + 7 + (13 * (vals.length - k) + 12 + (193 * capSibs.length + 5))))) ?_
      (by change 1 + (5 + _) ≤ _; omega) (fun e hp => hp)
    apply openReachLe_single (.BGEU .x20 .x29 0x0028#13) (by decide) odt_277_bgeu (by simp) state hpc rfl
    apply openReachLe_linear openD1StreamInitBlock obt_init (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [openD1StreamInitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    refine openReachLe_mono (open_phase5a5_loop vals hvals capSibs preBytes hcap_len h5_len k hk 0 0 0 (by decide) (by norm_num)
      (Nat.zero_le _) (by rw [h0, Nat.add_zero] at hbd; exact hbd)
      sI hI_pc hI_x10 hI_x11 hI_x12 hI_x20 hI_x21
      ((hI_reg .x24 (by decide)).trans hx24) ((hI_reg .x25 (by decide)).trans hx25)
      ((hI_reg .x26 (by decide)).trans hx26) ((hI_reg .x31 (by decide)).trans hx31)
      (fun j hj => (o_getByte_of_getMem_eq sI state _ (hI_mem _)).trans (hpre j hj))
      (fun i hi => (o_getByte_of_getMem_eq sI state _ (hI_mem _)).trans (h5bit i hi))
      (fun s hs => (read_digest_congr sI state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hI_mem _)).trans (hcap s hs)))
      le_rfl ?_
    intro e ⟨h1, h2, h3, h4, h5⟩
    have hcy : blockCycles openD1StreamInitBlock = 5 := rfl
    have hlen_i : openD1StreamInitBlock.length = 5 := rfl
    simp only [hd, h0, List.map_nil, List.append_nil, Nat.add_zero, hcy, hlen_i, instructionCycles, Execution.charge, Nat.zero_add]
    exact ⟨h1, h2, by omega, h4, h5⟩
  | succ rem' ih =>
    intro pos preBytes state hsum hbd hpc hx20 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hx31 hpre hlow h5bit hcap
    have hpos_lt : pos < lowSibs.length := by omega
    let dVal := ((lowSibs[pos]'hpos_lt).toNat / 2 ^ 227) % 128
    have hdrop : (lowSibs.drop pos).map (fun d : Digest => BitVec.ofNat 8 ((d.toNat / 2 ^ 227) % 128)) =
        BitVec.ofNat 8 dVal :: (lowSibs.drop (pos + 1)).map (fun d : Digest => BitVec.ofNat 8 ((d.toNat / 2 ^ 227) % 128)) := by
      rw [List.drop_eq_getElem_cons hpos_lt, List.map_cons]
    let sBr := execInstrBr state (.BGEU .x20 .x29 0x0028#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 278) := by
      have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 lowSibs.length) = true :=
        o_ult_of_lt (by omega) (by omega) hpos_lt
      simp only [sBr, execInstrBr, hx20, hx29, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r =>
      getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hBr_x20 : sBr.getReg .x20 = BitVec.ofNat 64 pos := (hBr_reg .x20).trans hx20
    have hBr_x25 : sBr.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length) := (hBr_reg .x25).trans hx25
    have hBr_x28 : sBr.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW := (hBr_reg .x28).trans hx28
    have hword3 : sBr.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * pos + 24)) =
        (lowSibs[pos]'hpos_lt).extractLsb' 192 64 := by
      rw [hBr_mem]
      have hrb := read_digest_word state (OPEN_SCRATCH_LOW + 32 * pos) 3
        (by unfold OPEN_SCRATCH_LOW; omega) (by decide)
      rw [hlow pos hpos_lt] at hrb
      exact hrb.symm
    let sBody := openD1TailBodyBlock.foldl execInstrBr sBr
    let sJ := execInstrBr sBody (.JAL .x0 0x1fffdc#21)
    have hBody_val : ∀ (i : Nat) (hi : i < openD1TailBodyBlock.length),
        memoryArgumentsValid ((openD1TailBodyBlock.take i).foldl execInstrBr sBr) openD1TailBodyBlock[i] = true := by
      intro i hi
      simp only [openD1TailBodyBlock, List.length_cons, List.length_nil] at hi
      interval_cases i
      · rfl
      · rfl
      · simp only [openD1TailBodyBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hBr_x20, hBr_x28, o_sh5, o_ofNat_shl, o_ofNat_add, o_se12_24]
        rw [show OPEN_SCRATCH_LOW + pos * 2 ^ 5 + 24 = OPEN_SCRATCH_LOW + 32 * pos + 24 by omega]
        exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_LOW; omega)
      · rfl
      · rfl
      · simp only [openD1TailBodyBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hBr_x25, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by unfold OPEN_PROOF_BASE; omega)
      · rfl
      · rfl
    have hBody_pc : sBody.pc = BitVec.ofNat 64 (0x1000 + 4 * 286) := by
      rw [pc_foldl_linear openD1TailBodyBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 277) := by
      simp only [sJ, execInstrBr, setPC_pc, hBody_pc]
      rw [show signExtend21 0x1fffdc#21 = BitVec.ofNat 64 (2 ^ 64 - 36) by decide, o_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hBody_mem : ∀ a, sBody.getMem a =
        (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 dVal)).getMem a := by
      intro a
      simp only [sBody, openD1TailBodyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hBr_x20, hBr_x25, hBr_x28, o_sh5, o_sh35, o_ofNat_shl, o_ofNat_add, o_se12_0, o_se12_24, o_se12_127, o_bv64_add_zero]
      rw [show OPEN_SCRATCH_LOW + pos * 2 ^ 5 + 24 = OPEN_SCRATCH_LOW + 32 * pos + 24 by omega, hword3,
        o_word3_bits_227_w7, o_truncate8_ofNat]
      exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, hBr_mem]) _ _ a
    have hJ_mem : ∀ a, sJ.getMem a =
        (state.setByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length)) (BitVec.ofNat 8 dVal)).getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sBody _ a rfl).trans (hBody_mem a)
    have hJ_reg : ∀ r, r ∉ [.x6, .x20, .x25] → sJ.getReg r = state.getReg r := fun r hr =>
      (o_getReg_jal_x0 sBody _ r).trans
        ((foldl_execInstrBr_getReg_preserved openD1TailBodyBlock sBr r
          (reg_not_in_block openD1TailBodyBlock [.x6, .x20, .x25] (by decide) r hr)).trans (hBr_reg r))
    have hJ_x25 : sJ.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + (preBytes ++ [BitVec.ofNat 8 dVal]).length) := by
      rw [o_getReg_jal_x0 sBody _ .x25]
      simp only [sBody, openD1TailBodyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hBr_x25, o_se12_1, o_ofNat_add, List.length_append, List.length_singleton]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (pos + 1) := by
      rw [o_getReg_jal_x0 sBody _ .x20]
      simp only [sBody, openD1TailBodyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hBr_x20, o_se12_1, o_ofNat_add]
    have hbd' : (preBytes ++ [BitVec.ofNat 8 dVal]).length + (lowSibs.length - (pos + 1)) + (pack5Loop ((vals.take k).drop 0) 0 0).length +
        (pack3Loop (vals.drop k) 0 0).length + 31 * capSibs.length ≤ 48 * LENGTH := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [show 10 * (rem' + 1) + 6 + (13 * (k - 0) + 7 + (13 * (vals.length - k) + 12 + (193 * capSibs.length + 5))) =
      1 + (openD1TailBodyBlock.length + (1 + (10 * rem' + 6 + (13 * (k - 0) + 7 + (13 * (vals.length - k) + 12 + (193 * capSibs.length + 5)))))) by
      change _ = 1 + (8 + (1 + _)); omega]
    apply openReachLe_single (.BGEU .x20 .x29 0x0028#13) (by decide) odt_277_bgeu (by simp) state hpc rfl
    apply openReachLe_linear openD1TailBodyBlock obt_body (by decide) (by decide) sBr hBr_pc hBody_val
    apply openReachLe_single (.JAL .x0 0x1fffdc#21) (by decide) odt_286_jal (by simp) sBody hBody_pc rfl
    refine openReachLe_mono (ih (pos + 1) (preBytes ++ [BitVec.ofNat 8 dVal]) sJ (by omega) hbd' hJ_pc hJ_x20
      ((hJ_reg .x23 (by decide)).trans hx23) ((hJ_reg .x24 (by decide)).trans hx24) hJ_x25
      ((hJ_reg .x26 (by decide)).trans hx26) ((hJ_reg .x27 (by decide)).trans hx27)
      ((hJ_reg .x28 (by decide)).trans hx28) ((hJ_reg .x29 (by decide)).trans hx29)
      ((hJ_reg .x31 (by decide)).trans hx31)
      (fun j hj => by
        rw [o_getByte_of_getMem_eq sJ _ _ (hJ_mem _)]
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < preBytes.length
        · rw [List.getElem_append_left hlt, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + j) (OPEN_PROOF_BASE + preBytes.length) _
            (by unfold OPEN_PROOF_BASE; omega) (by unfold OPEN_PROOF_BASE; omega) (by omega)]
          exact hpre j hlt
        · have hjeq : j = preBytes.length := by omega
          subst hjeq
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, o_setByte_getByte_eq])
      (fun t ht => by
        rw [read_digest_congr sJ state (OPEN_SCRATCH_LOW + 32 * t) (by unfold OPEN_SCRATCH_LOW; omega)
          (fun j hj => (hJ_mem _).trans (o_setByte_getMem_of_region_disj state (OPEN_SCRATCH_LOW + 32 * t + 8 * j)
            (OPEN_PROOF_BASE + preBytes.length) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH) _
            (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_PROOF_BASE; omega)
            (by unfold OPEN_PROOF_BASE; omega) (by omega)
            (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; omega))))]
        exact hlow t ht)
      (fun i hi => by
        rw [o_getByte_of_getMem_eq sJ _ _ (hJ_mem _),
            o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + i) (OPEN_PROOF_BASE + preBytes.length) _
              (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_PROOF_BASE; omega)
              (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)]
        exact h5bit i hi)
      (fun s hs => by
        rw [read_digest_congr sJ state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
          (fun j hj => (hJ_mem _).trans (o_setByte_getMem_of_region_disj state (OPEN_SCRATCH_CAP + 32 * s + 8 * j)
            (OPEN_PROOF_BASE + preBytes.length) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH) _
            (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_PROOF_BASE; omega)
            (by unfold OPEN_PROOF_BASE; omega) (by omega)
            (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))))]
        exact hcap s hs)) le_rfl ?_
    intro e ⟨h1, h2, h3, h4, h5⟩
    have hcy : blockCycles openD1TailBodyBlock = 8 := rfl
    have hlen_b : openD1TailBodyBlock.length = 8 := rfl
    have hlist : ((preBytes ++ [BitVec.ofNat 8 dVal]) ++ (lowSibs.drop (pos + 1)).map (fun d : Digest => BitVec.ofNat 8 ((d.toNat / 2 ^ 227) % 128))) =
        preBytes ++ (lowSibs.drop pos).map (fun d : Digest => BitVec.ofNat 8 ((d.toNat / 2 ^ 227) % 128)) := by
      rw [hdrop, List.append_assoc, List.singleton_append]
    rw [hlist] at h5
    simp only [List.length_append, List.length_singleton] at h4
    simp only [hcy, hlen_b, instructionCycles, Execution.charge, Nat.zero_add]
    exact ⟨h1, h2, by omega, by omega, h5⟩

/-! ### D1 chunk encoding: Horner digit loop (bodies at `238` and `249`, `bne` back) -/

private theorem encodeBase67_snoc (ds : List Nat) (d : Nat) :
    encodeBase67 (ds ++ [d]) = encodeBase67 ds + d * 67 ^ ds.length := by
  induction ds with
  | nil => simp [encodeBase67]
  | cons x rest ih =>
    simp only [List.cons_append, encodeBase67, ih, List.length_cons, pow_succ]
    ring

private theorem o_add_neg (a c : Nat) (hc : c ≤ 2 ^ 64) :
    BitVec.ofNat 64 (a + c) + BitVec.ofNat 64 (2 ^ 64 - c) = BitVec.ofNat 64 a := by
  rw [o_ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show a + c + (2 ^ 64 - c) = a + 2 ^ 64 by omega, Nat.add_mod_right]

private theorem o_se12_m32 : signExtend12 0xfe0#12 = BitVec.ofNat 64 (2 ^ 64 - 32) := by decide
private theorem o_se12_m1 : signExtend12 0xfff#12 = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide

private theorem open_d1_horner_loop {base b : Nat}
    (hbm : BlockMatches CommitGolf.Artifact.openingCode base openD1HornerBody)
    (hbne_lt : base + 7 < 329)
    (hbne : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.openingCode ⟨base + 7, hbne_lt⟩) =
      some (.base (.BNE .x12 .x0 0x1fe4#13)))
    (lowSibs : List Digest) (hlow_len : lowSibs.length < LENGTH)
    (lo rem : Nat) (hrem : 1 ≤ rem) (hhi : lo + rem ≤ lowSibs.length)
    (acc : Nat)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 acc)
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 rem)
    (hx14 : state.getReg .x14 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * (lo + rem)))
    (hx22 : state.getReg .x22 = 67#64)
    (hlow : ∀ t (ht : t < lowSibs.length),
      readBuffer state (OPEN_SCRATCH_LOW + 32 * t) 32 = lowSibs[t])
    {P : Execution → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 8)) →
      s'.getReg .x10 = BitVec.ofNat 64
        (acc * 67 ^ rem + encodeBase67 (((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop lo).take rem)) →
      s'.getReg .x12 = BitVec.ofNat 64 0 →
      s'.getReg .x14 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lo) →
      (∀ r, r ∉ [.x6, .x10, .x12, .x14] → s'.getReg r = state.getReg r) →
      (∀ a, s'.getMem a = state.getMem a) →
      OpenReachLe b s' (fun e => P (e.charge (11 * rem) 0))) :
    OpenReachLe (8 * rem + b) state P := by
  have hM := o_mem_eq; have hL := o_len_eq
  induction rem generalizing acc state P with
  | zero => omega
  | succ rem' ih =>
    have hidx_lt : lo + rem' < lowSibs.length := by omega
    let dVal := ((lowSibs[lo + rem']'hidx_lt).toNat / 2 ^ 227) % 128
    have hx14a : state.getReg .x14 = BitVec.ofNat 64 ((OPEN_SCRATCH_LOW + 32 * (lo + rem') + 24) + 8) := by
      rw [hx14]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hx14b : state.getReg .x14 = BitVec.ofNat 64 ((OPEN_SCRATCH_LOW + 32 * (lo + rem')) + 32) := by
      rw [hx14]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hx12a : state.getReg .x12 = BitVec.ofNat 64 (rem' + 1) := hx12
    have hword3 : state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * (lo + rem') + 24)) =
        (lowSibs[lo + rem']'hidx_lt).extractLsb' 192 64 := by
      have hrb := read_digest_word state (OPEN_SCRATCH_LOW + 32 * (lo + rem')) 3
        (by unfold OPEN_SCRATCH_LOW; omega) (by decide)
      rw [hlow (lo + rem') hidx_lt] at hrb
      exact hrb.symm
    let sBody := openD1HornerBody.foldl execInstrBr state
    let sEnd := execInstrBr sBody (.BNE .x12 .x0 0x1fe4#13)
    have hval : ∀ (i : Nat) (hi : i < openD1HornerBody.length),
        memoryArgumentsValid ((openD1HornerBody.take i).foldl execInstrBr state) openD1HornerBody[i] = true := by
      intro i hi
      simp only [openD1HornerBody, List.length_cons, List.length_nil] at hi
      interval_cases i
      · simp only [List.take_zero, List.foldl_nil, openD1HornerBody, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hx14a, o_se12_m8]
        rw [o_add_neg _ 8 (by norm_num)]
        exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_LOW; omega)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    have hBody_pc : sBody.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 7)) := by
      rw [pc_foldl_linear openD1HornerBody state (by decide), hpc, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by change 0x1000 + 4 * base + 4 * 7 = _; omega)
    have hBody_reg : ∀ r, r ∉ [.x6, .x10, .x12, .x14] → sBody.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openD1HornerBody state r
        (reg_not_in_block openD1HornerBody [.x6, .x10, .x12, .x14] (by decide) r hr)
    have hBody_mem : ∀ a, sBody.getMem a = state.getMem a := fun a =>
      foldl_execInstrBr_getMem_outside_sd .x0 [] openD1HornerBody state a (by decide) (by simp)
    have hBody_x10 : sBody.getReg .x10 = BitVec.ofNat 64 (acc * 67 + dVal) := by
      simp only [sBody, openD1HornerBody, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx14a, hx10, hx22, o_sh35, o_se12_127, o_se12_m8]
      rw [o_add_neg _ 8 (by norm_num), hword3, o_word3_bits_227_w7, o_ofNat_mul, o_ofNat_add]
    have hBody_x12 : sBody.getReg .x12 = BitVec.ofNat 64 rem' := by
      simp only [sBody, openD1HornerBody, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx12a, o_se12_m1]
      rw [o_add_neg _ 1 (by norm_num)]
    have hBody_x14 : sBody.getReg .x14 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * (lo + rem')) := by
      simp only [sBody, openD1HornerBody, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx14b, o_se12_m32]
      rw [o_add_neg _ 32 (by norm_num)]
    have hEnd_reg : ∀ r, sEnd.getReg r = sBody.getReg r := fun r =>
      getReg_execInstrBr_of_ne sBody _ r (by simp [instrDestReg])
    have hEnd_mem : ∀ a, sEnd.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sBody _ a rfl).trans (hBody_mem a)
    have hdig : acc * 67 ^ (rem' + 1) + encodeBase67 (((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop lo).take (rem' + 1)) =
        (acc * 67 + dVal) * 67 ^ rem' + encodeBase67 (((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop lo).take rem') := by
      have hlen_drop : rem' < ((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop lo).length := by
        simp only [List.length_drop, List.length_map]; omega
      have hget : ((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop lo)[rem']'hlen_drop = dVal := by
        simp [dVal]
      have hlen_take : (((lowSibs.map (fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop lo).take rem').length = rem' := by
        rw [List.length_take]; exact Nat.min_eq_left (by omega)
      rw [List.take_succ_eq_append_getElem hlen_drop, hget, encodeBase67_snoc, hlen_take, pow_succ]
      ring
    rw [show 8 * (rem' + 1) + b = openD1HornerBody.length + (1 + (8 * rem' + b)) by
      change 8 * (rem' + 1) + b = 7 + (1 + (8 * rem' + b)); omega]
    apply openReachLe_linear openD1HornerBody hbm (by decide) (by change 0x1000 + 4 * (base + 7) < 2 ^ 64; omega) state hpc hval
    apply openReachLe_single (.BNE .x12 .x0 0x1fe4#13) hbne_lt hbne (by simp) sBody hBody_pc rfl
    cases rem' with
    | zero =>
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 8)) := by
        have hz : (BitVec.ofNat 64 0 != 0#64) = false := by decide
        simp only [sEnd, execInstrBr, hBody_x12, getReg_x0, hBody_pc, hz, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
        exact congrArg (BitVec.ofNat 64) (by omega)
      simp only [Nat.mul_zero, Nat.zero_add]
      refine openReachLe_mono (hcont sEnd hEnd_pc
        (by rw [hEnd_reg, hBody_x10, hdig]; exact congrArg (BitVec.ofNat 64) (by simp [encodeBase67]))
        ((hEnd_reg .x12).trans hBody_x12)
        (by rw [hEnd_reg, hBody_x14]; exact congrArg (BitVec.ofNat 64) (by omega))
        (fun r hr => (hEnd_reg r).trans (hBody_reg r hr))
        hEnd_mem) le_rfl ?_
      intro e hp
      have hcy : blockCycles openD1HornerBody = 10 := rfl
      simpa only [charge_charge, hcy, instructionCycles] using hp
    | succ rem'' =>
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * base) := by
        have hnz : (BitVec.ofNat 64 (rem'' + 1) != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]
          exact o_bv64_ne (by omega) (by decide) (by omega)
        simp only [sEnd, execInstrBr, hBody_x12, getReg_x0, hBody_pc, hnz, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x1fe4#13 = BitVec.ofNat 64 (2 ^ 64 - 28) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [show 0x1000 + 4 * (base + 7) + (2 ^ 64 - 28) = (0x1000 + 4 * base) + 2 ^ 64 by omega,
          Nat.add_mod_right]
      exact ih (by omega) (by omega) (acc * 67 + dVal) sEnd hEnd_pc
        ((hEnd_reg .x10).trans hBody_x10) ((hEnd_reg .x12).trans hBody_x12)
        ((hEnd_reg .x14).trans hBody_x14)
        ((hEnd_reg .x22).trans ((hBody_reg .x22 (by decide)).trans hx22))
        (fun t ht => (read_digest_congr sEnd state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hEnd_mem _)).trans (hlow t ht))
        (fun s' hpc' hx10' hx12' hx14' hreg' hmem' => by
          refine openReachLe_mono (hcont s' hpc' (by rw [hx10', hdig]) hx12' hx14'
            (fun r hr => (hreg' r hr).trans ((hEnd_reg r).trans (hBody_reg r hr)))
            (fun a => (hmem' a).trans (hEnd_mem a))) le_rfl ?_
          intro e hp
          have hcy : blockCycles openD1HornerBody = 10 := rfl
          simp only [charge_charge, hcy, instructionCycles, Nat.zero_add]
          simpa only [show 11 * (rem'' + 1) + 1 + 10 = 11 * (rem'' + 1 + 1) by omega] using hp)

/-! ### D1 chunk encoding: 11-byte emit of the two-limb value (`264..272`) -/

private theorem o_sh56 : (0x38#6).toNat = 56 := rfl

private theorem o_low_byte (v : Nat) :
    (BitVec.ofNat 64 (v % 2 ^ 64) &&& BitVec.ofNat 64 255).truncate 8 = BitVec.ofNat 8 v := by
  change (BitVec.ofNat 64 (v % 2 ^ 64) &&& BitVec.ofNat 64 (2 ^ 8 - 1)).truncate 8 = _
  rw [o_ofNat_and_pow2 _ 8 (by decide), o_truncate8_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

private theorem o_limb_shift8 (v : Nat) :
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

private theorem open_d1_emit11_loop {b : Nat} (dstBase X : Nat) (hX : X < 2 ^ 128)
    (hdst_mem : dstBase + 11 ≤ MEMORY_BYTES)
    (j rem : Nat) (hrem : 1 ≤ rem) (hsum : j + rem = 11)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 264))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 (X / 2 ^ (8 * j) % 2 ^ 64))
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 (X / 2 ^ (8 * j) / 2 ^ 64))
    (hx12 : state.getReg .x12 = BitVec.ofNat 64 j)
    (hx13 : state.getReg .x13 = 11#64)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (dstBase + j))
    {P : Execution → Prop}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 273) →
      s'.getReg .x10 = BitVec.ofNat 64 (X / 2 ^ (8 * 11) % 2 ^ 64) →
      s'.getReg .x25 = BitVec.ofNat 64 (dstBase + 11) →
      (∀ r, r ∉ [.x6, .x10, .x11, .x12, .x25] → s'.getReg r = state.getReg r) →
      (∀ k < rem, s'.getByte (BitVec.ofNat 64 (dstBase + j + k)) =
        BitVec.ofNat 8 (X / 2 ^ (8 * (j + k)))) →
      (∀ a, a < 2 ^ 64 → (a < dstBase + j ∨ dstBase + 11 ≤ a) →
        s'.getByte (BitVec.ofNat 64 a) = state.getByte (BitVec.ofNat 64 a)) →
      (∀ a rLo rHi, a < 2 ^ 64 → rLo % 8 = 0 → rLo ≤ dstBase + j → dstBase + 11 ≤ rHi →
        (a < rLo ∨ rHi ≤ a) → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s' (fun e => P (e.charge (9 * rem) 0))) :
    OpenReachLe (9 * rem + b) state P := by
  have hM := o_mem_eq
  induction rem generalizing j state P with
  | zero => omega
  | succ rem' ih =>
    let bVal : Byte := BitVec.ofNat 8 (X / 2 ^ (8 * j))
    let sBody := openD1Emit11Body.foldl execInstrBr state
    let sEnd := execInstrBr sBody (.BLTU .x12 .x13 0x1fe0#13)
    have hv' : X / 2 ^ (8 * (j + 1)) = X / 2 ^ (8 * j) / 2 ^ 8 := by
      rw [show 8 * (j + 1) = 8 * j + 8 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have hvlt : X / 2 ^ (8 * j) < 2 ^ 128 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hX
    have hval : ∀ (k : Nat) (hk : k < openD1Emit11Body.length),
        memoryArgumentsValid ((openD1Emit11Body.take k).foldl execInstrBr state) openD1Emit11Body[k] = true := by
      intro k hk
      simp only [openD1Emit11Body, List.length_cons, List.length_nil] at hk
      interval_cases k
      · rfl
      · simp only [openD1Emit11Body, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx25, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by omega)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    have hBody_pc : sBody.pc = BitVec.ofNat 64 (0x1000 + 4 * 272) := by
      rw [pc_foldl_linear openD1Emit11Body state (by decide), hpc, ← BitVec.ofNat_add]; rfl
    have hBody_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x12, .x25] → sBody.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openD1Emit11Body state r
        (reg_not_in_block openD1Emit11Body [.x6, .x10, .x11, .x12, .x25] (by decide) r hr)
    have hBody_x10 : sBody.getReg .x10 = BitVec.ofNat 64 (X / 2 ^ (8 * (j + 1)) % 2 ^ 64) := by
      simp only [sBody, openD1Emit11Body, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx10, hx11, o_sh8, o_sh56]
      rw [o_limb_shift8, hv']
    have hBody_x11 : sBody.getReg .x11 = BitVec.ofNat 64 (X / 2 ^ (8 * (j + 1)) / 2 ^ 64) := by
      simp only [sBody, openD1Emit11Body, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx11, o_sh8]
      rw [o_ofNat_shr _ 8 (by omega), hv']
      congr 1
      generalize X / 2 ^ (8 * j) = v
      omega
    have hBody_x12 : sBody.getReg .x12 = BitVec.ofNat 64 (j + 1) := by
      simp only [sBody, openD1Emit11Body, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx12, o_se12_1, o_ofNat_add]
    have hBody_x25 : sBody.getReg .x25 = BitVec.ofNat 64 (dstBase + (j + 1)) := by
      simp only [sBody, openD1Emit11Body, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx25, o_se12_1, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hBody_x13 : sBody.getReg .x13 = 11#64 := (hBody_reg .x13 (by decide)).trans hx13
    have hEnd_mem : ∀ a, sEnd.getMem a = (state.setByte (BitVec.ofNat 64 (dstBase + j)) bVal).getMem a := by
      intro a
      rw [getMem_execInstrBr_of_no_write sBody _ a rfl]
      simp only [sBody, openD1Emit11Body, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx10, hx25, o_se12_0, o_se12_ff, o_bv64_add_zero, o_low_byte]
      exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
    have hEnd_byte : ∀ a, sEnd.getByte a = (state.setByte (BitVec.ofNat 64 (dstBase + j)) bVal).getByte a := fun a => by
      simp only [MachineState.getByte, hEnd_mem]
    have hEnd_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x12, .x25] → sEnd.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne sBody _ r (by simp [instrDestReg])).trans (hBody_reg r hr)
    rw [show 9 * (rem' + 1) + b = openD1Emit11Body.length + (1 + (9 * rem' + b)) by
      change 9 * (rem' + 1) + b = 8 + (1 + (9 * rem' + b)); omega]
    apply openReachLe_linear openD1Emit11Body obe_body (by decide) (by decide) state hpc hval
    apply openReachLe_single (.BLTU .x12 .x13 0x1fe0#13) (by decide) ode_272_bltu (by simp) sBody hBody_pc rfl
    cases rem' with
    | zero =>
      have hj : j + 1 = 11 := by omega
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 273) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (j + 1)) 11#64 = false := o_ult_of_ge (by omega) (by decide) (by omega)
        simp only [sEnd, execInstrBr, hBody_x12, hBody_x13, hBody_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      simp only [Nat.mul_zero, Nat.zero_add]
      refine openReachLe_mono (hcont sEnd hEnd_pc
        (by rw [getReg_execInstrBr_of_ne sBody _ .x10 (by decide), hBody_x10, hj])
        (by rw [getReg_execInstrBr_of_ne sBody _ .x25 (by decide), hBody_x25, hj])
        hEnd_reg
        (fun k hk => by
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [Nat.add_zero, hEnd_byte, o_setByte_getByte_eq, bVal])
        (fun a ha hout => by
          rw [hEnd_byte, o_setByte_getByte_of_ne _ a (dstBase + j) bVal ha (by omega) (by omega)])
        (fun a rLo rHi ha hrlo hlo hhi hreg => by
          rw [hEnd_mem, o_setByte_getMem_of_region_disj _ a (dstBase + j) rLo rHi bVal ha (by omega) hrlo (by omega) hreg]))
        le_rfl ?_
      intro e hp
      have hcy : blockCycles openD1Emit11Body = 8 := rfl
      simpa only [charge_charge, hcy, instructionCycles] using hp
    | succ rem'' =>
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * 264) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (j + 1)) 11#64 = true := o_ult_of_lt (by omega) (by decide) (by omega)
        simp only [sEnd, execInstrBr, hBody_x12, hBody_x13, hBody_pc, hult, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x1fe0#13 = BitVec.ofNat 64 (2 ^ 64 - 32) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      exact ih (j + 1) (by omega) (by omega) sEnd hEnd_pc
        ((getReg_execInstrBr_of_ne sBody _ .x10 (by decide)).trans hBody_x10)
        ((getReg_execInstrBr_of_ne sBody _ .x11 (by decide)).trans hBody_x11)
        ((getReg_execInstrBr_of_ne sBody _ .x12 (by decide)).trans hBody_x12)
        ((getReg_execInstrBr_of_ne sBody _ .x13 (by decide)).trans hBody_x13)
        ((getReg_execInstrBr_of_ne sBody _ .x25 (by decide)).trans hBody_x25)
        (fun s' hpc' hx10' hx25' hreg' hbytes' hout' hmem' =>
          openReachLe_mono (hcont s' hpc' hx10' hx25'
            (fun r hr => (hreg' r hr).trans (hEnd_reg r hr))
            (fun k hk => by
              cases k with
              | zero =>
                simp only [Nat.add_zero]
                rw [hout' (dstBase + j) (by omega) (Or.inl (by omega)), hEnd_byte, o_setByte_getByte_eq]
              | succ k' =>
                have h1 := hbytes' k' (by omega)
                rw [show dstBase + (j + 1) + k' = dstBase + j + (k' + 1) by omega,
                    show j + 1 + k' = j + (k' + 1) by omega] at h1
                exact h1)
            (fun a ha hout => (hout' a ha (by rcases hout with h | h <;> [exact Or.inl (by omega); exact Or.inr h])).trans
              (by rw [hEnd_byte, o_setByte_getByte_of_ne _ a (dstBase + j) bVal ha (by omega) (by omega)]))
            (fun a rLo rHi ha hrlo hlo hhi hreg =>
              (hmem' a rLo rHi ha hrlo (by omega) hhi hreg).trans
                (by rw [hEnd_mem, o_setByte_getMem_of_region_disj _ a (dstBase + j) rLo rHi bVal ha (by omega) hrlo (by omega) hreg])))
            le_rfl (fun e hp => by
              have hcy : blockCycles openD1Emit11Body = 8 := rfl
              simp only [charge_charge, hcy, instructionCycles, Nat.zero_add]
              simpa only [show 9 * (rem'' + 1) + 1 + 8 = 9 * (rem'' + 1 + 1) by omega] using hp))

/-! ### D1 chunk encoding: pure facts for the chunk loop (`232..276`) -/

private def d1All (salt5 : List Nat) (lowSibs : List Digest) : List Nat :=
  salt5 ++ (lowSibs.map fun d => (d.toNat / 2 ^ 224) % 8) ++
    (fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)).map chunkHigh

private theorem encodeBase67_append (xs ys : List Nat) :
    encodeBase67 (xs ++ ys) = encodeBase67 xs + 67 ^ xs.length * encodeBase67 ys := by
  induction xs with
  | nil => simp [encodeBase67]
  | cons x rest ih =>
    simp only [List.cons_append, encodeBase67, ih, List.length_cons, pow_succ]
    ring

private theorem encodeBase67_le128 (ds : List Nat) (hds : ∀ d ∈ ds, d < 128) :
    encodeBase67 ds + 2 ≤ 2 * 67 ^ ds.length := by
  induction ds with
  | nil => simp [encodeBase67]
  | cons d rest ih =>
    have hd : d < 128 := hds d (by simp)
    have hih := ih (fun x hx => hds x (by simp [hx]))
    simp only [encodeBase67, List.length_cons, pow_succ]
    omega

private theorem d1_take_add (l : List Nat) (m n : Nat) :
    l.take (m + n) = l.take m ++ (l.drop m).take n := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    cases l with
    | nil => simp
    | cons a t =>
      rw [Nat.add_right_comm m 1 n]
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, ih]

private theorem d1_chunksOf_drop {α : Type} (xs : List α) (ch : Nat) :
    (chunksOf 15 (by decide) xs).drop ch = chunksOf 15 (by decide) (xs.drop (15 * ch)) := by
  induction ch generalizing xs with
  | zero => simp
  | succ ch ih =>
    cases hxs : xs with
    | nil => simp [chunksOf]
    | cons a rest =>
      rw [chunksOf, List.drop_succ_cons, ih, List.drop_drop]
      congr 2; omega

private theorem o_ofNat_mod (n : Nat) : BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

private theorem o_mulhu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    rv64_mulhu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b / 2 ^ 64) := by
  have hab : a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  apply BitVec.eq_of_toNat_eq
  simp only [rv64_mulhu, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (show a < 2 ^ 128 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 128 by omega)]
  generalize a * b = p at *
  omega

private theorem o_d1_carry (p g : Nat) (hg : g < 2 ^ 64) :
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

/-! ### D1 chunk loop (`232..276`): 15 digits -> 11 bytes + one 3-bit item, then the tail loop -/

private theorem o_se12_10 : signExtend12 0x00a#12 = BitVec.ofNat 64 10 := by decide
private theorem o_se12_15d : signExtend12 0x00f#12 = BitVec.ofNat 64 15 := by decide
private theorem o_se12_480 : signExtend12 0x1e0#12 = BitVec.ofNat 64 480 := by decide
private theorem o_se12_11d : signExtend12 0x00b#12 = BitVec.ofNat 64 11 := by decide

private theorem open_d1_chunk_loop (lowSibs capSibs : List Digest) (salt5 : List Nat) (preBytes : List Byte)
    (hsalt5_lt : ∀ v ∈ salt5, v < 32) (hsalt5_len : salt5.length ≤ LENGTH)
    (hlow_len : lowSibs.length < LENGTH) (hcap_len : capSibs.length < 128)
    (ch remCh : Nat) (hsumCh : ch + remCh = lowSibs.length / 15)
    (hbd : preBytes.length + 11 * remCh + lowSibs.length % 15 + (pack5Loop (((d1All salt5 lowSibs).take salt5.length).drop 0) 0 0).length + (pack3Loop ((d1All salt5 lowSibs).drop salt5.length) 0 0).length +
      31 * capSibs.length ≤ 48 * LENGTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 232))
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 1350125107)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 (15 * ch))
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (15 * (lowSibs.length / 15)))
    (hx22 : state.getReg .x22 = 67#64)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + ch))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 salt5.length)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 lowSibs.length)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 capSibs.length)
    (hpre : ∀ j (hj : j < preBytes.length),
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = preBytes[j])
    (hlow : ∀ t (ht : t < lowSibs.length),
      readBuffer state (OPEN_SCRATCH_LOW + 32 * t) 32 = lowSibs[t])
    (hcap : ∀ s (hs : s < capSibs.length),
      readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s])
    (h5salt : ∀ i (hi : i < salt5.length),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 salt5[i])
    (h5low : ∀ t (ht : t < lowSibs.length),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + t)) =
        BitVec.ofNat 8 (((lowSibs[t]'ht).toNat / 2 ^ 224) % 8))
    (h5top : ∀ c' (hc' : c' < ch),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + c')) =
        BitVec.ofNat 8 (chunkHigh ((fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128))[c']'(by rw [fullChunks_length, List.length_map]; omega)))) :
    OpenReachLe (239 * remCh + 1 + (10 * (lowSibs.length - 15 * (lowSibs.length / 15)) + 6 + (13 * (salt5.length - 0) + 7 + (13 * ((d1All salt5 lowSibs).length - salt5.length) + 12 + (193 * capSibs.length + 5))))) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles ≤ 290 * remCh + 1 + (10 * (lowSibs.length - 15 * (lowSibs.length / 15)) + 6 + (8 * (salt5.length - 0) + 5 * (pack5Loop (((d1All salt5 lowSibs).take salt5.length).drop 0) 0 0).length + 7 + (8 * ((d1All salt5 lowSibs).length - salt5.length) + 5 * (pack3Loop ((d1All salt5 lowSibs).drop salt5.length) 0 0).length + 12 + (193 * capSibs.length + 5)))) ∧
      (e.state.getReg .x11).toNat =
        preBytes.length + 11 * remCh + lowSibs.length % 15 + (pack5Loop (((d1All salt5 lowSibs).take salt5.length).drop 0) 0 0).length + (pack3Loop ((d1All salt5 lowSibs).drop salt5.length) 0 0).length + 31 * capSibs.length ∧
      (∀ j (hj : j < (((((preBytes ++ ((fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop ch).flatMap chunkLow) ++ (lowSibs.drop (15 * (lowSibs.length / 15))).map (fun d : Digest => BitVec.ofNat 8 ((d.toNat / 2 ^ 227) % 128))) ++ pack5Loop (((d1All salt5 lowSibs).take salt5.length).drop 0) 0 0) ++ pack3Loop ((d1All salt5 lowSibs).drop salt5.length) 0 0) ++ capSibs.flatMap (digestToBytes 31)).length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = (((((preBytes ++ ((fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop ch).flatMap chunkLow) ++ (lowSibs.drop (15 * (lowSibs.length / 15))).map (fun d : Digest => BitVec.ofNat 8 ((d.toNat / 2 ^ 227) % 128))) ++ pack5Loop (((d1All salt5 lowSibs).take salt5.length).drop 0) 0 0) ++ pack3Loop ((d1All salt5 lowSibs).drop salt5.length) 0 0) ++ capSibs.flatMap (digestToBytes 31))[j])) := by
  have hM := o_mem_eq; have hL := o_len_eq
  have hA_len : (d1All salt5 lowSibs).length = salt5.length + lowSibs.length + lowSibs.length / 15 := by
    simp only [d1All, List.length_append, List.length_map, fullChunks_length]
  have hA_lt256 : ∀ v ∈ (d1All salt5 lowSibs), v < 256 := by
    intro v hv
    simp only [d1All, List.mem_append, List.mem_map] at hv
    rcases hv with (hs | ⟨d, _, rfl⟩) | ⟨c, _, rfl⟩
    · exact Nat.lt_trans (hsalt5_lt v hs) (by decide)
    · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    · unfold chunkHigh; exact Nat.mod_lt _ (by decide)
  have hdig_lt : ∀ d ∈ (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128), d < 128 := by
    intro d hd
    simp only [List.mem_map] at hd
    obtain ⟨x, _, rfl⟩ := hd
    exact Nat.mod_lt _ (by decide)
  induction remCh generalizing ch preBytes state with
  | zero =>
    have hch : ch = lowSibs.length / 15 := by omega
    subst hch
    have hdrop_nil : (fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop (lowSibs.length / 15) = [] :=
      List.drop_eq_nil_of_le (by rw [fullChunks_length, List.length_map])
    let sBr := execInstrBr state (.BGEU .x20 .x21 0x00b4#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 277) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (15 * (lowSibs.length / 15))) (BitVec.ofNat 64 (15 * (lowSibs.length / 15))) = false :=
        o_ult_of_ge (by omega) (by omega) le_rfl
      simp only [sBr, execInstrBr, hx20, hx21, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x00b4#13 = BitVec.ofNat 64 180 by decide, o_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r =>
      getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    refine openReachLe_mono (b1 := 1 + (10 * (lowSibs.length - 15 * (lowSibs.length / 15)) + 6 + (13 * (salt5.length - 0) + 7 + (13 * ((d1All salt5 lowSibs).length - salt5.length) + 12 + (193 * capSibs.length + 5))))) ?_ (by omega) (fun e hp => hp)
    apply openReachLe_single (.BGEU .x20 .x21 0x00b4#13) (by decide) odc_232_bgeu (by simp) state hpc rfl
    refine openReachLe_mono (open_d1_tail_loop lowSibs capSibs (d1All salt5 lowSibs) hA_lt256 hlow_len hcap_len (by omega)
      salt5.length (by omega) preBytes (15 * (lowSibs.length / 15)) (by omega) (by omega)
      sBr hBr_pc ((hBr_reg .x20).trans hx20) ((hBr_reg .x23).trans hx23)
      (by rw [hBr_reg, hx24, hA_len]; exact congrArg (BitVec.ofNat 64) (by omega))
      ((hBr_reg .x25).trans hx25) ((hBr_reg .x26).trans hx26) ((hBr_reg .x27).trans hx27)
      ((hBr_reg .x28).trans hx28) ((hBr_reg .x29).trans hx29) ((hBr_reg .x31).trans hx31)
      (fun j hj => (o_getByte_of_getMem_eq sBr state _ (hBr_mem _)).trans (hpre j hj))
      (fun t ht => (read_digest_congr sBr state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hBr_mem _)).trans (hlow t ht))
      (fun i hi => by
        rw [o_getByte_of_getMem_eq sBr state _ (hBr_mem _)]
        by_cases hlt0 : i < salt5.length
        · have hge : (d1All salt5 lowSibs)[i]'hi = salt5[i]'hlt0 := by
            simp only [d1All]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt0]
          rw [hge]; exact h5salt i hlt0
        · by_cases hlt : i < salt5.length + lowSibs.length
          · have hge : (d1All salt5 lowSibs)[i]'hi = ((lowSibs[i - salt5.length]'(by omega)).toNat / 2 ^ 224) % 8 := by
              simp only [d1All]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega), List.getElem_map]
            rw [hge, show OPEN_SCRATCH_5BIT + i = OPEN_SCRATCH_5BIT + salt5.length + (i - salt5.length) by omega]
            exact h5low (i - salt5.length) (by omega)
          · have hi' : i - salt5.length - lowSibs.length < lowSibs.length / 15 := by rw [hA_len] at hi; omega
            have hge : (d1All salt5 lowSibs)[i]'hi = chunkHigh ((fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128))[i - salt5.length - lowSibs.length]'(by
                rw [fullChunks_length, List.length_map]; exact hi')) := by
              simp only [d1All]
              rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, List.length_map, List.getElem_map]
              congr 2; omega
            rw [hge, show OPEN_SCRATCH_5BIT + i = OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + (i - salt5.length - lowSibs.length) by omega]
            exact h5top (i - salt5.length - lowSibs.length) hi')
      (fun s hs => (read_digest_congr sBr state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hBr_mem _)).trans (hcap s hs)))
      le_rfl ?_
    intro e ⟨h1, h2, h3, h4, h5⟩
    simp only [hdrop_nil, List.flatMap_nil, List.append_nil, instructionCycles, Execution.charge, Nat.zero_add]
    exact ⟨h1, h2, by omega, by omega, h5⟩
  | succ remCh' ih =>
    have hfull : 15 * ch + 15 ≤ lowSibs.length := by omega
    have hchlt : ch < (fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)).length := by rw [fullChunks_length, List.length_map]; omega
    have hlo5_len : (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5).length = 5 := by
      simp only [List.length_take, List.length_drop, List.length_map]; omega
    have hhi10_len : (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10).length = 10 := by
      simp only [List.length_take, List.length_drop, List.length_map]; omega
    have hg_le := encodeBase67_le128 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5) (fun d hd => hdig_lt d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
    have hY_le := encodeBase67_le128 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10) (fun d hd => hdig_lt d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
    rw [hlo5_len] at hg_le
    rw [hhi10_len] at hY_le
    have h67_5 : (67 : Nat) ^ 5 = 1350125107 := by norm_num
    have h67_10 : (67 : Nat) ^ 10 = 1822837804551761449 := by norm_num
    have hg_lt : encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5) < 2 ^ 64 := by omega
    have hY_lt : encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10) < 2 ^ 64 := by omega
    have hX_lt : (encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5) + 1350125107 * encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10)) < 2 ^ 128 := by omega
    have hdd : ((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).drop 5 = (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5) := by
      rw [List.drop_drop]
    have hsplit : (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 15) = (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5) ++ (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10) := by
      rw [(d1_take_add ((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)) 5 10 : ((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 15 = _), hdd]
    have hXcur : encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 15) = (encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5) + 1350125107 * encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10)) := by
      rw [hsplit, encodeBase67_append, hlo5_len, h67_5]
    have hget : (fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128))[ch]'hchlt = (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 15) := by
      have h1 := d1_chunksOf_drop ((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).take (15 * ((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).length / 15))) ch
      have hne : ((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).take (15 * ((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).length / 15))).drop (15 * ch) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_drop, List.length_take, List.length_map, List.length_nil] at this
        omega
      cases hdl : ((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).take (15 * ((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).length / 15))).drop (15 * ch) with
      | nil => exact (hne hdl).elim
      | cons a rest =>
        rw [hdl, chunksOf] at h1
        have h2 : ((fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop ch).head? = some ((a :: rest).take 15) := by
          unfold fullChunks; rw [h1]; rfl
        rw [List.drop_eq_getElem_cons hchlt, List.head?_cons] at h2
        rw [Option.some.inj h2, ← hdl, List.drop_take, List.take_take]
        congr 1
        simp only [List.length_map]
        omega
    have hdrop_cons : (fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop ch = (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 15) :: (fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop (ch + 1) := by
      rw [List.drop_eq_getElem_cons hchlt, hget]
    let sBr := execInstrBr state (.BGEU .x20 .x21 0x00b4#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 233) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (15 * ch)) (BitVec.ofNat 64 (15 * (lowSibs.length / 15))) = true :=
        o_ult_of_lt (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx21, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r =>
      getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    -- pre block
    let sP1 := openD1ChunkPreBlock.foldl execInstrBr sBr
    have hP1_pc : sP1.pc = BitVec.ofNat 64 (0x1000 + 4 * 238) := by
      rw [pc_foldl_linear openD1ChunkPreBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hP1_mem : ∀ a, sP1.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openD1ChunkPreBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hP1_reg : ∀ r, r ∉ [.x6, .x14, .x10, .x12] → sP1.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openD1ChunkPreBlock sBr r
        (reg_not_in_block openD1ChunkPreBlock [.x6, .x14, .x10, .x12] (by decide) r hr)).trans (hBr_reg r)
    have hP1_x10 : sP1.getReg .x10 = BitVec.ofNat 64 0 := by
      simp only [sP1, openD1ChunkPreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hP1_x12 : sP1.getReg .x12 = BitVec.ofNat 64 10 := by
      simp only [sP1, openD1ChunkPreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_10, BitVec.zero_add]
    have hP1_x14 : sP1.getReg .x14 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * (15 * ch + 5 + 10)) := by
      simp only [sP1, openD1ChunkPreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hBr_reg, hx20, hx28,
        o_sh5, o_ofNat_shl, o_ofNat_add, o_se12_480]
      exact congrArg (BitVec.ofNat 64) (by omega)
    refine openReachLe_mono (b1 := 1 + (openD1ChunkPreBlock.length + (8 * 10 + (openD1ChunkMidBlock.length + (8 * 5 + (openD1CombineBlock.length +
        (9 * 11 + (openD1ChunkEndBlock.length + (1 + (239 * remCh' + 1 + (10 * (lowSibs.length - 15 * (lowSibs.length / 15)) + 6 + (13 * (salt5.length - 0) + 7 + (13 * ((d1All salt5 lowSibs).length - salt5.length) + 12 + (193 * capSibs.length + 5)))))))))))))) ?_
      (by change 1 + (5 + (8 * 10 + (3 + (8 * 5 + (7 + (9 * 11 + (3 + (1 + _)))))))) ≤ _; omega) (fun e hp => hp)
    apply openReachLe_single (.BGEU .x20 .x21 0x00b4#13) (by decide) odc_232_bgeu (by simp) state hpc rfl
    apply openReachLe_linear openD1ChunkPreBlock obc_pre (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [openD1ChunkPreBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply open_d1_horner_loop obh_238 (by decide) odh_245_bne lowSibs hlow_len (15 * ch + 5) 10 (by decide) (by omega) 0
      sP1 hP1_pc hP1_x10 hP1_x12 hP1_x14 ((hP1_reg .x22 (by decide)).trans hx22)
      (fun t ht => (read_digest_congr sP1 state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hP1_mem _)).trans (hlow t ht))
    intro sH1 hH1_pc hH1_x10 hH1_x12 hH1_x14 hH1_reg hH1_mem
    have hH1_x10' : sH1.getReg .x10 = BitVec.ofNat 64 (encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10)) := by
      rw [hH1_x10, Nat.zero_mul, Nat.zero_add]
    -- mid block
    let sP2 := openD1ChunkMidBlock.foldl execInstrBr sH1
    have hP2_pc : sP2.pc = BitVec.ofNat 64 (0x1000 + 4 * 249) := by
      rw [pc_foldl_linear openD1ChunkMidBlock sH1 (by decide), hH1_pc, ← BitVec.ofNat_add]; rfl
    have hP2_mem : ∀ a, sP2.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openD1ChunkMidBlock sH1 a (by decide) (by simp)).trans
        ((hH1_mem a).trans (hP1_mem a))
    have hP2_reg : ∀ r, r ∉ [.x15, .x10, .x12] → sP2.getReg r = sH1.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openD1ChunkMidBlock sH1 r
        (reg_not_in_block openD1ChunkMidBlock [.x15, .x10, .x12] (by decide) r hr)
    have hP2_x15 : sP2.getReg .x15 = BitVec.ofNat 64 (encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10)) := by
      simp only [sP2, openD1ChunkMidBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hH1_x10', o_se12_0, o_bv64_add_zero]
    have hP2_x10 : sP2.getReg .x10 = BitVec.ofNat 64 0 := by
      simp only [sP2, openD1ChunkMidBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hP2_x12 : sP2.getReg .x12 = BitVec.ofNat 64 5 := by
      simp only [sP2, openD1ChunkMidBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_5, BitVec.zero_add]
    apply openReachLe_linear openD1ChunkMidBlock obc_mid (by decide) (by decide) sH1 hH1_pc
      (fun i hi => by simp only [openD1ChunkMidBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply open_d1_horner_loop obh_249 (by decide) odh_256_bne lowSibs hlow_len (15 * ch) 5 (by decide) (by omega) 0
      sP2 hP2_pc hP2_x10 hP2_x12 ((hP2_reg .x14 (by decide)).trans hH1_x14)
      ((hP2_reg .x22 (by decide)).trans ((hH1_reg .x22 (by decide)).trans ((hP1_reg .x22 (by decide)).trans hx22)))
      (fun t ht => (read_digest_congr sP2 state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hP2_mem _)).trans (hlow t ht))
    intro sH2 hH2_pc hH2_x10 hH2_x12 hH2_x14 hH2_reg hH2_mem
    have hH2_x10' : sH2.getReg .x10 = BitVec.ofNat 64 (encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5)) := by
      rw [hH2_x10, Nat.zero_mul, Nat.zero_add]
    have hH2_keep : ∀ r, r ∉ [.x6, .x10, .x12, .x14, .x15] → sH2.getReg r = state.getReg r := fun r hr =>
      (hH2_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
        ((hP2_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
          ((hH1_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
            (hP1_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm)))))
    have hH2_x15 : sH2.getReg .x15 = BitVec.ofNat 64 (encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10)) := (hH2_reg .x15 (by decide)).trans hP2_x15
    have hH2_x16 : sH2.getReg .x16 = BitVec.ofNat 64 1350125107 := (hH2_keep .x16 (by decide)).trans hx16
    -- combine block
    let sP3 := openD1CombineBlock.foldl execInstrBr sH2
    have hP3_pc : sP3.pc = BitVec.ofNat 64 (0x1000 + 4 * 264) := by
      rw [pc_foldl_linear openD1CombineBlock sH2 (by decide), hH2_pc, ← BitVec.ofNat_add]; rfl
    have hP3_mem : ∀ a, sP3.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openD1CombineBlock sH2 a (by decide) (by simp)).trans
        ((hH2_mem a).trans (hP2_mem a))
    have hP3_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13] → sP3.getReg r = sH2.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openD1CombineBlock sH2 r
        (reg_not_in_block openD1CombineBlock [.x6, .x7, .x10, .x11, .x12, .x13] (by decide) r hr)
    have hP3_keep : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] → sP3.getReg r = state.getReg r := fun r hr =>
      (hP3_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
        (hH2_keep r (fun hm => hr (o_mem_subset _ _ (by decide) hm)))
    have hP3_x10 : sP3.getReg .x10 = BitVec.ofNat 64 ((encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5) + 1350125107 * encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10)) / 2 ^ (8 * 0) % 2 ^ 64) := by
      simp only [sP3, openD1CombineBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hH2_x10', hH2_x15, hH2_x16]
      rw [o_ofNat_mul, o_ofNat_add, Nat.mul_zero, pow_zero, Nat.div_one, o_ofNat_mod]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hP3_x11 : sP3.getReg .x11 = BitVec.ofNat 64 ((encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5) + 1350125107 * encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10)) / 2 ^ (8 * 0) / 2 ^ 64) := by
      simp only [sP3, openD1CombineBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hH2_x10', hH2_x15, hH2_x16]
      rw [o_ofNat_mul, o_mulhu_ofNat _ _ (by norm_num) hY_lt, o_d1_carry _ _ hg_lt, Nat.mul_zero, pow_zero, Nat.div_one]
    have hP3_x12 : sP3.getReg .x12 = BitVec.ofNat 64 0 := by
      simp only [sP3, openD1CombineBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hP3_x13 : sP3.getReg .x13 = 11#64 := by
      simp only [sP3, openD1CombineBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_11d, BitVec.zero_add]
    have hP3_x25 : sP3.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + preBytes.length + 0) := by
      rw [hP3_keep .x25 (by decide), hx25, Nat.add_zero]
    apply openReachLe_linear openD1CombineBlock obc_comb (by decide) (by decide) sH2 hH2_pc
      (fun i hi => by simp only [openD1CombineBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply open_d1_emit11_loop (OPEN_PROOF_BASE + preBytes.length) (encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5) + 1350125107 * encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10)) hX_lt
      (by unfold OPEN_PROOF_BASE; omega) 0 11 (by decide) (by decide)
      sP3 hP3_pc hP3_x10 hP3_x11 hP3_x12 hP3_x13 hP3_x25
    intro sE hE_pc hE_x10 hE_x25 hE_reg hE_bytes hE_out hE_mem
    let sCe := openD1ChunkEndBlock.foldl execInstrBr sE
    let sJ := execInstrBr sCe (.JAL .x0 0x1fff50#21)
    have hE_x24 : sE.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + ch) :=
      (hE_reg .x24 (by decide)).trans ((hP3_keep .x24 (by decide)).trans hx24)
    have hCe_val : ∀ (i : Nat) (hi : i < openD1ChunkEndBlock.length),
        memoryArgumentsValid ((openD1ChunkEndBlock.take i).foldl execInstrBr sE) openD1ChunkEndBlock[i] = true := by
      intro i hi
      simp only [openD1ChunkEndBlock, List.length_cons, List.length_nil] at hi
      interval_cases i
      · simp only [List.take_zero, List.foldl_nil, openD1ChunkEndBlock, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hE_x24, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by unfold OPEN_SCRATCH_5BIT; omega)
      · rfl
      · rfl
    have hCe_pc : sCe.pc = BitVec.ofNat 64 (0x1000 + 4 * 276) := by
      rw [pc_foldl_linear openD1ChunkEndBlock sE (by decide), hE_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 232) := by
      simp only [sJ, execInstrBr, setPC_pc, hCe_pc]
      rw [show signExtend21 0x1fff50#21 = BitVec.ofNat 64 (2 ^ 64 - 176) by decide, o_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hCe_reg : ∀ r, r ∉ [.x20, .x24] → sCe.getReg r = sE.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openD1ChunkEndBlock sE r
        (reg_not_in_block openD1ChunkEndBlock [.x20, .x24] (by decide) r hr)
    have hJ_keep : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x20, .x24, .x25] →
        sJ.getReg r = state.getReg r := fun r hr =>
      (o_getReg_jal_x0 sCe _ r).trans
        ((hCe_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
          ((hE_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
            (hP3_keep r (fun hm => hr (o_mem_subset _ _ (by decide) hm)))))
    have hJ_mem : ∀ a, sJ.getMem a = (sE.setByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + ch))
        (BitVec.ofNat 8 ((encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5) + 1350125107 * encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10)) / 2 ^ (8 * 11) % 2 ^ 64))).getMem a := by
      intro a
      rw [getMem_execInstrBr_of_no_write sCe _ a rfl]
      simp only [sCe, openD1ChunkEndBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, hE_x24, hE_x10, o_se12_0, o_bv64_add_zero, o_truncate8_ofNat]
    have hJ_byte : ∀ a, sJ.getByte a = (sE.setByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + ch))
        (BitVec.ofNat 8 ((encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5) + 1350125107 * encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10)) / 2 ^ (8 * 11) % 2 ^ 64))).getByte a := fun a => by
      simp only [MachineState.getByte, hJ_mem]
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (15 * (ch + 1)) := by
      rw [o_getReg_jal_x0 sCe _ .x20]
      simp only [sCe, openD1ChunkEndBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hE_reg .x20 (by decide), hP3_keep .x20 (by decide), hx20, o_se12_15d, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hJ_x24 : sJ.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + (ch + 1)) := by
      rw [o_getReg_jal_x0 sCe _ .x24]
      simp only [sCe, openD1ChunkEndBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hE_x24, o_se12_1, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hnew_len : (chunkLow (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 15)).length = 11 := chunkLow_length _
    have hnew_byte : ∀ k (hk : k < 11), (chunkLow (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 15))[k]'(by rw [hnew_len]; exact hk) =
        BitVec.ofNat 8 ((encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5) + 1350125107 * encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10)) / 2 ^ (8 * k)) := by
      intro k hk
      simp only [chunkLow, natToBytesLE, List.getElem_map, List.getElem_range, hXcur]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      have hdiv : ((encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5) + 1350125107 * encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10)) % 2 ^ 88) / 2 ^ (8 * k) % 256 = ((encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 5) + 1350125107 * encodeBase67 (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch + 5)).take 10)) / 2 ^ (8 * k)) % 256 := by
        have h1 : 2 ^ 88 = (256 * 2 ^ (8 * (10 - k))) * 2 ^ (8 * k) := by
          have : 256 = 2 ^ 8 := rfl
          rw [this, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        rw [h1, Nat.mod_mul_left_div_self, Nat.mod_mul_right_mod]
      exact hdiv
    apply openReachLe_linear openD1ChunkEndBlock obc_end (by decide) (by decide) sE hE_pc hCe_val
    apply openReachLe_single (.JAL .x0 0x1fff50#21) (by decide) odc_276_jal (by simp) sCe hCe_pc rfl
    refine openReachLe_mono (ih (preBytes ++ chunkLow (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 15)) (ch + 1) (by omega)
      (by simp only [List.length_append, hnew_len]; omega)
      sJ hJ_pc ((hJ_keep .x16 (by decide)).trans hx16) hJ_x20
      ((hJ_keep .x21 (by decide)).trans hx21) ((hJ_keep .x22 (by decide)).trans hx22)
      ((hJ_keep .x23 (by decide)).trans hx23) hJ_x24
      (by rw [o_getReg_jal_x0 sCe _ .x25, hCe_reg .x25 (by decide), hE_x25, List.length_append, hnew_len]; exact congrArg (BitVec.ofNat 64) (by omega))
      ((hJ_keep .x26 (by decide)).trans hx26) ((hJ_keep .x27 (by decide)).trans hx27)
      ((hJ_keep .x28 (by decide)).trans hx28) ((hJ_keep .x29 (by decide)).trans hx29)
      ((hJ_keep .x31 (by decide)).trans hx31)
      (fun j hj => by
        rw [hJ_byte, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + j) (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + ch) _
          (by simp only [List.length_append, hnew_len] at hj; unfold OPEN_PROOF_BASE; omega)
          (by unfold OPEN_SCRATCH_5BIT; omega)
          (by simp only [List.length_append, hnew_len] at hj; unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)]
        by_cases hlt : j < preBytes.length
        · rw [List.getElem_append_left hlt,
              hE_out (OPEN_PROOF_BASE + j) (by unfold OPEN_PROOF_BASE; omega) (Or.inl (by omega)),
              o_getByte_of_getMem_eq sP3 state _ (hP3_mem _)]
          exact hpre j hlt
        · have hk : j - preBytes.length < 11 := by simp only [List.length_append, hnew_len] at hj; omega
          rw [List.getElem_append_right (by omega), hnew_byte (j - preBytes.length) hk]
          have hb := hE_bytes (j - preBytes.length) hk
          simp only [Nat.add_zero, Nat.zero_add] at hb
          rw [show OPEN_PROOF_BASE + j = OPEN_PROOF_BASE + preBytes.length + (j - preBytes.length) by omega, hb])
      (fun t ht => by
        rw [read_digest_congr sJ state (OPEN_SCRATCH_LOW + 32 * t) (by unfold OPEN_SCRATCH_LOW; omega)
          (fun j hj => (hJ_mem _).trans
            ((o_setByte_getMem_of_region_disj sE (OPEN_SCRATCH_LOW + 32 * t + 8 * j) (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + ch)
              OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP _ (by unfold OPEN_SCRATCH_LOW; omega)
              (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
              (by unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega)
              (Or.inl (by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_5BIT; omega))).trans
              ((hE_mem (OPEN_SCRATCH_LOW + 32 * t + 8 * j) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH)
                (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_PROOF_BASE; omega)
                (by omega) (by omega) (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; omega))).trans (hP3_mem _))))]
        exact hlow t ht)
      (fun s hs => by
        rw [read_digest_congr sJ state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
          (fun j hj => (hJ_mem _).trans
            ((o_setByte_getMem_of_region_disj sE (OPEN_SCRATCH_CAP + 32 * s + 8 * j) (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + ch)
              OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP _ (by unfold OPEN_SCRATCH_CAP; omega)
              (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
              (by unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega)
              (Or.inr (by unfold OPEN_SCRATCH_CAP; omega))).trans
              ((hE_mem (OPEN_SCRATCH_CAP + 32 * s + 8 * j) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH)
                (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_PROOF_BASE; omega)
                (by omega) (by omega) (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))).trans (hP3_mem _))))]
        exact hcap s hs)
      (fun i hi => by
        rw [hJ_byte, o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + i) (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + ch) _
          (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega),
          hE_out (OPEN_SCRATCH_5BIT + i) (by unfold OPEN_SCRATCH_5BIT; omega)
            (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)),
          o_getByte_of_getMem_eq sP3 state _ (hP3_mem _)]
        exact h5salt i hi)
      (fun t ht => by
        rw [hJ_byte, o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + salt5.length + t) (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + ch) _
          (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega),
          hE_out (OPEN_SCRATCH_5BIT + salt5.length + t) (by unfold OPEN_SCRATCH_5BIT; omega)
            (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)),
          o_getByte_of_getMem_eq sP3 state _ (hP3_mem _)]
        exact h5low t ht)
      (fun c' hc' => by
        rw [hJ_byte]
        by_cases hcc : c' = ch
        · subst hcc
          rw [o_setByte_getByte_eq]
          have hgc : (fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128))[c']'(by rw [fullChunks_length, List.length_map]; omega) = (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * c')).take 15) := hget
          rw [hgc]
          unfold chunkHigh
          rw [hXcur]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat, Nat.reduceMul]
          omega
        · rw [o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + c') (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + ch) _
            (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega),
            hE_out (OPEN_SCRATCH_5BIT + salt5.length + lowSibs.length + c') (by unfold OPEN_SCRATCH_5BIT; omega)
              (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)),
            o_getByte_of_getMem_eq sP3 state _ (hP3_mem _)]
          exact h5top c' (by omega))) le_rfl ?_
    intro e ⟨h1, h2, h3, h4, h5⟩
    have hcy1 : blockCycles openD1ChunkPreBlock = 5 := rfl
    have hcy2 : blockCycles openD1ChunkMidBlock = 3 := rfl
    have hcy3 : blockCycles openD1CombineBlock = 13 := rfl
    have hcy4 : blockCycles openD1ChunkEndBlock = 3 := rfl
    have hlist : (preBytes ++ chunkLow (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop (15 * ch)).take 15)) ++ ((fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop (ch + 1)).flatMap chunkLow =
        preBytes ++ ((fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)).drop ch).flatMap chunkLow := by
      rw [hdrop_cons, List.flatMap_cons, List.append_assoc]
    rw [hlist] at h5
    simp only [List.length_append, hnew_len] at h4
    simp only [hcy1, hcy2, hcy3, hcy4, charge_charge, instructionCycles, Execution.charge, Nat.zero_add]
    exact ⟨h1, h2, by omega, by omega, h5⟩

/-! ### D1 proof layout and cost of everything after the Phase 3 copy loop -/

private def d1Full (saltBytes : List Byte) (salt5 : List Nat) (lowSibs capSibs : List Digest) : List Byte :=
  (((((saltBytes ++ lowSibs.flatMap (digestToBytes 28)) ++ (fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)).flatMap chunkLow) ++
    (lowSibs.drop (15 * (lowSibs.length / 15))).map (fun d : Digest => BitVec.ofNat 8 ((d.toNat / 2 ^ 227) % 128))) ++
    pack5Loop (((d1All salt5 lowSibs).take salt5.length).drop 0) 0 0) ++ pack3Loop ((d1All salt5 lowSibs).drop salt5.length) 0 0) ++ capSibs.flatMap (digestToBytes 31)

private def d1Steps (k ml caps : Nat) : Nat :=
  239 * (ml / 15) + 1 + (10 * (ml - 15 * (ml / 15)) + 6 + (13 * k + 7 + (13 * (ml + ml / 15) + 12 + (193 * caps + 5))))

private def d1Cycles (k ml caps : Nat) : Nat :=
  290 * (ml / 15) + 1 + (10 * (ml - 15 * (ml / 15)) + 6 + (8 * k + 5 * ((5 * k + 7) / 8) + 7 +
    (8 * (ml + ml / 15) + 5 * ((3 * (ml + ml / 15) + 7) / 8) + 12 + (193 * caps + 5))))

/-- Low and cap siblings share the same frontier. Count the 15-digit
chunks, leftover digits and three-bit stream together before taking maxima. -/
private theorem scored_pack_cycles (ml caps : Nat) (shared : ml + 2 * caps ≤ 2176) :
    182 * ml + 15 + d1Cycles 128 ml caps ≤ 462485 := by
  have hq : ml / 15 ≤ 145 := by omega
  have ht : 15 * (ml / 15) ≤ ml := by omega
  have hs : (3 * (ml + ml / 15) + 7) / 8 ≤ 871 := by omega
  have hc : 200 * ml + 193 * caps ≤ 435200 := by omega
  unfold d1Cycles
  omega

private theorem d1All_length (salt5 : List Nat) (lowSibs : List Digest) :
    (d1All salt5 lowSibs).length = salt5.length + lowSibs.length + lowSibs.length / 15 := by
  simp only [d1All, List.length_append, List.length_map, fullChunks_length]

private theorem d1_p5_length (salt5 : List Nat) (lowSibs : List Digest) :
    (pack5Loop (((d1All salt5 lowSibs).take salt5.length).drop 0) 0 0).length = (5 * salt5.length + 7) / 8 := by
  have h : ∀ xs : List Nat, pack5Loop xs 0 0 = pack5 xs := fun _ => rfl
  rw [h, pack5_length, List.drop_zero, List.length_take, d1All_length]
  congr 2; omega

private theorem d1_p3_length (salt5 : List Nat) (lowSibs : List Digest) :
    (pack3Loop ((d1All salt5 lowSibs).drop salt5.length) 0 0).length = (3 * (lowSibs.length + lowSibs.length / 15) + 7) / 8 := by
  have h : ∀ xs : List Nat, pack3Loop xs 0 0 = pack3 xs := fun _ => rfl
  rw [h, pack3_length, List.length_drop, d1All_length]
  congr 2; omega

private theorem d1Full_length (saltBytes : List Byte) (salt5 : List Nat) (lowSibs capSibs : List Digest) :
    (d1Full saltBytes salt5 lowSibs capSibs).length =
      saltBytes.length + 28 * lowSibs.length + 11 * (lowSibs.length / 15) + lowSibs.length % 15 +
        (5 * salt5.length + 7) / 8 + (3 * (lowSibs.length + lowSibs.length / 15) + 7) / 8 + 31 * capSibs.length := by
  have h28 : (lowSibs.flatMap (digestToBytes 28)).length = 28 * lowSibs.length := by
    rw [List.length_flatMap]
    have hm : (lowSibs.map fun d => (digestToBytes 28 d).length) = lowSibs.map (fun _ => 28) :=
      List.map_congr_left fun _ _ => by simp [digestToBytes]
    rw [hm, o_list_sum_const]; omega
  have h31 : (capSibs.flatMap (digestToBytes 31)).length = 31 * capSibs.length := by
    rw [List.length_flatMap]
    have hm : (capSibs.map fun d => (digestToBytes 31 d).length) = capSibs.map (fun _ => 31) :=
      List.map_congr_left fun _ _ => by simp [digestToBytes]
    rw [hm, o_list_sum_const]; omega
  have hc := chunkLow_total (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)
  rw [List.length_map] at hc
  simp only [d1Full, List.length_append, List.length_map, List.length_drop, h28, h31, hc, d1_p5_length, d1_p3_length]
  omega

private theorem o_d1_sub_rem (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 15) = BitVec.ofNat 64 (15 * (n / 15)) := by
  have h15 : (BitVec.ofNat 64 15 == 0#64) = false := by decide
  simp only [rv64_remu, h15, Bool.false_eq_true, ↓reduceIte]
  have hr : BitVec.ofNat 64 n % BitVec.ofNat 64 15 = BitVec.ofNat 64 (n % 15) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, show (15 : Nat) % 2 ^ 64 = 15 from rfl]
    omega
  rw [hr, o_ofNat_sub (by omega) hn]
  congr 1; omega

/-! ### Phase 3: Emit `28 * mLow` Low Sibling Bytes + Low 5-Bit Remainders (`110..141`) -/

private theorem d1Full_spec_shape (saltBytes : List Byte) (salt5 : List Nat) (lowSibs capSibs : List Digest) :
    d1Full saltBytes salt5 lowSibs capSibs =
      saltBytes ++ (lowSibs.flatMap fun d => digestToBytes 28 d) ++
        ((fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)).flatMap chunkLow) ++
        (((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).drop
          (15 * ((lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128).length / 15))).map fun d => BitVec.ofNat 8 d) ++
        pack5 salt5 ++
        pack3 ((lowSibs.map fun d => (d.toNat / 2 ^ 224) % 8) ++
          (fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)).map chunkHigh) ++
        (capSibs.flatMap fun d => digestToBytes 31 d) := by
  have ht : (d1All salt5 lowSibs).take salt5.length = salt5 := by
    simp only [d1All, List.append_assoc, List.take_left']
  have hd : (d1All salt5 lowSibs).drop salt5.length = (lowSibs.map fun d => (d.toNat / 2 ^ 224) % 8) ++
      (fullChunks (lowSibs.map fun d : Digest => (d.toNat / 2 ^ 227) % 128)).map chunkHigh := by
    simp only [d1All, List.append_assoc, List.drop_left']
  unfold d1Full
  rw [ht, hd, List.drop_zero]
  simp only [List.length_map, List.map_drop, List.map_map, pack5, pack3]
  rfl

private theorem open_phase3_loop (lowSibs capSibs : List Digest) (saltBytes : List Byte)
    (salt5 : List Nat) (hsalt5_lt : ∀ v ∈ salt5, v < 32) (hsalt5_len : salt5.length ≤ LENGTH)
    (hlow_len : lowSibs.length < LENGTH) (hcap_len : capSibs.length < 128)
    (hproof_bd : saltBytes.length + 28 * lowSibs.length + 11 * (lowSibs.length / 15) + lowSibs.length % 15 +
      (5 * salt5.length + 7) / 8 + (3 * (lowSibs.length + lowSibs.length / 15) + 7) / 8 + 31 * capSibs.length ≤ 48 * LENGTH)
    (t rem : Nat) (hsum : t + rem = lowSibs.length)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 126))
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 t)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + t))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + saltBytes.length + 28 * t))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 salt5.length)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW)
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 lowSibs.length)
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 capSibs.length)
    (hsalt : ∀ j (hj : j < saltBytes.length),
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = saltBytes[j])
    (h5salt : ∀ i (hi : i < salt5.length),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 salt5[i])
    (hdone28 : ∀ s (hs : s < t), ∀ b < 28,
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + saltBytes.length + 28 * s + b)) =
        (lowSibs[s]'(by omega)).extractLsb' (8 * b) 8)
    (hdone5 : ∀ s (hs : s < t),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + s)) =
        BitVec.ofNat 8 (((lowSibs[s]'(by omega)).toNat / 2 ^ 224) % 8))
    (hlow : ∀ s (hs : s < lowSibs.length),
      readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s])
    (hcap : ∀ s (hs : s < capSibs.length),
      readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capSibs[s]) :
    OpenReachLe (182 * rem + 12 + d1Steps salt5.length lowSibs.length capSibs.length) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles ≤ 182 * rem + 15 + d1Cycles salt5.length lowSibs.length capSibs.length ∧
      (e.state.getReg .x11).toNat = (d1Full saltBytes salt5 lowSibs capSibs).length ∧
      (∀ j (hj : j < (d1Full saltBytes salt5 lowSibs capSibs).length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = (d1Full saltBytes salt5 lowSibs capSibs)[j])) := by
  have hM := o_mem_eq; have hL := o_len_eq
  let low28Bytes := lowSibs.flatMap (digestToBytes 28)
  have hA_len := d1All_length salt5 lowSibs
  have hP5len := d1_p5_length salt5 lowSibs
  have hP3len := d1_p3_length salt5 lowSibs
  have hlow28_len : low28Bytes.length = 28 * lowSibs.length := by
    rw [List.length_flatMap]
    have hm : (lowSibs.map fun d => (digestToBytes 28 d).length) = lowSibs.map (fun _ => 28) :=
      List.map_congr_left fun _ _ => by simp [digestToBytes]
    rw [hm, o_list_sum_const]; omega
  induction rem generalizing t state with
  | zero =>
    have ht_eq : t = lowSibs.length := by omega
    let sBr := execInstrBr state (.BGEU .x20 .x29 0x0050#13)
    let sJ0 := execInstrBr sBr (.JAL .x0 0x000130#21)
    let s4I := openD1InitBlock.foldl execInstrBr sJ0
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 146) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 lowSibs.length) = false :=
        o_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx29, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0050#13 = BitVec.ofNat 64 80 by decide, o_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hJ0_pc : sJ0.pc = BitVec.ofNat 64 (0x1000 + 4 * 222) := by
      simp only [sJ0, execInstrBr, setPC_pc, hBr_pc]
      rw [show signExtend21 0x000130#21 = BitVec.ofNat 64 304 by decide, o_ofNat_add]
    have hJ0_reg : ∀ r, sJ0.getReg r = state.getReg r := fun r =>
      (o_getReg_jal_x0 sBr _ r).trans (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg]))
    have hJ0_mem : ∀ a, sJ0.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sBr _ a rfl).trans (hBr_mem a)
    have h4I_pc : s4I.pc = BitVec.ofNat 64 (0x1000 + 4 * 232) := by
      rw [pc_foldl_linear openD1InitBlock sJ0 (by decide), hJ0_pc, ← BitVec.ofNat_add]; rfl
    have h4I_mem : ∀ a, s4I.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openD1InitBlock sJ0 a (by decide) (by simp)).trans (hJ0_mem a)
    have h4I_reg : ∀ r, r ∉ [.x22, .x16, .x20, .x6, .x7, .x21] → s4I.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openD1InitBlock sJ0 r
        (reg_not_in_block openD1InitBlock [.x22, .x16, .x20, .x6, .x7, .x21] (by decide) r hr)).trans (hJ0_reg r)
    have h4I_x16 : s4I.getReg .x16 = BitVec.ofNat 64 1350125107 := by
      simp only [s4I, openD1InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have h4I_x20 : s4I.getReg .x20 = BitVec.ofNat 64 (15 * 0) := by
      simp only [s4I, openD1InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have h4I_x22 : s4I.getReg .x22 = 67#64 := by
      simp only [s4I, openD1InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have h4I_x21 : s4I.getReg .x21 = BitVec.ofNat 64 (15 * (lowSibs.length / 15)) := by
      simp only [s4I, openD1InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hJ0_reg, hx29,
        o_se12_15d, BitVec.zero_add]
      exact o_d1_sub_rem _ (by omega)
    refine openReachLe_mono (b1 := 1 + (1 + (openD1InitBlock.length + (239 * (lowSibs.length / 15) + 1 +
        (10 * (lowSibs.length - 15 * (lowSibs.length / 15)) + 6 +
          (13 * (salt5.length - 0) + 7 + (13 * ((d1All salt5 lowSibs).length - salt5.length) + 12 + (193 * capSibs.length + 5)))))))) ?_
      (by unfold d1Steps; rw [hA_len]; change 1 + (1 + (10 + _)) ≤ _; omega) (fun e hp => hp)
    apply openReachLe_single (.BGEU .x20 .x29 0x0050#13) (by decide) odm_122_bgeu (by simp) state hpc rfl
    apply openReachLe_single (.JAL .x0 0x000130#21) (by decide) odm_146_jal (by simp) sBr hBr_pc rfl
    apply openReachLe_linear openD1InitBlock obm_d1_init (by decide) (by decide) sJ0 hJ0_pc
      (fun i hi => by simp only [openD1InitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    refine openReachLe_mono (open_d1_chunk_loop lowSibs capSibs salt5 (saltBytes ++ low28Bytes) hsalt5_lt hsalt5_len hlow_len hcap_len
      0 (lowSibs.length / 15) (by omega)
      (by simp only [List.length_append, hlow28_len]; rw [hP5len, hP3len]; omega)
      s4I h4I_pc h4I_x16 h4I_x20 h4I_x21 h4I_x22
      ((h4I_reg .x23 (by decide)).trans hx23)
      (by rw [h4I_reg .x24 (by decide), hx24, ht_eq, Nat.add_zero])
      (by rw [h4I_reg .x25 (by decide), hx25, ht_eq, List.length_append, hlow28_len]; exact congrArg (BitVec.ofNat 64) (by omega))
      ((h4I_reg .x26 (by decide)).trans hx26)
      ((h4I_reg .x27 (by decide)).trans hx27)
      ((h4I_reg .x28 (by decide)).trans hx28)
      ((h4I_reg .x29 (by decide)).trans hx29)
      ((h4I_reg .x31 (by decide)).trans hx31)
      (fun j hj => by
        rw [o_getByte_of_getMem_eq s4I state _ (h4I_mem _)]
        by_cases hlt : j < saltBytes.length
        · rw [List.getElem_append_left hlt]; exact hsalt j hlt
        · have hj2 : j - saltBytes.length < low28Bytes.length := by rw [List.length_append] at hj; omega
          rw [List.getElem_append_right (by omega)]
          have hfm28 : ∀ (ds : List Digest) (idx : Nat) (hidx : idx < (ds.flatMap (digestToBytes 28)).length),
              (ds.flatMap (digestToBytes 28))[idx]'hidx =
                (ds[idx / 28]'(by
                  rw [List.length_flatMap] at hidx
                  have hm : (ds.map fun d => (digestToBytes 28 d).length) = ds.map (fun _ => 28) :=
                    List.map_congr_left fun _ _ => by simp [digestToBytes]
                  rw [hm, o_list_sum_const] at hidx; omega)).extractLsb' (8 * (idx % 28)) 8 := by
            intro ds
            induction ds with
            | nil => intro idx hidx; simp at hidx
            | cons d rest ihds =>
              intro idx hidx
              simp only [List.flatMap_cons]
              by_cases h28 : idx < 28
              · rw [List.getElem_append_left (by simpa [digestToBytes] using h28)]
                simp only [digestToBytes, List.getElem_map, List.getElem_range,
                  Nat.div_eq_of_lt h28, List.getElem_cons_zero, Nat.mod_eq_of_lt h28]
              · rw [List.getElem_append_right (by simp [digestToBytes]; omega)]
                have hlen28 : (digestToBytes 28 d).length = 28 := by simp [digestToBytes]
                have hidx' : idx - 28 < (rest.flatMap (digestToBytes 28)).length := by
                  simp only [List.flatMap_cons, List.length_append, hlen28] at hidx; omega
                simp only [hlen28]
                rw [ihds (idx - 28) hidx']
                have hdiv : idx / 28 = (idx - 28) / 28 + 1 := by omega
                have hmod : idx % 28 = (idx - 28) % 28 := by omega
                simp only [hdiv, hmod, List.getElem_cons_succ]
          rw [hfm28 lowSibs (j - saltBytes.length) hj2]
          have haddr : OPEN_PROOF_BASE + j = OPEN_PROOF_BASE + saltBytes.length + 28 * ((j - saltBytes.length) / 28) + ((j - saltBytes.length) % 28) := by omega
          rw [haddr]
          exact hdone28 ((j - saltBytes.length) / 28) (by rw [hlow28_len] at hj2; omega) ((j - saltBytes.length) % 28) (Nat.mod_lt _ (by decide)))
      (fun s hs => (read_digest_congr s4I state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => h4I_mem _)).trans (hlow s hs))
      (fun s hs => (read_digest_congr s4I state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => h4I_mem _)).trans (hcap s hs))
      (fun i hi => (o_getByte_of_getMem_eq s4I state _ (h4I_mem _)).trans (h5salt i hi))
      (fun s hs => (o_getByte_of_getMem_eq s4I state _ (h4I_mem _)).trans (hdone5 s (by omega)))
      (fun _ hc' => absurd hc' (Nat.not_lt_zero _))) le_rfl ?_
    intro e ⟨h1, h2, h3, h4, h5⟩
    have hcy : blockCycles openD1InitBlock = 13 := rfl
    simp only [hcy, instructionCycles, Execution.charge, Nat.zero_add] at h3 h4 h5 ⊢
    refine ⟨h1, h2, ?_, ?_, h5⟩
    · rw [hP5len, hP3len, hA_len] at h3
      unfold d1Cycles
      omega
    · rw [d1Full_length]
      rw [hP5len, hP3len] at h4
      simp only [List.length_append, hlow28_len] at h4
      omega
  | succ rem' ih =>
    have ht_lt : t < lowSibs.length := by omega
    let sBr := execInstrBr state (.BGEU .x20 .x29 0x0050#13)
    let sPre := openPhase3PreCopyBlock.foldl execInstrBr sBr
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 127) := by
      have hult : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 lowSibs.length) = true := o_ult_of_lt (by omega) (by omega) ht_lt
      simp only [sBr, execInstrBr, hx20, hx29, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have hPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * 131) := by
      rw [pc_foldl_linear openPhase3PreCopyBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hPre_mem : ∀ a, sPre.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase3PreCopyBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have hPre_reg : ∀ r, r ∉ [.x6, .x10, .x11, .x12] → sPre.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openPhase3PreCopyBlock sBr r
        (reg_not_in_block openPhase3PreCopyBlock [.x6, .x10, .x11, .x12] (by decide) r hr)).trans
        (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg]))
    have hPre_x10 : sPre.getReg .x10 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * t) := by
      have hx20' : sBr.getReg .x20 = BitVec.ofNat 64 t := (getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20
      have hx28' : sBr.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW := (getReg_execInstrBr_of_ne state _ .x28 (by decide)).trans hx28
      simp only [sPre, openPhase3PreCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx20', hx28',
        o_sh5, o_ofNat_shl, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hPre_x11 : sPre.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [sPre, openPhase3PreCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hPre_x12 : sPre.getReg .x12 = BitVec.ofNat 64 28 := by
      simp only [sPre, openPhase3PreCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_28, BitVec.zero_add]
    refine openReachLe_mono (b1 := 1 + (openPhase3PreCopyBlock.length + (6 * 28 + (openPhase3PostCopyBlock.length + (1 +
        (182 * rem' + 12 + d1Steps salt5.length lowSibs.length capSibs.length)))))) ?_
      (by change 1 + (4 + (168 + (8 + (1 + _)))) ≤ _; omega) (fun e hp => hp)
    apply openReachLe_single (.BGEU .x20 .x29 0x0050#13) (by decide) odm_122_bgeu (by simp) state hpc rfl
    apply openReachLe_linear openPhase3PreCopyBlock obm_p3_pre (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [openPhase3PreCopyBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply open_copy_bytes_loop obm_p3_copy (by decide) odm_132_bltu
      (OPEN_SCRATCH_LOW + 32 * t) (OPEN_PROOF_BASE + saltBytes.length + 28 * t) 28 0 28
      (by decide) (by decide)
      (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_PROOF_BASE; omega)
      (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; omega))
      sPre hPre_pc (by simpa using hPre_x10)
      (by simpa using (hPre_reg .x25 (by decide)).trans hx25) hPre_x11 hPre_x12
    intro sCp hCp_pc _hCp_x10 hCp_x25 hCp_reg hCp_bytes hCp_out hCp_mem
    let sPost := openPhase3PostCopyBlock.foldl execInstrBr sCp
    let sJ := execInstrBr sPost (.JAL .x0 0x1fffb4#21)
    have hCp_x20 : sCp.getReg .x20 = BitVec.ofNat 64 t := (hCp_reg .x20 (by decide)).trans ((hPre_reg .x20 (by decide)).trans hx20)
    have hCp_x24 : sCp.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + t) := (hCp_reg .x24 (by decide)).trans ((hPre_reg .x24 (by decide)).trans hx24)
    have hCp_x28 : sCp.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW := (hCp_reg .x28 (by decide)).trans ((hPre_reg .x28 (by decide)).trans hx28)
    have hPost_val : ∀ (i : Nat) (hi : i < openPhase3PostCopyBlock.length),
        memoryArgumentsValid ((openPhase3PostCopyBlock.take i).foldl execInstrBr sCp) openPhase3PostCopyBlock[i] = true := by
      intro i hi
      simp only [openPhase3PostCopyBlock, List.length_cons, List.length_nil] at hi
      interval_cases i
      · rfl
      · rfl
      · simp only [openPhase3PostCopyBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hCp_x20, hCp_x28, o_sh5, o_ofNat_shl, o_ofNat_add, o_se12_24]
        rw [show OPEN_SCRATCH_LOW + t * 2 ^ 5 + 24 = OPEN_SCRATCH_LOW + 32 * t + 24 by omega]
        exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_LOW; omega)
      · rfl
      · rfl
      · simp only [openPhase3PostCopyBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hCp_x24, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by unfold OPEN_SCRATCH_5BIT; omega)
      · rfl
      · rfl
    have hPost_pc : sPost.pc = BitVec.ofNat 64 (0x1000 + 4 * 145) := by
      rw [pc_foldl_linear openPhase3PostCopyBlock sCp (by decide), hCp_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 126) := by
      simp only [sJ, execInstrBr, setPC_pc, hPost_pc]
      rw [show signExtend21 0x1fffb4#21 = BitVec.ofNat 64 (2 ^ 64 - 76) by decide, o_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hCp_low : ∀ s (hs : s < lowSibs.length), readBuffer sCp (OPEN_SCRATCH_LOW + 32 * s) 32 = lowSibs[s] := fun s hs =>
      (read_digest_congr sCp state (OPEN_SCRATCH_LOW + 32 * s) (by unfold OPEN_SCRATCH_LOW; omega)
        (fun j hj => (hCp_mem (OPEN_SCRATCH_LOW + 32 * s + 8 * j) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH)
          (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_PROOF_BASE; omega)
          (by omega) (by omega) (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_LOW; omega))).trans (hPre_mem _))).trans (hlow s hs)
    have hword3 : sCp.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * t + 24)) =
        (lowSibs[t]'ht_lt).extractLsb' 192 64 := by
      have hrb := read_digest_word sCp (OPEN_SCRATCH_LOW + 32 * t) 3 (by unfold OPEN_SCRATCH_LOW; omega) (by decide)
      rw [hCp_low t ht_lt] at hrb; exact hrb.symm
    let b5Val : Byte := BitVec.ofNat 8 (((lowSibs[t]'ht_lt).toNat / 2 ^ 224) % 8)
    have hJ_mem : ∀ a, sJ.getMem a = (sCp.setByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + t)) b5Val).getMem a := by
      intro a
      rw [getMem_execInstrBr_of_no_write sPost _ a rfl]
      simp only [sPost, openPhase3PostCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hCp_x20, hCp_x28, hCp_x24, o_sh5, o_sh32, o_ofNat_shl, o_ofNat_add, o_se12_0, o_se12_24, o_se12_7, o_bv64_add_zero]
      rw [show OPEN_SCRATCH_LOW + t * 2 ^ 5 + 24 = OPEN_SCRATCH_LOW + 32 * t + 24 by omega,
          hword3, o_word3_bits_224_w3, o_truncate8_ofNat]
      exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
    have hJ_byte : ∀ a, sJ.getByte a = (sCp.setByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + t)) b5Val).getByte a := fun a => by
      simp only [MachineState.getByte, hJ_mem]
    have hPost_reg : ∀ r, r ∉ [.x6, .x10, .x20, .x24] → sPost.getReg r = sCp.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openPhase3PostCopyBlock sCp r
        (reg_not_in_block openPhase3PostCopyBlock [.x6, .x10, .x20, .x24] (by decide) r hr)
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (t + 1) := by
      rw [getReg_execInstrBr_of_ne sPost _ .x20 (by decide)]
      simp only [sPost, openPhase3PostCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hCp_x20, o_se12_1, o_ofNat_add]
    have hJ_x24 : sJ.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + (t + 1)) := by
      rw [getReg_execInstrBr_of_ne sPost _ .x24 (by decide)]
      simp only [sPost, openPhase3PostCopyBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, o_setByte_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hCp_x24, o_se12_1, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hJ_x25 : sJ.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + saltBytes.length + 28 * (t + 1)) := by
      rw [getReg_execInstrBr_of_ne sPost _ .x25 (by decide), hPost_reg .x25 (by decide), hCp_x25]
      exact congrArg (BitVec.ofNat 64) (by omega)
    apply openReachLe_linear openPhase3PostCopyBlock obm_p3_post (by decide) (by decide) sCp hCp_pc hPost_val
    apply openReachLe_single (.JAL .x0 0x1fffb4#21) (by decide) odm_141_jal (by simp) sPost hPost_pc rfl
    refine openReachLe_mono (ih (t + 1) (by omega) sJ hJ_pc hJ_x20
      ((getReg_execInstrBr_of_ne sPost _ .x23 (by decide)).trans ((hPost_reg .x23 (by decide)).trans ((hCp_reg .x23 (by decide)).trans ((hPre_reg .x23 (by decide)).trans hx23))))
      hJ_x24 hJ_x25
      ((getReg_execInstrBr_of_ne sPost _ .x26 (by decide)).trans ((hPost_reg .x26 (by decide)).trans ((hCp_reg .x26 (by decide)).trans ((hPre_reg .x26 (by decide)).trans hx26))))
      ((getReg_execInstrBr_of_ne sPost _ .x27 (by decide)).trans ((hPost_reg .x27 (by decide)).trans ((hCp_reg .x27 (by decide)).trans ((hPre_reg .x27 (by decide)).trans hx27))))
      ((getReg_execInstrBr_of_ne sPost _ .x28 (by decide)).trans ((hPost_reg .x28 (by decide)).trans hCp_x28))
      ((getReg_execInstrBr_of_ne sPost _ .x29 (by decide)).trans ((hPost_reg .x29 (by decide)).trans ((hCp_reg .x29 (by decide)).trans ((hPre_reg .x29 (by decide)).trans hx29))))
      ((getReg_execInstrBr_of_ne sPost _ .x31 (by decide)).trans ((hPost_reg .x31 (by decide)).trans ((hCp_reg .x31 (by decide)).trans ((hPre_reg .x31 (by decide)).trans hx31))))
      (fun j hj => by
        rw [hJ_byte, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + j) (OPEN_SCRATCH_5BIT + salt5.length + t) _
          (by unfold OPEN_PROOF_BASE; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
          (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega),
          hCp_out (OPEN_PROOF_BASE + j) (by unfold OPEN_PROOF_BASE; omega) (Or.inl (by omega)),
          o_getByte_of_getMem_eq sPre state _ (hPre_mem _)]
        exact hsalt j hj)
      (fun i hi => by
        rw [hJ_byte, o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + i) (OPEN_SCRATCH_5BIT + salt5.length + t) _
          (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega),
          hCp_out (OPEN_SCRATCH_5BIT + i) (by unfold OPEN_SCRATCH_5BIT; omega)
            (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)),
          o_getByte_of_getMem_eq sPre state _ (hPre_mem _)]
        exact h5salt i hi)
      (fun s hs b hb => by
        rw [hJ_byte, o_setByte_getByte_of_ne _ (OPEN_PROOF_BASE + saltBytes.length + 28 * s + b) (OPEN_SCRATCH_5BIT + salt5.length + t) _
          (by unfold OPEN_PROOF_BASE; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
          (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)]
        by_cases hst : s = t
        · subst hst
          have hcb := hCp_bytes b hb
          simp only [Nat.add_zero] at hcb
          rw [hcb, o_getByte_of_getMem_eq sPre state _ (hPre_mem _),
              o_readBuffer_32_byte state (OPEN_SCRATCH_LOW + 32 * s) b (by omega), hlow s ht_lt]
        · rw [hCp_out (OPEN_PROOF_BASE + saltBytes.length + 28 * s + b) (by unfold OPEN_PROOF_BASE; omega) (Or.inl (by omega)),
              o_getByte_of_getMem_eq sPre state _ (hPre_mem _)]
          exact hdone28 s (by omega) b hb)
      (fun s hs => by
        rw [hJ_byte]
        by_cases hst : s = t
        · subst hst; rw [o_setByte_getByte_eq]
        · rw [o_setByte_getByte_of_ne _ (OPEN_SCRATCH_5BIT + salt5.length + s) (OPEN_SCRATCH_5BIT + salt5.length + t) _
            (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega),
            hCp_out (OPEN_SCRATCH_5BIT + salt5.length + s) (by unfold OPEN_SCRATCH_5BIT; omega)
              (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)),
            o_getByte_of_getMem_eq sPre state _ (hPre_mem _)]
          exact hdone5 s (by omega))
      (fun s hs => by
        rw [read_digest_congr sJ sCp (OPEN_SCRATCH_LOW + 32 * s) (by unfold OPEN_SCRATCH_LOW; omega)
          (fun j hj => (hJ_mem _).trans (o_setByte_getMem_of_region_disj sCp (OPEN_SCRATCH_LOW + 32 * s + 8 * j)
            (OPEN_SCRATCH_5BIT + salt5.length + t) OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP _
            (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
            (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega)
            (Or.inl (by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_5BIT; omega))))]
        exact hCp_low s hs)
      (fun s hs => by
        rw [read_digest_congr sJ state (OPEN_SCRATCH_CAP + 32 * s) (by unfold OPEN_SCRATCH_CAP; omega)
          (fun j hj => (hJ_mem _).trans
            ((o_setByte_getMem_of_region_disj sCp (OPEN_SCRATCH_CAP + 32 * s + 8 * j) (OPEN_SCRATCH_5BIT + salt5.length + t)
              OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP _ (by unfold OPEN_SCRATCH_CAP; omega)
              (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
              (by unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega)
              (Or.inr (by unfold OPEN_SCRATCH_CAP; omega))).trans
              ((hCp_mem (OPEN_SCRATCH_CAP + 32 * s + 8 * j) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH)
                (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_PROOF_BASE; omega)
                (by omega) (by omega) (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_CAP; omega))).trans (hPre_mem _))))]
        exact hcap s hs)) le_rfl ?_
    intro e ⟨h1, h2, h3, h4, h5⟩
    have hcy1 : blockCycles openPhase3PreCopyBlock = 4 := rfl
    have hcy2 : blockCycles openPhase3PostCopyBlock = 8 := rfl
    simp only [hcy1, hcy2, instructionCycles, Execution.charge, Nat.zero_add]
    exact ⟨h1, h2, by omega, h4, h5⟩

/-! ### Phase 2: Octopus Traversal (`37..109`) -/

/-- Charge at most 35 cycles for a single index. A pair uses 13
prefix instructions and six to push the parent, so a merge saves 51
of the 70 cycles allocated to the two inputs. Counting the current
and successor frontiers additively keeps all inequalities in Nat. -/
private theorem open_phase2_inner_scan {b : Nat} (trapNode : Nat → Nat → Digest)
    (h : Nat) (hh : h < DEPTH)
    (active : List Nat) (hact_lt : ∀ u ∈ active, u < 2 ^ (DEPTH - h))
    (hact_len : active.length ≤ LENGTH)
    (pos nextLen : Nat) (hpos_le : pos ≤ active.length) (hnext_le : nextLen ≤ pos)
    (lowPre capPre : List Digest)
    (hlow_bd : lowPre.length + (if h < CAP_START then (octopusStep (active.drop pos)).2.length else 0) < LENGTH)
    (hcap_bd : capPre.length + (if h < CAP_START then 0 else (octopusStep (active.drop pos)).2.length) < 128)
    (nextPre : List Nat) (hnextPre_len : nextPre.length = nextLen)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 67))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE)
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 pos)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 nextLen)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 h)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 active.length)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lowPre.length))
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 lowPre.length)
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * capPre.length))
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 capPre.length)
    (hidx_rem : ∀ i, pos ≤ i → ∀ hi : i < active.length,
      state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i])
    (hidx_out : ∀ i (hi : i < nextLen),
      state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (nextPre[i]'(by omega)))
    (htrap : ∀ h' < DEPTH, ∀ u < 2 ^ (DEPTH - h'),
      readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot h' u) 32 = trapNode h' u)
    (hlow : ∀ s (hs : s < lowPre.length),
      readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = lowPre[s])
    (hcap : ∀ s (hs : s < capPre.length),
      readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capPre[s])
    {P : Execution → Prop}
    (hcont : ∀ s',
      let step := octopusStep (active.drop pos)
      let newSibs := step.2.map (trapNode h)
      let lowOut := if h < CAP_START then lowPre ++ newSibs else lowPre
      let capOut := if h < CAP_START then capPre else capPre ++ newSibs
      let nextOut := nextPre ++ step.1
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 115) →
      s'.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE →
      s'.getReg .x11 = BitVec.ofNat 64 nextOut.length →
      s'.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX →
      s'.getReg .x20 = BitVec.ofNat 64 h →
      s'.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) →
      s'.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lowOut.length) →
      s'.getReg .x29 = BitVec.ofNat 64 lowOut.length →
      s'.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * capOut.length) →
      s'.getReg .x31 = BitVec.ofNat 64 capOut.length →
      (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30, .x31] →
        s'.getReg r = state.getReg r) →
      (∀ i (hi : i < nextOut.length),
        s'.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 nextOut[i]) →
      (∀ h' < DEPTH, ∀ u < 2 ^ (DEPTH - h'),
        readBuffer s' (OPEN_TRAP_BASE + 32 * heapSlot h' u) 32 = trapNode h' u) →
      (∀ s (hs : s < lowOut.length),
        readBuffer s' (OPEN_SCRATCH_LOW + 32 * s) 32 = lowOut[s]) →
      (∀ s (hs : s < capOut.length),
        readBuffer s' (OPEN_SCRATCH_CAP + 32 * s) 32 = capOut[s]) →
      (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      OpenReachLe b s' (fun e => ∀ cy, cy + 51 * (active.length - pos) ≤
          35 * (active.length - pos) + 1 + 51 * (octopusStep (active.drop pos)).1.length → P (e.charge cy 0))) :
    OpenReachLe (35 * (active.length - pos) + 1 + b) state P := by
  have hM := o_mem_eq; have hL := o_len_eq; have hD := o_depth_eq; have hC := o_cap_eq
  have hpow_le : 2 ^ (DEPTH - h) ≤ LENGTH := by
    have : 2 ^ (DEPTH - h) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  -- Strong induction on `nRem = active.length - pos`
  suffices hgen : ∀ nRem pos nextLen lowPre capPre nextPre state,
      active.length - pos = nRem → pos ≤ active.length → nextLen ≤ pos →
      lowPre.length + (if h < CAP_START then (octopusStep (active.drop pos)).2.length else 0) < LENGTH →
      capPre.length + (if h < CAP_START then 0 else (octopusStep (active.drop pos)).2.length) < 128 →
      (hnp : nextPre.length = nextLen) →
      state.pc = BitVec.ofNat 64 (0x1000 + 4 * 67) →
      state.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE →
      state.getReg .x10 = BitVec.ofNat 64 pos →
      state.getReg .x11 = BitVec.ofNat 64 nextLen →
      state.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX →
      state.getReg .x20 = BitVec.ofNat 64 h →
      state.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) →
      state.getReg .x22 = BitVec.ofNat 64 active.length →
      state.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lowPre.length) →
      state.getReg .x29 = BitVec.ofNat 64 lowPre.length →
      state.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * capPre.length) →
      state.getReg .x31 = BitVec.ofNat 64 capPre.length →
      (∀ i, pos ≤ i → ∀ hi : i < active.length,
        state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i]) →
      (∀ i (hi : i < nextLen),
        state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (nextPre[i]'(hnp.symm ▸ hi))) →
      (∀ h' < DEPTH, ∀ u < 2 ^ (DEPTH - h'),
        readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot h' u) 32 = trapNode h' u) →
      (∀ s (hs : s < lowPre.length), readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = lowPre[s]) →
      (∀ s (hs : s < capPre.length), readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = capPre[s]) →
      ∀ (P : Execution → Prop),
      (∀ s',
        let step := octopusStep (active.drop pos)
        let newSibs := step.2.map (trapNode h)
        let lowOut := if h < CAP_START then lowPre ++ newSibs else lowPre
        let capOut := if h < CAP_START then capPre else capPre ++ newSibs
        let nextOut := nextPre ++ step.1
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 115) →
        s'.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE →
        s'.getReg .x11 = BitVec.ofNat 64 nextOut.length →
        s'.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX →
        s'.getReg .x20 = BitVec.ofNat 64 h →
        s'.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) →
        s'.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lowOut.length) →
        s'.getReg .x29 = BitVec.ofNat 64 lowOut.length →
        s'.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * capOut.length) →
        s'.getReg .x31 = BitVec.ofNat 64 capOut.length →
        (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30, .x31] →
          s'.getReg r = state.getReg r) →
        (∀ i (hi : i < nextOut.length),
          s'.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 nextOut[i]) →
        (∀ h' < DEPTH, ∀ u < 2 ^ (DEPTH - h'),
          readBuffer s' (OPEN_TRAP_BASE + 32 * heapSlot h' u) 32 = trapNode h' u) →
        (∀ s (hs : s < lowOut.length), readBuffer s' (OPEN_SCRATCH_LOW + 32 * s) 32 = lowOut[s]) →
        (∀ s (hs : s < capOut.length), readBuffer s' (OPEN_SCRATCH_CAP + 32 * s) 32 = capOut[s]) →
        (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
        OpenReachLe b s' (fun e => ∀ cy, cy + 51 * nRem ≤
          35 * nRem + 1 + 51 * (octopusStep (active.drop pos)).1.length → P (e.charge cy 0))) →
      OpenReachLe (35 * nRem + 1 + b) state P by
    exact hgen (active.length - pos) pos nextLen lowPre capPre nextPre state rfl hpos_le hnext_le
      hlow_bd hcap_bd hnextPre_len hpc hx9 hx10 hx11 hx19 hx20 hx21 hx22 hx28 hx29 hx30 hx31
      hidx_rem hidx_out htrap hlow hcap P hcont
  intro nRem
  induction nRem using Nat.strong_induction_on with
  | h nRem ih =>
    intro pos nextLen lowPre capPre nextPre state hnRem hpos_le hnext_le hlow_bd hcap_bd hnextPre_len
      hpc hx9 hx10 hx11 hx19 hx20 hx21 hx22 hx28 hx29 hx30 hx31 hidx_rem hidx_out htrap hlow hcap P hcont
    by_cases hdone : nRem = 0
    · subst hdone
      have hdrop : active.drop pos = [] := List.drop_eq_nil_of_le (by omega)
      let sBr := execInstrBr state (.BGEU .x10 .x22 0x00c0#13)
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 115) := by
        have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 active.length) = false :=
          o_ult_of_ge (by omega) (by omega) (by omega)
        simp only [sBr, execInstrBr, hx10, hx22, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x00c0#13 = BitVec.ofNat 64 192 by decide, o_ofNat_add]
      have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
      have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
      rw [show 35 * 0 + 1 + b = 1 + b by omega]
      apply openReachLe_single (.BGEU .x10 .x22 0x00c0#13) (by decide) odm_58_bgeu (by simp) state hpc rfl
      refine openReachLe_mono (hcont sBr hBr_pc
        ((hBr_reg .x9).trans hx9)
        (by rw [hBr_reg .x11, hx11, hdrop]; simp [octopusStep, hnextPre_len])
        ((hBr_reg .x19).trans hx19) ((hBr_reg .x20).trans hx20) ((hBr_reg .x21).trans hx21)
        (by rw [hBr_reg .x28, hx28, hdrop]; simp [octopusStep])
        (by rw [hBr_reg .x29, hx29, hdrop]; simp [octopusStep])
        (by rw [hBr_reg .x30, hx30, hdrop]; simp [octopusStep])
        (by rw [hBr_reg .x31, hx31, hdrop]; simp [octopusStep])
        (fun r _ => hBr_reg r)
        (fun i hi => by
          rw [hBr_mem]
          simp only [hdrop, octopusStep, List.append_nil] at hi ⊢
          exact hidx_out i (by omega))
        (fun h' hh' u hu => (read_digest_congr sBr state _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => hBr_mem _)).trans (htrap h' hh' u hu))
        (fun s hs => by
          simp only [hdrop, octopusStep, List.map_nil, List.append_nil, ite_self] at hs ⊢
          exact (read_digest_congr sBr state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hBr_mem _)).trans (hlow s hs))
        (fun s hs => by
          simp only [hdrop, octopusStep, List.map_nil, List.append_nil, ite_self] at hs ⊢
          exact (read_digest_congr sBr state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hBr_mem _)).trans (hcap s hs))
        (fun a _ _ => hBr_mem _)) le_rfl ?_
      intro e hp
      simpa only [instructionCycles] using hp 1 (by omega)
    · have hpos_lt : pos < active.length := by omega
      let u := active[pos]'hpos_lt
      have hu_lt : u < 2 ^ (DEPTH - h) := hact_lt u (List.getElem_mem hpos_lt)
      -- Helper for the common suffix starting at pc = 100 (push `u/2` to SCRATCH_IDX[nextLen], JAL to 58)
      have hpush : ∀ (s100 : MachineState) (pos' : Nat) (low' cap' : List Digest) (prefixCy : Nat),
          pos < pos' → pos' ≤ active.length → nextLen + 1 ≤ pos' →
          prefixCy + 16 * (pos' - pos) ≤ 45 →
          low'.length + (if h < CAP_START then (octopusStep (active.drop pos')).2.length else 0) < LENGTH →
          cap'.length + (if h < CAP_START then 0 else (octopusStep (active.drop pos')).2.length) < 128 →
          s100.pc = BitVec.ofNat 64 (0x1000 + 4 * 109) →
          s100.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE →
          s100.getReg .x10 = BitVec.ofNat 64 pos' →
          s100.getReg .x11 = BitVec.ofNat 64 nextLen →
          s100.getReg .x12 = BitVec.ofNat 64 u →
          s100.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX →
          s100.getReg .x20 = BitVec.ofNat 64 h →
          s100.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) →
          s100.getReg .x22 = BitVec.ofNat 64 active.length →
          s100.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * low'.length) →
          s100.getReg .x29 = BitVec.ofNat 64 low'.length →
          s100.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * cap'.length) →
          s100.getReg .x31 = BitVec.ofNat 64 cap'.length →
          (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30, .x31] →
            s100.getReg r = state.getReg r) →
          (∀ i, pos' ≤ i → ∀ hi : i < active.length,
            s100.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 active[i]) →
          (∀ i (hi : i < nextLen),
            s100.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (nextPre[i]'(by omega))) →
          (∀ h' < DEPTH, ∀ w < 2 ^ (DEPTH - h'),
            readBuffer s100 (OPEN_TRAP_BASE + 32 * heapSlot h' w) 32 = trapNode h' w) →
          (∀ s (hs : s < low'.length), readBuffer s100 (OPEN_SCRATCH_LOW + 32 * s) 32 = low'[s]) →
          (∀ s (hs : s < cap'.length), readBuffer s100 (OPEN_SCRATCH_CAP + 32 * s) 32 = cap'[s]) →
          (∀ a, a < 2 ^ 64 → (a < OPEN_SCRATCH_IDX ∨ (OPEN_SCRATCH_5BIT ≤ a ∧ a < OPEN_SCRATCH_CAP)) → s100.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
          (nextPre ++ (octopusStep (active.drop pos)).1 = (nextPre ++ [u / 2]) ++ (octopusStep (active.drop pos')).1) →
          ((if h < CAP_START then lowPre ++ (octopusStep (active.drop pos)).2.map (trapNode h) else lowPre) =
            (if h < CAP_START then low' ++ (octopusStep (active.drop pos')).2.map (trapNode h) else low')) →
          ((if h < CAP_START then capPre else capPre ++ (octopusStep (active.drop pos)).2.map (trapNode h)) =
            (if h < CAP_START then cap' else cap' ++ (octopusStep (active.drop pos')).2.map (trapNode h))) →
          OpenReachLe (6 + (35 * (active.length - pos') + 1 + b)) s100
            (fun e => P (e.charge prefixCy 0)) := by
        intro s100 pos' low' cap' prefixCy hgt hle hnle hcy_le hlb hcb
          hpc100 hx9' hx10' hx11' hx12' hx19' hx20' hx21' hx22' hx28' hx29' hx30' hx31'
          hreg100 hrem100 hout100 htrap100 hlow100 hcap100 hmem100 hnext_eq hlow_eq hcap_eq
        let sPu := openPhase2PushParentBlock.foldl execInstrBr s100
        let sJ := execInstrBr sPu (.JAL .x0 0x1fff44#21)
        have hPu_val : ∀ (k : Nat) (hk : k < openPhase2PushParentBlock.length),
            memoryArgumentsValid ((openPhase2PushParentBlock.take k).foldl execInstrBr s100) openPhase2PushParentBlock[k] = true := by
          intro k hk
          simp only [openPhase2PushParentBlock, List.length_cons, List.length_nil] at hk
          interval_cases k
          · rfl
          · rfl
          · rfl
          · simp only [openPhase2PushParentBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
              List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
              hx11', hx19', o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
            rw [show OPEN_SCRATCH_IDX + nextLen * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * nextLen by omega]
            exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega)
          · rfl
        have hPu_pc : sPu.pc = BitVec.ofNat 64 (0x1000 + 4 * 114) := by
          rw [pc_foldl_linear openPhase2PushParentBlock s100 (by decide), hpc100, ← BitVec.ofNat_add]; rfl
        have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 67) := by
          simp only [sJ, execInstrBr, setPC_pc, hPu_pc]
          rw [show signExtend21 0x1fff44#21 = BitVec.ofNat 64 (2 ^ 64 - 188) by decide, o_ofNat_add]
          apply BitVec.eq_of_toNat_eq; decide
        have hPu_reg : ∀ r, r ∉ [.x6, .x11, .x12] → sPu.getReg r = s100.getReg r := fun r hr =>
          foldl_execInstrBr_getReg_preserved openPhase2PushParentBlock s100 r
            (reg_not_in_block openPhase2PushParentBlock [.x6, .x11, .x12] (by decide) r hr)
        have hJ_x11 : sJ.getReg .x11 = BitVec.ofNat 64 (nextLen + 1) := by
          rw [getReg_execInstrBr_of_ne sPu _ .x11 (by decide)]
          simp only [sPu, openPhase2PushParentBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hx11', o_se12_1, o_ofNat_add]
        have hJ_mem : ∀ a, sJ.getMem a = (s100.setMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * nextLen)) (BitVec.ofNat 64 (u / 2))).getMem a := by
          intro a
          rw [getMem_execInstrBr_of_no_write sPu _ a rfl]
          simp only [sPu, openPhase2PushParentBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
            setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hx12', hx11', hx19', o_sh1, o_sh3, o_ofNat_shr _ 1 (by omega : u < 2 ^ 64), o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
          rw [show OPEN_SCRATCH_IDX + nextLen * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * nextLen by omega,
              show u / 2 ^ 1 = u / 2 by omega]
          exact o_setMem_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
        rw [show 6 + (35 * (active.length - pos') + 1 + b) = openPhase2PushParentBlock.length + (1 + (35 * (active.length - pos') + 1 + b)) by
          change 6 + _ = 5 + (1 + _); omega]
        apply openReachLe_linear openPhase2PushParentBlock obm_p2_push (by decide) (by decide) s100 hpc100 hPu_val
        apply openReachLe_single (.JAL .x0 0x1fff44#21) (by decide) odm_105_jal (by simp) sPu hPu_pc rfl
        refine openReachLe_mono (ih (active.length - pos') (by omega) pos' (nextLen + 1) low' cap' (nextPre ++ [u / 2]) sJ
          rfl hle hnle hlb hcb (by simp [hnextPre_len]) hJ_pc
          ((getReg_execInstrBr_of_ne sPu _ .x9 (by decide)).trans ((hPu_reg .x9 (by decide)).trans hx9'))
          ((getReg_execInstrBr_of_ne sPu _ .x10 (by decide)).trans ((hPu_reg .x10 (by decide)).trans hx10'))
          hJ_x11
          ((getReg_execInstrBr_of_ne sPu _ .x19 (by decide)).trans ((hPu_reg .x19 (by decide)).trans hx19'))
          ((getReg_execInstrBr_of_ne sPu _ .x20 (by decide)).trans ((hPu_reg .x20 (by decide)).trans hx20'))
          ((getReg_execInstrBr_of_ne sPu _ .x21 (by decide)).trans ((hPu_reg .x21 (by decide)).trans hx21'))
          ((getReg_execInstrBr_of_ne sPu _ .x22 (by decide)).trans ((hPu_reg .x22 (by decide)).trans hx22'))
          ((getReg_execInstrBr_of_ne sPu _ .x28 (by decide)).trans ((hPu_reg .x28 (by decide)).trans hx28'))
          ((getReg_execInstrBr_of_ne sPu _ .x29 (by decide)).trans ((hPu_reg .x29 (by decide)).trans hx29'))
          ((getReg_execInstrBr_of_ne sPu _ .x30 (by decide)).trans ((hPu_reg .x30 (by decide)).trans hx30'))
          ((getReg_execInstrBr_of_ne sPu _ .x31 (by decide)).trans ((hPu_reg .x31 (by decide)).trans hx31'))
          (fun i hi1 hi2 => by
            rw [hJ_mem, MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega) (by omega))]
            exact hrem100 i hi1 hi2)
          (fun i hi => by
            rw [hJ_mem]
            by_cases hie : i = nextLen
            · subst hie
              rw [MachineState.getMem_setMem_eq, List.getElem_append_right (by omega)]
              simp [hnextPre_len]
            · rw [MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega) (by omega)),
                  List.getElem_append_left (by omega)]
              exact hout100 i (by omega))
          (fun h' hh' w hw => by
            have hsl : heapSlot h' w < 2 * LENGTH := by
              unfold heapSlot; have : 2 ^ (DEPTH - h') ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega); omega
            rw [read_digest_congr sJ s100 _ (by unfold OPEN_TRAP_BASE; omega) (fun j hj => by
              rw [hJ_mem, MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_TRAP_BASE; omega)
                (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_TRAP_BASE OPEN_SCRATCH_IDX; omega))])]
            exact htrap100 h' hh' w hw)
          (fun s hs => by
            rw [read_digest_congr sJ s100 _ (by unfold OPEN_SCRATCH_LOW; omega) (fun j hj => by
              rw [hJ_mem, MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_LOW; omega)
                (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_IDX; omega))])]
            exact hlow100 s hs)
          (fun s hs => by
            rw [read_digest_congr sJ s100 _ (by unfold OPEN_SCRATCH_CAP; omega) (fun j hj => by
              rw [hJ_mem, MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_CAP; omega)
                (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_CAP OPEN_SCRATCH_IDX; omega))])]
            exact hcap100 s hs)
          (fun e => P (e.charge (1 + (blockCycles openPhase2PushParentBlock + prefixCy)) 0))
          (fun s' hpc' hx9'' hx11'' hx19'' hx20'' hx21'' hx28'' hx29'' hx30'' hx31'' hreg' hidx' htrap' hlow' hcap' hmem' => by
            refine openReachLe_mono (hcont s' hpc' hx9''
              (by rw [hnext_eq]; exact hx11'') hx19'' hx20'' hx21''
              (by rw [hlow_eq]; exact hx28'') (by rw [hlow_eq]; exact hx29'')
              (by rw [hcap_eq]; exact hx30'') (by rw [hcap_eq]; exact hx31'')
              (fun r hr => (hreg' r hr).trans ((o_getReg_jal_x0 sPu _ r).trans
                ((hPu_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans (hreg100 r hr))))
              (fun i hi => by simp only [hnext_eq] at hi ⊢; exact hidx' i hi)
              htrap'
              (fun s hs => by simp only [hlow_eq] at hs ⊢; exact hlow' s hs)
              (fun s hs => by simp only [hcap_eq] at hs ⊢; exact hcap' s hs)
              (fun a ha hlt => (hmem' a ha hlt).trans ((hJ_mem _).trans
                ((MachineState.getMem_setMem_ne (o_bv64_ne ha (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP at *; omega))).trans (hmem100 a ha hlt)))))
              le_rfl ?_
            intro e hp cy hcy
            have hcy_pu : blockCycles openPhase2PushParentBlock = 5 := rfl
            simp only [charge_charge, hcy_pu] at hcy ⊢
            have parents := congrArg List.length hnext_eq
            simp only [List.length_append, List.length_cons, List.length_nil] at parents
            exact hp (cy + (1 + (5 + prefixCy))) (by omega)))
          le_rfl ?_
        intro e hp
        have hcy_pu : blockCycles openPhase2PushParentBlock = 5 := rfl
        simpa only [charge_charge, hcy_pu, instructionCycles, Nat.add_zero, show 1 + 5 + prefixCy = 1 + (5 + prefixCy) by omega] using hp
      -- Helper for the unpaired sibling path starting at pc = 71 (emits `trapNode h (u ^^^ 1)` to low or cap, then jumps to 100)
      have hunpaired : ∀ (s71 : MachineState) (preCy : Nat),
          preCy ≤ 11 →
          (octopusStep (active.drop pos) = (u / 2 :: (octopusStep (active.drop (pos + 1))).1, (u ^^^ 1) :: (octopusStep (active.drop (pos + 1))).2)) →
          s71.pc = BitVec.ofNat 64 (0x1000 + 4 * 80) →
          s71.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE →
          s71.getReg .x10 = BitVec.ofNat 64 pos →
          s71.getReg .x11 = BitVec.ofNat 64 nextLen →
          s71.getReg .x12 = BitVec.ofNat 64 u →
          s71.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX →
          s71.getReg .x20 = BitVec.ofNat 64 h →
          s71.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - h)) →
          s71.getReg .x22 = BitVec.ofNat 64 active.length →
          s71.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lowPre.length) →
          s71.getReg .x29 = BitVec.ofNat 64 lowPre.length →
          s71.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * capPre.length) →
          s71.getReg .x31 = BitVec.ofNat 64 capPre.length →
          (∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30, .x31] →
            s71.getReg r = state.getReg r) →
          (∀ a, s71.getMem a = state.getMem a) →
          OpenReachLe (18 + (6 + (35 * (active.length - (pos + 1)) + 1 + b))) s71
            (fun e => P (e.charge preCy 0)) := by
        intro s71 preCy hpreCy hstep_eq hpc71 hx9' hx10' hx11' hx12' hx19' hx20' hx21' hx22' hx28' hx29' hx30' hx31' hreg71 hmem71
        have hux_lt : u ^^^ 1 < 2 ^ (DEPTH - h) := by
          have hpow2 : 2 ^ (DEPTH - h) % 2 = 0 := by
            have : DEPTH - h = (DEPTH - h - 1) + 1 := by omega
            rw [this, Nat.pow_succ]; omega
          rw [o_xor_one]; split_ifs <;> omega
        have hslot_lt : heapSlot h (u ^^^ 1) < 2 * LENGTH := by unfold heapSlot; omega
        let srcPtr := OPEN_TRAP_BASE + 32 * heapSlot h (u ^^^ 1)
        let sSa := openPhase2SibAddrBlock.foldl execInstrBr s71
        let sBh := execInstrBr sSa (.BGEU .x20 .x14 0x0034#13)
        have hSa_pc : sSa.pc = BitVec.ofNat 64 (0x1000 + 4 * 85) := by
          rw [pc_foldl_linear openPhase2SibAddrBlock s71 (by decide), hpc71, ← BitVec.ofNat_add]; rfl
        have hSa_mem : ∀ a, sSa.getMem a = state.getMem a := fun a =>
          (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase2SibAddrBlock s71 a (by decide) (by simp)).trans (hmem71 a)
        have hSa_reg : ∀ r, r ∉ [.x13, .x14] → sSa.getReg r = s71.getReg r := fun r hr =>
          foldl_execInstrBr_getReg_preserved openPhase2SibAddrBlock s71 r
            (reg_not_in_block openPhase2SibAddrBlock [.x13, .x14] (by decide) r hr)
        have hSa_x13 : sSa.getReg .x13 = BitVec.ofNat 64 srcPtr := by
          simp only [sSa, openPhase2SibAddrBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hx12', hx21', hx9', o_se12_1, o_ofNat_xor1 _ (by omega : u < 2 ^ 64),
            o_ofNat_add, o_sh5, o_ofNat_shl]
          exact congrArg (BitVec.ofNat 64) (by simp only [srcPtr, heapSlot]; omega)
        have hSa_x14 : sSa.getReg .x14 = 17#64 := by
          simp only [sSa, openPhase2SibAddrBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_17, BitVec.zero_add]
        have hBh_mem : ∀ a, sBh.getMem a = state.getMem a := fun a =>
          (getMem_execInstrBr_of_no_write sSa _ a rfl).trans (hSa_mem a)
        have hBh_reg : ∀ r, r ∉ [.x13, .x14] → sBh.getReg r = s71.getReg r := fun r hr =>
          (getReg_execInstrBr_of_ne sSa _ r (by simp [instrDestReg])).trans (hSa_reg r hr)
        have hBh_x13 : sBh.getReg .x13 = BitVec.ofNat 64 srcPtr :=
          (getReg_execInstrBr_of_ne sSa _ .x13 (by decide)).trans hSa_x13
        have hBh_trap : readBuffer sBh srcPtr 32 = trapNode h (u ^^^ 1) :=
          (read_digest_congr sBh state srcPtr (by unfold srcPtr OPEN_TRAP_BASE; omega) (fun _ _ => hBh_mem _)).trans
            (htrap h hh (u ^^^ 1) hux_lt)
        by_cases hcap_flag : h < CAP_START
        · have hBh_pc : sBh.pc = BitVec.ofNat 64 (0x1000 + 4 * 86) := by
            have hult : BitVec.ult (BitVec.ofNat 64 h) 17#64 = true := o_ult_of_lt (by omega) (by decide) (by omega)
            simp only [sBh, execInstrBr, hSa_reg .x20 (by decide), hx20', hSa_x14, hSa_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
          have hlb_now : lowPre.length < LENGTH := by simp only [hcap_flag, ↓reduceIte, hstep_eq, List.length_cons] at hlow_bd; omega
          have hcp := open_copy32_spec .x28 .x29 (Or.inl ⟨rfl, rfl⟩) sBh srcPtr (OPEN_SCRATCH_LOW + 32 * lowPre.length) lowPre.length pos
            (by unfold srcPtr OPEN_TRAP_BASE; omega) (by unfold srcPtr OPEN_TRAP_BASE; omega)
            (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_LOW; omega)
            (Or.inl (by unfold srcPtr OPEN_TRAP_BASE OPEN_SCRATCH_LOW; omega))
            hBh_x13 ((hBh_reg .x28 (by decide)).trans hx28') ((hBh_reg .x29 (by decide)).trans hx29') ((hBh_reg .x10 (by decide)).trans hx10')
          let sCp := (openCopy32Block .x28 .x29).foldl execInstrBr sBh
          let sJ := execInstrBr sCp (.JAL .x0 0x000030#21)
          have hCp_pc : sCp.pc = BitVec.ofNat 64 (0x1000 + 4 * 97) := by
            rw [pc_foldl_linear (openCopy32Block .x28 .x29) sBh (by decide), hBh_pc, ← BitVec.ofNat_add]; rfl
          have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 109) := by
            simp only [sJ, execInstrBr, setPC_pc, hCp_pc]
            rw [show signExtend21 0x000030#21 = BitVec.ofNat 64 48 by decide, o_ofNat_add]
          have hJ_mem_out : ∀ a, (∀ j < 4, a ≠ BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * lowPre.length + 8 * j)) →
              sJ.getMem a = state.getMem a := fun a ha =>
            (getMem_execInstrBr_of_no_write sCp _ a rfl).trans ((hcp.2.2.2.1 a ha).trans (hBh_mem a))
          rw [show 18 + (6 + (35 * (active.length - (pos + 1)) + 1 + b)) =
            openPhase2SibAddrBlock.length + (1 + ((openCopy32Block .x28 .x29).length + (1 + (6 + (35 * (active.length - (pos + 1)) + 1 + b))))) by
            change 18 + _ = 5 + (1 + (11 + (1 + _))); omega]
          apply openReachLe_linear openPhase2SibAddrBlock obm_p2_sibaddr (by decide) (by decide) s71 hpc71
            (fun i hi => by simp only [openPhase2SibAddrBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
          apply openReachLe_single (.BGEU .x20 .x14 0x0034#13) (by decide) odm_76_bgeu (by simp) sSa hSa_pc rfl
          apply openReachLe_linear (openCopy32Block .x28 .x29) obm_p2_copy_low (by decide) (by decide) sBh hBh_pc hcp.1
          apply openReachLe_single (.JAL .x0 0x000030#21) (by decide) odm_88_jal (by simp) sCp hCp_pc rfl
          refine openReachLe_mono (hpush sJ (pos + 1) (lowPre ++ [trapNode h (u ^^^ 1)]) capPre (18 + preCy)
            (by omega) (by omega) (by omega) (by omega)
            (by
              have hlen2 : (octopusStep (active.drop pos)).2.length = (octopusStep (active.drop (pos + 1))).2.length + 1 := by
                rw [hstep_eq]; rfl
              simp only [hcap_flag, ↓reduceIte, hlen2, List.length_append, List.length_singleton] at hlow_bd ⊢; omega)
            (by simp only [hcap_flag, ↓reduceIte] at hcap_bd ⊢; exact hcap_bd)
            hJ_pc
            ((getReg_execInstrBr_of_ne sCp _ .x9 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x9 (by decide)).trans ((hBh_reg .x9 (by decide)).trans hx9')))
            ((getReg_execInstrBr_of_ne sCp _ .x10 (by decide)).trans hcp.2.2.2.2.2.2.1)
            ((getReg_execInstrBr_of_ne sCp _ .x11 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x11 (by decide)).trans ((hBh_reg .x11 (by decide)).trans hx11')))
            ((getReg_execInstrBr_of_ne sCp _ .x12 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x12 (by decide)).trans ((hBh_reg .x12 (by decide)).trans hx12')))
            ((getReg_execInstrBr_of_ne sCp _ .x19 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x19 (by decide)).trans ((hBh_reg .x19 (by decide)).trans hx19')))
            ((getReg_execInstrBr_of_ne sCp _ .x20 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x20 (by decide)).trans ((hBh_reg .x20 (by decide)).trans hx20')))
            ((getReg_execInstrBr_of_ne sCp _ .x21 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x21 (by decide)).trans ((hBh_reg .x21 (by decide)).trans hx21')))
            ((getReg_execInstrBr_of_ne sCp _ .x22 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x22 (by decide)).trans ((hBh_reg .x22 (by decide)).trans hx22')))
            (by rw [getReg_execInstrBr_of_ne sCp _ .x28 (by decide), hcp.2.2.2.2.1, List.length_append, List.length_singleton]; exact congrArg (BitVec.ofNat 64) (by omega))
            (by rw [getReg_execInstrBr_of_ne sCp _ .x29 (by decide), hcp.2.2.2.2.2.1, List.length_append, List.length_singleton])
            ((getReg_execInstrBr_of_ne sCp _ .x30 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x30 (by decide)).trans ((hBh_reg .x30 (by decide)).trans hx30')))
            ((getReg_execInstrBr_of_ne sCp _ .x31 (by decide)).trans ((hcp.2.2.2.2.2.2.2 .x31 (by decide)).trans ((hBh_reg .x31 (by decide)).trans hx31')))
            (fun r hr => (o_getReg_jal_x0 sCp _ r).trans
              ((hcp.2.2.2.2.2.2.2 r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
                ((hBh_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans (hreg71 r hr))))
            (fun i hi1 hi2 => (hJ_mem_out _ (fun j hj => o_bv64_ne (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_LOW; omega))).trans (hidx_rem i (by omega) hi2))
            (fun i hi => (hJ_mem_out _ (fun j hj => o_bv64_ne (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_LOW; omega))).trans (hidx_out i hi))
            (fun h' hh' w hw => by
              have hsl : heapSlot h' w < 2 * LENGTH := by
                unfold heapSlot; have : 2 ^ (DEPTH - h') ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega); omega
              exact (read_digest_congr sJ state _ (by unfold OPEN_TRAP_BASE; omega) (fun j hj => hJ_mem_out _ (fun k hk =>
                o_bv64_ne (by unfold OPEN_TRAP_BASE; omega) (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_TRAP_BASE OPEN_SCRATCH_LOW; omega)))).trans (htrap h' hh' w hw))
            (fun s hs => by
              simp only [List.length_append, List.length_singleton] at hs
              by_cases hse : s = lowPre.length
              · subst hse
                simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
                exact (read_digest_congr sJ sCp _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => getMem_execInstrBr_of_no_write sCp _ _ rfl)).trans (hcp.2.1.trans hBh_trap)
              · rw [List.getElem_append_left (by omega)]
                exact (read_digest_congr sJ state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun j hj => hJ_mem_out _ (fun k hk =>
                  o_bv64_ne (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_LOW; omega) (by omega)))).trans (hlow s (by omega)))
            (fun s hs => (read_digest_congr sJ state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun j hj => hJ_mem_out _ (fun k hk =>
              o_bv64_ne (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_SCRATCH_LOW; omega)
                (by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_CAP; omega)))).trans (hcap s hs))
            (fun a ha hlt => hJ_mem_out _ (fun k hk => o_bv64_ne ha (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_LOW OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP at *; omega)))
            (by rw [hstep_eq, List.append_assoc, List.singleton_append])
            (by simp only [hcap_flag, ↓reduceIte, hstep_eq, List.map_cons, List.append_assoc, List.singleton_append])
            (by simp only [hcap_flag, ↓reduceIte])) le_rfl ?_
          intro e hp
          have hcy1 : blockCycles openPhase2SibAddrBlock = 5 := rfl
          have hcy2 : blockCycles (openCopy32Block .x28 .x29) = 11 := rfl
          simpa only [charge_charge, hcy1, hcy2, instructionCycles, show 1 + (11 + (1 + 5)) + preCy = 18 + preCy by omega] using hp
        · have hBh_pc : sBh.pc = BitVec.ofNat 64 (0x1000 + 4 * 98) := by
            have hult : BitVec.ult (BitVec.ofNat 64 h) 17#64 = false := o_ult_of_ge (by omega) (by decide) (by omega)
            simp only [sBh, execInstrBr, hSa_reg .x20 (by decide), hx20', hSa_x14, hSa_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
            rw [show signExtend13 0x0034#13 = BitVec.ofNat 64 52 by decide, o_ofNat_add]
          have hcb_now : capPre.length < 128 := by simp only [hcap_flag, ↓reduceIte, hstep_eq, List.length_cons] at hcap_bd; omega
          have hlb_now : lowPre.length < LENGTH := by simp only [hcap_flag, ↓reduceIte, Nat.add_zero] at hlow_bd; exact hlow_bd
          have hcp := open_copy32_spec .x30 .x31 (Or.inr ⟨rfl, rfl⟩) sBh srcPtr (OPEN_SCRATCH_CAP + 32 * capPre.length) capPre.length pos
            (by unfold srcPtr OPEN_TRAP_BASE; omega) (by unfold srcPtr OPEN_TRAP_BASE; omega)
            (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_SCRATCH_CAP; omega)
            (Or.inl (by unfold srcPtr OPEN_TRAP_BASE OPEN_SCRATCH_CAP; omega))
            hBh_x13 ((hBh_reg .x30 (by decide)).trans hx30') ((hBh_reg .x31 (by decide)).trans hx31') ((hBh_reg .x10 (by decide)).trans hx10')
          let sCp := (openCopy32Block .x30 .x31).foldl execInstrBr sBh
          have hCp_pc : sCp.pc = BitVec.ofNat 64 (0x1000 + 4 * 109) := by
            rw [pc_foldl_linear (openCopy32Block .x30 .x31) sBh (by decide), hBh_pc, ← BitVec.ofNat_add]; rfl
          have hCp_mem_out : ∀ a, (∀ j < 4, a ≠ BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * capPre.length + 8 * j)) →
              sCp.getMem a = state.getMem a := fun a ha => (hcp.2.2.2.1 a ha).trans (hBh_mem a)
          refine openReachLe_mono (b1 := openPhase2SibAddrBlock.length + (1 + ((openCopy32Block .x30 .x31).length + (6 + (35 * (active.length - (pos + 1)) + 1 + b)))))
            ?_ (by change 5 + (1 + (11 + _)) ≤ 18 + _; omega) (fun e hp => hp)
          apply openReachLe_linear openPhase2SibAddrBlock obm_p2_sibaddr (by decide) (by decide) s71 hpc71
            (fun i hi => by simp only [openPhase2SibAddrBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
          apply openReachLe_single (.BGEU .x20 .x14 0x0034#13) (by decide) odm_76_bgeu (by simp) sSa hSa_pc rfl
          apply openReachLe_linear (openCopy32Block .x30 .x31) obm_p2_copy_cap (by decide) (by decide) sBh hBh_pc hcp.1
          refine openReachLe_mono (hpush sCp (pos + 1) lowPre (capPre ++ [trapNode h (u ^^^ 1)]) (17 + preCy)
            (by omega) (by omega) (by omega) (by omega)
            (by simp only [hcap_flag, ↓reduceIte] at hlow_bd ⊢; exact hlow_bd)
            (by
              have hlen2 : (octopusStep (active.drop pos)).2.length = (octopusStep (active.drop (pos + 1))).2.length + 1 := by
                rw [hstep_eq]; rfl
              simp only [hcap_flag, ↓reduceIte, hlen2, List.length_append, List.length_singleton] at hcap_bd ⊢; omega)
            hCp_pc
            ((hcp.2.2.2.2.2.2.2 .x9 (by decide)).trans ((hBh_reg .x9 (by decide)).trans hx9'))
            hcp.2.2.2.2.2.2.1
            ((hcp.2.2.2.2.2.2.2 .x11 (by decide)).trans ((hBh_reg .x11 (by decide)).trans hx11'))
            ((hcp.2.2.2.2.2.2.2 .x12 (by decide)).trans ((hBh_reg .x12 (by decide)).trans hx12'))
            ((hcp.2.2.2.2.2.2.2 .x19 (by decide)).trans ((hBh_reg .x19 (by decide)).trans hx19'))
            ((hcp.2.2.2.2.2.2.2 .x20 (by decide)).trans ((hBh_reg .x20 (by decide)).trans hx20'))
            ((hcp.2.2.2.2.2.2.2 .x21 (by decide)).trans ((hBh_reg .x21 (by decide)).trans hx21'))
            ((hcp.2.2.2.2.2.2.2 .x22 (by decide)).trans ((hBh_reg .x22 (by decide)).trans hx22'))
            ((hcp.2.2.2.2.2.2.2 .x28 (by decide)).trans ((hBh_reg .x28 (by decide)).trans hx28'))
            ((hcp.2.2.2.2.2.2.2 .x29 (by decide)).trans ((hBh_reg .x29 (by decide)).trans hx29'))
            (by rw [hcp.2.2.2.2.1, List.length_append, List.length_singleton]; exact congrArg (BitVec.ofNat 64) (by omega))
            (by rw [hcp.2.2.2.2.2.1, List.length_append, List.length_singleton])
            (fun r hr => (hcp.2.2.2.2.2.2.2 r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
              ((hBh_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans (hreg71 r hr)))
            (fun i hi1 hi2 => (hCp_mem_out _ (fun j hj => o_bv64_ne (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_CAP; omega))).trans (hidx_rem i (by omega) hi2))
            (fun i hi => (hCp_mem_out _ (fun j hj => o_bv64_ne (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_CAP; omega))).trans (hidx_out i hi))
            (fun h' hh' w hw => by
              have hsl : heapSlot h' w < 2 * LENGTH := by
                unfold heapSlot; have : 2 ^ (DEPTH - h') ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega); omega
              exact (read_digest_congr sCp state _ (by unfold OPEN_TRAP_BASE; omega) (fun j hj => hCp_mem_out _ (fun k hk =>
                o_bv64_ne (by unfold OPEN_TRAP_BASE; omega) (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_TRAP_BASE OPEN_SCRATCH_CAP; omega)))).trans (htrap h' hh' w hw))
            (fun s hs => (read_digest_congr sCp state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun j hj => hCp_mem_out _ (fun k hk =>
              o_bv64_ne (by unfold OPEN_SCRATCH_LOW; omega) (by unfold OPEN_SCRATCH_CAP; omega)
                (by unfold OPEN_SCRATCH_LOW OPEN_SCRATCH_CAP; omega)))).trans (hlow s hs))
            (fun s hs => by
              simp only [List.length_append, List.length_singleton] at hs
              by_cases hse : s = capPre.length
              · subst hse
                simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
                exact hcp.2.1.trans hBh_trap
              · rw [List.getElem_append_left (by omega)]
                exact (read_digest_congr sCp state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun j hj => hCp_mem_out _ (fun k hk =>
                  o_bv64_ne (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_SCRATCH_CAP; omega) (by omega)))).trans (hcap s (by omega)))
            (fun a ha hlt => hCp_mem_out _ (fun k hk => o_bv64_ne ha (by unfold OPEN_SCRATCH_CAP; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP at *; omega)))
            (by rw [hstep_eq, List.append_assoc, List.singleton_append])
            (by simp only [hcap_flag, ↓reduceIte])
            (by simp only [hcap_flag, ↓reduceIte, hstep_eq, List.map_cons, List.append_assoc, List.singleton_append])) le_rfl ?_
          intro e hp
          have hcy1 : blockCycles openPhase2SibAddrBlock = 5 := rfl
          have hcy2 : blockCycles (openCopy32Block .x30 .x31) = 11 := rfl
          simpa only [charge_charge, hcy1, hcy2, instructionCycles, show 11 + (1 + 5) + preCy = 17 + preCy by omega] using hp
      -- Now run `58..63`: check `pos < active.length`, load `u = SCRATCH_IDX[pos]`, test `u & 1`
      let s59 := execInstrBr state (.BGEU .x10 .x22 0x00c0#13)
      let sLd := openPhase2LoadBlock.foldl execInstrBr s59
      let sOdd := execInstrBr sLd (.BNE .x7 .x0 0x0020#13)
      have h59_pc : s59.pc = BitVec.ofNat 64 (0x1000 + 4 * 68) := by
        have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 active.length) = true := o_ult_of_lt (by omega) (by omega) hpos_lt
        simp only [s59, execInstrBr, hx10, hx22, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
      have h59_mem : ∀ a, s59.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
      have h59_reg : ∀ r, s59.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
      have hLd_val : ∀ (k : Nat) (hk : k < openPhase2LoadBlock.length),
          memoryArgumentsValid ((openPhase2LoadBlock.take k).foldl execInstrBr s59) openPhase2LoadBlock[k] = true := by
        intro k hk
        simp only [openPhase2LoadBlock, List.length_cons, List.length_nil] at hk
        interval_cases k
        · rfl
        · rfl
        · simp only [openPhase2LoadBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            h59_reg, hx10, hx19, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
          rw [show OPEN_SCRATCH_IDX + pos * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * pos by omega]
          exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega)
        · rfl
      have hLd_pc : sLd.pc = BitVec.ofNat 64 (0x1000 + 4 * 72) := by
        rw [pc_foldl_linear openPhase2LoadBlock s59 (by decide), h59_pc, ← BitVec.ofNat_add]; rfl
      have hLd_mem : ∀ a, sLd.getMem a = state.getMem a := fun a =>
        (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase2LoadBlock s59 a (by decide) (by simp)).trans (h59_mem a)
      have hLd_reg : ∀ r, r ∉ [.x6, .x7, .x12] → sLd.getReg r = state.getReg r := fun r hr =>
        (foldl_execInstrBr_getReg_preserved openPhase2LoadBlock s59 r
          (reg_not_in_block openPhase2LoadBlock [.x6, .x7, .x12] (by decide) r hr)).trans (h59_reg r)
      have hLd_x6 : sLd.getReg .x6 = BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * pos) := by
        simp only [sLd, openPhase2LoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h59_reg, hx10, hx19, o_sh3, o_ofNat_shl, o_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hLd_x12 : sLd.getReg .x12 = BitVec.ofNat 64 u := by
        simp only [sLd, openPhase2LoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h59_reg, hx10, hx19, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
        rw [show OPEN_SCRATCH_IDX + pos * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * pos by omega, h59_mem]
        exact hidx_rem pos le_rfl hpos_lt
      have hLd_x7 : sLd.getReg .x7 = BitVec.ofNat 64 (u % 2) := by
        simp only [sLd, openPhase2LoadBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, setPC_getMem, setReg_getMem, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h59_reg, hx10, hx19, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_se12_1, o_bv64_add_zero]
        rw [show OPEN_SCRATCH_IDX + pos * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * pos by omega, h59_mem,
            hidx_rem pos le_rfl hpos_lt]
        exact o_ofNat_and_pow2 u 1 (by decide)
      have hOdd_mem : ∀ a, sOdd.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write sLd _ a rfl).trans (hLd_mem a)
      have hOdd_reg : ∀ r, r ∉ [.x6, .x7, .x12] → sOdd.getReg r = state.getReg r := fun r hr =>
        (getReg_execInstrBr_of_ne sLd _ r (by simp [instrDestReg])).trans (hLd_reg r hr)
      have hOdd_x12 : sOdd.getReg .x12 = BitVec.ofNat 64 u := (getReg_execInstrBr_of_ne sLd _ .x12 (by decide)).trans hLd_x12
      by_cases hev : u % 2 = 0
      · -- Even `u`: check if `pos + 1 < active.length` and `active[pos + 1] = u + 1`
        have hOdd_pc : sOdd.pc = BitVec.ofNat 64 (0x1000 + 4 * 73) := by
          have hneq : (BitVec.ofNat 64 (u % 2) != 0#64) = false := by rw [hev]; decide
          simp only [sOdd, execInstrBr, hLd_x7, getReg_x0, hLd_pc, hneq, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
        let s65 := execInstrBr sOdd (.ADDI .x13 .x10 1#12)
        let s66 := execInstrBr s65 (.BGEU .x13 .x22 0x0018#13)
        have h65_pc : s65.pc = BitVec.ofNat 64 (0x1000 + 4 * 74) := by
          simp only [s65, execInstrBr, setPC_pc, hOdd_pc, pc_add_4]
        have h65_x13 : s65.getReg .x13 = BitVec.ofNat 64 (pos + 1) := by
          simp only [s65, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            hOdd_reg .x10 (by decide), hx10, o_se12_1, o_ofNat_add]
        have h66_mem : ∀ a, s66.getMem a = state.getMem a := fun a =>
          (getMem_execInstrBr_of_no_write s65 _ a rfl).trans ((getMem_execInstrBr_of_no_write sOdd _ a rfl).trans (hOdd_mem a))
        have h66_reg : ∀ r, r ∉ [.x6, .x7, .x12, .x13] → s66.getReg r = state.getReg r := fun r hr =>
          (getReg_execInstrBr_of_ne s65 _ r (by simp [instrDestReg])).trans
            ((getReg_execInstrBr_of_ne sOdd _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
              (hOdd_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))))
        have h66_x12 : s66.getReg .x12 = BitVec.ofNat 64 u :=
          (getReg_execInstrBr_of_ne s65 _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sOdd _ .x12 (by decide)).trans hOdd_x12)
        by_cases hnext_exists : pos + 1 < active.length
        · have h66_pc : s66.pc = BitVec.ofNat 64 (0x1000 + 4 * 75) := by
            have hult : BitVec.ult (BitVec.ofNat 64 (pos + 1)) (BitVec.ofNat 64 active.length) = true := o_ult_of_lt (by omega) (by omega) hnext_exists
            have hx22' : s65.getReg .x22 = BitVec.ofNat 64 active.length :=
              (getReg_execInstrBr_of_ne sOdd _ .x22 (by decide)).trans ((hOdd_reg .x22 (by decide)).trans hx22)
            simp only [s66, execInstrBr, h65_x13, hx22', h65_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
          let v := active[pos + 1]'hnext_exists
          have hv_lt : v < 2 ^ (DEPTH - h) := hact_lt v (List.getElem_mem hnext_exists)
          have hdrop2 : active.drop pos = u :: v :: active.drop (pos + 2) := by
            rw [List.drop_eq_getElem_cons hpos_lt, List.drop_eq_getElem_cons hnext_exists]
          let sPc := openPhase2PairCheckBlock.foldl execInstrBr s66
          let sBne := execInstrBr sPc (.BNE .x14 .x15 0x000c#13)
          have h66_x6 : s66.getReg .x6 = BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * pos) :=
            (getReg_execInstrBr_of_ne s65 _ .x6 (by decide)).trans ((getReg_execInstrBr_of_ne sOdd _ .x6 (by decide)).trans ((getReg_execInstrBr_of_ne sLd _ .x6 (by decide)).trans hLd_x6))
          have hPc_val : ∀ (k : Nat) (hk : k < openPhase2PairCheckBlock.length),
              memoryArgumentsValid ((openPhase2PairCheckBlock.take k).foldl execInstrBr s66) openPhase2PairCheckBlock[k] = true := by
            intro k hk
            simp only [openPhase2PairCheckBlock, List.length_cons, List.length_nil] at hk
            interval_cases k
            · simp only [List.take_zero, List.foldl_nil, openPhase2PairCheckBlock, List.getElem_cons_zero,
                memoryArgumentsValid, memAccess, h66_x6, o_se12_8, o_ofNat_add]
              rw [show OPEN_SCRATCH_IDX + 8 * pos + 8 = OPEN_SCRATCH_IDX + 8 * (pos + 1) by omega]
              exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega)
            · rfl
          have hPc_pc : sPc.pc = BitVec.ofNat 64 (0x1000 + 4 * 77) := by
            rw [pc_foldl_linear openPhase2PairCheckBlock s66 (by decide), h66_pc, ← BitVec.ofNat_add]; rfl
          have hPc_mem : ∀ a, sPc.getMem a = state.getMem a := fun a =>
            (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase2PairCheckBlock s66 a (by decide) (by simp)).trans (h66_mem a)
          have hPc_reg : ∀ r, r ∉ [.x14, .x15] → sPc.getReg r = s66.getReg r := fun r hr =>
            foldl_execInstrBr_getReg_preserved openPhase2PairCheckBlock s66 r
              (reg_not_in_block openPhase2PairCheckBlock [.x14, .x15] (by decide) r hr)
          have hPc_x14 : sPc.getReg .x14 = BitVec.ofNat 64 v := by
            simp only [sPc, openPhase2PairCheckBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h66_x6, o_se12_8, o_ofNat_add]
            rw [show OPEN_SCRATCH_IDX + 8 * pos + 8 = OPEN_SCRATCH_IDX + 8 * (pos + 1) by omega, h66_mem]
            exact hidx_rem (pos + 1) (by omega) hnext_exists
          have hPc_x15 : sPc.getReg .x15 = BitVec.ofNat 64 (u + 1) := by
            simp only [sPc, openPhase2PairCheckBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h66_x12, o_se12_1, o_ofNat_add]
          have hBne_mem : ∀ a, sBne.getMem a = state.getMem a := fun a =>
            (getMem_execInstrBr_of_no_write sPc _ a rfl).trans (hPc_mem a)
          have hBne_reg : ∀ r, r ∉ [.x6, .x7, .x12, .x13, .x14, .x15] → sBne.getReg r = state.getReg r := fun r hr =>
            (getReg_execInstrBr_of_ne sPc _ r (by simp [instrDestReg])).trans
              ((hPc_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
                (h66_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))))
          have hBne_x12 : sBne.getReg .x12 = BitVec.ofNat 64 u :=
            (getReg_execInstrBr_of_ne sPc _ .x12 (by decide)).trans ((hPc_reg .x12 (by decide)).trans h66_x12)
          by_cases hpair : v = u + 1
          · -- Paired! `69..70` (`pos += 2`, `JAL` to `100`)
            have hstep_eq : octopusStep (active.drop pos) =
                (u / 2 :: (octopusStep (active.drop (pos + 2))).1, (octopusStep (active.drop (pos + 2))).2) := by
              rw [hdrop2, octopusStep]; simp only [hev, hpair, and_self, ↓reduceIte]
            have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 78) := by
              have hneq : (BitVec.ofNat 64 v != BitVec.ofNat 64 (u + 1)) = false := by rw [hpair]; simp
              simp only [sBne, execInstrBr, hPc_x14, hPc_x15, hPc_pc, hneq, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
            let s69 := execInstrBr sBne (.ADDI .x10 .x10 2#12)
            let s70 := execInstrBr s69 (.JAL .x0 0x000078#21)
            have h69_pc : s69.pc = BitVec.ofNat 64 (0x1000 + 4 * 79) := by
              simp only [s69, execInstrBr, setPC_pc, hBne_pc, pc_add_4]
            have h70_pc : s70.pc = BitVec.ofNat 64 (0x1000 + 4 * 109) := by
              simp only [s70, execInstrBr, setPC_pc, h69_pc]
              rw [show signExtend21 0x000078#21 = BitVec.ofNat 64 120 by decide, o_ofNat_add]
            have h70_mem : ∀ a, s70.getMem a = state.getMem a := fun a =>
              (getMem_execInstrBr_of_no_write s69 _ a rfl).trans ((getMem_execInstrBr_of_no_write sBne _ a rfl).trans (hBne_mem a))
            have h70_x10 : s70.getReg .x10 = BitVec.ofNat 64 (pos + 2) := by
              rw [getReg_execInstrBr_of_ne s69 _ .x10 (by decide)]
              simp only [s69, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                hBne_reg .x10 (by decide), hx10, o_se12_2, o_ofNat_add]
            refine openReachLe_mono (b1 := 1 + (openPhase2LoadBlock.length + (1 + (1 + (1 + (openPhase2PairCheckBlock.length +
              (1 + (1 + (1 + (6 + (35 * (active.length - (pos + 2)) + 1 + b)))))))))))
              ?_ (by change 1 + (4 + (1 + (1 + (1 + (2 + (1 + (1 + (1 + (6 + _))))))))) ≤ _; omega) (fun e hp => hp)
            apply openReachLe_single (.BGEU .x10 .x22 0x00c0#13) (by decide) odm_58_bgeu (by simp) state hpc rfl
            apply openReachLe_linear openPhase2LoadBlock obm_p2_load (by decide) (by decide) s59 h59_pc hLd_val
            apply openReachLe_single (.BNE .x7 .x0 0x0020#13) (by decide) odm_63_bne (by simp) sLd hLd_pc rfl
            apply openReachLe_single (.ADDI .x13 .x10 1#12) (by decide) odm_64_inc (by simp) sOdd hOdd_pc rfl
            apply openReachLe_single (.BGEU .x13 .x22 0x0018#13) (by decide) odm_65_bgeu (by simp) s65 h65_pc rfl
            apply openReachLe_linear openPhase2PairCheckBlock obm_p2_pairchk (by decide) (by decide) s66 h66_pc hPc_val
            apply openReachLe_single (.BNE .x14 .x15 0x000c#13) (by decide) odm_68_bne (by simp) sPc hPc_pc rfl
            apply openReachLe_single (.ADDI .x10 .x10 2#12) (by decide) odm_69_inc2 (by simp) sBne hBne_pc rfl
            apply openReachLe_single (.JAL .x0 0x000078#21) (by decide) odm_70_jal (by simp) s69 h69_pc rfl
            refine openReachLe_mono (hpush s70 (pos + 2) lowPre capPre 13 (by omega) (by omega) (by omega) (by omega)
              (by rw [hstep_eq] at hlow_bd; exact hlow_bd) (by rw [hstep_eq] at hcap_bd; exact hcap_bd)
              h70_pc
              ((getReg_execInstrBr_of_ne s69 _ .x9 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x9 (by decide)).trans ((hBne_reg .x9 (by decide)).trans hx9)))
              h70_x10
              ((getReg_execInstrBr_of_ne s69 _ .x11 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x11 (by decide)).trans ((hBne_reg .x11 (by decide)).trans hx11)))
              ((getReg_execInstrBr_of_ne s69 _ .x12 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x12 (by decide)).trans hBne_x12))
              ((getReg_execInstrBr_of_ne s69 _ .x19 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x19 (by decide)).trans ((hBne_reg .x19 (by decide)).trans hx19)))
              ((getReg_execInstrBr_of_ne s69 _ .x20 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x20 (by decide)).trans ((hBne_reg .x20 (by decide)).trans hx20)))
              ((getReg_execInstrBr_of_ne s69 _ .x21 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x21 (by decide)).trans ((hBne_reg .x21 (by decide)).trans hx21)))
              ((getReg_execInstrBr_of_ne s69 _ .x22 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x22 (by decide)).trans ((hBne_reg .x22 (by decide)).trans hx22)))
              ((getReg_execInstrBr_of_ne s69 _ .x28 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x28 (by decide)).trans ((hBne_reg .x28 (by decide)).trans hx28)))
              ((getReg_execInstrBr_of_ne s69 _ .x29 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x29 (by decide)).trans ((hBne_reg .x29 (by decide)).trans hx29)))
              ((getReg_execInstrBr_of_ne s69 _ .x30 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x30 (by decide)).trans ((hBne_reg .x30 (by decide)).trans hx30)))
              ((getReg_execInstrBr_of_ne s69 _ .x31 (by decide)).trans ((getReg_execInstrBr_of_ne sBne _ .x31 (by decide)).trans ((hBne_reg .x31 (by decide)).trans hx31)))
              (fun r hr => (o_getReg_jal_x0 s69 _ r).trans
                ((getReg_execInstrBr_of_ne sBne _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
                  (hBne_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm)))))
              (fun i hi1 hi2 => (h70_mem _).trans (hidx_rem i (by omega) hi2))
              (fun i hi => (h70_mem _).trans (hidx_out i hi))
              (fun h' hh' w hw => (read_digest_congr s70 state _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => h70_mem _)).trans (htrap h' hh' w hw))
              (fun s hs => (read_digest_congr s70 state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => h70_mem _)).trans (hlow s hs))
              (fun s hs => (read_digest_congr s70 state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => h70_mem _)).trans (hcap s hs))
              (fun a _ _ => h70_mem _)
              (by rw [hstep_eq, List.append_assoc, List.singleton_append])
              (by rw [hstep_eq]) (by rw [hstep_eq])) le_rfl ?_
            intro e hp
            have hcy1 : blockCycles openPhase2LoadBlock = 4 := rfl
            have hcy2 : blockCycles openPhase2PairCheckBlock = 2 := rfl
            simpa only [charge_charge, hcy1, hcy2, instructionCycles] using hp
          · -- Even `u` with next element `v ≠ u + 1`: jump to `71` (unpaired)
            have hstep_eq : octopusStep (active.drop pos) =
                (u / 2 :: (octopusStep (active.drop (pos + 1))).1, (u ^^^ 1) :: (octopusStep (active.drop (pos + 1))).2) := by
              rw [hdrop2, octopusStep, List.drop_eq_getElem_cons hnext_exists]
              have hnot : ¬ (u % 2 = 0 ∧ v = u + 1) := fun h' => hpair h'.2
              dsimp only [u, v] at hnot ⊢
              simp only [hnot, ↓reduceIte]
            have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 80) := by
              have hneq : (BitVec.ofNat 64 v != BitVec.ofNat 64 (u + 1)) = true := by
                simp only [bne_iff_ne]; exact o_bv64_ne (by omega) (by omega) hpair
              simp only [sBne, execInstrBr, hPc_x14, hPc_x15, hPc_pc, hneq, ↓reduceIte, setPC_pc]
              rw [show signExtend13 0x000c#13 = BitVec.ofNat 64 12 by decide, o_ofNat_add]
            rw [show 35 * nRem + 1 + b = 1 + (openPhase2LoadBlock.length + (1 + (1 + (1 + (openPhase2PairCheckBlock.length +
              (1 + (18 + (6 + (35 * (active.length - (pos + 1)) + 1 + b))))))))) by
              change 35 * nRem + 1 + b = 1 + (4 + (1 + (1 + (1 + (2 + (1 + (18 + (6 + _)))))))); omega]
            apply openReachLe_single (.BGEU .x10 .x22 0x00c0#13) (by decide) odm_58_bgeu (by simp) state hpc rfl
            apply openReachLe_linear openPhase2LoadBlock obm_p2_load (by decide) (by decide) s59 h59_pc hLd_val
            apply openReachLe_single (.BNE .x7 .x0 0x0020#13) (by decide) odm_63_bne (by simp) sLd hLd_pc rfl
            apply openReachLe_single (.ADDI .x13 .x10 1#12) (by decide) odm_64_inc (by simp) sOdd hOdd_pc rfl
            apply openReachLe_single (.BGEU .x13 .x22 0x0018#13) (by decide) odm_65_bgeu (by simp) s65 h65_pc rfl
            apply openReachLe_linear openPhase2PairCheckBlock obm_p2_pairchk (by decide) (by decide) s66 h66_pc hPc_val
            apply openReachLe_single (.BNE .x14 .x15 0x000c#13) (by decide) odm_68_bne (by simp) sPc hPc_pc rfl
            refine openReachLe_mono (hunpaired sBne 11 le_rfl hstep_eq hBne_pc
              ((hBne_reg .x9 (by decide)).trans hx9) ((hBne_reg .x10 (by decide)).trans hx10)
              ((hBne_reg .x11 (by decide)).trans hx11) hBne_x12
              ((hBne_reg .x19 (by decide)).trans hx19) ((hBne_reg .x20 (by decide)).trans hx20)
              ((hBne_reg .x21 (by decide)).trans hx21) ((hBne_reg .x22 (by decide)).trans hx22)
              ((hBne_reg .x28 (by decide)).trans hx28) ((hBne_reg .x29 (by decide)).trans hx29)
              ((hBne_reg .x30 (by decide)).trans hx30) ((hBne_reg .x31 (by decide)).trans hx31)
              (fun r hr => hBne_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))) hBne_mem) le_rfl ?_
            intro e hp
            have hcy1 : blockCycles openPhase2LoadBlock = 4 := rfl
            have hcy2 : blockCycles openPhase2PairCheckBlock = 2 := rfl
            simpa only [charge_charge, hcy1, hcy2, instructionCycles] using hp
        · -- Even `u`, last element (`pos + 1 = active.length`): jump to `71` (unpaired)
          have hstep_eq : octopusStep (active.drop pos) =
              (u / 2 :: (octopusStep (active.drop (pos + 1))).1, (u ^^^ 1) :: (octopusStep (active.drop (pos + 1))).2) := by
            rw [List.drop_eq_getElem_cons hpos_lt, List.drop_eq_nil_of_le (by omega), octopusStep, octopusStep]
          have h66_pc : s66.pc = BitVec.ofNat 64 (0x1000 + 4 * 80) := by
            have hult : BitVec.ult (BitVec.ofNat 64 (pos + 1)) (BitVec.ofNat 64 active.length) = false := o_ult_of_ge (by omega) (by omega) (by omega)
            have hx22' : s65.getReg .x22 = BitVec.ofNat 64 active.length :=
              (getReg_execInstrBr_of_ne sOdd _ .x22 (by decide)).trans ((hOdd_reg .x22 (by decide)).trans hx22)
            simp only [s66, execInstrBr, h65_x13, hx22', h65_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
            rw [show signExtend13 0x0018#13 = BitVec.ofNat 64 24 by decide, o_ofNat_add]
          refine openReachLe_mono (b1 := 1 + (openPhase2LoadBlock.length + (1 + (1 + (1 + (18 + (6 + (35 * (active.length - (pos + 1)) + 1 + b))))))))
            ?_ (by change 1 + (4 + (1 + (1 + (1 + (18 + (6 + _)))))) ≤ _; omega) (fun e hp => hp)
          apply openReachLe_single (.BGEU .x10 .x22 0x00c0#13) (by decide) odm_58_bgeu (by simp) state hpc rfl
          apply openReachLe_linear openPhase2LoadBlock obm_p2_load (by decide) (by decide) s59 h59_pc hLd_val
          apply openReachLe_single (.BNE .x7 .x0 0x0020#13) (by decide) odm_63_bne (by simp) sLd hLd_pc rfl
          apply openReachLe_single (.ADDI .x13 .x10 1#12) (by decide) odm_64_inc (by simp) sOdd hOdd_pc rfl
          apply openReachLe_single (.BGEU .x13 .x22 0x0018#13) (by decide) odm_65_bgeu (by simp) s65 h65_pc rfl
          refine openReachLe_mono (hunpaired s66 8 (by decide) hstep_eq h66_pc
            ((h66_reg .x9 (by decide)).trans hx9) ((h66_reg .x10 (by decide)).trans hx10)
            ((h66_reg .x11 (by decide)).trans hx11) h66_x12
            ((h66_reg .x19 (by decide)).trans hx19) ((h66_reg .x20 (by decide)).trans hx20)
            ((h66_reg .x21 (by decide)).trans hx21) ((h66_reg .x22 (by decide)).trans hx22)
            ((h66_reg .x28 (by decide)).trans hx28) ((h66_reg .x29 (by decide)).trans hx29)
            ((h66_reg .x30 (by decide)).trans hx30) ((h66_reg .x31 (by decide)).trans hx31)
            (fun r hr => h66_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))) h66_mem) le_rfl ?_
          intro e hp
          have hcy1 : blockCycles openPhase2LoadBlock = 4 := rfl
          simpa only [charge_charge, hcy1, instructionCycles] using hp
      · -- Odd `u`: jump immediately from `63` to `71` (unpaired)
        have hstep_eq : octopusStep (active.drop pos) =
            (u / 2 :: (octopusStep (active.drop (pos + 1))).1, (u ^^^ 1) :: (octopusStep (active.drop (pos + 1))).2) := by
          rw [List.drop_eq_getElem_cons hpos_lt]
          cases htl : active.drop (pos + 1) with
          | nil => dsimp only [u]; simp [octopusStep]
          | cons v rest =>
            have hnot : ¬ (u % 2 = 0 ∧ v = u + 1) := fun h' => hev h'.1
            dsimp only [u] at hnot ⊢
            simp only [octopusStep, hnot, ↓reduceIte]
        have hOdd_pc : sOdd.pc = BitVec.ofNat 64 (0x1000 + 4 * 80) := by
          have hu1 : u % 2 = 1 := by omega
          have hneq : (BitVec.ofNat 64 (u % 2) != 0#64) = true := by rw [hu1]; decide
          simp only [sOdd, execInstrBr, hLd_x7, getReg_x0, hLd_pc, hneq, ↓reduceIte, setPC_pc]
          rw [show signExtend13 0x0020#13 = BitVec.ofNat 64 32 by decide, o_ofNat_add]
        refine openReachLe_mono (b1 := 1 + (openPhase2LoadBlock.length + (1 + (18 + (6 + (35 * (active.length - (pos + 1)) + 1 + b))))))
          ?_ (by change 1 + (4 + (1 + (18 + (6 + _)))) ≤ _; omega) (fun e hp => hp)
        apply openReachLe_single (.BGEU .x10 .x22 0x00c0#13) (by decide) odm_58_bgeu (by simp) state hpc rfl
        apply openReachLe_linear openPhase2LoadBlock obm_p2_load (by decide) (by decide) s59 h59_pc hLd_val
        apply openReachLe_single (.BNE .x7 .x0 0x0020#13) (by decide) odm_63_bne (by simp) sLd hLd_pc rfl
        refine openReachLe_mono (hunpaired sOdd 6 (by decide) hstep_eq hOdd_pc
          ((hOdd_reg .x9 (by decide)).trans hx9) ((hOdd_reg .x10 (by decide)).trans hx10)
          ((hOdd_reg .x11 (by decide)).trans hx11) hOdd_x12
          ((hOdd_reg .x19 (by decide)).trans hx19) ((hOdd_reg .x20 (by decide)).trans hx20)
          ((hOdd_reg .x21 (by decide)).trans hx21) ((hOdd_reg .x22 (by decide)).trans hx22)
          ((hOdd_reg .x28 (by decide)).trans hx28) ((hOdd_reg .x29 (by decide)).trans hx29)
          ((hOdd_reg .x30 (by decide)).trans hx30) ((hOdd_reg .x31 (by decide)).trans hx31)
          (fun r hr => hOdd_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))) hOdd_mem) le_rfl ?_
        intro e hp
        have hcy1 : blockCycles openPhase2LoadBlock = 4 := rfl
        simpa only [charge_charge, hcy1, instructionCycles] using hp

private def openPhase2Cost (active0 : List Nat) (h rem : Nat) : Nat :=
  (List.range rem).foldl (fun acc d => acc + 35 * (activeAt active0 (h + d)).length + 9) 0

private theorem openPhase2Cost_succ (active0 : List Nat) (h rem : Nat) :
    openPhase2Cost active0 h (rem + 1) =
      35 * (activeAt active0 h).length + 9 + openPhase2Cost active0 (h + 1) rem := by
  have hgen : ∀ (n init h : Nat),
      (List.range n).foldl (fun acc d => acc + 35 * (activeAt active0 (h + d)).length + 9) init =
        init + (List.range n).foldl (fun acc d => acc + 35 * (activeAt active0 (h + d)).length + 9) 0 := by
    intro n
    induction n with
    | zero => intro init h; simp
    | succ n ih =>
      intro init h
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih init h]; omega
  unfold openPhase2Cost
  rw [List.range_succ_eq_map, List.foldl_cons]
  simp only [Nat.zero_add, Nat.add_zero]
  rw [List.foldl_map]
  have h1 : (List.range rem).foldl (fun acc d => acc + 35 * (activeAt active0 (h + d.succ)).length + 9)
      (35 * (activeAt active0 h).length + 9) =
      (List.range rem).foldl (fun acc d => acc + 35 * (activeAt active0 ((h + 1) + d)).length + 9)
      (35 * (activeAt active0 h).length + 9) := by
    congr 1; funext acc d; rw [show h + d.succ = (h + 1) + d by omega]
  rw [h1, hgen rem _ (h + 1)]

private theorem openPhase2Cost_universal_bound {active0 : List Nat}
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH) :
    openPhase2Cost active0 0 DEPTH ≤ 35 * (2 * LENGTH) + 9 * DEPTH := by
  have hgen : ∀ (h rem : Nat), h + rem ≤ DEPTH →
      openPhase2Cost active0 h rem ≤
        35 * (∑ d ∈ Finset.range rem, 2 ^ (DEPTH - (h + d))) + 9 * rem := by
    intro h rem
    induction rem generalizing h with
    | zero => intro _; simp [openPhase2Cost]
    | succ rem ih =>
      intro hle
      rw [openPhase2Cost_succ]
      have hact : (activeAt active0 h).length ≤ 2 ^ (DEPTH - h) :=
        activeAt_length_le_pow hsort hlt h (by omega)
      have hih := ih (h + 1) (by omega)
      have hsum : ∑ d ∈ Finset.range (rem + 1), 2 ^ (DEPTH - (h + d)) =
          2 ^ (DEPTH - h) + ∑ d ∈ Finset.range rem, 2 ^ (DEPTH - ((h + 1) + d)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [Nat.add_comm]
        congr 1; apply Finset.sum_congr rfl; intro d _; congr 2; omega
      rw [hsum]; omega
  have h1 := hgen 0 DEPTH (by omega)
  have hsum_val : ∑ d ∈ Finset.range DEPTH, 2 ^ (DEPTH - (0 + d)) ≤ 2 * LENGTH := by decide
  omega

private theorem openPhase2Cost_batch_bound {active0 : List Nat}
    (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (hcard : active0.length = BATCH) :
    openPhase2Cost active0 0 DEPTH ≤ 35 * (17 * BATCH + 254) + 9 * DEPTH := by
  have hgen : ∀ (h rem : Nat), h + rem ≤ DEPTH →
      openPhase2Cost active0 h rem ≤
        35 * (∑ d ∈ Finset.range rem, min BATCH (2 ^ (DEPTH - (h + d)))) + 9 * rem := by
    intro h rem
    induction rem generalizing h with
    | zero => intro _; simp [openPhase2Cost]
    | succ rem ih =>
      intro hle
      rw [openPhase2Cost_succ]
      have hact1 : (activeAt active0 h).length ≤ BATCH := by
        rw [← hcard]; exact activeAt_length_le active0 h
      have hact2 : (activeAt active0 h).length ≤ 2 ^ (DEPTH - h) :=
        activeAt_length_le_pow hsort hlt h (by omega)
      have hact : (activeAt active0 h).length ≤ min BATCH (2 ^ (DEPTH - h)) := le_min hact1 hact2
      have hih := ih (h + 1) (by omega)
      have hsum : ∑ d ∈ Finset.range (rem + 1), min BATCH (2 ^ (DEPTH - (h + d))) =
          min BATCH (2 ^ (DEPTH - h)) + ∑ d ∈ Finset.range rem, min BATCH (2 ^ (DEPTH - ((h + 1) + d))) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [Nat.add_comm]
        congr 1; apply Finset.sum_congr rfl; intro d _; congr 3; omega
      rw [hsum]; omega
  have h1 := hgen 0 DEPTH (by omega)
  have hsum_val : ∑ d ∈ Finset.range DEPTH, min BATCH (2 ^ (DEPTH - (0 + d))) = 17 * BATCH + 254 := by decide
  rw [hsum_val] at h1
  exact h1

private theorem collectSiblings_split (tree : Nat → Nat → Digest) (active0 : List Nat) (h : Nat) (hh : h ≤ DEPTH) :
    (collectSiblings tree active0).1 =
      ((List.range (min h CAP_START)).flatMap fun d => (sibsAt active0 d).map (tree d)) ++
      ((List.range (CAP_START - min h CAP_START)).flatMap fun d =>
        (sibsAt active0 (min h CAP_START + d)).map (tree (min h CAP_START + d))) ∧
    (collectSiblings tree active0).2 =
      ((List.range (h - CAP_START)).flatMap fun d =>
        (sibsAt active0 (CAP_START + d)).map (tree (CAP_START + d))) ++
      ((List.range (DEPTH - max h CAP_START)).flatMap fun d =>
        (sibsAt active0 (max h CAP_START + d)).map (tree (max h CAP_START + d))) := by
  have hsplit : ∀ (f : Nat → List Digest) (a b : Nat),
      (List.range (a + b)).flatMap f =
        (List.range a).flatMap f ++ (List.range b).flatMap (fun d => f (a + d)) := by
    intro f a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
          List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  constructor
  · unfold collectSiblings
    have h1 := hsplit (fun d => (sibsAt active0 d).map (tree d)) (min h CAP_START) (CAP_START - min h CAP_START)
    rwa [show min h CAP_START + (CAP_START - min h CAP_START) = CAP_START by omega] at h1
  · unfold collectSiblings
    have h1 := hsplit (fun d => (sibsAt active0 (CAP_START + d)).map (tree (CAP_START + d)))
      (h - CAP_START) (DEPTH - max h CAP_START)
    have hsum : (h - CAP_START) + (DEPTH - max h CAP_START) = DEPTH - CAP_START := by omega
    rw [hsum] at h1
    rw [h1]
    exact congrArg (List.append _) (List.flatMap_congr fun d _ => by
      rw [show CAP_START + (h - CAP_START + d) = max h CAP_START + d by omega])

private theorem open_phase2_outer_loop (trapNode : Nat → Nat → Digest)
    (active0 : List Nat) (hsort : active0.Pairwise (· < ·)) (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH)
    (saltBytes : List Byte) (hsalt_len : saltBytes.length = 14 * active0.length)
    (salt5 : List Nat) (hsalt5_lt : ∀ v ∈ salt5, v < 32) (hsalt5_len : salt5.length = active0.length)
    (hrem : Nat) (h : Nat) (hsum : h + hrem = DEPTH)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 63))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 h)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - h)))
    (hx22 : state.getReg .x22 = BitVec.ofNat 64 (activeAt active0 h).length)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + saltBytes.length))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 active0.length)
    (hx28 : state.getReg .x28 = BitVec.ofNat 64 (OPEN_SCRATCH_LOW + 32 * ((List.range (min h CAP_START)).flatMap fun d => (sibsAt active0 d).map (trapNode d)).length))
    (hx29 : state.getReg .x29 = BitVec.ofNat 64 ((List.range (min h CAP_START)).flatMap fun d => (sibsAt active0 d).map (trapNode d)).length)
    (hx30 : state.getReg .x30 = BitVec.ofNat 64 (OPEN_SCRATCH_CAP + 32 * ((List.range (h - CAP_START)).flatMap fun d => (sibsAt active0 (CAP_START + d)).map (trapNode (CAP_START + d))).length))
    (hx31 : state.getReg .x31 = BitVec.ofNat 64 ((List.range (h - CAP_START)).flatMap fun d => (sibsAt active0 (CAP_START + d)).map (trapNode (CAP_START + d))).length)
    (hidx : ∀ i (hi : i < (activeAt active0 h).length),
      state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (activeAt active0 h)[i])
    (htrap : ∀ h' < DEPTH, ∀ u < 2 ^ (DEPTH - h'),
      readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot h' u) 32 = trapNode h' u)
    (hlow : ∀ s (hs : s < ((List.range (min h CAP_START)).flatMap fun d => (sibsAt active0 d).map (trapNode d)).length),
      readBuffer state (OPEN_SCRATCH_LOW + 32 * s) 32 = ((List.range (min h CAP_START)).flatMap fun d => (sibsAt active0 d).map (trapNode d))[s])
    (hcap : ∀ s (hs : s < ((List.range (h - CAP_START)).flatMap fun d => (sibsAt active0 (CAP_START + d)).map (trapNode (CAP_START + d))).length),
      readBuffer state (OPEN_SCRATCH_CAP + 32 * s) 32 = ((List.range (h - CAP_START)).flatMap fun d => (sibsAt active0 (CAP_START + d)).map (trapNode (CAP_START + d)))[s])
    (hsalt : ∀ j (hj : j < saltBytes.length),
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = saltBytes[j])
    (h5salt : ∀ i (hi : i < salt5.length),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) = BitVec.ofNat 8 salt5[i]) :
    let lowSibs := (collectSiblings trapNode active0).1
    let capSibs := (collectSiblings trapNode active0).2
    let full := d1Full saltBytes salt5 lowSibs capSibs
    let p345Steps := 182 * lowSibs.length + 12 + d1Steps salt5.length lowSibs.length capSibs.length
    let p345Cy := 182 * lowSibs.length + 15 + d1Cycles salt5.length lowSibs.length capSibs.length
    OpenReachLe (openPhase2Cost active0 h hrem + 9 + p345Steps) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles + 51 * (activeAt active0 h).length ≤ openPhase2Cost active0 h hrem + 9 + p345Cy + 51 ∧
      (e.state.getReg .x11).toNat = full.length ∧
      (∀ j (hj : j < full.length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = full[j])) := by
  have hM := o_mem_eq; have hL := o_len_eq; have hD := o_depth_eq; have hC := o_cap_eq
  dsimp only
  have hbounds := octopus_universal_bounds hsort hlt
  let lowSibs := (collectSiblings trapNode active0).1
  let capSibs := (collectSiblings trapNode active0).2
  have hml_eq : lowSibs.length = mLow active0 := collectSiblings_low_length trapNode active0
  have hmh_eq : capSibs.length = mHigh active0 := collectSiblings_cap_length trapNode active0
  have hlow_lt : lowSibs.length < LENGTH := by rw [hml_eq]; exact hbounds.1
  have hcap_lt : capSibs.length < 128 := by rw [hmh_eq]; exact hbounds.2.1
  have hk_le : active0.length ≤ LENGTH := by
    simpa [LENGTH, DEPTH] using pairwise_lt_length_le hsort hlt
  have hs5_le : salt5.length ≤ LENGTH := by omega
  have hproof_bd : saltBytes.length + 28 * lowSibs.length + 11 * (lowSibs.length / 15) + lowSibs.length % 15 +
      (5 * salt5.length + 7) / 8 + (3 * (lowSibs.length + lowSibs.length / 15) + 7) / 8 + 31 * capSibs.length ≤ 48 * LENGTH := by
    rw [hsalt_len]
    omega
  induction hrem generalizing h state with
  | zero =>
    have hh_eq : h = DEPTH := by omega
    have hlow_full : ((List.range (min h CAP_START)).flatMap fun d => (sibsAt active0 d).map (trapNode d)) = lowSibs := by
      have : min h CAP_START = CAP_START := by omega
      rw [this]; dsimp only [lowSibs, collectSiblings]
    have hcap_full : ((List.range (h - CAP_START)).flatMap fun d => (sibsAt active0 (CAP_START + d)).map (trapNode (CAP_START + d))) = capSibs := by
      have : h - CAP_START = DEPTH - CAP_START := by omega
      rw [this]; dsimp only [capSibs, collectSiblings]
    let s55 := execInstrBr state (.ADDI .x6 .x0 0x018#12)
    let sBr := execInstrBr s55 (.BGEU .x20 .x6 0x00dc#13)
    let s3I := openPhase3InitBlock.foldl execInstrBr sBr
    have h55_pc : s55.pc = BitVec.ofNat 64 (0x1000 + 4 * 64) := by
      simp only [s55, execInstrBr, setPC_pc, hpc, pc_add_4]
    have h55_x6 : s55.getReg .x6 = 24#64 := by
      simp only [s55, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_24, BitVec.zero_add]
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 119) := by
      have hx20' : s55.getReg .x20 = BitVec.ofNat 64 DEPTH := by rw [getReg_execInstrBr_of_ne state _ .x20 (by decide), hx20, hh_eq]
      have hult : BitVec.ult (BitVec.ofNat 64 DEPTH) 24#64 = false := by decide
      simp only [sBr, execInstrBr, hx20', h55_x6, h55_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x00dc#13 = BitVec.ofNat 64 220 by decide, o_ofNat_add]
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s55 _ a rfl).trans (getMem_execInstrBr_of_no_write state _ a rfl)
    have h3I_pc : s3I.pc = BitVec.ofNat 64 (0x1000 + 4 * 126) := by
      rw [pc_foldl_linear openPhase3InitBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have h3I_mem : ∀ a, s3I.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase3InitBlock sBr a (by decide) (by simp)).trans (hBr_mem a)
    have h3I_reg : ∀ r, r ∉ [.x6, .x20, .x24, .x28] → s3I.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openPhase3InitBlock sBr r
        (reg_not_in_block openPhase3InitBlock [.x20, .x24, .x28] (by decide) r
          (fun hm => hr (o_mem_subset _ _ (by decide) hm)))).trans
        ((getReg_execInstrBr_of_ne s55 _ r (by simp [instrDestReg])).trans
          (getReg_execInstrBr_of_ne state _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))))
    have h3I_init : s3I.getReg .x20 = BitVec.ofNat 64 0 ∧ s3I.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT ∧
        s3I.getReg .x24 = BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + salt5.length + 0) ∧ s3I.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW := by
      have hBr_23 : sBr.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT :=
        (getReg_execInstrBr_of_ne s55 _ .x23 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x23 (by decide)).trans hx23)
      have hBr_27 : sBr.getReg .x27 = BitVec.ofNat 64 active0.length :=
        (getReg_execInstrBr_of_ne s55 _ .x27 (by decide)).trans ((getReg_execInstrBr_of_ne state _ .x27 (by decide)).trans hx27)
      refine ⟨?_, h3I_reg .x23 (by decide) |>.trans hx23, ?_, ?_⟩
      · simp only [s3I, openPhase3InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
      · simp only [s3I, openPhase3InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hBr_23, hBr_27, o_ofNat_add, hsalt5_len, Nat.add_zero]
      · simp only [s3I, openPhase3InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    refine openReachLe_mono (b1 := 1 + (1 + (openPhase3InitBlock.length +
        (182 * lowSibs.length + 12 + d1Steps salt5.length lowSibs.length capSibs.length)))) ?_
      (by
        have hlen3i : openPhase3InitBlock.length = 7 := rfl
        have hp20 : openPhase2Cost active0 h 0 = 0 := rfl
        dsimp only [lowSibs, capSibs]
        rw [hlen3i, hp20]; omega) (fun e hp => hp)
    apply openReachLe_single (.ADDI .x6 .x0 0x018#12) (by decide) odm_54_x6 (by simp) state hpc rfl
    apply openReachLe_single (.BGEU .x20 .x6 0x00dc#13) (by decide) odm_55_bgeu (by simp) s55 h55_pc rfl
    apply openReachLe_linear openPhase3InitBlock obm_p3_init (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [openPhase3InitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    refine openReachLe_mono (open_phase3_loop lowSibs capSibs saltBytes salt5 hsalt5_lt hs5_le hlow_lt hcap_lt hproof_bd
      0 lowSibs.length (by omega) s3I h3I_pc h3I_init.1 h3I_init.2.1 h3I_init.2.2.1
      (by simpa using (h3I_reg .x25 (by decide)).trans hx25)
      ((h3I_reg .x26 (by decide)).trans hx26)
      (by rw [h3I_reg .x27 (by decide), hx27, hsalt5_len])
      h3I_init.2.2.2
      (by rw [h3I_reg .x29 (by decide), hx29, hlow_full])
      (by rw [h3I_reg .x31 (by decide), hx31, hcap_full])
      (fun j hj => (o_getByte_of_getMem_eq s3I state _ (h3I_mem _)).trans (hsalt j hj))
      (fun i hi => (o_getByte_of_getMem_eq s3I state _ (h3I_mem _)).trans (h5salt i hi))
      (fun _ hs => absurd hs (Nat.not_lt_zero _))
      (fun _ hs => absurd hs (Nat.not_lt_zero _))
      (fun s hs => by
        have hget : ∀ (l1 l2 : List Digest) (hl : l1 = l2) (hs' : s < l2.length),
            l1[s]'(hl ▸ hs') = l2[s]'hs' := by rintro l _ rfl _; rfl
        exact (read_digest_congr s3I state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => h3I_mem _)).trans
          ((hlow s (hlow_full ▸ hs)).trans (hget _ _ hlow_full hs)))
      (fun s hs => by
        have hget : ∀ (l1 l2 : List Digest) (hl : l1 = l2) (hs' : s < l2.length),
            l1[s]'(hl ▸ hs') = l2[s]'hs' := by rintro l _ rfl _; rfl
        exact (read_digest_congr s3I state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => h3I_mem _)).trans
          ((hcap s (hcap_full ▸ hs)).trans (hget _ _ hcap_full hs))))
      le_rfl ?_
    intro e ⟨h1, h2, h3, h4, h5⟩
    have hcy : blockCycles openPhase3InitBlock = 7 := rfl
    simp only [openPhase2Cost, List.range_zero, List.foldl_nil, hcy, instructionCycles, Execution.charge, Nat.zero_add]
    dsimp only [lowSibs, capSibs] at h3
    have oneRoot : (activeAt active0 h).length ≤ 1 := by
      rw [hh_eq]
      simpa [DEPTH] using activeAt_length_le_pow hsort hlt DEPTH le_rfl
    exact ⟨h1, h2, by omega, h4, h5⟩
  | succ hrem' ih =>
    have hh_lt : h < DEPTH := by omega
    let lowPre := (List.range (min h CAP_START)).flatMap fun d => (sibsAt active0 d).map (trapNode d)
    let capPre := (List.range (h - CAP_START)).flatMap fun d => (sibsAt active0 (CAP_START + d)).map (trapNode (CAP_START + d))
    have hsp := collectSiblings_split trapNode active0 h (by omega)
    have hsp_next := collectSiblings_split trapNode active0 (h + 1) (by omega)
    have hlow_step : (if h < CAP_START then lowPre ++ (sibsAt active0 h).map (trapNode h) else lowPre) =
        ((List.range (min (h + 1) CAP_START)).flatMap fun d => (sibsAt active0 d).map (trapNode d)) := by
      by_cases hc : h < CAP_START
      · simp only [hc, ↓reduceIte, show min (h + 1) CAP_START = h + 1 by omega,
          show min h CAP_START = h by omega, lowPre, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      · simp only [hc, ↓reduceIte, show min (h + 1) CAP_START = CAP_START by omega,
          show min h CAP_START = CAP_START by omega, lowPre]
    have hcap_step : (if h < CAP_START then capPre else capPre ++ (sibsAt active0 h).map (trapNode h)) =
        ((List.range (h + 1 - CAP_START)).flatMap fun d => (sibsAt active0 (CAP_START + d)).map (trapNode (CAP_START + d))) := by
      by_cases hc : h < CAP_START
      · simp only [hc, ↓reduceIte, show h + 1 - CAP_START = 0 by omega, show h - CAP_START = 0 by omega, capPre]
      · simp only [hc, ↓reduceIte, show h + 1 - CAP_START = (h - CAP_START) + 1 by omega, capPre,
          List.range_succ, List.flatMap_append, List.flatMap_singleton,
          show CAP_START + (h - CAP_START) = h by omega]
    have hlow_lt' : (collectSiblings trapNode active0).1.length < LENGTH := hlow_lt
    have hcap_lt' : (collectSiblings trapNode active0).2.length < 128 := hcap_lt
    have hlow_bd' : lowPre.length + (if h < CAP_START then (octopusStep (activeAt active0 h)).2.length else 0) < LENGTH := by
      by_cases hc : h < CAP_START
      · simp only [hc, ↓reduceIte]
        have hle : (lowPre ++ (sibsAt active0 h).map (trapNode h)).length ≤ lowSibs.length := by
          have hstep' : lowPre ++ (sibsAt active0 h).map (trapNode h) =
              (List.range (min (h + 1) CAP_START)).flatMap fun d => (sibsAt active0 d).map (trapNode d) := by
            simpa [hc] using hlow_step
          rw [hstep']
          have h1 := congrArg List.length hsp_next.1; rw [List.length_append] at h1
          dsimp only [lowSibs]; omega
        simp only [List.length_append, List.length_map, sibsAt] at hle; omega
      · simp only [hc, ↓reduceIte, Nat.add_zero]
        have h1 := congrArg List.length hsp.1; rw [List.length_append] at h1
        dsimp only [lowPre]; omega
    have hcap_bd' : capPre.length + (if h < CAP_START then 0 else (octopusStep (activeAt active0 h)).2.length) < 128 := by
      by_cases hc : h < CAP_START
      · simp only [hc, ↓reduceIte, Nat.add_zero]
        have h1 := congrArg List.length hsp.2; rw [List.length_append] at h1
        dsimp only [capPre]; omega
      · simp only [hc, ↓reduceIte]
        have hle : (capPre ++ (sibsAt active0 h).map (trapNode h)).length ≤ capSibs.length := by
          have hstep' : capPre ++ (sibsAt active0 h).map (trapNode h) =
              (List.range (h + 1 - CAP_START)).flatMap fun d => (sibsAt active0 (CAP_START + d)).map (trapNode (CAP_START + d)) := by
            simpa [hc] using hcap_step
          rw [hstep']
          have h1 := congrArg List.length hsp_next.2; rw [List.length_append] at h1
          dsimp only [capSibs]; omega
        simp only [List.length_append, List.length_map, sibsAt] at hle; omega
    let s55 := execInstrBr state (.ADDI .x6 .x0 0x018#12)
    let sBr := execInstrBr s55 (.BGEU .x20 .x6 0x00dc#13)
    let sSt := openPhase2LevelStartBlock.foldl execInstrBr sBr
    have h55_pc : s55.pc = BitVec.ofNat 64 (0x1000 + 4 * 64) := by
      simp only [s55, execInstrBr, setPC_pc, hpc, pc_add_4]
    have h55_x6 : s55.getReg .x6 = 24#64 := by
      simp only [s55, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_24, BitVec.zero_add]
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 65) := by
      have hx20' : s55.getReg .x20 = BitVec.ofNat 64 h := (getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20
      have hult : BitVec.ult (BitVec.ofNat 64 h) 24#64 = true := o_ult_of_lt (by omega) (by decide) (by omega)
      simp only [sBr, execInstrBr, hx20', h55_x6, h55_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have hSt_pc : sSt.pc = BitVec.ofNat 64 (0x1000 + 4 * 67) := by
      rw [pc_foldl_linear openPhase2LevelStartBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have hSt_mem : ∀ a, sSt.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase2LevelStartBlock sBr a (by decide) (by simp)).trans
        ((getMem_execInstrBr_of_no_write s55 _ a rfl).trans (getMem_execInstrBr_of_no_write state _ a rfl))
    have hSt_reg : ∀ r, r ∉ [.x6, .x10, .x11] → sSt.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openPhase2LevelStartBlock sBr r
        (reg_not_in_block openPhase2LevelStartBlock [.x10, .x11] (by decide) r
          (fun hm => hr (o_mem_subset _ _ (by decide) hm)))).trans
        ((getReg_execInstrBr_of_ne s55 _ r (by simp [instrDestReg])).trans
          (getReg_execInstrBr_of_ne state _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))))
    have hSt_x10 : sSt.getReg .x10 = BitVec.ofNat 64 0 := by
      simp only [sSt, openPhase2LevelStartBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hSt_x11 : sSt.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [sSt, openPhase2LevelStartBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    refine openReachLe_mono (b1 := 1 + (1 + (openPhase2LevelStartBlock.length + (35 * ((activeAt active0 h).length - 0) + 1 +
        (openPhase2LevelEndBlock.length + (1 + (openPhase2Cost active0 (h + 1) hrem' + 9 +
          (182 * lowSibs.length + 12 + d1Steps salt5.length lowSibs.length capSibs.length)))))))) ?_
      (by
        have hlenSt : openPhase2LevelStartBlock.length = 2 := rfl
        have hlenEn : openPhase2LevelEndBlock.length = 3 := rfl
        dsimp only [lowSibs, capSibs]
        rw [openPhase2Cost_succ, hlenSt, hlenEn]; omega) (fun e hp => hp)
    apply openReachLe_single (.ADDI .x6 .x0 0x018#12) (by decide) odm_54_x6 (by simp) state hpc rfl
    apply openReachLe_single (.BGEU .x20 .x6 0x00dc#13) (by decide) odm_55_bgeu (by simp) s55 h55_pc rfl
    apply openReachLe_linear openPhase2LevelStartBlock obm_p2_lvl_start (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [openPhase2LevelStartBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    have hact_le : (activeAt active0 h).length ≤ LENGTH := by
      have h1 := activeAt_length_le_pow hsort hlt h (by omega)
      have h2 : 2 ^ (DEPTH - h) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    apply open_phase2_inner_scan trapNode h hh_lt (activeAt active0 h) (activeAt_lt hlt h (by omega)) hact_le
      0 0 (Nat.zero_le _) le_rfl lowPre capPre (by simpa using hlow_bd') (by simpa using hcap_bd') [] rfl
      sSt hSt_pc ((hSt_reg .x9 (by decide)).trans hx9) hSt_x10 hSt_x11
      ((hSt_reg .x19 (by decide)).trans hx19) ((hSt_reg .x20 (by decide)).trans hx20)
      ((hSt_reg .x21 (by decide)).trans hx21) ((hSt_reg .x22 (by decide)).trans hx22)
      ((hSt_reg .x28 (by decide)).trans hx28) ((hSt_reg .x29 (by decide)).trans hx29)
      ((hSt_reg .x30 (by decide)).trans hx30) ((hSt_reg .x31 (by decide)).trans hx31)
      (fun i _ hi => (hSt_mem _).trans (hidx i hi))
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun h' hh' u hu => (read_digest_congr sSt state _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => hSt_mem _)).trans (htrap h' hh' u hu))
      (fun s hs => (read_digest_congr sSt state _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hSt_mem _)).trans (hlow s hs))
      (fun s hs => (read_digest_congr sSt state _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hSt_mem _)).trans (hcap s hs))
    intro sMid step newSibs lowOut capOut nextOut hMid_pc hMid_9 hMid_11 hMid_19 hMid_20 hMid_21 hMid_28 hMid_29 hMid_30 hMid_31 hMid_reg
      hMid_idx hMid_trap hMid_low hMid_cap hMid_mem
    dsimp only [nextOut, lowOut, capOut, newSibs, step] at hMid_11 hMid_28 hMid_29 hMid_30 hMid_31 hMid_idx hMid_low hMid_cap
    simp only [List.drop_zero, List.nil_append] at hMid_11 hMid_28 hMid_29 hMid_30 hMid_31 hMid_idx hMid_low hMid_cap
    change sMid.getReg .x11 = BitVec.ofNat 64 (activeAt active0 (h + 1)).length at hMid_11
    change ∀ i (hi : i < (activeAt active0 (h + 1)).length),
      sMid.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (activeAt active0 (h + 1))[i] at hMid_idx
    rw [show (octopusStep (activeAt active0 h)).2 = sibsAt active0 h from rfl, hlow_step] at hMid_28 hMid_29
    rw [show (octopusStep (activeAt active0 h)).2 = sibsAt active0 h from rfl, hcap_step] at hMid_30 hMid_31
    let sEn := openPhase2LevelEndBlock.foldl execInstrBr sMid
    let sJ := execInstrBr sEn (.JAL .x0 0x1fff24#21)
    have hEn_pc : sEn.pc = BitVec.ofNat 64 (0x1000 + 4 * 118) := by
      rw [pc_foldl_linear openPhase2LevelEndBlock sMid (by decide), hMid_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 63) := by
      simp only [sJ, execInstrBr, setPC_pc, hEn_pc]
      rw [show signExtend21 0x1fff24#21 = BitVec.ofNat 64 (2 ^ 64 - 220) by decide, o_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hJ_mem : ∀ a, sJ.getMem a = sMid.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sEn _ a rfl).trans
        (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase2LevelEndBlock sMid a (by decide) (by simp))
    have hJ_reg : ∀ r, r ∉ [.x20, .x21, .x22] → sJ.getReg r = sMid.getReg r := fun r hr =>
      (o_getReg_jal_x0 sEn _ r).trans
        (foldl_execInstrBr_getReg_preserved openPhase2LevelEndBlock sMid r
          (reg_not_in_block openPhase2LevelEndBlock [.x20, .x21, .x22] (by decide) r hr))
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (h + 1) := by
      rw [o_getReg_jal_x0]
      simp only [sEn, openPhase2LevelEndBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hMid_20, o_se12_1, o_ofNat_add]
    have hJ_x21 : sJ.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - (h + 1))) := by
      rw [o_getReg_jal_x0]
      have hpow_bd : 2 ^ (DEPTH - h) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      simp only [sEn, openPhase2LevelEndBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hMid_21, o_sh1, o_ofNat_shr _ 1 hpow_bd]
      have hdiv : 2 ^ (DEPTH - h) / 2 ^ 1 = 2 ^ (DEPTH - (h + 1)) := by
        have heq : DEPTH - h = (DEPTH - (h + 1)) + 1 := by omega
        rw [heq, Nat.pow_succ]; omega
      rw [hdiv]
    have hJ_x22 : sJ.getReg .x22 = BitVec.ofNat 64 (activeAt active0 (h + 1)).length := by
      rw [o_getReg_jal_x0]
      simp only [sEn, openPhase2LevelEndBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hMid_11, o_se12_0, o_bv64_add_zero]
    apply openReachLe_linear openPhase2LevelEndBlock obm_p2_lvl_end (by decide) (by decide) sMid hMid_pc
      (fun i hi => by simp only [openPhase2LevelEndBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply openReachLe_single (.JAL .x0 0x1fff24#21) (by decide) odm_109_jal (by simp) sEn hEn_pc rfl
    refine openReachLe_mono (ih (h + 1) (by omega) sJ hJ_pc
      ((hJ_reg .x9 (by decide)).trans hMid_9) ((hJ_reg .x19 (by decide)).trans hMid_19)
      hJ_x20 hJ_x21 hJ_x22
      ((hJ_reg .x23 (by decide)).trans ((hMid_reg .x23 (by decide)).trans ((hSt_reg .x23 (by decide)).trans hx23)))
      ((hJ_reg .x25 (by decide)).trans ((hMid_reg .x25 (by decide)).trans ((hSt_reg .x25 (by decide)).trans hx25)))
      ((hJ_reg .x26 (by decide)).trans ((hMid_reg .x26 (by decide)).trans ((hSt_reg .x26 (by decide)).trans hx26)))
      ((hJ_reg .x27 (by decide)).trans ((hMid_reg .x27 (by decide)).trans ((hSt_reg .x27 (by decide)).trans hx27)))
      ((hJ_reg .x28 (by decide)).trans hMid_28) ((hJ_reg .x29 (by decide)).trans hMid_29)
      ((hJ_reg .x30 (by decide)).trans hMid_30) ((hJ_reg .x31 (by decide)).trans hMid_31)
      (fun i hi => (hJ_mem _).trans (hMid_idx i hi))
      (fun h' hh' u hu => (read_digest_congr sJ sMid _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => hJ_mem _)).trans (hMid_trap h' hh' u hu))
      (fun s hs => by
        have hget : ∀ (l1 l2 : List Digest) (hl : l1 = l2) (hs' : s < l2.length),
            l1[s]'(hl ▸ hs') = l2[s]'hs' := by rintro l _ rfl _; rfl
        have h1 := hMid_low s (hlow_step ▸ hs)
        exact (read_digest_congr sJ sMid _ (by unfold OPEN_SCRATCH_LOW; omega) (fun _ _ => hJ_mem _)).trans
          (h1.trans (hget _ _ hlow_step hs)))
      (fun s hs => by
        have hget : ∀ (l1 l2 : List Digest) (hl : l1 = l2) (hs' : s < l2.length),
            l1[s]'(hl ▸ hs') = l2[s]'hs' := by rintro l _ rfl _; rfl
        have h1 := hMid_cap s (hcap_step ▸ hs)
        exact (read_digest_congr sJ sMid _ (by unfold OPEN_SCRATCH_CAP; omega) (fun _ _ => hJ_mem _)).trans
          (h1.trans (hget _ _ hcap_step hs)))
      (fun j hj => by
        have hlt_addr : 8 * ((OPEN_PROOF_BASE + j) / 8) < OPEN_SCRATCH_IDX := by
          unfold OPEN_PROOF_BASE OPEN_SCRATCH_IDX; omega
        rw [o_getByte_of_getMem_eq sJ state _ ((hJ_mem _).trans ((hMid_mem _ (by unfold OPEN_SCRATCH_IDX at *; omega) (Or.inl hlt_addr)).trans (hSt_mem _)))]
        exact hsalt j hj)
      (fun i hi => by
        have hrange : OPEN_SCRATCH_5BIT ≤ 8 * ((OPEN_SCRATCH_5BIT + i) / 8) ∧ 8 * ((OPEN_SCRATCH_5BIT + i) / 8) < OPEN_SCRATCH_CAP := by
          unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega
        rw [o_getByte_of_getMem_eq sJ state _ ((hJ_mem _).trans ((hMid_mem _ (by unfold OPEN_SCRATCH_CAP at *; omega) (Or.inr hrange)).trans (hSt_mem _)))]
        exact h5salt i hi)) le_rfl ?_
    intro e ⟨h1, h2, h3, h4, h5⟩ cy hcy
    simp only [List.drop_zero, Nat.sub_zero] at hcy
    change cy + 51 * (activeAt active0 h).length ≤
      35 * (activeAt active0 h).length + 1 + 51 * (activeAt active0 (h + 1)).length at hcy
    have hcy1 : blockCycles openPhase2LevelStartBlock = 2 := rfl
    have hcy2 : blockCycles openPhase2LevelEndBlock = 3 := rfl
    simp only [openPhase2Cost_succ, hcy1, hcy2, instructionCycles, Execution.charge, Nat.zero_add]
    exact ⟨h1, h2, by omega, h4, h5⟩

/-! ### Phase 1: Copy Sorted Indices & Emit `15 * k` Salt Bytes (`10..36`) -/

private theorem open_phase1_loop (trapNode : Nat → Nat → Digest) (trapSalt : Index → Salt)
    (sorted : List Index) (hsort : (sorted.map Fin.val).Pairwise (· < ·))
    (hk_pos : 1 ≤ sorted.length)
    (u rem : Nat) (hrem : 1 ≤ rem) (hsum : u + rem = sorted.length)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 25))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE)
    (hx18 : state.getReg .x18 = BitVec.ofNat 64 OPEN_SALT_BASE)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 u)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 OPEN_IDX_BASE)
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + 14 * u))
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 sorted.length)
    (hidx_in : ∀ i (hi : i < sorted.length),
      state.getMem (BitVec.ofNat 64 (OPEN_IDX_BASE + 8 * i)) = BitVec.ofNat 64 sorted[i].val)
    (hidx_done : ∀ i (hi : i < u),
      state.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (sorted[i]'(by omega)).val)
    (hsalt_done : ∀ i (hi : i < u), ∀ b < 14,
      state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + 14 * i + b)) =
        (trapSalt (sorted[i]'(by omega))).extractLsb' (8 * b) 8)
    (hsalt5_done : ∀ i (hi : i < u),
      state.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) =
        BitVec.ofNat 8 (((trapSalt (sorted[i]'(by omega))).toNat / 2 ^ 112) % 32))
    (htrap : ∀ h' < DEPTH, ∀ v < 2 ^ (DEPTH - h'),
      readBuffer state (OPEN_TRAP_BASE + 32 * heapSlot h' v) 32 = trapNode h' v)
    (hsalt_mem : ∀ i : Index,
      (∀ b < 14, state.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + b)) =
        (trapSalt i).extractLsb' (8 * b) 8) ∧
      (state.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + 14))).toNat % 32 =
        ((trapSalt i).toNat / 2 ^ 112) % 32) :
    let active0 := sorted.map Fin.val
    let lowSibs := (collectSiblings trapNode active0).1
    let capSibs := (collectSiblings trapNode active0).2
    let proof := specEncodeProof (sorted.map trapSalt) lowSibs capSibs
    let p345Steps := 182 * lowSibs.length + 12 + d1Steps sorted.length lowSibs.length capSibs.length
    let p345Cy := 182 * lowSibs.length + 15 + d1Cycles sorted.length lowSibs.length capSibs.length
    OpenReachLe (99 * rem + 17 + (openPhase2Cost active0 0 DEPTH + 9 + p345Steps)) state (fun e =>
      e.exit = .success ∧ e.oracleCalls = 0 ∧
      e.cycles + 51 * sorted.length ≤ 99 * rem + 17 + (openPhase2Cost active0 0 DEPTH + 9 + p345Cy) + 51 ∧
      (e.state.getReg .x11).toNat = proof.length ∧
      (∀ j (hj : j < proof.length),
        e.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = proof[j])) := by
  have hM := o_mem_eq; have hL := o_len_eq; have hD := o_depth_eq
  dsimp only
  let active0 := sorted.map Fin.val
  let lowSibs := (collectSiblings trapNode active0).1
  let capSibs := (collectSiblings trapNode active0).2
  let p345Steps := 182 * lowSibs.length + 12 + d1Steps sorted.length lowSibs.length capSibs.length
  have hact_lt : ∀ v ∈ active0, v < 2 ^ DEPTH := by
    intro v hv; simp only [active0, List.mem_map] at hv; obtain ⟨i, _, rfl⟩ := hv
    have hpow : 2 ^ DEPTH = LENGTH := rfl; rw [hpow]; exact i.isLt
  have hk_le : sorted.length ≤ LENGTH := by
    have := pairwise_lt_length_le hsort hact_lt
    simp only [List.length_map, DEPTH] at this; exact this
  induction rem generalizing u state with
  | zero => omega
  | succ rem' ih =>
    have hu_lt : u < sorted.length := by omega
    let idx := sorted[u]'hu_lt
    have hidx_lt : idx.val < LENGTH := idx.isLt
    let sPre := openPhase1PreBlock.foldl execInstrBr state
    have hPre_val : ∀ (k : Nat) (hk : k < openPhase1PreBlock.length),
        memoryArgumentsValid ((openPhase1PreBlock.take k).foldl execInstrBr state) openPhase1PreBlock[k] = true := by
      intro k hk
      simp only [openPhase1PreBlock, List.length_cons, List.length_nil] at hk
      interval_cases k
      · rfl
      · rfl
      · simp only [openPhase1PreBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hx20, hx24, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
        rw [show OPEN_IDX_BASE + u * 2 ^ 3 = OPEN_IDX_BASE + 8 * u by omega]
        exact o_accessValid_8 _ (by unfold OPEN_IDX_BASE; omega) (by unfold OPEN_IDX_BASE; omega)
      · rfl
      · simp only [openPhase1PreBlock, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hx20, hx19, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
        rw [show OPEN_SCRATCH_IDX + u * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * u by omega]
        exact o_accessValid_8 _ (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega)
      · rfl
      · rfl
      · rfl
      · rfl
    have hPre_pc : sPre.pc = BitVec.ofNat 64 (0x1000 + 4 * 34) := by
      rw [pc_foldl_linear openPhase1PreBlock state (by decide), hpc, ← BitVec.ofNat_add]; rfl
    have hPre_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12] → sPre.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openPhase1PreBlock state r
        (reg_not_in_block openPhase1PreBlock [.x6, .x7, .x10, .x11, .x12] (by decide) r hr)
    have hPre_mem : ∀ a, sPre.getMem a = (state.setMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * u)) (BitVec.ofNat 64 idx.val)).getMem a := by
      intro a
      simp only [sPre, openPhase1PreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx20, hx24, hx19, o_sh3, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
      rw [show OPEN_IDX_BASE + u * 2 ^ 3 = OPEN_IDX_BASE + 8 * u by omega,
          show OPEN_SCRATCH_IDX + u * 2 ^ 3 = OPEN_SCRATCH_IDX + 8 * u by omega, hidx_in u hu_lt]
      exact o_setMem_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
    have hPre_x10 : sPre.getReg .x10 = BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * idx.val + 0) := by
      simp only [sPre, openPhase1PreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setPC_getMem, setReg_getMem, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx20, hx24, hx18, o_sh3, o_sh4, o_ofNat_shl, o_ofNat_add, o_se12_0, o_bv64_add_zero]
      rw [show OPEN_IDX_BASE + u * 2 ^ 3 = OPEN_IDX_BASE + 8 * u by omega, hidx_in u hu_lt,
          o_ofNat_shl, o_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hPre_x11 : sPre.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [sPre, openPhase1PreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hPre_x12 : sPre.getReg .x12 = BitVec.ofNat 64 14 := by
      simp only [sPre, openPhase1PreBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_14, BitVec.zero_add]
    refine openReachLe_mono (b1 := openPhase1PreBlock.length + (6 * 14 + (openPhase1Salt5Block.length + (1 + (1 + (99 * rem' + 17 + (openPhase2Cost active0 0 DEPTH + 9 + p345Steps))))))) ?_
      (by dsimp only [p345Steps, lowSibs, capSibs, active0]; change 9 + (84 + (4 + (1 + (1 + _)))) ≤ _; omega) (fun e hp => hp)
    apply openReachLe_linear openPhase1PreBlock obm_p1_pre (by decide) (by decide) state hpc hPre_val
    apply open_copy_bytes_loop obm_p1_copy (by decide) odm_34_bltu
      (OPEN_SALT_BASE + 16 * idx.val) (OPEN_PROOF_BASE + 14 * u) 14 0 14
      (by decide) (by decide)
      (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega)
      (by unfold OPEN_PROOF_BASE; omega)
      (Or.inl (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE OPEN_PROOF_BASE; omega))
      sPre hPre_pc hPre_x10
      (by simpa using (hPre_reg .x25 (by decide)).trans hx25) hPre_x11 hPre_x12
    intro sCp hCp_pc hCp_x10 hCp_x25 hCp_reg hCp_bytes hCp_out hCp_mem
    have hCp_x20 : sCp.getReg .x20 = BitVec.ofNat 64 u := (hCp_reg .x20 (by decide)).trans ((hPre_reg .x20 (by decide)).trans hx20)
    have hCp_x23 : sCp.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT := (hCp_reg .x23 (by decide)).trans ((hPre_reg .x23 (by decide)).trans hx23)
    let sS5 := openPhase1Salt5Block.foldl execInstrBr sCp
    have hS5_val : ∀ (k : Nat) (hk : k < openPhase1Salt5Block.length),
        memoryArgumentsValid ((openPhase1Salt5Block.take k).foldl execInstrBr sCp) openPhase1Salt5Block[k] = true := by
      intro k hk
      simp only [openPhase1Salt5Block, List.length_cons, List.length_nil] at hk
      interval_cases k
      · simp only [List.take_zero, List.foldl_nil, openPhase1Salt5Block, List.getElem_cons_zero,
          memoryArgumentsValid, memAccess, hCp_x10, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega)
      · rfl
      · rfl
      · simp only [openPhase1Salt5Block, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hCp_x23, hCp_x20, o_ofNat_add, o_se12_0, o_bv64_add_zero]
        exact o_accessValid_1 _ (by unfold OPEN_SCRATCH_5BIT; omega)
    have hS5_pc : sS5.pc = BitVec.ofNat 64 (0x1000 + 4 * 44) := by
      rw [pc_foldl_linear openPhase1Salt5Block sCp (by decide), hCp_pc, ← BitVec.ofNat_add]; rfl
    have hS5_reg : ∀ r, r ∉ [.x6, .x7] → sS5.getReg r = sCp.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved openPhase1Salt5Block sCp r
        (reg_not_in_block openPhase1Salt5Block [.x6, .x7] (by decide) r hr)
    have hbyte14_eq : sCp.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * idx.val + 14)) =
        state.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * idx.val + 14)) := by
      rw [hCp_out (OPEN_SALT_BASE + 16 * idx.val + 14) (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega)
            (Or.inl (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE OPEN_PROOF_BASE; omega)),
          o_getByte_of_getMem_eq sPre state _ ((hPre_mem _).trans
            (MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega)
              (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE OPEN_SCRATCH_IDX; omega))))]
    let bS5 : Byte := BitVec.ofNat 8 (((trapSalt idx).toNat / 2 ^ 112) % 32)
    have hS5_mem : ∀ a, sS5.getMem a = (sCp.setByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + u)) bS5).getMem a := by
      intro a
      simp only [sS5, openPhase1Salt5Block, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hCp_x10, hCp_x23, hCp_x20, o_se12_0, o_se12_31, o_ofNat_add, o_bv64_add_zero, o_byte_and31,
        hbyte14_eq, (hsalt_mem idx).2]
      exact o_setByte_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem]) _ _ a
    let sInc := execInstrBr sS5 (.ADDI .x20 .x20 1#12)
    let sBr := execInstrBr sInc (.BLTU .x20 .x27 0x1fb0#13)
    have hInc_pc : sInc.pc = BitVec.ofNat 64 (0x1000 + 4 * 45) := by
      simp only [sInc, execInstrBr, setPC_pc, hS5_pc, pc_add_4]
    have hInc_x20 : sInc.getReg .x20 = BitVec.ofNat 64 (u + 1) := by
      simp only [sInc, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hS5_reg .x20 (by decide), hCp_x20, o_se12_1, o_ofNat_add]
    have hInc_x27 : sInc.getReg .x27 = BitVec.ofNat 64 sorted.length :=
      (getReg_execInstrBr_of_ne sS5 _ .x27 (by decide)).trans ((hS5_reg .x27 (by decide)).trans ((hCp_reg .x27 (by decide)).trans ((hPre_reg .x27 (by decide)).trans hx27)))
    have hBr_mem : ∀ a, sBr.getMem a = (sCp.setByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + u)) bS5).getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sInc _ a rfl).trans ((getMem_execInstrBr_of_no_write sS5 _ a rfl).trans (hS5_mem a))
    have hBr_byte : ∀ a, sBr.getByte a = (sCp.setByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + u)) bS5).getByte a := fun a => by
      simp only [MachineState.getByte, hBr_mem]
    have hBr_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x12, .x20, .x25] → sBr.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne sInc _ r (by simp [instrDestReg])).trans
        ((getReg_execInstrBr_of_ne sS5 _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
          ((hS5_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
            ((hCp_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))).trans
              (hPre_reg r (fun hm => hr (o_mem_subset _ _ (by decide) hm))))))
    have hBr_x25 : sBr.getReg .x25 = BitVec.ofNat 64 (OPEN_PROOF_BASE + 14 * (u + 1)) := by
      rw [getReg_execInstrBr_of_ne sInc _ .x25 (by decide), getReg_execInstrBr_of_ne sS5 _ .x25 (by decide),
          hS5_reg .x25 (by decide), hCp_x25]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hBr_idx_done : ∀ i (hi : i < u + 1),
        sBr.getMem (BitVec.ofNat 64 (OPEN_SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (sorted[i]'(by omega)).val := by
      intro i hi
      rw [hBr_mem,
          o_setByte_getMem_of_region_disj sCp (OPEN_SCRATCH_IDX + 8 * i) (OPEN_SCRATCH_5BIT + u)
            OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP bS5 (by unfold OPEN_SCRATCH_IDX; omega)
            (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
            (by unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega)
            (Or.inl (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_5BIT; omega)),
          hCp_mem (OPEN_SCRATCH_IDX + 8 * i) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH)
            (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_PROOF_BASE; omega)
            (by omega) (by omega) (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_IDX; omega)), hPre_mem]
      by_cases hiu : i = u
      · subst hiu; rw [MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX; omega) (by omega))]
        exact hidx_done i (by omega)
    have hBr_salt_done : ∀ i (hi : i < u + 1), ∀ b < 14,
        sBr.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + 14 * i + b)) =
          (trapSalt (sorted[i]'(by omega))).extractLsb' (8 * b) 8 := by
      intro i hi b hb
      rw [hBr_byte, o_setByte_getByte_of_ne sCp (OPEN_PROOF_BASE + 14 * i + b) (OPEN_SCRATCH_5BIT + u) bS5
        (by unfold OPEN_PROOF_BASE; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
        (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)]
      by_cases hiu : i = u
      · subst hiu
        have hcb := hCp_bytes b hb
        simp only [Nat.add_zero] at hcb
        rw [hcb, o_getByte_of_getMem_eq sPre state _ ((hPre_mem _).trans
          (MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega)
            (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE OPEN_SCRATCH_IDX; omega))))]
        exact (hsalt_mem idx).1 b hb
      · rw [hCp_out (OPEN_PROOF_BASE + 14 * i + b) (by unfold OPEN_PROOF_BASE; omega) (Or.inl (by omega)),
            o_getByte_of_getMem_eq sPre state _ ((hPre_mem _).trans
              (MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_PROOF_BASE; omega)
                (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_IDX; omega))))]
        exact hsalt_done i (by omega) b hb
    have hBr_salt5_done : ∀ i (hi : i < u + 1),
        sBr.getByte (BitVec.ofNat 64 (OPEN_SCRATCH_5BIT + i)) =
          BitVec.ofNat 8 (((trapSalt (sorted[i]'(by omega))).toNat / 2 ^ 112) % 32) := by
      intro i hi
      rw [hBr_byte]
      by_cases hiu : i = u
      · subst hiu; rw [o_setByte_getByte_eq]
      · rw [o_setByte_getByte_of_ne sCp (OPEN_SCRATCH_5BIT + i) (OPEN_SCRATCH_5BIT + u) bS5
          (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega) (by omega),
          hCp_out (OPEN_SCRATCH_5BIT + i) (by unfold OPEN_SCRATCH_5BIT; omega)
            (Or.inr (by unfold OPEN_PROOF_BASE OPEN_SCRATCH_5BIT; omega)),
          o_getByte_of_getMem_eq sPre state _ ((hPre_mem _).trans
            (MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SCRATCH_5BIT; omega)
              (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SCRATCH_IDX OPEN_SCRATCH_5BIT; omega))))]
        exact hsalt5_done i (by omega)
    have hBr_trap : ∀ h' < DEPTH, ∀ v < 2 ^ (DEPTH - h'),
        readBuffer sBr (OPEN_TRAP_BASE + 32 * heapSlot h' v) 32 = trapNode h' v := by
      intro h' hh' v hv
      have hsl : heapSlot h' v < 2 * LENGTH := by
        unfold heapSlot; have : 2 ^ (DEPTH - h') ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega); omega
      rw [read_digest_congr sBr state _ (by unfold OPEN_TRAP_BASE; omega) (fun j hj =>
        (hBr_mem _).trans
          ((o_setByte_getMem_of_region_disj sCp (OPEN_TRAP_BASE + 32 * heapSlot h' v + 8 * j) (OPEN_SCRATCH_5BIT + u)
            OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP bS5 (by unfold OPEN_TRAP_BASE; omega)
            (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
            (by unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega)
            (Or.inl (by unfold OPEN_TRAP_BASE OPEN_SCRATCH_5BIT; omega))).trans
          ((hCp_mem (OPEN_TRAP_BASE + 32 * heapSlot h' v + 8 * j) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH)
            (by unfold OPEN_TRAP_BASE; omega) (by unfold OPEN_PROOF_BASE; omega) (by omega) (by omega)
            (Or.inl (by unfold OPEN_TRAP_BASE OPEN_PROOF_BASE; omega))).trans
            ((hPre_mem _).trans (MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_TRAP_BASE; omega)
              (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_TRAP_BASE OPEN_SCRATCH_IDX; omega)))))))]
      exact htrap h' hh' v hv
    apply openReachLe_linear openPhase1Salt5Block obm_p1_salt5 (by decide) (by decide) sCp hCp_pc hS5_val
    apply openReachLe_single (.ADDI .x20 .x20 1#12) (by decide) odm_35_inc (by simp) sS5 hS5_pc rfl
    apply openReachLe_single (.BLTU .x20 .x27 0x1fb0#13) (by decide) odm_36_bltu (by simp) sInc hInc_pc rfl
    cases rem' with
    | zero =>
      have hu_end : u + 1 = sorted.length := by omega
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 46) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (u + 1)) (BitVec.ofNat 64 sorted.length) = false := o_ult_of_ge (by omega) (by omega) (by omega)
        simp only [sBr, execInstrBr, hInc_x20, hInc_x27, hInc_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
      let s2I := openPhase2InitBlock.foldl execInstrBr sBr
      have h2I_pc : s2I.pc = BitVec.ofNat 64 (0x1000 + 4 * 63) := by
        rw [pc_foldl_linear openPhase2InitBlock sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
      have h2I_mem : ∀ a, s2I.getMem a = sBr.getMem a := fun a =>
        foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase2InitBlock sBr a (by decide) (by simp)
      have h2I_reg : ∀ r, r ∉ [.x20, .x21, .x22, .x28, .x29, .x30, .x31] → s2I.getReg r = sBr.getReg r := fun r hr =>
        foldl_execInstrBr_getReg_preserved openPhase2InitBlock sBr r
          (reg_not_in_block openPhase2InitBlock [.x20, .x21, .x22, .x28, .x29, .x30, .x31] (by decide) r hr)
      have h2I_x22 : s2I.getReg .x22 = BitVec.ofNat 64 (activeAt active0 0).length := by
        have hx27' : sBr.getReg .x27 = BitVec.ofNat 64 sorted.length := (hBr_reg .x27 (by decide)).trans hx27
        simp only [s2I, openPhase2InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx27', o_se12_0, o_bv64_add_zero]
        simp [activeAt, active0]
      have h2I_consts : s2I.getReg .x20 = BitVec.ofNat 64 0 ∧ s2I.getReg .x21 = BitVec.ofNat 64 (2 ^ (DEPTH - 0)) ∧
          s2I.getReg .x28 = BitVec.ofNat 64 OPEN_SCRATCH_LOW ∧ s2I.getReg .x29 = BitVec.ofNat 64 0 ∧
          s2I.getReg .x30 = BitVec.ofNat 64 OPEN_SCRATCH_CAP ∧ s2I.getReg .x31 = BitVec.ofNat 64 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals simp only [s2I, openPhase2InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]
        all_goals decide
      let saltBytes := (sorted.map trapSalt).flatMap fun s => natToBytesLE 14 s.toNat
      let salt5 := (sorted.map trapSalt).map fun s => (s.toNat / 2 ^ 112) % 32
      have hsb_len : saltBytes.length = 14 * active0.length := by
        simp only [saltBytes, active0, List.length_flatMap, List.length_map]
        have hm : ((sorted.map trapSalt).map fun s => (natToBytesLE 14 s.toNat).length) = (sorted.map trapSalt).map (fun _ => 14) :=
          List.map_congr_left fun _ _ => by simp [natToBytesLE]
        rw [hm, o_list_sum_const, List.length_map]; omega
      have hs5_len : salt5.length = active0.length := by simp [salt5, active0]
      have hs5_lt : ∀ v ∈ salt5, v < 32 := by
        intro v hv; simp only [salt5, List.mem_map] at hv; obtain ⟨_, _, rfl⟩ := hv; exact Nat.mod_lt _ (by decide)
      simp only [Nat.mul_zero, Nat.zero_add]
      rw [show 17 + _ = openPhase2InitBlock.length + _ by rfl]
      apply openReachLe_linear openPhase2InitBlock obm_p2_init (by decide) (by decide) sBr hBr_pc
        (fun i hi => by simp only [openPhase2InitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      refine openReachLe_mono (open_phase2_outer_loop trapNode active0 hsort hact_lt saltBytes hsb_len salt5 hs5_lt hs5_len DEPTH 0 (by omega)
        s2I h2I_pc
        ((h2I_reg .x9 (by decide)).trans ((hBr_reg .x9 (by decide)).trans hx9))
        ((h2I_reg .x19 (by decide)).trans ((hBr_reg .x19 (by decide)).trans hx19))
        h2I_consts.1 h2I_consts.2.1 h2I_x22
        ((h2I_reg .x23 (by decide)).trans ((hBr_reg .x23 (by decide)).trans hx23))
        (by rw [h2I_reg .x25 (by decide), hBr_x25, hu_end, hsb_len]; simp [active0])
        ((h2I_reg .x26 (by decide)).trans ((hBr_reg .x26 (by decide)).trans hx26))
        (by rw [h2I_reg .x27 (by decide), hBr_reg .x27 (by decide), hx27]; simp [active0])
        (by simpa using h2I_consts.2.2.1) (by simpa using h2I_consts.2.2.2.1)
        (by simpa using h2I_consts.2.2.2.2.1) (by simpa using h2I_consts.2.2.2.2.2)
        (fun i hi => by
          rw [h2I_mem]
          simp only [activeAt, active0, List.length_map, List.getElem_map] at hi ⊢
          exact hBr_idx_done i (by omega))
        (fun h' hh' v hv => (read_digest_congr s2I sBr _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => h2I_mem _)).trans (hBr_trap h' hh' v hv))
        (fun _ hs => by simp at hs)
        (fun _ hs => by simp at hs)
        (fun j hj => by
          rw [o_getByte_of_getMem_eq s2I sBr _ (h2I_mem _)]
          have hfm14 : ∀ (ss : List Salt) (idx : Nat) (hidx : idx < (ss.flatMap fun s => natToBytesLE 14 s.toNat).length),
              (ss.flatMap fun s => natToBytesLE 14 s.toNat)[idx]'hidx =
                (ss[idx / 14]'(by
                  rw [List.length_flatMap] at hidx
                  have hm : (ss.map fun s => (natToBytesLE 14 s.toNat).length) = ss.map (fun _ => 14) :=
                    List.map_congr_left fun _ _ => by simp [natToBytesLE]
                  rw [hm, o_list_sum_const] at hidx; omega)).extractLsb' (8 * (idx % 14)) 8 := by
            intro ss
            induction ss with
            | nil => intro idx hidx; simp at hidx
            | cons s rest ihss =>
              intro idx hidx
              simp only [List.flatMap_cons]
              by_cases h14 : idx < 14
              · rw [List.getElem_append_left (by simpa [natToBytesLE] using h14)]
                simp only [natToBytesLE, List.getElem_map, List.getElem_range,
                  Nat.div_eq_of_lt h14, List.getElem_cons_zero, Nat.mod_eq_of_lt h14, o_extractLsb_eq_natToBytesLE]
              · rw [List.getElem_append_right (by simp [natToBytesLE]; omega)]
                have hlen14 : (natToBytesLE 14 s.toNat).length = 14 := by simp [natToBytesLE]
                have hidx' : idx - 14 < (rest.flatMap fun s => natToBytesLE 14 s.toNat).length := by
                  simp only [List.flatMap_cons, List.length_append, hlen14] at hidx; omega
                simp only [hlen14]
                rw [ihss (idx - 14) hidx']
                have hdiv : idx / 14 = (idx - 14) / 14 + 1 := by omega
                have hmod : idx % 14 = (idx - 14) % 14 := by omega
                simp only [hdiv, hmod, List.getElem_cons_succ]
          rw [hfm14 (sorted.map trapSalt) j hj, List.getElem_map]
          have haddr : OPEN_PROOF_BASE + j = OPEN_PROOF_BASE + 14 * (j / 14) + (j % 14) := by omega
          rw [haddr]
          exact hBr_salt_done (j / 14) (by rw [hsb_len] at hj; simp [active0] at hj; omega) (j % 14) (Nat.mod_lt _ (by decide)))
        (fun i hi => by
          rw [o_getByte_of_getMem_eq s2I sBr _ (h2I_mem _)]
          simp only [salt5, List.getElem_map]
          exact hBr_salt5_done i (by simp only [salt5, List.length_map] at hi; omega)))
        (by dsimp only [salt5]; simp only [List.length_map]; exact le_rfl) ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy_pre : blockCycles openPhase1PreBlock = 9 := rfl
      have hcy_s5 : blockCycles openPhase1Salt5Block = 4 := rfl
      have hcy_2i : blockCycles openPhase2InitBlock = 17 := rfl
      have hne : (sorted.map trapSalt).isEmpty = false := by
        cases hso : sorted with | nil => simp [hso] at hk_pos | cons _ _ => rfl
      have hsb_eq : ((sorted.map trapSalt).flatMap fun s => natToBytesLE 14 (s.toNat % 2 ^ 112)) = saltBytes := by
        dsimp only [saltBytes]
        apply List.flatMap_congr; intro s _
        unfold natToBytesLE
        apply List.map_congr_left; intro b hb
        have hblt : b < 14 := List.mem_range.mp hb
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        have h256 : (2 ^ 8 : Nat) = 256 := rfl
        have hpow : 2 ^ 112 = (256 * 2 ^ (112 - 8 - 8 * b)) * 2 ^ (8 * b) := by
          rw [← h256, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        rw [h256, hpow, Nat.mod_mul_left_div_self, Nat.mod_mul_right_mod]
      have hs5_eq : ((sorted.map trapSalt).map fun s => s.toNat / 2 ^ 112) = salt5 := by
        dsimp only [salt5]
        apply List.map_congr_left; intro s _
        have hslt := s.isLt
        have hdiv : s.toNat / 2 ^ 112 < 32 := Nat.div_lt_of_lt_mul (by omega)
        exact (Nat.mod_eq_of_lt hdiv).symm
      have hspec_eq : specEncodeProof (sorted.map trapSalt) (collectSiblings trapNode active0).1 (collectSiblings trapNode active0).2 =
          d1Full saltBytes salt5 (collectSiblings trapNode active0).1 (collectSiblings trapNode active0).2 := by
        rw [d1Full_spec_shape]
        unfold specEncodeProof
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hsb_eq, hs5_eq, List.length_map]
      rw [← hspec_eq] at h4 h5
      simp only [hcy_pre, hcy_s5, hcy_2i, instructionCycles, Execution.charge, Nat.zero_add]
      dsimp only [active0, salt5] at h3
      simp only [activeAt, List.length_map] at h3
      exact ⟨h1, h2, by omega, h4, h5⟩
    | succ rem'' =>
      have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 25) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (u + 1)) (BitVec.ofNat 64 sorted.length) = true := o_ult_of_lt (by omega) (by omega) (by omega)
        simp only [sBr, execInstrBr, hInc_x20, hInc_x27, hInc_pc, hult, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x1fb0#13 = BitVec.ofNat 64 (2 ^ 64 - 80) by decide, o_ofNat_add]
        apply BitVec.eq_of_toNat_eq; decide
      refine openReachLe_mono (ih (u + 1) (by omega) (by omega) sBr hBr_pc
        ((hBr_reg .x9 (by decide)).trans hx9) ((hBr_reg .x18 (by decide)).trans hx18)
        ((hBr_reg .x19 (by decide)).trans hx19) ((getReg_execInstrBr_of_ne sInc _ .x20 (by decide)).trans hInc_x20)
        ((hBr_reg .x23 (by decide)).trans hx23)
        ((hBr_reg .x24 (by decide)).trans hx24) hBr_x25
        ((hBr_reg .x26 (by decide)).trans hx26) ((hBr_reg .x27 (by decide)).trans hx27)
        (fun i hi => (hBr_mem _).trans
          ((o_setByte_getMem_of_region_disj sCp (OPEN_IDX_BASE + 8 * i) (OPEN_SCRATCH_5BIT + u)
            OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP bS5 (by unfold OPEN_IDX_BASE; omega)
            (by unfold OPEN_SCRATCH_5BIT; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
            (by unfold OPEN_SCRATCH_5BIT OPEN_SCRATCH_CAP; omega)
            (Or.inl (by unfold OPEN_IDX_BASE OPEN_SCRATCH_5BIT; omega))).trans
          ((hCp_mem (OPEN_IDX_BASE + 8 * i) OPEN_PROOF_BASE (OPEN_PROOF_BASE + 48 * LENGTH)
            (by unfold OPEN_IDX_BASE; omega) (by unfold OPEN_PROOF_BASE; omega) (by omega) (by omega)
            (Or.inl (by unfold OPEN_IDX_BASE OPEN_PROOF_BASE; omega))).trans
            ((hPre_mem _).trans ((MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_IDX_BASE; omega)
              (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_IDX_BASE OPEN_SCRATCH_IDX; omega))).trans (hidx_in i hi))))))
        hBr_idx_done hBr_salt_done hBr_salt5_done hBr_trap
        (fun i => by
          have hi := i.isLt
          have hmem_salt : ∀ b < 15, sBr.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + b)) =
              state.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + b)) := fun b hb => by
            rw [hBr_byte, o_setByte_getByte_of_ne sCp (OPEN_SALT_BASE + 16 * i.val + b) (OPEN_SCRATCH_5BIT + u) bS5
              (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega) (by unfold OPEN_SCRATCH_5BIT; omega)
              (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE OPEN_SCRATCH_5BIT; omega),
              hCp_out (OPEN_SALT_BASE + 16 * i.val + b) (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega)
                (Or.inl (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE OPEN_PROOF_BASE; omega)),
              o_getByte_of_getMem_eq sPre state _ ((hPre_mem _).trans
                (MachineState.getMem_setMem_ne (o_bv64_ne (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE; omega)
                  (by unfold OPEN_SCRATCH_IDX; omega) (by unfold OPEN_SALT_BASE OPEN_TRAP_BASE OPEN_SCRATCH_IDX; omega))))]
          exact ⟨fun b hb => (hmem_salt b (by omega)).trans ((hsalt_mem i).1 b hb),
            by rw [hmem_salt 14 (by decide)]; exact (hsalt_mem i).2⟩)) le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy_pre : blockCycles openPhase1PreBlock = 9 := rfl
      have hcy_s5 : blockCycles openPhase1Salt5Block = 4 := rfl
      simp only [hcy_pre, hcy_s5, instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨h1, h2, by omega, h4, h5⟩

/-! ### Top-Level Opening Execution Specification (Arbitrary Trapdoor & Honest Corollary) -/

private theorem opening_input_index_word (trapdoor : BitVec (8 * submission.sizes.trapdoor))
    (positions : Positions) (offset : Nat) (bounded : offset < positions.card) :
    (submission.initialState .opening (trapdoor, positions)).getMem
      (BitVec.ofNat 64 (OPEN_IDX_BASE + 8 * offset)) =
        BitVec.ofNat 64 ((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).val := by
  have hM := o_mem_eq; have hL := o_len_eq
  have hcard : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have hts : submission.sizes.trapdoor = 1342177280 := rfl
  have hlt : OPEN_IDX_BASE + 8 * offset < 2 ^ 64 := by unfold OPEN_IDX_BASE; omega
  rw [initial_input_word submission .opening (trapdoor, positions) _ hlt]
  have hbytes : ∀ j < 8, inputByte submission .opening (trapdoor, positions) (OPEN_IDX_BASE + 8 * offset + j) =
      BitVec.ofNat 8 (((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).val / 2 ^ (8 * j)) := by
    intro j hj
    have hnot_trap : ¬ (submission.layout.trapdoor ≤ OPEN_IDX_BASE + 8 * offset + j ∧
        OPEN_IDX_BASE + 8 * offset + j < submission.layout.trapdoor + (8 * submission.sizes.trapdoor + 7) / 8) := by
      have htl : submission.layout.trapdoor = OPEN_TRAP_BASE := rfl
      rw [htl, hts]; unfold OPEN_TRAP_BASE OPEN_IDX_BASE; omega
    have hin_idx : submission.layout.indices ≤ OPEN_IDX_BASE + 8 * offset + j ∧
        OPEN_IDX_BASE + 8 * offset + j < submission.layout.indices + 8 * (positions.sort (· ≤ ·)).length := by
      have hil : submission.layout.indices = OPEN_IDX_BASE := rfl
      rw [hil, Finset.length_sort]; omega
    simp only [inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer, hnot_trap, decide_false,
      positionsBuffer, hin_idx, and_self, decide_true]
    have hsub : OPEN_IDX_BASE + 8 * offset + j - submission.layout.indices = 8 * offset + j := by
      have hil : submission.layout.indices = OPEN_IDX_BASE := rfl; omega
    rw [hsub, show (8 * offset + j) / 8 = offset by omega, show (8 * offset + j) % 8 = j by omega,
        List.getElem?_eq_getElem (by simpa using bounded)]
  have hsum : (∑ j ∈ Finset.range 8, (inputByte submission .opening (trapdoor, positions) (OPEN_IDX_BASE + 8 * offset + j)).toNat * 2 ^ (8 * j)) =
      ((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).val := by
    have hval_lt : ((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).val < 2 ^ 64 := by
      have := ((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).isLt; omega
    trans (∑ j ∈ Finset.range 8, (((positions.sort (· ≤ ·))[offset]'(by simpa using bounded)).val / 2 ^ (8 * j) % 256) * 2 ^ (8 * j))
    · apply Finset.sum_congr rfl; intro j hj; rw [hbytes j (Finset.mem_range.mp hj), BitVec.toNat_ofNat]
    · have hd : ∀ (v n : Nat), (∑ i ∈ Finset.range n, (v / 2 ^ (8 * i) % 256) * 2 ^ (8 * i)) = v % 2 ^ (8 * n) := by
        intro v n; induction n with
        | zero => simp [Nat.mod_one]
        | succ n ihn => rw [Finset.sum_range_succ, ihn, Nat.mul_succ, Nat.pow_add, Nat.mod_mul]; simp [Nat.mul_comm]
      rw [hd _ 8, Nat.mod_eq_of_lt (by simpa using hval_lt)]
  rw [hsum]

private theorem positions_sort_pairwise_lt (positions : Positions) :
    ((positions.sort (· ≤ ·)).map Fin.val).Pairwise (· < ·) := by
  have hnd : (positions.sort (· ≤ ·)).Nodup := Finset.sort_nodup positions (· ≤ ·)
  have hle : (positions.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort positions (· ≤ ·)
  rw [List.pairwise_map]
  exact (hle.and hnd).imp fun {a b} ⟨hab, hne⟩ => lt_of_le_of_ne hab (fun h => hne (Fin.ext h))

private theorem opening_run_from_state (trapNode : Nat → Nat → Digest) (trapSalt : Index → Salt)
    (positions : Positions) (s0 : MachineState)
    (hpc0 : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 0))
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 OPEN_TRAP_BASE)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 OPEN_IDX_BASE)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 OPEN_PROOF_BASE)
    (hx16 : s0.getReg .x16 = BitVec.ofNat 64 positions.card)
    (hidx_in : ∀ i (hi : i < (positions.sort (· ≤ ·)).length),
      s0.getMem (BitVec.ofNat 64 (OPEN_IDX_BASE + 8 * i)) = BitVec.ofNat 64 ((positions.sort (· ≤ ·))[i]'hi).val)
    (htrap : ∀ h' < DEPTH, ∀ v < 2 ^ (DEPTH - h'),
      readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot h' v) 32 = trapNode h' v)
    (hsalt : ∀ i : Index,
      (∀ b < 14, s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + b)) = (trapSalt i).extractLsb' (8 * b) 8) ∧
      (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + 14))).toNat % 32 = ((trapSalt i).toNat / 2 ^ 112) % 32) :
    let sorted := positions.sort (· ≤ ·)
    let active0 := sorted.map Fin.val
    let lowSibs := (collectSiblings trapNode active0).1
    let capSibs := (collectSiblings trapNode active0).2
    let proof := specEncodeProof (sorted.map trapSalt) lowSibs capSibs
    ∃ exec, execute (submission.image .opening) (submission.steps .opening) s0 true = pure exec ∧
      exec.exit = .success ∧ exec.oracleCalls = 0 ∧
      (exec.state.getReg .x11).toNat = proof.length ∧
      proof.length ≤ submission.sizes.proof ∧
      (∀ j (hj : j < proof.length), exec.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = proof[j]) ∧
      (positions.card = BATCH → exec.cycles ≤ 553993) := by
  have hM := o_mem_eq; have hL := o_len_eq; have hD := o_depth_eq
  let sorted := positions.sort (· ≤ ·)
  let active0 := sorted.map Fin.val
  have hcard_eq : sorted.length = positions.card := Finset.length_sort (· ≤ ·)
  have hcard_le : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  have hsort : active0.Pairwise (· < ·) := positions_sort_pairwise_lt positions
  have hact_lt : ∀ v ∈ active0, v < 2 ^ DEPTH := by
    intro v hv; simp only [active0, List.mem_map] at hv; obtain ⟨i, _, rfl⟩ := hv
    have hpow : 2 ^ DEPTH = LENGTH := rfl; rw [hpow]; exact i.isLt
  have hbounds := octopus_universal_bounds hsort hact_lt
  let lowSibs := (collectSiblings trapNode active0).1
  let capSibs := (collectSiblings trapNode active0).2
  have hml_eq : lowSibs.length = mLow active0 := collectSiblings_low_length trapNode active0
  have hmh_eq : capSibs.length = mHigh active0 := collectSiblings_cap_length trapNode active0
  have hplen_eq : (specEncodeProof (sorted.map trapSalt) lowSibs capSibs).length =
      expectedProofLen positions.card (mLow active0) (mHigh active0) := by
    rw [specEncodeProof_length, List.length_map, hcard_eq, hml_eq, hmh_eq]
  have hplen_le : (specEncodeProof (sorted.map trapSalt) lowSibs capSibs).length ≤ submission.sizes.proof := by
    rw [hplen_eq]
    have h1 := hbounds.2.2
    simp only [active0, List.length_map, hcard_eq] at h1
    exact h1
  let sPro := openPrologueBlock.foldl execInstrBr s0
  let sBne := execInstrBr sPro (.BNE .x27 .x0 0x0014#13)
  have hPro_pc : sPro.pc = BitVec.ofNat 64 (0x1000 + 4 * 5) := by
    rw [pc_foldl_linear openPrologueBlock s0 (by decide), hpc0, ← BitVec.ofNat_add]; rfl
  have hPro_mem : ∀ a, sPro.getMem a = s0.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] openPrologueBlock s0 a (by decide) (by simp)
  have hPro_regs : sPro.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE ∧
      sPro.getReg .x24 = BitVec.ofNat 64 OPEN_IDX_BASE ∧
      sPro.getReg .x25 = BitVec.ofNat 64 OPEN_PROOF_BASE ∧
      sPro.getReg .x26 = BitVec.ofNat 64 OPEN_PROOF_BASE ∧
      sPro.getReg .x27 = BitVec.ofNat 64 positions.card := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [sPro, openPrologueBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx12, hx13, hx15, hx16, o_se12_0, o_bv64_add_zero]
  have hBne_mem : ∀ a, sBne.getMem a = s0.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write sPro _ a rfl).trans (hPro_mem a)
  have hBne_reg : ∀ r, sBne.getReg r = sPro.getReg r := fun r => getReg_execInstrBr_of_ne sPro _ r (by simp [instrDestReg])
  have hsteps_val : submission.steps .opening = 20000000000 := rfl
  by_cases hk0 : positions.card = 0
  · have hsorted_nil : sorted = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hproof_nil : specEncodeProof (sorted.map trapSalt) lowSibs capSibs = [] := by
      rw [hsorted_nil]; simp [specEncodeProof]
    have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 6) := by
      have hneq : (BitVec.ofNat 64 positions.card != 0#64) = false := by rw [hk0]; decide
      simp only [sBne, execInstrBr, hPro_regs.2.2.2.2, getReg_x0, hPro_pc, hneq, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
    let sHt := openEmptyHaltBlock.foldl execInstrBr sBne
    have hHt_pc : sHt.pc = BitVec.ofNat 64 (0x1000 + 4 * 9) := by
      rw [pc_foldl_linear openEmptyHaltBlock sBne (by decide), hBne_pc, ← BitVec.ofNat_add]; rfl
    have hHt_x11 : sHt.getReg .x11 = BitVec.ofNat 64 0 := by
      simp only [sHt, openEmptyHaltBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    have hHt_x5 : sHt.getReg .x5 = 1 := by
      simp only [sHt, openEmptyHaltBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_1, BitVec.zero_add]; rfl
    have hHt_x10 : sHt.getReg .x10 = 0 := by
      simp only [sHt, openEmptyHaltBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]
    have hreach : OpenReachLe (openPrologueBlock.length + (1 + (openEmptyHaltBlock.length + 1))) s0 (fun exec =>
        exec.exit = .success ∧ exec.oracleCalls = 0 ∧
        (exec.state.getReg .x11).toNat = (specEncodeProof (sorted.map trapSalt) lowSibs capSibs).length ∧
        (specEncodeProof (sorted.map trapSalt) lowSibs capSibs).length ≤ submission.sizes.proof ∧
        (∀ j (hj : j < (specEncodeProof (sorted.map trapSalt) lowSibs capSibs).length),
          exec.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = (specEncodeProof (sorted.map trapSalt) lowSibs capSibs)[j]) ∧
        (positions.card = BATCH → exec.cycles ≤ 553993)) := by
      apply openReachLe_linear openPrologueBlock obm_prologue (by decide) (by decide) s0 hpc0
        (fun i hi => by simp only [openPrologueBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply openReachLe_single (.BNE .x27 .x0 0x0014#13) (by decide) odm_5_bne (by simp) sPro hPro_pc rfl
      apply openReachLe_linear openEmptyHaltBlock obm_empty_halt (by decide) (by decide) sBne hBne_pc
        (fun i hi => by simp only [openEmptyHaltBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply openReachLe_halt (by decide) odm_9_ecall sHt hHt_pc hHt_x5 hHt_x10
      have hcy1 : blockCycles openPrologueBlock = 5 := rfl
      have hcy2 : blockCycles openEmptyHaltBlock = 3 := rfl
      simp only [hproof_nil, List.length_nil, hcy1, hcy2, instructionCycles, Execution.charge, Nat.zero_add]
      exact ⟨trivial, trivial, by rw [hHt_x11]; decide, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ => by decide⟩
    exact hreach (submission.steps .opening) (by rw [hsteps_val]; decide)
  · have hk_pos : 1 ≤ sorted.length := by omega
    have hBne_pc : sBne.pc = BitVec.ofNat 64 (0x1000 + 4 * 10) := by
      have hneq : (BitVec.ofNat 64 positions.card != 0#64) = true := by
        simp only [bne_iff_ne]; exact o_bv64_ne (by omega) (by decide) hk0
      simp only [sBne, execInstrBr, hPro_regs.2.2.2.2, getReg_x0, hPro_pc, hneq, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0014#13 = BitVec.ofNat 64 20 by decide, o_ofNat_add]
    let s1I := openPhase1InitBlock.foldl execInstrBr sBne
    have h1I_pc : s1I.pc = BitVec.ofNat 64 (0x1000 + 4 * 25) := by
      rw [pc_foldl_linear openPhase1InitBlock sBne (by decide), hBne_pc, ← BitVec.ofNat_add]; rfl
    have h1I_mem : ∀ a, s1I.getMem a = s0.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] openPhase1InitBlock sBne a (by decide) (by simp)).trans (hBne_mem a)
    have h1I_reg : ∀ r, r ∉ [.x6, .x18, .x19, .x20, .x23] → s1I.getReg r = sPro.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved openPhase1InitBlock sBne r
        (reg_not_in_block openPhase1InitBlock [.x6, .x18, .x19, .x20, .x23] (by decide) r hr)).trans (hBne_reg r)
    have h1I_x18 : s1I.getReg .x18 = BitVec.ofNat 64 OPEN_SALT_BASE := by
      have hx9' : sBne.getReg .x9 = BitVec.ofNat 64 OPEN_TRAP_BASE := (hBne_reg .x9).trans hPro_regs.1
      simp only [s1I, openPhase1InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, hx9']
      decide
    have h1I_x19 : s1I.getReg .x19 = BitVec.ofNat 64 OPEN_SCRATCH_IDX := by
      simp only [s1I, openPhase1InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]
      decide
    have h1I_x23 : s1I.getReg .x23 = BitVec.ofNat 64 OPEN_SCRATCH_5BIT := by
      simp only [s1I, openPhase1InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte]
      decide
    have h1I_x20 : s1I.getReg .x20 = BitVec.ofNat 64 0 := by
      simp only [s1I, openPhase1InitBlock, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte, o_se12_0, BitVec.zero_add]; rfl
    let p345Steps := 182 * lowSibs.length + 12 + d1Steps sorted.length lowSibs.length capSibs.length
    let totalSteps := openPrologueBlock.length + (1 + (openPhase1InitBlock.length +
      (99 * sorted.length + 17 + (openPhase2Cost active0 0 DEPTH + 9 + p345Steps))))
    have hreach : OpenReachLe totalSteps s0 (fun exec =>
        exec.exit = .success ∧ exec.oracleCalls = 0 ∧
        (exec.state.getReg .x11).toNat = (specEncodeProof (sorted.map trapSalt) lowSibs capSibs).length ∧
        (specEncodeProof (sorted.map trapSalt) lowSibs capSibs).length ≤ submission.sizes.proof ∧
        (∀ j (hj : j < (specEncodeProof (sorted.map trapSalt) lowSibs capSibs).length),
          exec.state.getByte (BitVec.ofNat 64 (OPEN_PROOF_BASE + j)) = (specEncodeProof (sorted.map trapSalt) lowSibs capSibs)[j]) ∧
        (positions.card = BATCH → exec.cycles ≤ 553993)) := by
      apply openReachLe_linear openPrologueBlock obm_prologue (by decide) (by decide) s0 hpc0
        (fun i hi => by simp only [openPrologueBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply openReachLe_single (.BNE .x27 .x0 0x0014#13) (by decide) odm_5_bne (by simp) sPro hPro_pc rfl
      apply openReachLe_linear openPhase1InitBlock obm_p1_init (by decide) (by decide) sBne hBne_pc
        (fun i hi => by simp only [openPhase1InitBlock, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      refine openReachLe_mono (open_phase1_loop trapNode trapSalt sorted hsort hk_pos 0 sorted.length hk_pos (Nat.zero_add _)
        s1I h1I_pc ((h1I_reg .x9 (by decide)).trans hPro_regs.1) h1I_x18 h1I_x19 h1I_x20 h1I_x23
        ((h1I_reg .x24 (by decide)).trans hPro_regs.2.1)
        (by simpa using (h1I_reg .x25 (by decide)).trans hPro_regs.2.2.1)
        ((h1I_reg .x26 (by decide)).trans hPro_regs.2.2.2.1)
        (by rw [h1I_reg .x27 (by decide), hPro_regs.2.2.2.2, hcard_eq])
        (fun i hi => (h1I_mem _).trans (hidx_in i hi))
        (fun _ hi => absurd hi (Nat.not_lt_zero _))
        (fun _ hi => absurd hi (Nat.not_lt_zero _))
        (fun _ hi => absurd hi (Nat.not_lt_zero _))
        (fun h' hh' v hv => (read_digest_congr s1I s0 _ (by unfold OPEN_TRAP_BASE; omega) (fun _ _ => h1I_mem _)).trans (htrap h' hh' v hv))
        (fun i => ⟨fun b hb => (o_getByte_of_getMem_eq s1I s0 _ (h1I_mem _)).trans ((hsalt i).1 b hb),
          by rw [o_getByte_of_getMem_eq s1I s0 _ (h1I_mem _)]; exact (hsalt i).2⟩)) le_rfl ?_
      intro e ⟨h1, h2, h3, h4, h5⟩
      have hcy1 : blockCycles openPrologueBlock = 5 := rfl
      have hcy2 : blockCycles openPhase1InitBlock = 15 := rfl
      simp only [hcy1, hcy2, instructionCycles, Execution.charge, Nat.zero_add]
      refine ⟨h1, h2, h4, hplen_le, h5, ?_⟩
      intro hbatch
      have hact_len : active0.length = BATCH := by simp [active0, hcard_eq, hbatch]
      have hp2 := openPhase2Cost_batch_bound hsort hact_lt hact_len
      obtain ⟨hml_batch, hmh_batch⟩ := batch_sibling_bounds hsort hact_lt hact_len
      rw [← hml_eq] at hml_batch
      rw [← hmh_eq] at hmh_batch
      have hB : BATCH = 128 := rfl
      change e.cycles + 51 * sorted.length ≤ 99 * sorted.length + 17 + (openPhase2Cost active0 0 DEPTH + 9 +
        (182 * lowSibs.length + 15 + d1Cycles sorted.length lowSibs.length capSibs.length)) + 51 at h3
      have hpack : 182 * lowSibs.length + 15 +
          d1Cycles sorted.length lowSibs.length capSibs.length ≤ 462485 := by
        rw [hcard_eq, hbatch, hB]
        exact scored_pack_cycles _ _ (by omega)
      omega
    have hsteps_le : totalSteps ≤ submission.steps .opening := by
      have hp2 := openPhase2Cost_universal_bound hsort hact_lt
      have hml_lt : lowSibs.length < LENGTH := by rw [hml_eq]; exact hbounds.1
      have hmh_lt : capSibs.length < 128 := by rw [hmh_eq]; exact hbounds.2.1
      have hl1 : openPrologueBlock.length = 5 := rfl
      have hl2 : openPhase1InitBlock.length = 15 := rfl
      dsimp only [totalSteps, p345Steps, d1Steps]
      rw [hsteps_val, hl1, hl2]
      omega
    exact hreach (submission.steps .opening) hsteps_le

/-- Complete unified execution theorem for `submission.run .opening` on EVERY `(trapdoor, positions)`
(honest or adversarial). -/
theorem opening_exec_spec (trapdoor : BitVec (8 * submission.sizes.trapdoor))
    (positions : Positions) :
    let s0 := submission.initialState .opening (trapdoor, positions)
    let trapNode := fun h u => readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot h u) 32
    let trapSalt := fun i : Index => (readBuffer s0 (OPEN_SALT_BASE + 16 * i.val) 15).truncate 117
    let sorted := positions.sort (· ≤ ·)
    let active0 := sorted.map Fin.val
    let lowSibs := (collectSiblings trapNode active0).1
    let capSibs := (collectSiblings trapNode active0).2
    let proof := specEncodeProof (sorted.map trapSalt) lowSibs capSibs
    ∃ exec,
      submission.run .opening (trapdoor, positions) = pure exec ∧
      exec.exit = .success ∧
      exec.oracleCalls = 0 ∧
      submission.openingSucceeded exec = true ∧
      submission.readProof exec = proof ∧
      (exec.state.getReg .x11).toNat = expectedProofLen positions.card (mLow active0) (mHigh active0) ∧
      (positions.card = BATCH → exec.cycles ≤ 553993) := by
  let s0 := submission.initialState .opening (trapdoor, positions)
  let trapNode := fun h u => readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot h u) 32
  let trapSalt := fun i : Index => (readBuffer s0 (OPEN_SALT_BASE + 16 * i.val) 15).truncate 117
  have hpc0 : s0.pc = BitVec.ofNat 64 (0x1000 + 4 * 0) := by
    simp only [s0, Submission.initialState, Riscv.initialMachine, MachineState.pc_setReg]; rfl
  have hx12 : s0.getReg .x12 = BitVec.ofNat 64 OPEN_TRAP_BASE := by
    simp only [s0, Submission.initialState, getReg_setReg_if, reduceCtorEq, ↓reduceIte]; rfl
  have hx13 : s0.getReg .x13 = BitVec.ofNat 64 OPEN_IDX_BASE := by
    simp only [s0, Submission.initialState, getReg_setReg_if, reduceCtorEq, ↓reduceIte]; rfl
  have hx15 : s0.getReg .x15 = BitVec.ofNat 64 OPEN_PROOF_BASE := by
    simp only [s0, Submission.initialState, getReg_setReg_if, reduceCtorEq, ↓reduceIte]; rfl
  have hx16 : s0.getReg .x16 = BitVec.ofNat 64 positions.card := by
    simp only [s0, Submission.initialState, getReg_setReg_if, reduceCtorEq, ↓reduceIte]; rfl
  have hcard_eq : (positions.sort (· ≤ ·)).length = positions.card := Finset.length_sort (· ≤ ·)
  obtain ⟨exec, hrun, hexit, hcalls, hx11, hplen_le, hbytes, hbatch⟩ :=
    opening_run_from_state trapNode trapSalt positions s0 hpc0 hx12 hx13 hx15 hx16
      (fun i hi => opening_input_index_word trapdoor positions i (by rw [← hcard_eq]; exact hi))
      (fun _ _ _ _ => rfl)
      (fun i => ⟨fun b hb => o_readBuffer_salt117_byte s0 (OPEN_SALT_BASE + 16 * i.val) b hb,
        o_readBuffer_salt117_hi5 s0 (OPEN_SALT_BASE + 16 * i.val)⟩)
  have hsuc : submission.openingSucceeded exec = true := by
    simp only [Submission.openingSucceeded, hexit, beq_self_eq_true, Bool.true_and, decide_eq_true_eq, hx11]
    exact hplen_le
  have hread : submission.readProof exec =
      specEncodeProof ((positions.sort (· ≤ ·)).map trapSalt)
        (collectSiblings trapNode ((positions.sort (· ≤ ·)).map Fin.val)).1
        (collectSiblings trapNode ((positions.sort (· ≤ ·)).map Fin.val)).2 := by
    simp only [Submission.readProof, hsuc, ↓reduceIte, hx11]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      exact hbytes j hj2
  have hexp : (exec.state.getReg .x11).toNat =
      expectedProofLen positions.card (mLow ((positions.sort (· ≤ ·)).map Fin.val))
        (mHigh ((positions.sort (· ≤ ·)).map Fin.val)) := by
    rw [hx11, specEncodeProof_length, List.length_map, hcard_eq,
        collectSiblings_low_length, collectSiblings_cap_length]
  have hrun_eq : submission.run .opening (trapdoor, positions) =
      execute (submission.image .opening) (submission.steps .opening) s0 true := by
    simp only [Submission.run, show (Program.opening != Program.check) = true from rfl, ↓reduceIte, s0]
  exact ⟨exec, hrun_eq.trans hrun, hexit, hcalls, hsuc, hread, hexp, hbatch⟩

/-- Honest opening corollary: given any state satisfying `HonestCommitted` (from `commit_run_exists`),
feeding its serialized trapdoor into `submission.run .opening` produces `specOpen` byte-for-byte! -/
theorem opening_honest_eq (compress : Compression) (message : Message) (salts : Index → Salt)
    (committedState : MachineState) (positions : Positions)
    (hhon : HonestCommitted compress message salts committedState) :
    let trapdoor := readBuffer committedState COMMIT_TRAP_BASE submission.sizes.trapdoor
    ∃ exec,
      submission.run .opening (trapdoor, positions) = pure exec ∧
      exec.exit = .success ∧
      exec.oracleCalls = 0 ∧
      submission.openingSucceeded exec = true ∧
      submission.readProof exec = specOpen compress message salts positions ∧
      (positions.card = BATCH → exec.cycles ≤ 553993) := by
  let trapdoor := readBuffer committedState COMMIT_TRAP_BASE submission.sizes.trapdoor
  obtain ⟨exec, hrun, hexit, hcalls, hsuc, hread, _, hbatch⟩ := opening_exec_spec trapdoor positions
  let s0 := submission.initialState .opening (trapdoor, positions)
  have hL := o_len_eq; have hD := o_depth_eq
  have hts : submission.sizes.trapdoor = 1342177280 := rfl
  have htl : submission.layout.trapdoor = OPEN_TRAP_BASE := rfl
  have htrap_byte : ∀ off < 1342177280,
      s0.getByte (BitVec.ofNat 64 (OPEN_TRAP_BASE + off)) =
        committedState.getByte (BitVec.ofNat 64 (COMMIT_TRAP_BASE + off)) := by
    intro off hoff
    have hlt : OPEN_TRAP_BASE + off < 2 ^ 64 := by unfold OPEN_TRAP_BASE; omega
    rw [initial_input_byte submission .opening (trapdoor, positions) _ hlt]
    have hin : submission.layout.trapdoor ≤ OPEN_TRAP_BASE + off ∧
        OPEN_TRAP_BASE + off < submission.layout.trapdoor + (8 * submission.sizes.trapdoor + 7) / 8 := by
      rw [htl, hts]; omega
    simp only [inputByte, Submission.inputBuffers, List.find?_cons, fixedBuffer, hin, and_self, decide_true]
    have hsub : OPEN_TRAP_BASE + off - submission.layout.trapdoor = off := by rw [htl]; omega
    rw [hsub]
    exact read_buffer_byte committedState COMMIT_TRAP_BASE submission.sizes.trapdoor off (by rw [hts]; exact hoff)
  have hnode_eq : ∀ h < DEPTH, ∀ u < 2 ^ (DEPTH - h),
      readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot h u) 32 =
        treeNode compress (honestLeafFn compress message salts) h u := by
    intro h hh u hu
    have hsl : heapSlot h u < 2 * LENGTH := by
      unfold heapSlot; have : 2 ^ (DEPTH - h) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega); omega
    have hrb : readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot h u) 32 =
        readBuffer committedState (COMMIT_TRAP_BASE + 32 * heapSlot h u) 32 := by
      unfold readBuffer
      apply congrArg (BitVec.ofNat (8 * 32))
      apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_range.mp hj
      apply congrArg (fun b : Byte => b.toNat * 2 ^ (8 * j))
      rw [Nat.add_assoc, Nat.add_assoc, htrap_byte (32 * heapSlot h u + j) (by omega)]
    rw [hrb]
    exact hhon.2.1 h hh u hu
  have hsalt_eq : ∀ i : Index, (readBuffer s0 (OPEN_SALT_BASE + 16 * i.val) 15).truncate 117 = salts i := by
    intro i
    have hi := i.isLt
    have hbyte_s0 : ∀ j < 15, s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j)) =
        committedState.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + j)) := by
      intro j hj
      have h1 : OPEN_SALT_BASE + 16 * i.val + j = OPEN_TRAP_BASE + (64 * LENGTH + 16 * i.val + j) := by
        unfold OPEN_SALT_BASE; omega
      have h2 : COMMIT_TRAP_BASE + (64 * LENGTH + 16 * i.val + j) = COMMIT_SALT_BASE + 16 * i.val + j := by
        unfold COMMIT_SALT_BASE; omega
      rw [h1, htrap_byte (64 * LENGTH + 16 * i.val + j) (by omega), h2]
    apply BitVec.eq_of_toNat_eq
    have hsum_eq : (readBuffer s0 (OPEN_SALT_BASE + 16 * i.val) 15).toNat % 2 ^ 117 =
        (∑ j ∈ Finset.range 14, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j)) +
        ((s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + 14))).toNat % 32) * 2 ^ 112 := by
      unfold readBuffer
      rw [BitVec.toNat_ofNat]
      have hlt120 : (∑ j ∈ Finset.range 15, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j)) < 2 ^ (8 * 15) := by
        have hbd : ∀ n, (∑ j ∈ Finset.range n, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j)) < 2 ^ (8 * n) := by
          intro n; induction n with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, Nat.mul_succ, Nat.pow_add]
            have hb := (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + m))).isLt
            have hmul : (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + m))).toNat * 2 ^ (8 * m) ≤ 255 * 2 ^ (8 * m) :=
              Nat.mul_le_mul_right _ (by omega)
            have h256 : 2 ^ 8 = 256 := rfl
            omega
        exact hbd 15
      rw [Nat.mod_eq_of_lt hlt120, Finset.sum_range_succ]
      have hlt112 : (∑ j ∈ Finset.range 14, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j)) < 2 ^ 112 := by
        have hbd : ∀ n, (∑ j ∈ Finset.range n, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j)) < 2 ^ (8 * n) := by
          intro n; induction n with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, Nat.mul_succ, Nat.pow_add]
            have hb := (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + m))).isLt
            have hmul : (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + m))).toNat * 2 ^ (8 * m) ≤ 255 * 2 ^ (8 * m) :=
              Nat.mul_le_mul_right _ (by omega)
            have h256 : 2 ^ 8 = 256 := rfl
            omega
        exact hbd 14
      set S14 := ∑ j ∈ Finset.range 14, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j)
      set b14 := (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + 14))).toNat
      have hsplit : b14 = 32 * (b14 / 32) + b14 % 32 := (Nat.div_add_mod b14 32).symm
      have hpow117 : 2 ^ 117 = 32 * 2 ^ 112 := rfl
      have h1 : S14 + b14 * 2 ^ (8 * 14) = (S14 + (b14 % 32) * 2 ^ 112) + (b14 / 32) * 2 ^ 117 := by
        have h112 : (8 * 14 : Nat) = 112 := rfl
        rw [h112, hpow117]
        calc S14 + b14 * 2 ^ 112
            = S14 + (32 * (b14 / 32) + b14 % 32) * 2 ^ 112 := by rw [← hsplit]
          _ = (S14 + (b14 % 32) * 2 ^ 112) + (b14 / 32) * (32 * 2 ^ 112) := by ring
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
      have hmod32 : b14 % 32 < 32 := Nat.mod_lt _ (by decide)
      omega
    simp only [BitVec.truncate, BitVec.toNat_setWidth, hsum_eq]
    have hlow_bytes : ∀ j < 14, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat =
        ((salts i).toNat / 2 ^ (8 * j)) % 256 := by
      intro j hj
      rw [hbyte_s0 j (by omega)]
      have hh := hhon.2.2 i j (by omega)
      simp only [maskSaltByte, hj, ↓reduceIte] at hh
      rw [hh]
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod,
        Nat.zero_shiftLeft, Nat.zero_or, Nat.shiftRight_eq_div_pow]
    have hhi5 : (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + 14))).toNat % 32 =
        (salts i).toNat / 2 ^ 112 := by
      rw [hbyte_s0 14 (by decide)]
      have hh := hhon.2.2 i 14 (by decide)
      simp only [maskSaltByte, show ¬ (14 < 14) by decide, ↓reduceIte] at hh
      have hto : (committedState.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + 14)) &&& 31#8).toNat =
          (committedState.getByte (BitVec.ofNat 64 (COMMIT_SALT_BASE + 16 * i.val + 14))).toNat % 32 := by
        change (_ &&& BitVec.ofNat 8 (2 ^ 5 - 1)).toNat = _
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod]
      rw [← hto, hh]
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_append, Nat.zero_mod,
        Nat.zero_shiftLeft, Nat.zero_or, Nat.shiftRight_eq_div_pow]
      have hs_lt := (salts i).isLt
      have hlt32 : (salts i).toNat / 2 ^ 112 < 32 := Nat.div_lt_of_lt_mul (by omega)
      exact Nat.mod_eq_of_lt (by omega)
    have hsum14 : (∑ j ∈ Finset.range 14, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j)) =
        (salts i).toNat % 2 ^ 112 := by
      have h1 : ∀ n ≤ 14, (∑ j ∈ Finset.range n, (s0.getByte (BitVec.ofNat 64 (OPEN_SALT_BASE + 16 * i.val + j))).toNat * 2 ^ (8 * j)) =
          (salts i).toNat % 2 ^ (8 * n) := by
        intro n hn; induction n with
        | zero => simp [Nat.mod_one]
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm (by omega), hlow_bytes m (by omega), Nat.mul_succ, Nat.pow_add, Nat.mod_mul]
          have : 2 ^ 8 = 256 := rfl; rw [this, Nat.mul_comm (2 ^ (8 * m))]
      exact h1 14 le_rfl
    rw [hsum14, hhi5, Nat.add_comm, Nat.mul_comm]
    exact Nat.div_add_mod (salts i).toNat (2 ^ 112)
  have hcoll_eq : collectSiblings (fun h u => readBuffer s0 (OPEN_TRAP_BASE + 32 * heapSlot h u) 32)
      ((positions.sort (· ≤ ·)).map Fin.val) =
      collectSiblings (treeNode compress (honestLeafFn compress message salts))
        ((positions.sort (· ≤ ·)).map Fin.val) := by
    have hsort := positions_sort_pairwise_lt positions
    have hact_lt : ∀ v ∈ (positions.sort (· ≤ ·)).map Fin.val, v < 2 ^ DEPTH := by
      intro v hv; simp only [List.mem_map] at hv; obtain ⟨i, _, rfl⟩ := hv
      have hpow : 2 ^ DEPTH = LENGTH := rfl; rw [hpow]; exact i.isLt
    have hsib_lt : ∀ h < DEPTH, ∀ u ∈ sibsAt ((positions.sort (· ≤ ·)).map Fin.val) h, u < 2 ^ (DEPTH - h) := by
      intro h hh u hu
      have hact := activeAt_lt hact_lt h (by omega)
      -- Every element in `(octopusStep l).2` is `w ^^^ 1` for some `w ∈ l`
      have hmem : ∀ (l : List Nat), ∀ z ∈ (octopusStep l).2, ∃ w ∈ l, z = w ^^^ 1 := by
        intro l
        induction l using octopusStep.induct with
        | case1 => intro z hz; simp [octopusStep] at hz
        | case2 a => intro z hz; simp [octopusStep] at hz; exact ⟨a, by simp, hz⟩
        | case3 a b t hab ih =>
          intro z hz; simp only [octopusStep, hab, and_self, ↓reduceIte] at hz
          obtain ⟨w, hw, rfl⟩ := ih z hz; exact ⟨w, by simp [hw], rfl⟩
        | case4 a b t hab ih =>
          intro z hz; simp only [octopusStep, hab, ↓reduceIte, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ⟨a, by simp, rfl⟩
          · obtain ⟨w, hw, rfl⟩ := ih z hz; exact ⟨w, by simp [hw], rfl⟩
      obtain ⟨w, hw, rfl⟩ := hmem _ u hu
      have hwlt := hact w hw
      have hpow2 : 2 ^ (DEPTH - h) % 2 = 0 := by
        have : DEPTH - h = (DEPTH - h - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      rw [o_xor_one]; split_ifs <;> omega
    dsimp only [collectSiblings]
    refine congrArg₂ Prod.mk ?_ ?_
    · apply List.flatMap_congr; intro h hh
      have hh' : h < CAP_START := List.mem_range.mp hh
      have hC := o_cap_eq
      exact List.map_congr_left fun u hu => hnode_eq h (by omega) u (hsib_lt h (by omega) u hu)
    · apply List.flatMap_congr; intro d hd
      have hd' : d < DEPTH - CAP_START := List.mem_range.mp hd
      have hC := o_cap_eq
      exact List.map_congr_left fun u hu => hnode_eq (CAP_START + d) (by omega) u (hsib_lt (CAP_START + d) (by omega) u hu)
  have hsalts_eq : (positions.sort (· ≤ ·)).map (fun i : Index => (readBuffer s0 (OPEN_SALT_BASE + 16 * i.val) 15).truncate 117) =
      (positions.sort (· ≤ ·)).map salts :=
    List.map_congr_left fun i _ => hsalt_eq i
  refine ⟨exec, hrun, hexit, hcalls, hsuc, ?_, hbatch⟩
  rw [hread, hsalts_eq, hcoll_eq]
  dsimp only [specOpen]

end CommitGolfCandidate
