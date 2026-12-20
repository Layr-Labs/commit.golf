import CommitGolfCandidate.CheckParse

/-! Complete verification of `check` Phases 4–6 (`202..358`) and top-level theorems:
- `check_exec_spec`: for EVERY `input : CheckInput` (including oversized proofs),
  `((fun r => r.exit == .success) <$> submission.run .check input) = specCheckQ ...`
  and every `r ∈ support (submission.run .check input)` has `r.exit ≠ .unfinished` and
  `r.oracleCalls ≤ CHECK_BUDGET input.positions.card`.
- `check_termination`: `Pr{let r ← oracle.run (submission.run .check input)}[r.1.exit ≠ .unfinished] = 1`.
- `check_scheme_eval`: deterministic checker output equals `specCheckEval` and query count
  `≤ CHECK_BUDGET positions.card`. -/

namespace CommitGolfCandidate
open CommitGolf CommitGolf.Riscv CommitGolf.ArtifactEncoding RiscvZkvm.Rv64 OracleComp

/-! ### Small Helpers for Salt Words, 4-Word Copy & `mask248` -/

private theorem ck_readBuffer_32_from_words (state : MachineState) (ptr : Nat) (d : Digest)
    (hal : ptr % 8 = 0)
    (hw : ∀ j < 4, state.getMem (BitVec.ofNat 64 (ptr + 8 * j)) = wordOf256 d j) :
    readBuffer state ptr 32 = d := by
  rw [readBuffer_32_eq_ofWords4 state ptr hal]
  have h0 := hw 0 (by decide)
  have h1 := hw 1 (by decide)
  have h2 := hw 2 (by decide)
  have h3 := hw 3 (by decide)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h0 h1
  rw [h0, h1, h2, h3]
  exact ofWords4_wordOf256 d

private theorem ck_and_1 (u : Nat) (hu : u < 2 ^ 64) :
    BitVec.ofNat 64 u &&& 1#64 = BitVec.ofNat 64 (u % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu,
    Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (show u % 2 < 2 ^ 64 by omega)]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and]
  cases k with
  | zero =>
    rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [Nat.testBit_zero, h]
  | succ k' =>
    have hpow : 2 ≤ 2 ^ (k' + 1) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k' + 1 by omega)
      simpa using this
    rw [Nat.testBit_lt_two_pow (by omega : 1 < 2 ^ (k' + 1)),
        Nat.testBit_lt_two_pow (by omega : u % 2 < 2 ^ (k' + 1)), Bool.and_false]

private theorem ck_salt_split_words (bs : List Byte) (hlen : bs.length = 15) :
    let salt : Salt := BitVec.ofNat 120 (bytesToNatLE bs)
    BitVec.ofNat 64 (bytesToNatLE (bs.take 8)) = salt.extractLsb' 0 64 ∧
    BitVec.ofNat 64 (bytesToNatLE (bs.drop 8)) = (0#8) ++ salt.extractLsb' 64 56 := by
  intro salt
  have hval_lt : bytesToNatLE bs < 2 ^ 120 := by
    have h1 := ck_bytesToNatLE_lt bs; rw [hlen] at h1; exact h1
  have hsplit : bytesToNatLE bs = bytesToNatLE (bs.take 8) + bytesToNatLE (bs.drop 8) * 2 ^ 64 := by
    have happ : ∀ (xs ys : List Byte), bytesToNatLE (xs ++ ys) = bytesToNatLE xs + bytesToNatLE ys * 2 ^ (8 * xs.length) := by
      intro xs ys
      induction xs with
      | nil => simp [bytesToNatLE]
      | cons x rest ihx =>
        rw [List.cons_append, bytesToNatLE, bytesToNatLE, ihx, List.length_cons, Nat.mul_succ, Nat.pow_add]
        have h256 : 2 ^ 8 = 256 := rfl
        rw [h256]; ring
    have h1 := happ (bs.take 8) (bs.drop 8)
    rw [List.take_append_drop, show (bs.take 8).length = 8 by simp [hlen]] at h1
    exact h1
  have hlo_lt : bytesToNatLE (bs.take 8) < 2 ^ 64 := by
    have h1 := ck_bytesToNatLE_lt (bs.take 8)
    rw [show (bs.take 8).length = 8 by simp [hlen]] at h1; exact h1
  have hhi_lt : bytesToNatLE (bs.drop 8) < 2 ^ 56 := by
    have h1 := ck_bytesToNatLE_lt (bs.drop 8)
    rw [show (bs.drop 8).length = 7 by simp [hlen]] at h1; exact h1
  constructor
  · apply BitVec.eq_of_toNat_eq
    have hmod : (bytesToNatLE (bs.take 8) + bytesToNatLE (bs.drop 8) * 2 ^ 64) % 2 ^ 64 = bytesToNatLE (bs.take 8) := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
    simp only [salt, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
      Nat.mod_eq_of_lt hval_lt, Nat.mod_eq_of_lt hlo_lt]
    rw [hsplit, hmod]
  · apply BitVec.eq_of_toNat_eq
    have hdiv : (bytesToNatLE (bs.take 8) + bytesToNatLE (bs.drop 8) * 2 ^ 64) / 2 ^ 64 = bytesToNatLE (bs.drop 8) := by
      rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 64), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
    simp only [salt, BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.extractLsb',
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hval_lt,
      Nat.mod_eq_of_lt (lt_trans hhi_lt (by decide : 2 ^ 56 < 2 ^ 64))]
    rw [hsplit, hdiv, Nat.mod_eq_of_lt hhi_lt]
    simp

private theorem ck_copy4_io_to_mem (s : MachineState) (dst : Nat) (d : Digest)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 dst)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hio : ∀ k < 4, s.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) = wordOf256 d k)
    (hdisj : ∀ k1 < 4, ∀ k2 < 4, BitVec.ofNat 64 (SCRATCH_IO + 8 * k1) ≠ BitVec.ofNat 64 (dst + 8 * k2)) :
    let blk : List Instr := [.LD .x6 .x21 0x000#12, .SD .x7 .x6 0x000#12,
      .LD .x6 .x21 0x008#12, .SD .x7 .x6 0x008#12,
      .LD .x6 .x21 0x010#12, .SD .x7 .x6 0x010#12,
      .LD .x6 .x21 0x018#12, .SD .x7 .x6 0x018#12]
    ∀ a, (blk.foldl execInstrBr s).getMem a =
      ((((s.setMem (BitVec.ofNat 64 (dst + 0)) (wordOf256 d 0)).setMem
        (BitVec.ofNat 64 (dst + 8)) (wordOf256 d 1)).setMem
        (BitVec.ofNat 64 (dst + 16)) (wordOf256 d 2)).setMem
        (BitVec.ofNat 64 (dst + 24)) (wordOf256 d 3)).getMem a := by
  intro blk a
  have hstep : ∀ (st : MachineState) (off : BitVec 12) (offN : Nat) (v : Word),
      signExtend12 off = BitVec.ofNat 64 offN →
      st.getReg .x7 = BitVec.ofNat 64 dst →
      st.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO →
      st.getMem (BitVec.ofNat 64 (SCRATCH_IO + offN)) = v →
      let st' := execInstrBr (execInstrBr st (.LD .x6 .x21 off)) (.SD .x7 .x6 off)
      st'.getReg .x7 = BitVec.ofNat 64 dst ∧
      st'.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
      (∀ x, st'.getMem x = (st.setMem (BitVec.ofNat 64 (dst + offN)) v).getMem x) := by
    intro st off offN v hoff h7 h21 hv
    refine ⟨?_, ?_, fun x => ?_⟩
    · simp only [execInstrBr, MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h7]
    · simp only [execInstrBr, MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h21]
    · simp only [execInstrBr, setPC_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h7, h21, hoff, ck_ofNat_add, hv]
      exact ck_setMem_getMem_congr (fun y => by simp only [setPC_getMem, setReg_getMem]) _ _ x
  have h0 := hstep s 0x000#12 0 (wordOf256 d 0) (by decide) hx7 hx21 (by simpa using hio 0 (by decide))
  set s1 := execInstrBr (execInstrBr s (.LD .x6 .x21 0x000#12)) (.SD .x7 .x6 0x000#12)
  have h1 := hstep s1 0x008#12 8 (wordOf256 d 1) (by decide) h0.1 h0.2.1 (by
    rw [h0.2.2, MachineState.getMem_setMem_ne (by simpa using hdisj 1 (by decide) 0 (by decide))]; exact hio 1 (by decide))
  set s2 := execInstrBr (execInstrBr s1 (.LD .x6 .x21 0x008#12)) (.SD .x7 .x6 0x008#12)
  have h2 := hstep s2 0x010#12 16 (wordOf256 d 2) (by decide) h1.1 h1.2.1 (by
    rw [h1.2.2, MachineState.getMem_setMem_ne (by simpa using hdisj 2 (by decide) 1 (by decide)),
        h0.2.2, MachineState.getMem_setMem_ne (by simpa using hdisj 2 (by decide) 0 (by decide))]; exact hio 2 (by decide))
  set s3 := execInstrBr (execInstrBr s2 (.LD .x6 .x21 0x010#12)) (.SD .x7 .x6 0x010#12)
  have h3 := hstep s3 0x018#12 24 (wordOf256 d 3) (by decide) h2.1 h2.2.1 (by
    rw [h2.2.2, MachineState.getMem_setMem_ne (by simpa using hdisj 3 (by decide) 2 (by decide)),
        h1.2.2, MachineState.getMem_setMem_ne (by simpa using hdisj 3 (by decide) 1 (by decide)),
        h0.2.2, MachineState.getMem_setMem_ne (by simpa using hdisj 3 (by decide) 0 (by decide))]; exact hio 3 (by decide))
  change (execInstrBr (execInstrBr s3 (.LD .x6 .x21 0x018#12)) (.SD .x7 .x6 0x018#12)).getMem a = _
  rw [h3.2.2]
  apply ck_setMem_getMem_congr; intro x1; rw [h2.2.2]
  apply ck_setMem_getMem_congr; intro x2; rw [h1.2.2]
  apply ck_setMem_getMem_congr; intro x3; rw [h0.2.2]

private theorem ck_clean248_of_lt (d : Digest) (hlt : d.toNat < 2 ^ 248) :
    d.extractLsb' 248 8 = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt hlt, Nat.zero_mod]

/-! ### Phase 4: Reusable Salt Byte-Reader Loop (`224..230` for 8B into `x15`, `234..240` for 7B into `x16`) -/

private theorem ck_read_salt_loop {base n b c : Nat} {dstReg : Reg} {blk : List Instr}
    (hmode : (dstReg = .x15 ∧ blk = checkBlk_224_229 ∧ base = 224 ∧ n = 8) ∨
             (dstReg = .x16 ∧ blk = checkBlk_234_239 ∧ base = 234 ∧ n = 7))
    (hbm : BlockMatches CommitGolf.Artifact.checkCode base blk)
    (hbltu : decodeInstruction (packedGetDiv 32 CommitGolf.Artifact.checkCode ⟨base + 6, by rcases hmode with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> decide⟩) =
      some (.base (.BLTU .x10 .x11 0x1fe8#13)))
    (srcBase : Nat) (srcBytes : List Byte) (hlen : srcBytes.length = n)
    (hsrc_mem : srcBase + n ≤ MEMORY_BYTES)
    (i rem acc : Nat) (hrem_pos : 1 ≤ rem) (hsum : i + rem = n)
    (hacc : acc = bytesToNatLE (srcBytes.take i))
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * base))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 (srcBase + i))
    (hx10 : state.getReg .x10 = BitVec.ofNat 64 i)
    (hx11 : state.getReg .x11 = BitVec.ofNat 64 n)
    (hxdst : state.getReg dstReg = BitVec.ofNat 64 acc)
    (hsrc : ∀ j (hj : j < n), state.getByte (BitVec.ofNat 64 (srcBase + j)) = srcBytes[j]'(hlen.symm ▸ hj))
    {comp : OracleComp World Bool}
    (hcont : ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 7)) →
      s'.getReg .x9 = BitVec.ofNat 64 (srcBase + n) →
      s'.getReg dstReg = BitVec.ofNat 64 (bytesToNatLE srcBytes) →
      (∀ r, r ∉ [.x6, .x7, .x9, .x10, dstReg] → s'.getReg r = state.getReg r) →
      (∀ a, s'.getMem a = state.getMem a) →
      CheckReach b s' comp c) :
    CheckReach (7 * rem + b) state comp c := by
  have hM := ck_mem_eq
  have hn_le8 : n ≤ 8 := by rcases hmode with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> decide
  have hlin : blk.all isLinearInstr = true := by rcases hmode with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have hlen6 : blk.length = 6 := by rcases hmode with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
  have hbd_pc : 0x1000 + 4 * (base + blk.length) < 2 ^ 64 := by rw [hlen6]; rcases hmode with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> decide
  have hbltu_lt : base + 6 < 588 := by rcases hmode with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> decide
  induction rem generalizing i acc state with
  | zero => omega
  | succ rem' ih =>
    have hi_lt : i < n := by omega
    let bi := srcBytes[i]'(hlen.symm ▸ hi_lt)
    have hacc_lt : acc < 2 ^ (8 * i) := by
      rw [hacc]; have h1 := ck_bytesToNatLE_lt (srcBytes.take i)
      rw [show (srcBytes.take i).length = i by simp [hlen]; omega] at h1; exact h1
    have hacc_lt64 : acc < 2 ^ 64 := lt_of_lt_of_le hacc_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have hbi_sh_lt64 : bi.toNat * 2 ^ (8 * i) < 2 ^ 64 := by
      have h1 : bi.toNat < 2 ^ 8 := bi.isLt
      have h2 : bi.toNat * 2 ^ (8 * i) < 2 ^ 8 * 2 ^ (8 * i) := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      rw [← Nat.pow_add] at h2
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    have hnext_acc : bytesToNatLE (srcBytes.take (i + 1)) = acc + bi.toNat * 2 ^ (8 * i) := by
      have htake : srcBytes.take (i + 1) = srcBytes.take i ++ [bi] := by
        rw [List.take_succ_eq_append_getElem (by omega : i < srcBytes.length)]
      have hbn_app : ∀ (xs : List Byte) (x : Byte), bytesToNatLE (xs ++ [x]) = bytesToNatLE xs + x.toNat * 2 ^ (8 * xs.length) := by
        intro xs x
        induction xs with
        | nil => simp [bytesToNatLE]
        | cons a rest iha =>
          rw [List.cons_append, bytesToNatLE, bytesToNatLE, iha, List.length_cons, Nat.mul_succ, Nat.pow_add]
          have h256 : 2 ^ 8 = 256 := rfl
          rw [h256]; ring
      rw [htake, hbn_app, show (srcBytes.take i).length = i by simp [hlen]; omega, hacc]
    let sBody := blk.foldl execInstrBr state
    let sEnd := execInstrBr sBody (.BLTU .x10 .x11 0x1fe8#13)
    have hval : ∀ (k : Nat) (hk : k < blk.length),
        memoryArgumentsValid ((blk.take k).foldl execInstrBr state) blk[k] = true := by
      intro k hk
      rcases hmode with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      all_goals
        simp only [checkBlk_224_229, checkBlk_234_239, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take_zero, List.foldl_nil, checkBlk_224_229, checkBlk_234_239, List.getElem_cons_zero,
            memoryArgumentsValid, memAccess, hx9, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
          exact ck_accessValid_1 _ (by omega)
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
    have hBody_pc : sBody.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 6)) := by
      rw [pc_foldl_linear blk state hlin, hpc, hlen6, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hEnd_mem : ∀ a, sEnd.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write sBody _ a rfl).trans
        (foldl_execInstrBr_getMem_outside_sd .x0 [] blk state a
          (by rcases hmode with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide) (by simp))
    have hBody_reg : ∀ r, r ∉ [.x6, .x7, .x9, .x10, dstReg] → sBody.getReg r = state.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved blk state r
        (reg_not_in_block blk [.x6, .x7, .x9, .x10, dstReg]
          (by rcases hmode with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide) r hr)
    have hEnd_reg : ∀ r, r ∉ [.x6, .x7, .x9, .x10, dstReg] → sEnd.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne sBody _ r (by simp [instrDestReg])).trans (hBody_reg r hr)
    have hBody_x9 : sBody.getReg .x9 = BitVec.ofNat 64 (srcBase + (i + 1)) := by
      rcases hmode with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      all_goals
        simp only [sBody, checkBlk_224_229, checkBlk_234_239, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hx9, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
    have hBody_x10 : sBody.getReg .x10 = BitVec.ofNat 64 (i + 1) := by
      rcases hmode with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      all_goals
        simp only [sBody, checkBlk_224_229, checkBlk_234_239, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hx10, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have hBody_x11 : sBody.getReg .x11 = BitVec.ofNat 64 n :=
      (hBody_reg .x11 (by rcases hmode with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> decide)).trans hx11
    have hBody_xdst : sBody.getReg dstReg = BitVec.ofNat 64 (acc + bi.toNat * 2 ^ (8 * i)) := by
      have hgb : state.getByte (BitVec.ofNat 64 (srcBase + i)) = bi := hsrc i hi_lt
      have hsh8i : (BitVec.ofNat 64 (i * 2 ^ 3)).toNat % 64 = 8 * i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i * 2 ^ 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i * 2 ^ 3 < 64)]; omega
      have hor_eq : (acc ||| bi.toNat * 2 ^ (8 * i)) = acc + bi.toNat * 2 ^ (8 * i) := by
        rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hacc_lt, Nat.shiftLeft_eq, Nat.add_comm]
      rcases hmode with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      all_goals
        simp only [sBody, checkBlk_224_229, checkBlk_234_239, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          hx9, hx10, hxdst, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero,
          hgb, ck_zeroExtend64_ofNat, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl,
          hsh8i, ck_ofNat_or acc (bi.toNat * 2 ^ (8 * i)) hacc_lt64 hbi_sh_lt64, hor_eq]
    rw [show 7 * (rem' + 1) + b = blk.length + (1 + (7 * rem' + b)) by rw [hlen6]; omega]
    apply checkReach_linear blk hbm hlin hbd_pc state hpc hval
    apply checkReach_single (.BLTU .x10 .x11 0x1fe8#13) hbltu_lt hbltu (by simp) sBody hBody_pc rfl
    cases rem' with
    | zero =>
      have hi_end : i + 1 = n := by omega
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * (base + 7)) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 n) = false :=
          ck_ult_of_ge (by omega) (by omega) (by omega)
        simp only [sEnd, execInstrBr, hBody_x10, hBody_x11, hBody_pc, hult, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
        exact congrArg (BitVec.ofNat 64) (by omega)
      simp only [Nat.mul_zero, Nat.zero_add]
      exact hcont sEnd hEnd_pc
        (by rw [getReg_execInstrBr_of_ne sBody _ .x9 (by simp [instrDestReg]), hBody_x9, hi_end])
        (by rw [getReg_execInstrBr_of_ne sBody _ dstReg (by simp [instrDestReg]), hBody_xdst, ← hnext_acc, hi_end, ← hlen, List.take_length])
        hEnd_reg hEnd_mem
    | succ rem'' =>
      have hEnd_pc : sEnd.pc = BitVec.ofNat 64 (0x1000 + 4 * base) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 n) = true :=
          ck_ult_of_lt (by omega) (by omega) (by omega)
        simp only [sEnd, execInstrBr, hBody_x10, hBody_x11, hBody_pc, hult, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x1fe8#13 = BitVec.ofNat 64 (2 ^ 64 - 24) by decide, ck_ofNat_add]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
        rw [show 0x1000 + 4 * (base + 6) + (2 ^ 64 - 24) = (0x1000 + 4 * base) + 2 ^ 64 by omega, Nat.add_mod_right]
      exact ih (i + 1) (acc + bi.toNat * 2 ^ (8 * i)) (by omega) (by omega) hnext_acc.symm sEnd hEnd_pc
        ((getReg_execInstrBr_of_ne sBody _ .x9 (by simp [instrDestReg])).trans hBody_x9)
        ((getReg_execInstrBr_of_ne sBody _ .x10 (by simp [instrDestReg])).trans hBody_x10)
        ((getReg_execInstrBr_of_ne sBody _ .x11 (by simp [instrDestReg])).trans hBody_x11)
        ((getReg_execInstrBr_of_ne sBody _ dstReg (by simp [instrDestReg])).trans hBody_xdst)
        (fun j hj => (ck_getByte_of_getMem_eq sEnd state _ (hEnd_mem _)).trans (hsrc j hj))
        (fun s' hpc' hx9' hxdst' hreg' hmem' =>
          hcont s' hpc' hx9' hxdst' (fun r hr => (hreg' r hr).trans (hEnd_reg r hr)) (fun a => (hmem' a).trans (hEnd_mem a)))

/-! ### Phase 4: Leaf-Hash Loop (`215..254`) -/

private theorem ck_phase4_leaf_loop {b c : Nat}
    (positions : Positions) (values : Values positions)
    (proof : Proof) (hplen : 15 * positions.card ≤ proof.length) (hplen_bd : proof.length ≤ 48 * LENGTH)
    (j rem : Nat) (hsum : j + rem = positions.card)
    (prev : List (Nat × Digest)) (hprev_len : prev.length = j)
    (hprev_fst : prev.map Prod.fst = ((positions.attach.sort (fun a b => a.1 ≤ b.1)).take j).map fun i => i.1.val)
    (hprev_clean : ∀ p ∈ prev, p.2.extractLsb' 248 8 = 0#8)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 215))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 (CHECK_VAL_BASE + 256 * j))
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 (CHECK_PROOF_BASE + 15 * j))
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 j)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 CHECK_IDX_BASE)
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 positions.card)
    (hidx_in : ∀ i (hi : i < (positions.attach.sort (fun a b => a.1 ≤ b.1)).length),
      state.getMem (BitVec.ofNat 64 (CHECK_IDX_BASE + 8 * i)) = BitVec.ofNat 64 (positions.attach.sort (fun a b => a.1 ≤ b.1))[i].1.val)
    (hval_in : ∀ i (hi : i < (positions.attach.sort (fun a b => a.1 ≤ b.1)).length), ∀ w < 32,
      state.getMem (BitVec.ofNat 64 (CHECK_VAL_BASE + 256 * i + 8 * w)) =
        wordOfEntry (values (positions.attach.sort (fun a b => a.1 ≤ b.1))[i]) w)
    (hproof_in : ∀ t (ht : t < proof.length), state.getByte (BitVec.ofNat 64 (CHECK_PROOF_BASE + t)) = proof[t])
    (hprev_idx : ∀ u (hu : u < j),
      state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * u)) = BitVec.ofNat 64 (prev[u]'(hprev_len.symm ▸ hu)).1)
    (hprev_val : ∀ u (hu : u < j),
      readBuffer state (SCRATCH_VAL + 32 * u) 32 = (prev[u]'(hprev_len.symm ▸ hu)).2)
    {cont : List (Nat × Digest) → OracleComp World Bool}
    (hcont : ∀ leaves,
      leaves.length = positions.card →
      leaves.map Prod.fst = (positions.attach.sort (fun a b => a.1 ≤ b.1)).map (fun i => i.1.val) →
      (∀ p ∈ leaves, p.2.extractLsb' 248 8 = 0#8) →
      ∀ s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 255) →
      (∀ r, r ∈ [.x19, .x21, .x22, .x23, .x26, .x27] → s'.getReg r = state.getReg r) →
      (∀ u (hu : u < leaves.length), s'.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * u)) = BitVec.ofNat 64 leaves[u].1) →
      (∀ u (hu : u < leaves.length), readBuffer s' (SCRATCH_VAL + 32 * u) 32 = leaves[u].2) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_IO ∨ SCRATCH_SIB_LOW ≤ a) →
        s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (cont leaves) c) :
    CheckReach (356 * rem + 1 + b) state
      ((((List.range positions.card).drop j).mapM fun u =>
          Option.casesOn ((positions.attach.sort (fun a b => a.1 ≤ b.1))[u]?) (pure (0, 0)) fun i => do
            let d ← leafDigestQ
              (((List.range positions.card).map fun k =>
                BitVec.ofNat 120 (bytesToNatLE (((proof.take (15 * positions.card)).drop (15 * k)).take 15))).getD u 0)
              i.1 (values i)
            pure (i.1.val, d)) >>= fun tail => cont (prev ++ tail))
      (12 * rem + c) := by
  have hM := ck_mem_eq; have hL := ck_len_eq
  let sorted := positions.attach.sort (fun a b => a.1 ≤ b.1)
  let saltRaw := proof.take (15 * positions.card)
  let salts : List Salt := (List.range positions.card).map fun u =>
    BitVec.ofNat 120 (bytesToNatLE ((saltRaw.drop (15 * u)).take 15))
  change CheckReach (356 * rem + 1 + b) state
    ((((List.range positions.card).drop j).mapM fun u =>
        Option.casesOn (sorted[u]?) (pure (0, 0)) fun i => do
          let d ← leafDigestQ (salts.getD u 0) i.1 (values i)
          pure (i.1.val, d)) >>= fun tail => cont (prev ++ tail))
    (12 * rem + c)
  have hlen_s : sorted.length = positions.card := by simp [sorted]
  have hcard_le : positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ positions
  induction rem generalizing j prev state with
  | zero =>
    have hj_eq : j = positions.card := by omega
    have hdrop_nil : (List.range positions.card).drop j = [] := List.drop_eq_nil_of_le (by simp; omega)
    let sBr := execInstrBr state (.BGEU .x20 .x27 0x00a0#13)
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 255) := by
      have hult : BitVec.ult (BitVec.ofNat 64 j) (BitVec.ofNat 64 positions.card) = false :=
        ck_ult_of_ge (by omega) (by omega) (by omega)
      simp only [sBr, execInstrBr, hx20, hx27, hpc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x00a0#13 = BitVec.ofNat 64 160 by decide, ck_ofNat_add]
    have hBr_reg : ∀ r, sBr.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    simp only [Nat.mul_zero, Nat.zero_add, hdrop_nil, List.mapM_nil, pure_bind, List.append_nil]
    apply checkReach_single (.BGEU .x20 .x27 0x00a0#13) (by decide) cdm_215 (by simp) state hpc rfl
    exact hcont prev (by omega)
      (by rw [hprev_fst, hj_eq, ← hlen_s, List.take_length])
      hprev_clean sBr hBr_pc (fun r _ => hBr_reg r)
      (fun u hu => (hBr_mem _).trans (hprev_idx u (by omega)))
      (fun u hu => (read_digest_congr sBr state _ (by unfold SCRATCH_VAL; omega) (fun _ _ => hBr_mem _)).trans (hprev_val u (by omega)))
      (fun a _ _ => hBr_mem _)
  | succ rem' ih =>
    have hj_lt : j < positions.card := by omega
    have hdrop_cons : (List.range positions.card).drop j = j :: (List.range positions.card).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    let idxItem := sorted[j]'(by omega)
    let saltBytes := (saltRaw.drop (15 * j)).take 15
    have hsb_len : saltBytes.length = 15 := by simp [saltBytes, saltRaw]; omega
    let curSalt : Salt := BitVec.ofNat 120 (bytesToNatLE saltBytes)
    have hsalt_getD : salts.getD j 0 = curSalt := by
      have hj_rng : j < (List.range positions.card).length := by rw [List.length_range]; exact hj_lt
      simp only [salts, curSalt, saltBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hj_rng, List.getElem_range, Option.map_some, Option.getD_some]
    let s216 := execInstrBr state (.BGEU .x20 .x27 0x00a0#13)
    let s224 := checkBlk_216_223.foldl execInstrBr s216
    have h216_pc : s216.pc = BitVec.ofNat 64 (0x1000 + 4 * 216) := by
      have hult : BitVec.ult (BitVec.ofNat 64 j) (BitVec.ofNat 64 positions.card) = true := ck_ult_of_lt (by omega) (by omega) hj_lt
      simp only [s216, execInstrBr, hx20, hx27, hpc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have h216_reg : ∀ r, s216.getReg r = state.getReg r := fun r => getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg])
    have h216_mem : ∀ a, s216.getMem a = state.getMem a := fun a => getMem_execInstrBr_of_no_write state _ a rfl
    have h216_val : ∀ (k : Nat) (hk : k < checkBlk_216_223.length),
        memoryArgumentsValid ((checkBlk_216_223.take k).foldl execInstrBr s216) checkBlk_216_223[k] = true := by
      intro k hk
      simp only [checkBlk_216_223, List.length_cons, List.length_nil] at hk
      interval_cases k
      · rfl
      · rfl
      · simp only [checkBlk_216_223, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h216_reg, hx20, hx24,
          show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
          show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_8 _ (by unfold CHECK_IDX_BASE; omega) (by unfold CHECK_IDX_BASE; omega)
      · rfl
      · simp only [checkBlk_216_223, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h216_reg, hx19, hx20,
          show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
          show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_8 _ (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega)
      · rfl
      · rfl
      · rfl
    have h224_pc : s224.pc = BitVec.ofNat 64 (0x1000 + 4 * 224) := by
      rw [pc_foldl_linear checkBlk_216_223 s216 (by decide), h216_pc, ← BitVec.ofNat_add]; rfl
    have h224_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x11, .x15, .x17] → s224.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved checkBlk_216_223 s216 r
        (reg_not_in_block checkBlk_216_223 [.x6, .x7, .x10, .x11, .x15, .x17] (by decide) r hr)).trans (h216_reg r)
    have h224_x17 : s224.getReg .x17 = BitVec.ofNat 64 idxItem.1.val := by
      simp only [s224, checkBlk_216_223, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h216_reg, hx20, hx24, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
        show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero, setPC_getMem, setReg_getMem, h216_mem]
      rw [show CHECK_IDX_BASE + j * 2 ^ 3 = CHECK_IDX_BASE + 8 * j by omega]
      exact hidx_in j (by simpa [sorted] using (by omega : j < sorted.length))
    have h224_x15 : s224.getReg .x15 = BitVec.ofNat 64 0 := by
      simp only [s224, checkBlk_216_223, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    have h224_x10 : s224.getReg .x10 = BitVec.ofNat 64 0 := by
      simp only [s224, checkBlk_216_223, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    have h224_x11 : s224.getReg .x11 = BitVec.ofNat 64 8 := by
      simp only [s224, checkBlk_216_223, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x008#12 = BitVec.ofNat 64 8 by decide, ck_bv64_zero64_add]
    have h224_mem : ∀ a, s224.getMem a = (state.setMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * j)) (BitVec.ofNat 64 idxItem.1.val)).getMem a := by
      intro a
      simp only [s224, checkBlk_216_223, List.foldl_cons, List.foldl_nil, execInstrBr,
        setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h216_reg, hx19, hx20, hx24, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
        show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero, h216_mem]
      rw [show CHECK_IDX_BASE + j * 2 ^ 3 = CHECK_IDX_BASE + 8 * j by omega,
          show SCRATCH_IDX + j * 2 ^ 3 = SCRATCH_IDX + 8 * j by omega,
          hidx_in j (by simpa [sorted] using (by omega : j < sorted.length))]
      exact ck_setMem_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, h216_mem]) _ _ a
    rw [hdrop_cons, List.mapM_cons, List.getElem?_eq_getElem (by omega : j < sorted.length), hsalt_getD]
    simp only [bind_assoc, pure_bind]
    have hstep_split : 356 * (rem' + 1) + 1 + b =
        1 + (checkBlk_216_223.length + (7 * 8 + (checkBlk_231_233.length + (7 * 7 + (1 + (225 + (checkBlk_242_253.length + (1 + (356 * rem' + 1 + b))))))))) := by
      change 356 * (rem' + 1) + 1 + b = 1 + (8 + (56 + (3 + (49 + (1 + (225 + (12 + (1 + (356 * rem' + 1 + b))))))))); omega
    have hcall_split : 12 * (rem' + 1) + c = 12 + (12 * rem' + c) := by omega
    rw [hstep_split, hcall_split]
    apply checkReach_single (.BGEU .x20 .x27 0x00a0#13) (by decide) cdm_215 (by simp) state hpc rfl
    apply checkReach_linear checkBlk_216_223 cbm_216_223 (by decide) (by decide) s216 h216_pc h216_val
    -- Read 8 low bytes of salt into x15
    apply ck_read_salt_loop (Or.inl ⟨rfl, rfl, rfl, rfl⟩) cbm_224_229 cdm_230
      (CHECK_PROOF_BASE + 15 * j) (saltBytes.take 8) (by simp [hsb_len])
      (by unfold CHECK_PROOF_BASE; omega) 0 8 0 (by decide) rfl (by simp [bytesToNatLE])
      s224 h224_pc (by simpa using (h224_reg .x9 (by decide)).trans hx9) h224_x10 h224_x11 h224_x15
      (fun o ho => by
        rw [ck_getByte_of_getMem_eq s224 state _ (by rw [h224_mem, MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold CHECK_PROOF_BASE; omega)
          (by unfold SCRATCH_IDX; omega) (by unfold CHECK_PROOF_BASE SCRATCH_IDX; omega))]),
          show CHECK_PROOF_BASE + 15 * j + o = CHECK_PROOF_BASE + (15 * j + o) by omega, hproof_in (15 * j + o) (by omega)]
        simp only [saltBytes, saltRaw, List.getElem_take, List.getElem_drop])
    intro s231 h231_pc h231_x9 h231_x15 h231_reg h231_mem
    -- Init x16 = 0, x10 = 0, x11 = 7
    let s234 := checkBlk_231_233.foldl execInstrBr s231
    have h234_pc : s234.pc = BitVec.ofNat 64 (0x1000 + 4 * 234) := by
      rw [pc_foldl_linear checkBlk_231_233 s231 (by decide), h231_pc, ← BitVec.ofNat_add]; rfl
    have h234_mem : ∀ a, s234.getMem a = s224.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_231_233 s231 a (by decide) (by simp)).trans (h231_mem a)
    have h234_reg : ∀ r, r ∉ [.x10, .x11, .x16] → s234.getReg r = s231.getReg r := fun r hr =>
      foldl_execInstrBr_getReg_preserved checkBlk_231_233 s231 r
        (reg_not_in_block checkBlk_231_233 [.x10, .x11, .x16] (by decide) r hr)
    have h234_init : s234.getReg .x16 = BitVec.ofNat 64 0 ∧ s234.getReg .x10 = BitVec.ofNat 64 0 ∧ s234.getReg .x11 = BitVec.ofNat 64 7 := by
      refine ⟨?_, ?_, ?_⟩
      all_goals
        simp only [s234, checkBlk_231_233, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
          show signExtend12 0x000#12 = 0 by decide, show signExtend12 0x007#12 = BitVec.ofNat 64 7 by decide,
          ck_bv64_zero64_add]
        try rfl
    apply checkReach_linear checkBlk_231_233 cbm_231_233 (by decide) (by decide) s231 h231_pc
      (fun i hi => by simp only [checkBlk_231_233, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    -- Read 7 high bytes of salt into x16
    apply ck_read_salt_loop (Or.inr ⟨rfl, rfl, rfl, rfl⟩) cbm_234_239 cdm_240
      (CHECK_PROOF_BASE + 15 * j + 8) (saltBytes.drop 8) (by simp [hsb_len])
      (by unfold CHECK_PROOF_BASE; omega) 0 7 0 (by decide) rfl (by simp [bytesToNatLE])
      s234 h234_pc (by simpa using (h234_reg .x9 (by decide)).trans h231_x9) h234_init.2.1 h234_init.2.2 h234_init.1
      (fun o ho => by
        rw [ck_getByte_of_getMem_eq s234 state _ ((h234_mem _).trans (by rw [h224_mem, MachineState.getMem_setMem_ne (ck_bv64_ne
          (by unfold CHECK_PROOF_BASE; omega) (by unfold SCRATCH_IDX; omega) (by unfold CHECK_PROOF_BASE SCRATCH_IDX; omega))])),
          show CHECK_PROOF_BASE + 15 * j + 8 + o = CHECK_PROOF_BASE + (15 * j + (8 + o)) by omega, hproof_in (15 * j + (8 + o)) (by omega)]
        simp only [saltBytes, saltRaw, List.getElem_drop, List.getElem_take])
    intro s241 h241_pc h241_x9 h241_x16 h241_reg h241_mem
    -- Call `sub_leaf_hash` via `241: JAL x1 0x0001d8#21`
    let s359 := execInstrBr s241 (.JAL .x1 0x0001d8#21)
    have h359_pc : s359.pc = BitVec.ofNat 64 (0x1000 + 4 * 359) := by
      simp only [s359, execInstrBr, setPC_pc, h241_pc]
      rw [show signExtend21 0x0001d8#21 = BitVec.ofNat 64 472 by decide, ck_ofNat_add]
    have h359_x1 : s359.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 242) := by
      simp only [s359, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h241_pc, pc_add_4]
    have h359_reg : ∀ r, r ≠ .x1 → s359.getReg r = s241.getReg r := fun r hr =>
      getReg_execInstrBr_of_ne s241 _ r (by simp [instrDestReg, hr.symm])
    have h359_mem : ∀ a, s359.getMem a = s224.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s241 _ a rfl).trans ((h241_mem a).trans (h234_mem a))
    have hsalt_words := ck_salt_split_words saltBytes hsb_len
    apply checkReach_single (.JAL .x1 0x0001d8#21) (by decide) cdm_241 (by simp) s241 h241_pc rfl
    apply checkReach_sub_leaf_hash s359 h359_pc (CHECK_VAL_BASE + 256 * j)
      (by unfold CHECK_VAL_BASE; omega) (by unfold CHECK_VAL_BASE; omega)
      (fun w hw k hk => ck_bv64_ne (by unfold CHECK_VAL_BASE; omega) (by unfold SCRATCH_IO; omega) (by unfold CHECK_VAL_BASE SCRATCH_IO; omega))
      (values idxItem)
      (fun w hw => (h359_mem _).trans (by rw [h224_mem, MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold CHECK_VAL_BASE; omega)
        (by unfold SCRATCH_IDX; omega) (by unfold CHECK_VAL_BASE SCRATCH_IDX; omega))]; exact hval_in j (by simpa [sorted] using (by omega : j < sorted.length)) w hw))
      curSalt idxItem.1
      ((h359_reg .x8 (by decide)).trans ((h241_reg .x8 (by decide)).trans ((h234_reg .x8 (by decide)).trans ((h231_reg .x8 (by decide)).trans ((h224_reg .x8 (by decide)).trans hx8)))))
      ((h359_reg .x15 (by decide)).trans ((h241_reg .x15 (by decide)).trans ((h234_reg .x15 (by decide)).trans (h231_x15.trans hsalt_words.1))))
      ((h359_reg .x16 (by decide)).trans (h241_x16.trans hsalt_words.2))
      ((h359_reg .x17 (by decide)).trans ((h241_reg .x17 (by decide)).trans ((h234_reg .x17 (by decide)).trans ((h231_reg .x17 (by decide)).trans h224_x17))))
      ((h359_reg .x21 (by decide)).trans ((h241_reg .x21 (by decide)).trans ((h234_reg .x21 (by decide)).trans ((h231_reg .x21 (by decide)).trans ((h224_reg .x21 (by decide)).trans hx21)))))
      ((h359_reg .x22 (by decide)).trans ((h241_reg .x22 (by decide)).trans ((h234_reg .x22 (by decide)).trans ((h231_reg .x22 (by decide)).trans ((h224_reg .x22 (by decide)).trans hx22)))))
    intro s242 d hpost hd_clean
    obtain ⟨h242_pc_raw, h242_io, h242_mem_out, h242_reg⟩ := hpost
    have h242_pc : s242.pc = BitVec.ofNat 64 (0x1000 + 4 * 242) := by
      rw [h242_pc_raw, h359_x1]; decide
    have h242_keep : ∀ r, r ∈ [.x8, .x19, .x20, .x21, .x22, .x23, .x24, .x26, .x27] → s242.getReg r = state.getReg r := fun r hr => by
      have hn1 : r ∉ [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] := by
        rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]]]]
      have hn2 : r ≠ .x1 := by intro h; subst h; exact hn1 (by decide)
      have hn3 : r ∉ [.x6, .x7, .x9, .x10, .x16] := by
        rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]]]]
      have hn4 : r ∉ [.x10, .x11, .x16] := by
        rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]]]]
      have hn5 : r ∉ [.x6, .x7, .x9, .x10, .x15] := by
        rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]]]]
      have hn6 : r ∉ [.x6, .x7, .x10, .x11, .x15, .x17] := by
        rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]]]]
      rw [h242_reg r hn1, h359_reg r hn2, h241_reg r hn3, h234_reg r hn4, h231_reg r hn5, h224_reg r hn6]
    have h242_x9 : s242.getReg .x9 = BitVec.ofNat 64 (CHECK_PROOF_BASE + 15 * (j + 1)) := by
      rw [h242_reg .x9 (by decide), h359_reg .x9 (by decide), h241_x9]
      exact congrArg (BitVec.ofNat 64) (by omega)
    -- Copy 4 words from `SCRATCH_IO` to `SCRATCH_VAL + 32 * j` (`242..253`) + `254: JAL x0 215`
    let s254 := checkBlk_242_253.foldl execInstrBr s242
    let sJ := execInstrBr s254 (.JAL .x0 0x1fff64#21)
    have h242_x20 : s242.getReg .x20 = BitVec.ofNat 64 j := (h242_keep .x20 (by decide)).trans hx20
    have h242_x21 : s242.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := (h242_keep .x21 (by decide)).trans hx21
    have h242_x23 : s242.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL := (h242_keep .x23 (by decide)).trans hx23
    have h242_x8 : s242.getReg .x8 = BitVec.ofNat 64 (CHECK_VAL_BASE + 256 * j) := (h242_keep .x8 (by decide)).trans hx8
    have h242_val : ∀ (k : Nat) (hk : k < checkBlk_242_253.length),
        memoryArgumentsValid ((checkBlk_242_253.take k).foldl execInstrBr s242) checkBlk_242_253[k] = true := by
      intro k hk
      simp only [checkBlk_242_253, List.length_cons, List.length_nil] at hk
      interval_cases k
      all_goals try rfl
      all_goals
        simp only [checkBlk_242_253, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h242_x20, h242_x21, h242_x23, show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add,
          show signExtend12 0x000#12 = 0 by decide,
          show signExtend12 0x008#12 = BitVec.ofNat 64 8 by decide,
          show signExtend12 0x010#12 = BitVec.ofNat 64 16 by decide,
          show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide, ck_bv64_add_zero]
        exact ck_accessValid_8 _ (by (try unfold SCRATCH_IO); (try unfold SCRATCH_VAL); omega) (by (try unfold SCRATCH_IO); (try unfold SCRATCH_VAL); omega)
    have h254_pc : s254.pc = BitVec.ofNat 64 (0x1000 + 4 * 254) := by
      rw [pc_foldl_linear checkBlk_242_253 s242 (by decide), h242_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 215) := by
      simp only [sJ, execInstrBr, setPC_pc, h254_pc]
      rw [show signExtend21 0x1fff64#21 = BitVec.ofNat 64 (2 ^ 64 - 156) by decide, ck_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hJ_reg : ∀ r, r ∉ [.x6, .x7, .x8, .x20] → sJ.getReg r = s242.getReg r := fun r hr =>
      (ck_getReg_jal_x0 s254 _ r).trans
        (foldl_execInstrBr_getReg_preserved checkBlk_242_253 s242 r
          (reg_not_in_block checkBlk_242_253 [.x6, .x7, .x8, .x20] (by decide) r hr))
    have hJ_x8 : sJ.getReg .x8 = BitVec.ofNat 64 (CHECK_VAL_BASE + 256 * (j + 1)) := by
      rw [ck_getReg_jal_x0]
      simp only [s254, checkBlk_242_253, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h242_x8, show signExtend12 0x100#12 = BitVec.ofNat 64 256 by decide, ck_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (j + 1) := by
      rw [ck_getReg_jal_x0]
      simp only [s254, checkBlk_242_253, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h242_x20, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have hJ_mem : ∀ a, sJ.getMem a =
        ((((s242.setMem (BitVec.ofNat 64 (SCRATCH_VAL + 32 * j + 0)) (wordOf256 d 0)).setMem
          (BitVec.ofNat 64 (SCRATCH_VAL + 32 * j + 8)) (wordOf256 d 1)).setMem
          (BitVec.ofNat 64 (SCRATCH_VAL + 32 * j + 16)) (wordOf256 d 2)).setMem
          (BitVec.ofNat 64 (SCRATCH_VAL + 32 * j + 24)) (wordOf256 d 3)).getMem a := by
      intro a
      rw [getMem_execInstrBr_of_no_write s254 _ a rfl]
      let sPre := execInstrBr (execInstrBr s242 (.SLLI .x6 .x20 0x05#6)) (.ADD .x7 .x23 .x6)
      let blkCp : List Instr := [.LD .x6 .x21 0x000#12, .SD .x7 .x6 0x000#12,
        .LD .x6 .x21 0x008#12, .SD .x7 .x6 0x008#12,
        .LD .x6 .x21 0x010#12, .SD .x7 .x6 0x010#12,
        .LD .x6 .x21 0x018#12, .SD .x7 .x6 0x018#12]
      have hpre_mem : ∀ x, sPre.getMem x = s242.getMem x := fun x => by
        simp only [sPre, execInstrBr, setPC_getMem, setReg_getMem]
      have hpre_x7 : sPre.getReg .x7 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * j) := by
        simp only [sPre, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h242_x20, h242_x23, show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hpre_x21 : sPre.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := by
        simp only [sPre, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h242_x21]
      have hs254_eq : s254 = execInstrBr (execInstrBr (blkCp.foldl execInstrBr sPre) (.ADDI .x8 .x8 0x100#12)) (.ADDI .x20 .x20 0x001#12) := rfl
      rw [hs254_eq, getMem_execInstrBr_of_no_write _ _ a rfl, getMem_execInstrBr_of_no_write _ _ a rfl]
      rw [ck_copy4_io_to_mem sPre (SCRATCH_VAL + 32 * j) d hpre_x7 hpre_x21
        (fun k hk => (hpre_mem _).trans (h242_io k hk))
        (fun k1 _ k2 _ => ck_bv64_ne (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_IO SCRATCH_VAL; omega))]
      apply ck_setMem_getMem_congr; intro x1
      apply ck_setMem_getMem_congr; intro x2
      apply ck_setMem_getMem_congr; intro x3
      exact ck_setMem_getMem_congr hpre_mem _ _ x3
    have hJ_mem_outside : ∀ a, a < 2 ^ 64 → (a < SCRATCH_IO ∨ SCRATCH_SIB_LOW ≤ a) →
        sJ.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a) := fun a ha hout => by
      rw [hJ_mem]
      repeat rw [MachineState.getMem_setMem_ne (ck_bv64_ne ha (by unfold SCRATCH_VAL; omega)
        (by unfold SCRATCH_IO SCRATCH_VAL SCRATCH_SIB_LOW at *; omega))]
      rw [h242_mem_out _ (fun k hk => ck_bv64_ne ha (by unfold SCRATCH_IO; omega)
        (by unfold SCRATCH_IO SCRATCH_SIB_LOW at *; omega)),
        h359_mem, h224_mem, MachineState.getMem_setMem_ne (ck_bv64_ne ha (by unfold SCRATCH_IDX; omega)
          (by unfold SCRATCH_IO SCRATCH_IDX SCRATCH_SIB_LOW at *; omega))]
    have hJ_cur_val : readBuffer sJ (SCRATCH_VAL + 32 * j) 32 = d := by
      apply ck_readBuffer_32_from_words sJ (SCRATCH_VAL + 32 * j) d (by unfold SCRATCH_VAL; omega)
      intro w hw
      rw [hJ_mem]
      interval_cases w
      · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega)),
            MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega)),
            MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega)),
            MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega)),
            MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega)),
            MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega)),
            MachineState.getMem_setMem_eq]
      · exact MachineState.getMem_setMem_eq
    have hJ_idx_all : ∀ u (hu : u < j + 1),
        sJ.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * u)) = BitVec.ofNat 64 ((prev ++ [(idxItem.1.val, d)])[u]'(by simp [hprev_len]; omega)).1 := by
      intro u hu
      rw [hJ_mem]
      repeat rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_VAL; omega)
        (by unfold SCRATCH_IDX SCRATCH_VAL; omega))]
      rw [h242_mem_out _ (fun k hk => ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IO; omega)
        (by unfold SCRATCH_IO SCRATCH_IDX; omega)), h359_mem, h224_mem]
      by_cases huj : u = j
      · subst huj
        rw [MachineState.getMem_setMem_eq, List.getElem_append_right (by omega : prev.length ≤ u)]
        simp [hprev_len]
      · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega) (by omega)),
            List.getElem_append_left (by omega : u < prev.length)]
        exact hprev_idx u (by omega)
    have hJ_val_all : ∀ u (hu : u < j + 1),
        readBuffer sJ (SCRATCH_VAL + 32 * u) 32 = ((prev ++ [(idxItem.1.val, d)])[u]'(by simp [hprev_len]; omega)).2 := by
      intro u hu
      by_cases huj : u = j
      · subst huj
        rw [hJ_cur_val, List.getElem_append_right (by omega : prev.length ≤ u)]
        simp [hprev_len]
      · rw [List.getElem_append_left (by omega : u < prev.length)]
        refine (read_digest_congr sJ state _ (by unfold SCRATCH_VAL; omega) (fun w hw => ?_)).trans (hprev_val u (by omega))
        rw [hJ_mem]
        repeat rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega))]
        rw [h242_mem_out _ (fun k hk => ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_IO; omega)
          (by unfold SCRATCH_IO SCRATCH_VAL; omega)), h359_mem, h224_mem,
          MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_IDX; omega)
            (by unfold SCRATCH_IDX SCRATCH_VAL; omega))]
    apply checkReach_linear checkBlk_242_253 cbm_242_253 (by decide) (by decide) s242 h242_pc h242_val
    apply checkReach_single (.JAL .x0 0x1fff64#21) (by decide) cdm_254 (by simp) s254 h254_pc rfl
    have hcomp_eq : (do
          let tail ← ((List.range positions.card).drop (j + 1)).mapM fun u =>
            Option.casesOn (sorted[u]?) (pure (0, 0)) fun i => do
              let d' ← leafDigestQ (salts.getD u 0) i.1 (values i); pure (i.1.val, d')
          cont (prev ++ (idxItem.1.val, d) :: tail)) =
        ((((List.range positions.card).drop (j + 1)).mapM fun u =>
            Option.casesOn (sorted[u]?) (pure (0, 0)) fun i => do
              let d' ← leafDigestQ (salts.getD u 0) i.1 (values i); pure (i.1.val, d')) >>=
          fun tail => cont ((prev ++ [(idxItem.1.val, d)]) ++ tail)) := by
      congr 1; funext tail; simp [List.append_assoc]
    rw [hcomp_eq]
    exact ih (j + 1) (by omega) (prev ++ [(idxItem.1.val, d)]) (by simp [hprev_len])
      (by
        rw [List.map_append, List.map_singleton, hprev_fst, List.take_succ_eq_append_getElem (by omega : j < sorted.length),
            List.map_append, List.map_singleton])
      (fun p hp => by simp only [List.mem_append, List.mem_singleton] at hp; rcases hp with hp | rfl; exact hprev_clean p hp; exact hd_clean)
      sJ hJ_pc hJ_x8 ((hJ_reg .x9 (by decide)).trans h242_x9)
      ((hJ_reg .x19 (by decide)).trans ((h242_keep .x19 (by decide)).trans hx19))
      hJ_x20
      ((hJ_reg .x21 (by decide)).trans h242_x21)
      ((hJ_reg .x22 (by decide)).trans ((h242_keep .x22 (by decide)).trans hx22))
      ((hJ_reg .x23 (by decide)).trans h242_x23)
      ((hJ_reg .x24 (by decide)).trans ((h242_keep .x24 (by decide)).trans hx24))
      ((hJ_reg .x27 (by decide)).trans ((h242_keep .x27 (by decide)).trans hx27))
      (fun i hi => by
        have hiL : i < LENGTH := by rw [Finset.length_sort, Finset.card_attach] at hi; omega
        exact (hJ_mem_outside _ (by unfold CHECK_IDX_BASE; omega) (Or.inl (by unfold CHECK_IDX_BASE SCRATCH_IO; omega))).trans (hidx_in i hi))
      (fun i hi w hw => by
        have hiL : i < LENGTH := by rw [Finset.length_sort, Finset.card_attach] at hi; omega
        exact (hJ_mem_outside _ (by unfold CHECK_VAL_BASE; omega) (Or.inl (by unfold CHECK_VAL_BASE SCRATCH_IO; omega))).trans (hval_in i hi w hw))
      (fun t ht => (ck_getByte_of_getMem_eq sJ state _ (hJ_mem_outside _ (by unfold CHECK_PROOF_BASE; omega)
        (Or.inl (by unfold CHECK_PROOF_BASE SCRATCH_IO; omega)))).trans (hproof_in t ht))
      hJ_idx_all hJ_val_all
      (fun leaves hll hlf hlc s' hpc' hreg' hidx' hval' hmem' =>
        hcont leaves hll hlf hlc s' hpc'
          (fun r hr => (hreg' r hr).trans ((hJ_reg r (by
            rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]])).trans
            (h242_keep r (ck_mem_subset _ _ (by decide) hr))))
          hidx' hval'
          (fun a ha hout => (hmem' a ha hout).trans (hJ_mem_outside a ha hout)))

/-! ### Phase 5a: Single Parent Hash Dispatch (`304..323`) -/

private theorem ck_parent_hash_spec {b c : Nat} (h : Nat) (hh : h < DEPTH)
    (Lptr Rptr : Nat) (hL_al : Lptr % 8 = 0) (hL_rg : Lptr + 32 ≤ MEMORY_BYTES)
    (hR_al : Rptr % 8 = 0) (hR_rg : Rptr + 32 ≤ MEMORY_BYTES)
    (hL_disj : ∀ j < 4, ∀ k < 8, BitVec.ofNat 64 (Lptr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (hR_disj : ∀ j < 4, ∀ k < 8, BitVec.ofNat 64 (Rptr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k))
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 304))
    (hx15 : state.getReg .x15 = BitVec.ofNat 64 Lptr)
    (hx16 : state.getReg .x16 = BitVec.ofNat 64 Rptr)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 h)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64)
    (hL_clean : (readBuffer state Lptr 32).extractLsb' 248 8 = 0#8)
    (hR_clean : (readBuffer state Rptr 32).extractLsb' 248 8 = 0#8)
    {cont : Digest → OracleComp World Bool}
    (hcont : ∀ s' d,
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 323) →
      (h + 1 < DEPTH → d.extractLsb' 248 8 = 0#8) →
      (∀ j < 4, s'.getMem (BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) = wordOf256 d j) →
      (∀ addr, (∀ j < 8, addr ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * j)) → s'.getMem addr = state.getMem addr) →
      (∀ r, r ∈ [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] → s'.getReg r = state.getReg r) →
      CheckReach b s' (cont d) c) :
    CheckReach (106 + b) state
      (parentDigestQ (h + 1) (readBuffer state Lptr 32) (readBuffer state Rptr 32) >>= cont)
      ((if h + 1 < CAP_START then 5 else 1) + c) := by
  have hM := ck_mem_eq; have hD := ck_depth_eq; have hC := ck_cap_eq
  let s306 := checkBlk_304_305.foldl execInstrBr state
  let sBr := execInstrBr s306 (.BGEU .x10 .x11 0x0020#13)
  have h306_pc : s306.pc = BitVec.ofNat 64 (0x1000 + 4 * 306) := by
    rw [pc_foldl_linear checkBlk_304_305 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have h306_mem : ∀ a, s306.getMem a = state.getMem a := fun a =>
    foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_304_305 state a (by decide) (by simp)
  have h306_reg : ∀ r, r ∉ [.x10, .x11] → s306.getReg r = state.getReg r := fun r hr =>
    foldl_execInstrBr_getReg_preserved checkBlk_304_305 state r
      (reg_not_in_block checkBlk_304_305 [.x10, .x11] (by decide) r hr)
  have h306_x10 : s306.getReg .x10 = BitVec.ofNat 64 (h + 1) := by
    simp only [s306, checkBlk_304_305, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx20, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
  have h306_x11 : s306.getReg .x11 = 17#64 := by
    simp only [s306, checkBlk_304_305, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
      show signExtend12 0x011#12 = 17#64 by decide, ck_bv64_zero64_add]
  have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a => (getMem_execInstrBr_of_no_write s306 _ a rfl).trans (h306_mem a)
  have hBr_reg : ∀ r, r ∉ [.x10, .x11] → sBr.getReg r = state.getReg r := fun r hr =>
    (getReg_execInstrBr_of_ne s306 _ r (by simp [instrDestReg])).trans (h306_reg r hr)
  have hkeep_not_10_11 : ∀ r : Reg, r ∈ [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] → r ∉ [.x10, .x11] := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]]]]]]]
  by_cases hcap : h + 1 < CAP_START
  · -- Hardened branch (`307..313`): `pack_pair31` + `harden4`
    unfold parentDigestQ
    simp only [hcap, ↓reduceIte, bind_assoc, show h + 1 - 1 = h by omega]
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 307) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (h + 1)) 17#64 = true := ck_ult_of_lt (by omega) (by decide) (by omega)
      simp only [sBr, execInstrBr, h306_x10, h306_x11, h306_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    let s308 := execInstrBr sBr (.ADDI .x14 .x20 0x010#12)
    let s551 := execInstrBr s308 (.JAL .x1 0x0003cc#21)
    have h308_pc : s308.pc = BitVec.ofNat 64 (0x1000 + 4 * 308) := by simp only [s308, execInstrBr, setPC_pc, hBr_pc, pc_add_4]
    have h308_x14 : s308.getReg .x14 = BitVec.ofNat 64 (0x10 + h) := by
      have h20 : sBr.getReg .x20 = BitVec.ofNat 64 h := (hBr_reg .x20 (by decide)).trans hx20
      simp only [s308, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h20, show signExtend12 0x010#12 = BitVec.ofNat 64 0x10 by decide, ck_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have h551_pc : s551.pc = BitVec.ofNat 64 (0x1000 + 4 * 551) := by
      simp only [s551, execInstrBr, setPC_pc, h308_pc]
      rw [show signExtend21 0x0003cc#21 = BitVec.ofNat 64 972 by decide, ck_ofNat_add]
    have h551_x1 : s551.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 309) := by
      simp only [s551, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h308_pc, pc_add_4]
    have h551_mem : ∀ a, s551.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s308 _ a rfl).trans ((getMem_execInstrBr_of_no_write sBr _ a rfl).trans (hBr_mem a))
    have h551_reg : ∀ r, r ∉ [.x1, .x10, .x11, .x14] → s551.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne s308 _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
        ((getReg_execInstrBr_of_ne sBr _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
          (hBr_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))
    refine checkReach_mono (b1 := checkBlk_304_305.length + (1 + (1 + (1 + (37 + (checkBlk_309_311.length + (1 + (57 + (1 + b))))))))) ?_
      (by change 2 + (1 + (1 + (1 + (37 + (3 + (1 + (57 + (1 + b)))))))) ≤ _; omega) le_rfl
    apply checkReach_linear checkBlk_304_305 cbm_304_305 (by decide) (by decide) state hpc
      (fun i hi => by simp only [checkBlk_304_305, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.BGEU .x10 .x11 0x0020#13) (by decide) cdm_306 (by simp) s306 h306_pc rfl
    apply checkReach_single (.ADDI .x14 .x20 0x010#12) (by decide) cdm_307 (by simp) sBr hBr_pc rfl
    apply checkReach_single (.JAL .x1 0x0003cc#21) (by decide) cdm_308 (by simp) s308 h308_pc rfl
    have hrbL : readBuffer s551 Lptr 32 = readBuffer state Lptr 32 := read_digest_congr s551 state Lptr hL_al (fun _ _ => h551_mem _)
    have hrbR : readBuffer s551 Rptr 32 = readBuffer state Rptr 32 := read_digest_congr s551 state Rptr hR_al (fun _ _ => h551_mem _)
    rw [← hrbL, ← hrbR, show 5 + c = 1 + (4 + c) by omega]
    apply checkReach_sub_pack_pair31 s551 h551_pc ((h551_reg .x21 (by decide)).trans hx21)
      Lptr Rptr (0x10 + h) hL_al hL_rg hR_al hR_rg hL_disj hR_disj
      ((h551_reg .x15 (by decide)).trans hx15) ((h551_reg .x16 (by decide)).trans hx16)
      ((getReg_execInstrBr_of_ne s308 _ .x14 (by decide)).trans h308_x14) (by omega)
      (by rw [hrbL]; exact hL_clean) (by rw [hrbR]; exact hR_clean)
    intro s309 y0 hpost1
    obtain ⟨h309_pc_raw, h309_io, h309_mem_out, h309_reg⟩ := hpost1
    have h309_pc : s309.pc = BitVec.ofNat 64 (0x1000 + 4 * 309) := by rw [h309_pc_raw, h551_x1]; decide
    let s312 := checkBlk_309_311.foldl execInstrBr s309
    let s527 := execInstrBr s312 (.JAL .x1 0x00035c#21)
    have h312_pc : s312.pc = BitVec.ofNat 64 (0x1000 + 4 * 312) := by
      rw [pc_foldl_linear checkBlk_309_311 s309 (by decide), h309_pc, ← BitVec.ofNat_add]; rfl
    have h312_x14 : s312.getReg .x14 = BitVec.ofNat 64 (0x20 + 4 * (h + 1)) := by
      have h20 : s309.getReg .x20 = BitVec.ofNat 64 h := (h309_reg .x20 (by decide)).trans ((h551_reg .x20 (by decide)).trans hx20)
      simp only [s312, checkBlk_309_311, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h20, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide,
        show (0x02#6).toNat = 2 from rfl,
        show signExtend12 0x020#12 = BitVec.ofNat 64 0x20 by decide, ck_ofNat_add, ck_ofNat_shl]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have h527_pc : s527.pc = BitVec.ofNat 64 (0x1000 + 4 * 527) := by
      simp only [s527, execInstrBr, setPC_pc, h312_pc]
      rw [show signExtend21 0x00035c#21 = BitVec.ofNat 64 860 by decide, ck_ofNat_add]
    have h527_x1 : s527.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 313) := by
      simp only [s527, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h312_pc, pc_add_4]
    have h527_mem : ∀ a, s527.getMem a = s309.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s312 _ a rfl).trans
        (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_309_311 s309 a (by decide) (by simp))
    have h527_reg : ∀ r, r ∉ [.x1, .x14] → s527.getReg r = s309.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne s312 _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
        (foldl_execInstrBr_getReg_preserved checkBlk_309_311 s309 r
          (reg_not_in_block checkBlk_309_311 [.x14] (by decide) r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))
    have h527_io : readBuffer s527 SCRATCH_IO 32 = y0 :=
      ck_readBuffer_32_from_words s527 SCRATCH_IO y0 (by unfold SCRATCH_IO; omega)
        (fun k hk => (h527_mem _).trans (h309_io k hk))
    apply checkReach_linear checkBlk_309_311 cbm_309_311 (by decide) (by decide) s309 h309_pc
      (fun i hi => by simp only [checkBlk_309_311, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.JAL .x1 0x00035c#21) (by decide) cdm_312 (by simp) s312 h312_pc rfl
    rw [← h527_io]
    apply checkReach_sub_harden4 s527 h527_pc
      ((h527_reg .x21 (by decide)).trans ((h309_reg .x21 (by decide)).trans ((h551_reg .x21 (by decide)).trans hx21)))
      ((h527_reg .x22 (by decide)).trans ((h309_reg .x22 (by decide)).trans ((h551_reg .x22 (by decide)).trans hx22)))
      (0x20 + 4 * (h + 1)) (by omega)
      ((getReg_execInstrBr_of_ne s312 _ .x14 (by decide)).trans h312_x14)
    intro s313 d hpost2 hd_clean
    obtain ⟨h313_pc_raw, h313_io, h313_mem_out, h313_reg⟩ := hpost2
    have h313_pc : s313.pc = BitVec.ofNat 64 (0x1000 + 4 * 313) := by rw [h313_pc_raw, h527_x1]; decide
    let s323 := execInstrBr s313 (.JAL .x0 0x000028#21)
    have h323_pc : s323.pc = BitVec.ofNat 64 (0x1000 + 4 * 323) := by
      simp only [s323, execInstrBr, setPC_pc, h313_pc]
      rw [show signExtend21 0x000028#21 = BitVec.ofNat 64 40 by decide, ck_ofNat_add]
    apply checkReach_single (.JAL .x0 0x000028#21) (by decide) cdm_313 (by simp) s313 h313_pc rfl
    exact hcont s323 d h323_pc (fun _ => hd_clean)
      (fun k hk => (getMem_execInstrBr_of_no_write s313 _ _ rfl).trans (h313_io k hk))
      (fun addr hne => (getMem_execInstrBr_of_no_write s313 _ _ rfl).trans ((h313_mem_out addr hne).trans
        ((h527_mem addr).trans ((h309_mem_out addr hne).trans (h551_mem addr)))))
      (fun r hr => by
        have hn1 : r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] := by
          rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]]]]]]]
        have hn2 : r ∉ [.x1, .x14] := by
          rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]]]]]]]
        have hn3 : r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] := by
          rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]]]]]]]
        have hn4 : r ∉ [.x1, .x10, .x11, .x14] := by
          intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact hn2 (by decide)
          · exact hn1 (by decide)
          · exact hn1 (by decide)
          · exact hn1 (by decide)
        rw [ck_getReg_jal_x0, h313_reg r hn1, h527_reg r hn2, h309_reg r hn3, h551_reg r hn4])
  · -- Cap or Root branch (`314..322`): single `pack_pair31` + optional `mask248`
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 314) := by
      have hult : BitVec.ult (BitVec.ofNat 64 (h + 1)) 17#64 = false := ck_ult_of_ge (by omega) (by decide) (by omega)
      simp only [sBr, execInstrBr, h306_x10, h306_x11, h306_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
      rw [show signExtend13 0x0020#13 = BitVec.ofNat 64 32 by decide, ck_ofNat_add]
    let s315 := execInstrBr sBr (.ADDI .x14 .x20 0x060#12)
    let s551 := execInstrBr s315 (.JAL .x1 0x0003b0#21)
    have h315_pc : s315.pc = BitVec.ofNat 64 (0x1000 + 4 * 315) := by simp only [s315, execInstrBr, setPC_pc, hBr_pc, pc_add_4]
    have h315_x14 : s315.getReg .x14 = BitVec.ofNat 64 (0x60 + h) := by
      have h20 : sBr.getReg .x20 = BitVec.ofNat 64 h := (hBr_reg .x20 (by decide)).trans hx20
      simp only [s315, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h20, show signExtend12 0x060#12 = BitVec.ofNat 64 0x60 by decide, ck_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have h551_pc : s551.pc = BitVec.ofNat 64 (0x1000 + 4 * 551) := by
      simp only [s551, execInstrBr, setPC_pc, h315_pc]
      rw [show signExtend21 0x0003b0#21 = BitVec.ofNat 64 944 by decide, ck_ofNat_add]
    have h551_x1 : s551.getReg .x1 = BitVec.ofNat 64 (0x1000 + 4 * 316) := by
      simp only [s551, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h315_pc, pc_add_4]
    have h551_mem : ∀ a, s551.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s315 _ a rfl).trans ((getMem_execInstrBr_of_no_write sBr _ a rfl).trans (hBr_mem a))
    have h551_reg : ∀ r, r ∉ [.x1, .x10, .x11, .x14] → s551.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne s315 _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
        ((getReg_execInstrBr_of_ne sBr _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))).trans
          (hBr_reg r (fun hm => hr (ck_mem_subset _ _ (by decide) hm))))
    have hrbL : readBuffer s551 Lptr 32 = readBuffer state Lptr 32 := read_digest_congr s551 state Lptr hL_al (fun _ _ => h551_mem _)
    have hrbR : readBuffer s551 Rptr 32 = readBuffer state Rptr 32 := read_digest_congr s551 state Rptr hR_al (fun _ _ => h551_mem _)
    have htag_eq : 0x70 + (h + 1 - CAP_START) = 0x60 + h := by omega
    have htag_root : 0x70 + (DEPTH - CAP_START) = 0x60 + h ↔ h = 23 := by omega
    unfold parentDigestQ
    simp only [hcap, ↓reduceIte]
    refine checkReach_mono (b1 := checkBlk_304_305.length + (1 + (1 + (1 + (37 + (checkBlk_316_317.length + (1 + (checkBlk_319_322.length + b)))))))) ?_
      (by change 2 + (1 + (1 + (1 + (37 + (2 + (1 + (4 + b))))))) ≤ _; omega) le_rfl
    apply checkReach_linear checkBlk_304_305 cbm_304_305 (by decide) (by decide) state hpc
      (fun i hi => by simp only [checkBlk_304_305, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.BGEU .x10 .x11 0x0020#13) (by decide) cdm_306 (by simp) s306 h306_pc rfl
    apply checkReach_single (.ADDI .x14 .x20 0x060#12) (by decide) cdm_314 (by simp) sBr hBr_pc rfl
    apply checkReach_single (.JAL .x1 0x0003b0#21) (by decide) cdm_315 (by simp) s315 h315_pc rfl
    by_cases hltD : h + 1 < DEPTH
    · simp only [hltD, ↓reduceIte, bind_assoc, pure_bind, htag_eq]
      rw [← hrbL, ← hrbR]
      apply checkReach_sub_pack_pair31 s551 h551_pc ((h551_reg .x21 (by decide)).trans hx21)
        Lptr Rptr (0x60 + h) hL_al hL_rg hR_al hR_rg hL_disj hR_disj
        ((h551_reg .x15 (by decide)).trans hx15) ((h551_reg .x16 (by decide)).trans hx16)
        ((getReg_execInstrBr_of_ne s315 _ .x14 (by decide)).trans h315_x14) (by omega)
        (by rw [hrbL]; exact hL_clean) (by rw [hrbR]; exact hR_clean)
      intro s316 y hpost1
      obtain ⟨h316_pc_raw, h316_io, h316_mem_out, h316_reg⟩ := hpost1
      have h316_pc : s316.pc = BitVec.ofNat 64 (0x1000 + 4 * 316) := by rw [h316_pc_raw, h551_x1]; decide
      let s318 := checkBlk_316_317.foldl execInstrBr s316
      let s319 := execInstrBr s318 (.BGEU .x10 .x11 0x0014#13)
      let s323 := checkBlk_319_322.foldl execInstrBr s319
      have h318_pc : s318.pc = BitVec.ofNat 64 (0x1000 + 4 * 318) := by
        rw [pc_foldl_linear checkBlk_316_317 s316 (by decide), h316_pc, ← BitVec.ofNat_add]; rfl
      have h318_x10 : s318.getReg .x10 = BitVec.ofNat 64 (h + 1) := by
        have h20 : s316.getReg .x20 = BitVec.ofNat 64 h := (h316_reg .x20 (by decide)).trans ((h551_reg .x20 (by decide)).trans hx20)
        simp only [s318, checkBlk_316_317, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h20, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      have h318_x11 : s318.getReg .x11 = 24#64 := by
        simp only [s318, checkBlk_316_317, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
          show signExtend12 0x018#12 = 24#64 by decide, ck_bv64_zero64_add]
      have h319_pc : s319.pc = BitVec.ofNat 64 (0x1000 + 4 * 319) := by
        have hult : BitVec.ult (BitVec.ofNat 64 (h + 1)) 24#64 = true := ck_ult_of_lt (by omega) (by decide) (by omega)
        simp only [s319, execInstrBr, h318_x10, h318_x11, h318_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
      have h319_mem : ∀ a, s319.getMem a = s316.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write s318 _ a rfl).trans
          (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_316_317 s316 a (by decide) (by simp))
      have h319_reg : ∀ r, r ∉ [.x10, .x11] → s319.getReg r = s316.getReg r := fun r hr =>
        (getReg_execInstrBr_of_ne s318 _ r (by simp [instrDestReg])).trans
          (foldl_execInstrBr_getReg_preserved checkBlk_316_317 s316 r
            (reg_not_in_block checkBlk_316_317 [.x10, .x11] (by decide) r hr))
      have h319_x21 : s319.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO :=
        (h319_reg .x21 (by decide)).trans ((h316_reg .x21 (by decide)).trans ((h551_reg .x21 (by decide)).trans hx21))
      have h319_val : ∀ (k : Nat) (hk : k < checkBlk_319_322.length),
          memoryArgumentsValid ((checkBlk_319_322.take k).foldl execInstrBr s319) checkBlk_319_322[k] = true := by
        intro k hk
        simp only [checkBlk_319_322, List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp only [List.take_zero, List.foldl_nil, checkBlk_319_322, List.getElem_cons_zero,
            memoryArgumentsValid, memAccess, h319_x21, show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide, ck_ofNat_add]
          exact ck_accessValid_8 _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega)
        · rfl
        · rfl
        · simp only [checkBlk_319_322, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h319_x21,
            show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide, ck_ofNat_add]
          exact ck_accessValid_8 _ (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega)
      have h323_pc : s323.pc = BitVec.ofNat 64 (0x1000 + 4 * 323) := by
        rw [pc_foldl_linear checkBlk_319_322 s319 (by decide), h319_pc, ← BitVec.ofNat_add]; rfl
      have h323_reg : ∀ r, r ≠ .x6 → s323.getReg r = s319.getReg r := fun r hr =>
        foldl_execInstrBr_getReg_preserved checkBlk_319_322 s319 r
          (reg_not_in_block checkBlk_319_322 [.x6] (by decide) r (by simp [hr]))
      have h323_mem : ∀ a, s323.getMem a =
          (s316.setMem (BitVec.ofNat 64 (SCRATCH_IO + 24)) ((wordOf256 y 3 <<< 8) >>> 8)).getMem a := by
        intro a
        have hw3 : s319.getMem (BitVec.ofNat 64 (SCRATCH_IO + 24)) = wordOf256 y 3 := (h319_mem _).trans (h316_io 3 (by decide))
        simp only [s323, checkBlk_319_322, List.foldl_cons, List.foldl_nil, execInstrBr,
          setPC_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h319_x21, show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide, ck_ofNat_add, hw3,
          show (0x08#6).toNat = 8 from rfl]
        exact ck_setMem_getMem_congr (fun x => by simp only [setPC_getMem, setReg_getMem, h319_mem]) _ _ a
      apply checkReach_linear checkBlk_316_317 cbm_316_317 (by decide) (by decide) s316 h316_pc
        (fun i hi => by simp only [checkBlk_316_317, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply checkReach_single (.BGEU .x10 .x11 0x0014#13) (by decide) cdm_318 (by simp) s318 h318_pc rfl
      apply checkReach_linear checkBlk_319_322 cbm_319_322 (by decide) (by decide) s319 h319_pc h319_val
      exact hcont s323 (mask248 y) h323_pc (fun _ => mask248_clean248 y)
        (fun k hk => by
          rw [h323_mem]
          interval_cases k
          · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) (by omega)),
                h316_io 0 (by decide), (mask248_wordOf256 y).1]
          · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) (by omega)),
                h316_io 1 (by decide), (mask248_wordOf256 y).2.1]
          · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO; omega) (by omega)),
                h316_io 2 (by decide), (mask248_wordOf256 y).2.2.1]
          · rw [MachineState.getMem_setMem_eq, (mask248_wordOf256 y).2.2.2])
        (fun addr hne => by
          rw [h323_mem, MachineState.getMem_setMem_ne (hne 3 (by decide)), h316_mem_out addr hne, h551_mem addr])
        (fun r hr => by
          have hn6 : r ≠ .x6 := by
            rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]]]]]]]
          have hn3 : r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] := by
            rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]]]]]]]
          have hn4 : r ∉ [.x1, .x10, .x11, .x14] := by
            rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]]]]]]]
          rw [h323_reg r hn6, h319_reg r (hkeep_not_10_11 r hr), h316_reg r hn3, h551_reg r hn4])
    · -- Root level (`h = 23`, `h + 1 = 24 = DEPTH`): no `mask248`
      have hh23 : h = 23 := by omega
      simp only [hltD, ↓reduceIte, show 0x70 + (DEPTH - CAP_START) = 0x60 + h by omega]
      rw [← hrbL, ← hrbR]
      apply checkReach_sub_pack_pair31 s551 h551_pc ((h551_reg .x21 (by decide)).trans hx21)
        Lptr Rptr (0x60 + h) hL_al hL_rg hR_al hR_rg hL_disj hR_disj
        ((h551_reg .x15 (by decide)).trans hx15) ((h551_reg .x16 (by decide)).trans hx16)
        ((getReg_execInstrBr_of_ne s315 _ .x14 (by decide)).trans h315_x14) (by omega)
        (by rw [hrbL]; exact hL_clean) (by rw [hrbR]; exact hR_clean)
      intro s316 y hpost1
      obtain ⟨h316_pc_raw, h316_io, h316_mem_out, h316_reg⟩ := hpost1
      have h316_pc : s316.pc = BitVec.ofNat 64 (0x1000 + 4 * 316) := by rw [h316_pc_raw, h551_x1]; decide
      let s318 := checkBlk_316_317.foldl execInstrBr s316
      let s323 := execInstrBr s318 (.BGEU .x10 .x11 0x0014#13)
      have h318_pc : s318.pc = BitVec.ofNat 64 (0x1000 + 4 * 318) := by
        rw [pc_foldl_linear checkBlk_316_317 s316 (by decide), h316_pc, ← BitVec.ofNat_add]; rfl
      have h318_x10 : s318.getReg .x10 = 24#64 := by
        have h20 : s316.getReg .x20 = BitVec.ofNat 64 23 := by
          rw [h316_reg .x20 (by decide), h551_reg .x20 (by decide), hx20, hh23]
        simp only [s318, checkBlk_316_317, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h20, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
      have h318_x11 : s318.getReg .x11 = 24#64 := by
        simp only [s318, checkBlk_316_317, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
          show signExtend12 0x018#12 = 24#64 by decide, ck_bv64_zero64_add]
      have h323_pc : s323.pc = BitVec.ofNat 64 (0x1000 + 4 * 323) := by
        have hult : BitVec.ult 24#64 24#64 = false := by decide
        simp only [s323, execInstrBr, h318_x10, h318_x11, h318_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
        rw [show signExtend13 0x0014#13 = BitVec.ofNat 64 20 by decide, ck_ofNat_add]
      have h323_mem : ∀ a, s323.getMem a = s316.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write s318 _ a rfl).trans
          (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_316_317 s316 a (by decide) (by simp))
      have h323_reg : ∀ r, r ∉ [.x10, .x11] → s323.getReg r = s316.getReg r := fun r hr =>
        (getReg_execInstrBr_of_ne s318 _ r (by simp [instrDestReg])).trans
          (foldl_execInstrBr_getReg_preserved checkBlk_316_317 s316 r
            (reg_not_in_block checkBlk_316_317 [.x10, .x11] (by decide) r hr))
      apply checkReach_linear checkBlk_316_317 cbm_316_317 (by decide) (by decide) s316 h316_pc
        (fun i hi => by simp only [checkBlk_316_317, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
      apply checkReach_single (.BGEU .x10 .x11 0x0014#13) (by decide) cdm_318 (by simp) s318 h318_pc rfl
      refine checkReach_mono (hcont s323 y h323_pc (fun h' => absurd h' hltD)
        (fun k hk => (h323_mem _).trans (h316_io k hk))
        (fun addr hne => (h323_mem addr).trans ((h316_mem_out addr hne).trans (h551_mem addr)))
        (fun r hr => by
          have hn3 : r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] := by
            rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]]]]]]]
          have hn4 : r ∉ [.x1, .x10, .x11, .x14] := by
            rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]]]]]]]
          rw [h323_reg r (hkeep_not_10_11 r hr), h316_reg r hn3, h551_reg r hn4])) (by omega) le_rfl

/-! ### Phase 6: 4-Word Root Comparison (`341..358`) -/

private theorem ck_phase6_root_cmp (rt root : Digest) (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 341))
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL)
    (hx26 : state.getReg .x26 = BitVec.ofNat 64 CHECK_ROOT_BASE)
    (hrt : readBuffer state SCRATCH_VAL 32 = rt)
    (hroot : readBuffer state CHECK_ROOT_BASE 32 = root) :
    CheckReach 15 state (pure (rt == root)) 0 := by
  have hM := ck_mem_eq
  have hw_rt : ∀ j < 4, state.getMem (BitVec.ofNat 64 (SCRATCH_VAL + 8 * j)) = wordOf256 rt j := fun j hj => by
    have h1 := readBuffer_32_eq_ofWords4 state SCRATCH_VAL (by unfold SCRATCH_VAL; omega)
    rw [hrt] at h1
    have h2 : wordOf256 rt j = wordOf256 (ofWords4 (state.getMem (BitVec.ofNat 64 SCRATCH_VAL))
        (state.getMem (BitVec.ofNat 64 (SCRATCH_VAL + 8))) (state.getMem (BitVec.ofNat 64 (SCRATCH_VAL + 16)))
        (state.getMem (BitVec.ofNat 64 (SCRATCH_VAL + 24)))) j := by rw [← h1]
    rw [h2]; interval_cases j <;> simp [wordOf256_ofWords4]
  have hw_root : ∀ j < 4, state.getMem (BitVec.ofNat 64 (CHECK_ROOT_BASE + 8 * j)) = wordOf256 root j := fun j hj => by
    have h1 := readBuffer_32_eq_ofWords4 state CHECK_ROOT_BASE (by unfold CHECK_ROOT_BASE; omega)
    rw [hroot] at h1
    have h2 : wordOf256 root j = wordOf256 (ofWords4 (state.getMem (BitVec.ofNat 64 CHECK_ROOT_BASE))
        (state.getMem (BitVec.ofNat 64 (CHECK_ROOT_BASE + 8))) (state.getMem (BitVec.ofNat 64 (CHECK_ROOT_BASE + 16)))
        (state.getMem (BitVec.ofNat 64 (CHECK_ROOT_BASE + 24)))) j := by rw [← h1]
    rw [h2]; interval_cases j <;> simp [wordOf256_ofWords4]
  have hword_eq_iff : rt = root ↔
      wordOf256 rt 0 = wordOf256 root 0 ∧ wordOf256 rt 1 = wordOf256 root 1 ∧
      wordOf256 rt 2 = wordOf256 root 2 ∧ wordOf256 rt 3 = wordOf256 root 3 := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
    · rintro ⟨h0, h1, h2, h3⟩
      rw [← ofWords4_wordOf256 rt, ← ofWords4_wordOf256 root, h0, h1, h2, h3]
  -- Step word 0 (`341..343`)
  let s343 := checkBlk_341_342.foldl execInstrBr state
  let s344 := execInstrBr s343 (.BNE .x6 .x7 0x0034#13)
  have h343_pc : s343.pc = BitVec.ofNat 64 (0x1000 + 4 * 343) := by
    rw [pc_foldl_linear checkBlk_341_342 state (by decide), hpc, ← BitVec.ofNat_add]; rfl
  have h343_x6 : s343.getReg .x6 = wordOf256 rt 0 := by
    simp only [s343, checkBlk_341_342, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      hx23, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
    simpa using hw_rt 0 (by decide)
  have h343_x7 : s343.getReg .x7 = wordOf256 root 0 := by
    simp only [s343, checkBlk_341_342, List.foldl_cons, List.foldl_nil, execInstrBr,
      MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
      setPC_getMem, setReg_getMem, hx26, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
    simpa using hw_root 0 (by decide)
  have h344_mem : ∀ a, s344.getMem a = state.getMem a := fun a =>
    (getMem_execInstrBr_of_no_write s343 _ a rfl).trans
      (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_341_342 state a (by decide) (by simp))
  have h344_reg : ∀ r, r ∉ [.x6, .x7] → s344.getReg r = state.getReg r := fun r hr =>
    (getReg_execInstrBr_of_ne s343 _ r (by simp [instrDestReg])).trans
      (foldl_execInstrBr_getReg_preserved checkBlk_341_342 state r
        (reg_not_in_block checkBlk_341_342 [.x6, .x7] (by decide) r hr))
  rw [show (15 : Nat) = checkBlk_341_342.length + (1 + 12) by rfl]
  apply checkReach_linear checkBlk_341_342 cbm_341_342 (by decide) (by decide) state hpc
    (fun i hi => by
      simp only [checkBlk_341_342, List.length_cons, List.length_nil] at hi
      interval_cases i
      · simp only [List.take_zero, List.foldl_nil, checkBlk_341_342, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
          hx23, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_8 _ (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega)
      · simp only [checkBlk_341_342, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
          List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, hx26,
          show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
        exact ck_accessValid_8 _ (by unfold CHECK_ROOT_BASE; omega) (by unfold CHECK_ROOT_BASE; omega))
  apply checkReach_single (.BNE .x6 .x7 0x0034#13) (by decide) cdm_343 (by simp) s343 h343_pc rfl
  by_cases hw0 : wordOf256 rt 0 = wordOf256 root 0
  · have h344_pc : s344.pc = BitVec.ofNat 64 (0x1000 + 4 * 344) := by
      simp only [s344, execInstrBr, h343_x6, h343_x7, hw0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, h343_pc, pc_add_4]
    -- Word 1 (`344..346`)
    let s346 := checkBlk_344_345.foldl execInstrBr s344
    let s347 := execInstrBr s346 (.BNE .x6 .x7 0x0028#13)
    have h344_x23 : s344.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL := (h344_reg .x23 (by decide)).trans hx23
    have h344_x26 : s344.getReg .x26 = BitVec.ofNat 64 CHECK_ROOT_BASE := (h344_reg .x26 (by decide)).trans hx26
    have h346_pc : s346.pc = BitVec.ofNat 64 (0x1000 + 4 * 346) := by
      rw [pc_foldl_linear checkBlk_344_345 s344 (by decide), h344_pc, ← BitVec.ofNat_add]; rfl
    have h346_x6 : s346.getReg .x6 = wordOf256 rt 1 := by
      simp only [s346, checkBlk_344_345, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h344_x23, show signExtend12 0x008#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add, h344_mem]
      exact hw_rt 1 (by decide)
    have h346_x7 : s346.getReg .x7 = wordOf256 root 1 := by
      simp only [s346, checkBlk_344_345, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        setPC_getMem, setReg_getMem, h344_x26, show signExtend12 0x008#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add, h344_mem]
      exact hw_root 1 (by decide)
    have h347_mem : ∀ a, s347.getMem a = state.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s346 _ a rfl).trans
        ((foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_344_345 s344 a (by decide) (by simp)).trans (h344_mem a))
    have h347_reg : ∀ r, r ∉ [.x6, .x7] → s347.getReg r = state.getReg r := fun r hr =>
      (getReg_execInstrBr_of_ne s346 _ r (by simp [instrDestReg])).trans
        ((foldl_execInstrBr_getReg_preserved checkBlk_344_345 s344 r
          (reg_not_in_block checkBlk_344_345 [.x6, .x7] (by decide) r hr)).trans (h344_reg r hr))
    rw [show (12 : Nat) = checkBlk_344_345.length + (1 + 9) by rfl]
    apply checkReach_linear checkBlk_344_345 cbm_344_345 (by decide) (by decide) s344 h344_pc
      (fun i hi => by
        simp only [checkBlk_344_345, List.length_cons, List.length_nil] at hi
        interval_cases i
        · simp only [List.take_zero, List.foldl_nil, checkBlk_344_345, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
            h344_x23, show signExtend12 0x008#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add]
          exact ck_accessValid_8 _ (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega)
        · simp only [checkBlk_344_345, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h344_x26,
            show signExtend12 0x008#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add]
          exact ck_accessValid_8 _ (by unfold CHECK_ROOT_BASE; omega) (by unfold CHECK_ROOT_BASE; omega))
    apply checkReach_single (.BNE .x6 .x7 0x0028#13) (by decide) cdm_346 (by simp) s346 h346_pc rfl
    by_cases hw1 : wordOf256 rt 1 = wordOf256 root 1
    · have h347_pc : s347.pc = BitVec.ofNat 64 (0x1000 + 4 * 347) := by
        simp only [s347, execInstrBr, h346_x6, h346_x7, hw1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, h346_pc, pc_add_4]
      -- Word 2 (`347..349`)
      let s349 := checkBlk_347_348.foldl execInstrBr s347
      let s350 := execInstrBr s349 (.BNE .x6 .x7 0x001c#13)
      have h347_x23 : s347.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL := (h347_reg .x23 (by decide)).trans hx23
      have h347_x26 : s347.getReg .x26 = BitVec.ofNat 64 CHECK_ROOT_BASE := (h347_reg .x26 (by decide)).trans hx26
      have h349_pc : s349.pc = BitVec.ofNat 64 (0x1000 + 4 * 349) := by
        rw [pc_foldl_linear checkBlk_347_348 s347 (by decide), h347_pc, ← BitVec.ofNat_add]; rfl
      have h349_x6 : s349.getReg .x6 = wordOf256 rt 2 := by
        simp only [s349, checkBlk_347_348, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          h347_x23, show signExtend12 0x010#12 = BitVec.ofNat 64 16 by decide, ck_ofNat_add, h347_mem]
        exact hw_rt 2 (by decide)
      have h349_x7 : s349.getReg .x7 = wordOf256 root 2 := by
        simp only [s349, checkBlk_347_348, List.foldl_cons, List.foldl_nil, execInstrBr,
          MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
          setPC_getMem, setReg_getMem, h347_x26, show signExtend12 0x010#12 = BitVec.ofNat 64 16 by decide, ck_ofNat_add, h347_mem]
        exact hw_root 2 (by decide)
      have h350_mem : ∀ a, s350.getMem a = state.getMem a := fun a =>
        (getMem_execInstrBr_of_no_write s349 _ a rfl).trans
          ((foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_347_348 s347 a (by decide) (by simp)).trans (h347_mem a))
      have h350_reg : ∀ r, r ∉ [.x6, .x7] → s350.getReg r = state.getReg r := fun r hr =>
        (getReg_execInstrBr_of_ne s349 _ r (by simp [instrDestReg])).trans
          ((foldl_execInstrBr_getReg_preserved checkBlk_347_348 s347 r
            (reg_not_in_block checkBlk_347_348 [.x6, .x7] (by decide) r hr)).trans (h347_reg r hr))
      rw [show (9 : Nat) = checkBlk_347_348.length + (1 + 6) by rfl]
      apply checkReach_linear checkBlk_347_348 cbm_347_348 (by decide) (by decide) s347 h347_pc
        (fun i hi => by
          simp only [checkBlk_347_348, List.length_cons, List.length_nil] at hi
          interval_cases i
          · simp only [List.take_zero, List.foldl_nil, checkBlk_347_348, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
              h347_x23, show signExtend12 0x010#12 = BitVec.ofNat 64 16 by decide, ck_ofNat_add]
            exact ck_accessValid_8 _ (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega)
          · simp only [checkBlk_347_348, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
              List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h347_x26,
              show signExtend12 0x010#12 = BitVec.ofNat 64 16 by decide, ck_ofNat_add]
            exact ck_accessValid_8 _ (by unfold CHECK_ROOT_BASE; omega) (by unfold CHECK_ROOT_BASE; omega))
      apply checkReach_single (.BNE .x6 .x7 0x001c#13) (by decide) cdm_349 (by simp) s349 h349_pc rfl
      by_cases hw2 : wordOf256 rt 2 = wordOf256 root 2
      · have h350_pc : s350.pc = BitVec.ofNat 64 (0x1000 + 4 * 350) := by
          simp only [s350, execInstrBr, h349_x6, h349_x7, hw2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, h349_pc, pc_add_4]
        -- Word 3 (`350..352`)
        let s352 := checkBlk_350_351.foldl execInstrBr s350
        let s353 := execInstrBr s352 (.BNE .x6 .x7 0x0010#13)
        have h350_x23 : s350.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL := (h350_reg .x23 (by decide)).trans hx23
        have h350_x26 : s350.getReg .x26 = BitVec.ofNat 64 CHECK_ROOT_BASE := (h350_reg .x26 (by decide)).trans hx26
        have h352_pc : s352.pc = BitVec.ofNat 64 (0x1000 + 4 * 352) := by
          rw [pc_foldl_linear checkBlk_350_351 s350 (by decide), h350_pc, ← BitVec.ofNat_add]; rfl
        have h352_x6 : s352.getReg .x6 = wordOf256 rt 3 := by
          simp only [s352, checkBlk_350_351, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            h350_x23, show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide, ck_ofNat_add, h350_mem]
          exact hw_rt 3 (by decide)
        have h352_x7 : s352.getReg .x7 = wordOf256 root 3 := by
          simp only [s352, checkBlk_350_351, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            setPC_getMem, setReg_getMem, h350_x26, show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide, ck_ofNat_add, h350_mem]
          exact hw_root 3 (by decide)
        rw [show (6 : Nat) = checkBlk_350_351.length + (1 + 3) by rfl]
        apply checkReach_linear checkBlk_350_351 cbm_350_351 (by decide) (by decide) s350 h350_pc
          (fun i hi => by
            simp only [checkBlk_350_351, List.length_cons, List.length_nil] at hi
            interval_cases i
            · simp only [List.take_zero, List.foldl_nil, checkBlk_350_351, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
                h350_x23, show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide, ck_ofNat_add]
              exact ck_accessValid_8 _ (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega)
            · simp only [checkBlk_350_351, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
                List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
                MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h350_x26,
                show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide, ck_ofNat_add]
              exact ck_accessValid_8 _ (by unfold CHECK_ROOT_BASE; omega) (by unfold CHECK_ROOT_BASE; omega))
        apply checkReach_single (.BNE .x6 .x7 0x0010#13) (by decide) cdm_352 (by simp) s352 h352_pc rfl
        by_cases hw3 : wordOf256 rt 3 = wordOf256 root 3
        · have heq : rt = root := hword_eq_iff.mpr ⟨hw0, hw1, hw2, hw3⟩
          rw [show (rt == root) = true by simp [heq]]
          have h353_pc : s353.pc = BitVec.ofNat 64 (0x1000 + 4 * 353) := by
            simp only [s353, execInstrBr, h352_x6, h352_x7, hw3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, h352_pc, pc_add_4]
          exact checkReach_accept_final s353 h353_pc
        · have hne : rt ≠ root := fun h => hw3 (hword_eq_iff.mp h).2.2.2
          rw [show (rt == root) = false by simp [hne]]
          have h353_pc : s353.pc = BitVec.ofNat 64 (0x1000 + 4 * 356) := by
            have hb : (wordOf256 rt 3 != wordOf256 root 3) = true := bne_iff_ne.mpr hw3
            simp only [s353, execInstrBr, h352_x6, h352_x7, hb, ↓reduceIte, setPC_pc, h352_pc]
            rw [show signExtend13 0x0010#13 = BitVec.ofNat 64 16 by decide, ck_ofNat_add]
          exact checkReach_reject s353 h353_pc
      · have hne : rt ≠ root := fun h => hw2 (hword_eq_iff.mp h).2.2.1
        rw [show (rt == root) = false by simp [hne]]
        have h350_pc : s350.pc = BitVec.ofNat 64 (0x1000 + 4 * 356) := by
          have hb : (wordOf256 rt 2 != wordOf256 root 2) = true := bne_iff_ne.mpr hw2
          simp only [s350, execInstrBr, h349_x6, h349_x7, hb, ↓reduceIte, setPC_pc, h349_pc]
          rw [show signExtend13 0x001c#13 = BitVec.ofNat 64 28 by decide, ck_ofNat_add]
        exact checkReach_mono (checkReach_reject s350 h350_pc) (by omega) le_rfl
    · have hne : rt ≠ root := fun h => hw1 (hword_eq_iff.mp h).2.1
      rw [show (rt == root) = false by simp [hne]]
      have h347_pc : s347.pc = BitVec.ofNat 64 (0x1000 + 4 * 356) := by
        have hb : (wordOf256 rt 1 != wordOf256 root 1) = true := bne_iff_ne.mpr hw1
        simp only [s347, execInstrBr, h346_x6, h346_x7, hb, ↓reduceIte, setPC_pc, h346_pc]
        rw [show signExtend13 0x0028#13 = BitVec.ofNat 64 40 by decide, ck_ofNat_add]
      exact checkReach_mono (checkReach_reject s347 h347_pc) (by omega) le_rfl
  · have hne : rt ≠ root := fun h => hw0 (hword_eq_iff.mp h).1
    rw [show (rt == root) = false by simp [hne]]
    have h344_pc : s344.pc = BitVec.ofNat 64 (0x1000 + 4 * 356) := by
      have hb : (wordOf256 rt 0 != wordOf256 root 0) = true := bne_iff_ne.mpr hw0
      simp only [s344, execInstrBr, h343_x6, h343_x7, hb, ↓reduceIte, setPC_pc, h343_pc]
      rw [show signExtend13 0x0034#13 = BitVec.ofNat 64 52 by decide, ck_ofNat_add]
    exact checkReach_mono (checkReach_reject s344 h344_pc) (by omega) le_rfl

/-! ### Phase 5b: Inner Merge Level Loop (`270..337`) -/

private theorem specMergeStepQ_paired (parentH u v : Nat) (vu vv : Digest)
    (rest : List (Nat × Digest)) (sibs : List Digest)
    (hp : u % 2 = 0 ∧ v = u + 1) :
    specMergeStepQ parentH ((u, vu) :: (v, vv) :: rest) sibs =
      (do let p ← parentDigestQ parentH vu vv
          let (nxt, rem) ← specMergeStepQ parentH rest sibs
          pure ((u / 2, p) :: nxt, rem)) := by
  simp only [specMergeStepQ, hp, and_self, ↓reduceIte]

private theorem specMergeStepQ_unpaired (parentH u : Nat) (vu s : Digest)
    (rest : List (Nat × Digest)) (srest : List Digest)
    (hunp : rest = [] ∨ ∃ v vv r', rest = (v, vv) :: r' ∧ ¬ (u % 2 = 0 ∧ v = u + 1)) :
    specMergeStepQ parentH ((u, vu) :: rest) (s :: srest) =
      (do let p ← parentDigestQ parentH (if u % 2 = 0 then vu else s) (if u % 2 = 0 then s else vu)
          let (nxt, rem) ← specMergeStepQ parentH rest srest
          pure ((u / 2, p) :: nxt, rem)) := by
  rcases hunp with rfl | ⟨v, vv, r', rfl, hnot⟩
  · simp [specMergeStepQ]
  · simp only [specMergeStepQ, hnot, ↓reduceIte]

private theorem octopusStep_paired (u v : Nat) (rest : List Nat) (hp : u % 2 = 0 ∧ v = u + 1) :
    octopusStep (u :: v :: rest) = (u / 2 :: (octopusStep rest).1, (octopusStep rest).2) := by
  simp only [octopusStep, hp, and_self, ↓reduceIte]

private theorem octopusStep_unpaired (u : Nat) (rest : List Nat)
    (hunp : rest = [] ∨ ∃ v r', rest = v :: r' ∧ ¬ (u % 2 = 0 ∧ v = u + 1)) :
    octopusStep (u :: rest) = (u / 2 :: (octopusStep rest).1, (u ^^^ 1) :: (octopusStep rest).2) := by
  rcases hunp with rfl | ⟨v, r', rfl, hnot⟩
  · simp [octopusStep]
  · simp only [octopusStep, hnot, ↓reduceIte]

set_option maxHeartbeats 600000 in
private theorem ck_phase5_inner_merge {b c : Nat} (h : Nat) (hh : h < DEPTH)
    (cur : List (Nat × Digest)) (hcur_len : cur.length ≤ LENGTH)
    (hcur_lt : ∀ p ∈ cur, p.1 < 2 ^ (DEPTH - h))
    (hcur_clean : ∀ p ∈ cur, p.2.extractLsb' 248 8 = 0#8)
    (allLow allCap : List Digest)
    (hlow_len : allLow.length < LENGTH) (hcap_len : allCap.length < 128)
    (hlow_clean : ∀ d ∈ allLow, d.extractLsb' 248 8 = 0#8)
    (hcap_clean : ∀ d ∈ allCap, d.extractLsb' 248 8 = 0#8)
    (lowIdx0 capIdx0 : Nat)
    (hlow_bd0 : lowIdx0 + (if h < CAP_START then (octopusStep (cur.map Prod.fst)).2.length else 0) ≤ allLow.length)
    (hcap_bd0 : capIdx0 + (if h < CAP_START then 0 else (octopusStep (cur.map Prod.fst)).2.length) ≤ allCap.length)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 270))
    (hx8 : state.getReg .x8 = BitVec.ofNat 64 0)
    (hx9 : state.getReg .x9 = BitVec.ofNat 64 0)
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 h)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * lowIdx0))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * capIdx0))
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 cur.length)
    (hidx0 : ∀ i (hi : i < cur.length), state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 cur[i].1)
    (hval0 : ∀ i (hi : i < cur.length), readBuffer state (SCRATCH_VAL + 32 * i) 32 = cur[i].2)
    (hlow0 : ∀ s (hs : s < allLow.length), readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 = allLow[s])
    (hcap0 : ∀ s (hs : s < allCap.length), readBuffer state (SCRATCH_SIB_CAP + 32 * s) 32 = allCap[s])
    {cont : List (Nat × Digest) → List Digest → OracleComp World Bool}
    (hcont : ∀ nxt s',
      nxt.map Prod.fst = (octopusStep (cur.map Prod.fst)).1 →
      (∀ p ∈ nxt, h + 1 < DEPTH → p.2.extractLsb' 248 8 = 0#8) →
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 338) →
      s'.getReg .x9 = BitVec.ofNat 64 nxt.length →
      s'.getReg .x24 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * (lowIdx0 + if h < CAP_START then (octopusStep (cur.map Prod.fst)).2.length else 0)) →
      s'.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * (capIdx0 + if h < CAP_START then 0 else (octopusStep (cur.map Prod.fst)).2.length)) →
      (∀ r, r ∈ [.x19, .x20, .x21, .x22, .x23, .x26] → s'.getReg r = state.getReg r) →
      (∀ i (hi : i < nxt.length), s'.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 nxt[i].1) →
      (∀ i (hi : i < nxt.length), readBuffer s' (SCRATCH_VAL + 32 * i) 32 = nxt[i].2) →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_IO ∨ SCRATCH_SIB_LOW ≤ a) → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (cont nxt (if h < CAP_START then allLow.drop (lowIdx0 + (octopusStep (cur.map Prod.fst)).2.length)
        else allCap.drop (capIdx0 + (octopusStep (cur.map Prod.fst)).2.length))) c) :
    CheckReach (150 * cur.length + 1 + b) state
      (specMergeStepQ (h + 1) cur (if h < CAP_START then allLow.drop lowIdx0 else allCap.drop capIdx0) >>= fun res => cont res.1 res.2)
      ((if h + 1 < CAP_START then 5 else 1) * cur.length + c) := by
  have hM := ck_mem_eq; have hL := ck_len_eq; have hD := ck_depth_eq; have hC := ck_cap_eq
  let costN : Nat := if h + 1 < CAP_START then 5 else 1
  have hloop : ∀ (rem : Nat), ∀ (pos nextLen lowIdx capIdx : Nat) (nextPre : List (Nat × Digest)) (st : MachineState),
      rem = cur.length - pos → pos ≤ cur.length → nextLen ≤ pos → (hnp_len : nextPre.length = nextLen) →
      (∀ p ∈ nextPre, h + 1 < DEPTH → p.2.extractLsb' 248 8 = 0#8) →
      lowIdx + (if h < CAP_START then (octopusStep ((cur.drop pos).map Prod.fst)).2.length else 0) ≤ allLow.length →
      capIdx + (if h < CAP_START then 0 else (octopusStep ((cur.drop pos).map Prod.fst)).2.length) ≤ allCap.length →
      st.pc = BitVec.ofNat 64 (0x1000 + 4 * 270) →
      st.getReg .x8 = BitVec.ofNat 64 pos →
      st.getReg .x9 = BitVec.ofNat 64 nextLen →
      st.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX →
      st.getReg .x20 = BitVec.ofNat 64 h →
      st.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO →
      st.getReg .x22 = 17#64 →
      st.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL →
      st.getReg .x24 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * lowIdx) →
      st.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * capIdx) →
      st.getReg .x27 = BitVec.ofNat 64 cur.length →
      (∀ i (hi1 : pos ≤ i) (hi2 : i < cur.length), st.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 cur[i].1) →
      (∀ i (hi1 : pos ≤ i) (hi2 : i < cur.length), readBuffer st (SCRATCH_VAL + 32 * i) 32 = cur[i].2) →
      (∀ i (hi : i < nextLen), st.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 (nextPre[i]'(by omega)).1) →
      (∀ i (hi : i < nextLen), readBuffer st (SCRATCH_VAL + 32 * i) 32 = (nextPre[i]'(by omega)).2) →
      (∀ s (hs : s < allLow.length), readBuffer st (SCRATCH_SIB_LOW + 32 * s) 32 = allLow[s]) →
      (∀ s (hs : s < allCap.length), readBuffer st (SCRATCH_SIB_CAP + 32 * s) 32 = allCap[s]) →
      (∀ nxt s',
        nxt.map Prod.fst = nextPre.map Prod.fst ++ (octopusStep ((cur.drop pos).map Prod.fst)).1 →
        (∀ p ∈ nxt, h + 1 < DEPTH → p.2.extractLsb' 248 8 = 0#8) →
        s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 338) →
        s'.getReg .x9 = BitVec.ofNat 64 nxt.length →
        s'.getReg .x24 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * (lowIdx + if h < CAP_START then (octopusStep ((cur.drop pos).map Prod.fst)).2.length else 0)) →
        s'.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * (capIdx + if h < CAP_START then 0 else (octopusStep ((cur.drop pos).map Prod.fst)).2.length)) →
        (∀ r, r ∈ [.x19, .x20, .x21, .x22, .x23, .x26] → s'.getReg r = st.getReg r) →
        (∀ i (hi : i < nxt.length), s'.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 nxt[i].1) →
        (∀ i (hi : i < nxt.length), readBuffer s' (SCRATCH_VAL + 32 * i) 32 = nxt[i].2) →
        (∀ a, a < 2 ^ 64 → (a < SCRATCH_IO ∨ SCRATCH_SIB_LOW ≤ a) → s'.getMem (BitVec.ofNat 64 a) = st.getMem (BitVec.ofNat 64 a)) →
        CheckReach b s' (cont nxt (if h < CAP_START then allLow.drop (lowIdx + (octopusStep ((cur.drop pos).map Prod.fst)).2.length)
          else allCap.drop (capIdx + (octopusStep ((cur.drop pos).map Prod.fst)).2.length))) c) →
      CheckReach (150 * rem + 1 + b) st
        (specMergeStepQ (h + 1) (cur.drop pos) (if h < CAP_START then allLow.drop lowIdx else allCap.drop capIdx) >>= fun res => cont (nextPre ++ res.1) res.2)
        (costN * rem + c) := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih =>
      intro pos nextLen lowIdx capIdx nextPre st hrem hpos_le hnl_le hnp_len hnp_clean hlow_bd hcap_bd
        hst_pc hst_x8 hst_x9 hst_x19 hst_x20 hst_x21 hst_x22 hst_x23 hst_x24 hst_x25 hst_x27
        hidx_rem hval_rem hidx_pre hval_pre hlow_st hcap_st hcont_st
      by_cases hrem0 : rem = 0
      · subst hrem0
        have hpos_eq : pos = cur.length := by omega
        have hdrop_nil : cur.drop pos = [] := List.drop_eq_nil_of_le (by omega)
        let sBr := execInstrBr st (.BGEU .x8 .x27 0x0110#13)
        have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 338) := by
          have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 cur.length) = false :=
            ck_ult_of_ge (by omega) (by omega) (by omega)
          simp only [sBr, execInstrBr, hst_x8, hst_x27, hst_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
          rw [show signExtend13 0x0110#13 = BitVec.ofNat 64 272 by decide, ck_ofNat_add]
        have hBr_mem : ∀ a, sBr.getMem a = st.getMem a := fun a => getMem_execInstrBr_of_no_write st _ a rfl
        have hBr_reg : ∀ r, sBr.getReg r = st.getReg r := fun r => getReg_execInstrBr_of_ne st _ r (by simp [instrDestReg])
        simp only [hdrop_nil, specMergeStepQ, pure_bind, List.append_nil, Nat.mul_zero, Nat.zero_add]
        rw [hdrop_nil] at hcont_st
        simp only [List.map_nil, octopusStep, List.length_nil, ite_self, Nat.add_zero, List.append_nil] at hcont_st
        apply checkReach_single (.BGEU .x8 .x27 0x0110#13) (by decide) cdm_270 (by simp) st hst_pc rfl
        exact hcont_st nextPre sBr rfl hnp_clean hBr_pc
          ((hBr_reg .x9).trans (by rw [hst_x9, hnp_len]))
          ((hBr_reg .x24).trans hst_x24)
          ((hBr_reg .x25).trans hst_x25)
          (fun r _ => hBr_reg r)
          (fun i hi => (hBr_mem _).trans (hidx_pre i (by omega)))
          (fun i hi => (read_digest_congr sBr st _ (by unfold SCRATCH_VAL; omega) (fun _ _ => hBr_mem _)).trans (hval_pre i (by omega)))
          (fun a _ _ => hBr_mem _)
      · have hpos_lt : pos < cur.length := by omega
        let u := cur[pos].1
        let vu := cur[pos].2
        have hu_lt : u < 2 ^ (DEPTH - h) := hcur_lt cur[pos] (List.getElem_mem hpos_lt)
        have hu_lt64 : u < 2 ^ 64 := lt_trans hu_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show DEPTH - h ≤ 24 by rw [hD]; omega)) (by decide))
        have hvu_clean : vu.extractLsb' 248 8 = 0#8 := hcur_clean cur[pos] (List.getElem_mem hpos_lt)
        -- Shared suffix helper from pc = 304 (`ck_parent_hash_spec` + `checkBlk_323_336` + `337: JAL x0 270`)
        have hsuffix : ∀ (s304 : MachineState) (Lptr Rptr pos' lowIdx' capIdx' : Nat) (Ldig Rdig : Digest),
            pos < pos' → pos' ≤ cur.length → nextLen + 1 ≤ pos' →
            Lptr % 8 = 0 → Lptr + 32 ≤ MEMORY_BYTES →
            Rptr % 8 = 0 → Rptr + 32 ≤ MEMORY_BYTES →
            (∀ j < 4, ∀ k < 8, BitVec.ofNat 64 (Lptr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) →
            (∀ j < 4, ∀ k < 8, BitVec.ofNat 64 (Rptr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) →
            readBuffer s304 Lptr 32 = Ldig → readBuffer s304 Rptr 32 = Rdig →
            Ldig.extractLsb' 248 8 = 0#8 → Rdig.extractLsb' 248 8 = 0#8 →
            lowIdx' + (if h < CAP_START then (octopusStep ((cur.drop pos').map Prod.fst)).2.length else 0) ≤ allLow.length →
            capIdx' + (if h < CAP_START then 0 else (octopusStep ((cur.drop pos').map Prod.fst)).2.length) ≤ allCap.length →
            (octopusStep ((cur.drop pos).map Prod.fst)).1 = u / 2 :: (octopusStep ((cur.drop pos').map Prod.fst)).1 →
            (if h < CAP_START then lowIdx + (octopusStep ((cur.drop pos).map Prod.fst)).2.length else lowIdx) =
              (if h < CAP_START then lowIdx' + (octopusStep ((cur.drop pos').map Prod.fst)).2.length else lowIdx') →
            (if h < CAP_START then capIdx else capIdx + (octopusStep ((cur.drop pos).map Prod.fst)).2.length) =
              (if h < CAP_START then capIdx' else capIdx' + (octopusStep ((cur.drop pos').map Prod.fst)).2.length) →
            s304.pc = BitVec.ofNat 64 (0x1000 + 4 * 304) →
            s304.getReg .x8 = BitVec.ofNat 64 pos' →
            s304.getReg .x9 = BitVec.ofNat 64 nextLen →
            s304.getReg .x15 = BitVec.ofNat 64 Lptr →
            s304.getReg .x16 = BitVec.ofNat 64 Rptr →
            s304.getReg .x18 = BitVec.ofNat 64 (u / 2) →
            s304.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX →
            s304.getReg .x20 = BitVec.ofNat 64 h →
            s304.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO →
            s304.getReg .x22 = 17#64 →
            s304.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL →
            s304.getReg .x24 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * lowIdx') →
            s304.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * capIdx') →
            s304.getReg .x27 = BitVec.ofNat 64 cur.length →
            (∀ r, r ∈ [.x19, .x20, .x21, .x22, .x23, .x26] → s304.getReg r = st.getReg r) →
            (∀ a, s304.getMem a = st.getMem a) →
            CheckReach (121 + (150 * (cur.length - pos') + 1 + b)) s304
              (do let p ← parentDigestQ (h + 1) Ldig Rdig
                  let (nxt, remS) ← specMergeStepQ (h + 1) (cur.drop pos')
                    (if h < CAP_START then allLow.drop lowIdx' else allCap.drop capIdx')
                  cont (nextPre ++ (u / 2, p) :: nxt) remS)
              (costN + (costN * (cur.length - pos') + c)) := by
          intro s304 Lptr Rptr pos' lowIdx' capIdx' Ldig Rdig hpos_gt hpos'_le hnl'_le
            hL_al hL_rg hR_al hR_rg hL_disj hR_disj hL_rb hR_rb hL_cl hR_cl
            hlow'_bd hcap'_bd hoct_fst hlow_eq hcap_eq
            h304_pc h304_x8 h304_x9 h304_x15 h304_x16 h304_x18 h304_x19 h304_x20 h304_x21 h304_x22 h304_x23 h304_x24 h304_x25 h304_x27
            h304_keep h304_mem
          rw [show 121 + (150 * (cur.length - pos') + 1 + b) = 106 + (checkBlk_323_336.length + (1 + (150 * (cur.length - pos') + 1 + b))) by
            change 121 + _ = 106 + (14 + (1 + _)); omega]
          rw [← hL_rb, ← hR_rb]
          apply ck_parent_hash_spec h hh Lptr Rptr hL_al hL_rg hR_al hR_rg hL_disj hR_disj s304
            h304_pc h304_x15 h304_x16 h304_x20 h304_x21 h304_x22 (by rw [hL_rb]; exact hL_cl) (by rw [hR_rb]; exact hR_cl)
          intro s323 d h323_pc hd_clean h323_io h323_mem_out h323_reg
          let s337 := checkBlk_323_336.foldl execInstrBr s323
          let sJ := execInstrBr s337 (.JAL .x0 0x1ffef4#21)
          have h323_x9 : s323.getReg .x9 = BitVec.ofNat 64 nextLen := (h323_reg .x9 (by decide)).trans h304_x9
          have h323_x18 : s323.getReg .x18 = BitVec.ofNat 64 (u / 2) := (h323_reg .x18 (by decide)).trans h304_x18
          have h323_x19 : s323.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX := (h323_reg .x19 (by decide)).trans h304_x19
          have h323_x21 : s323.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := (h323_reg .x21 (by decide)).trans h304_x21
          have h323_x23 : s323.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL := (h323_reg .x23 (by decide)).trans h304_x23
          have h323_val : ∀ (k : Nat) (hk : k < checkBlk_323_336.length),
              memoryArgumentsValid ((checkBlk_323_336.take k).foldl execInstrBr s323) checkBlk_323_336[k] = true := by
            intro k hk
            simp only [checkBlk_323_336, List.length_cons, List.length_nil] at hk
            interval_cases k
            all_goals try rfl
            · simp only [checkBlk_323_336, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
                List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
                MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                h323_x9, h323_x19, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
                show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
              rw [show SCRATCH_IDX + nextLen * 2 ^ 3 = SCRATCH_IDX + 8 * nextLen by omega]
              exact ck_accessValid_8 _ (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega)
            all_goals
              simp only [checkBlk_323_336, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
                List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
                MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                h323_x9, h323_x21, h323_x23, show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add,
                show signExtend12 0x000#12 = 0 by decide,
                show signExtend12 0x008#12 = BitVec.ofNat 64 8 by decide,
                show signExtend12 0x010#12 = BitVec.ofNat 64 16 by decide,
                show signExtend12 0x018#12 = BitVec.ofNat 64 24 by decide, ck_bv64_add_zero]
              exact ck_accessValid_8 _ (by (try unfold SCRATCH_IO); (try unfold SCRATCH_VAL); omega) (by (try unfold SCRATCH_IO); (try unfold SCRATCH_VAL); omega)
          have h337_pc : s337.pc = BitVec.ofNat 64 (0x1000 + 4 * 337) := by
            rw [pc_foldl_linear checkBlk_323_336 s323 (by decide), h323_pc, ← BitVec.ofNat_add]; rfl
          have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 270) := by
            simp only [sJ, execInstrBr, setPC_pc, h337_pc]
            rw [show signExtend21 0x1ffef4#21 = BitVec.ofNat 64 (2 ^ 64 - 268) by decide, ck_ofNat_add]
            apply BitVec.eq_of_toNat_eq; decide
          have hJ_reg : ∀ r, r ∉ [.x6, .x7, .x9] → sJ.getReg r = s323.getReg r := fun r hr =>
            (ck_getReg_jal_x0 s337 _ r).trans
              (foldl_execInstrBr_getReg_preserved checkBlk_323_336 s323 r
                (reg_not_in_block checkBlk_323_336 [.x6, .x7, .x9] (by decide) r hr))
          have hJ_x9 : sJ.getReg .x9 = BitVec.ofNat 64 (nextLen + 1) := by
            rw [ck_getReg_jal_x0]
            simp only [s337, checkBlk_323_336, List.foldl_cons, List.foldl_nil, execInstrBr,
              MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
              h323_x9, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
          have hJ_mem : ∀ a, sJ.getMem a =
              (((((s323.setMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * nextLen)) (BitVec.ofNat 64 (u / 2))).setMem
                (BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen + 0)) (wordOf256 d 0)).setMem
                (BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen + 8)) (wordOf256 d 1)).setMem
                (BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen + 16)) (wordOf256 d 2)).setMem
                (BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen + 24)) (wordOf256 d 3)).getMem a := by
            intro a
            rw [getMem_execInstrBr_of_no_write s337 _ a rfl]
            let blkPre : List Instr := [.SLLI .x6 .x9 0x03#6, .ADD .x6 .x19 .x6, .SD .x6 .x18 0x000#12,
              .SLLI .x6 .x9 0x05#6, .ADD .x7 .x23 .x6]
            let sPre := blkPre.foldl execInstrBr s323
            let blkCp : List Instr := [.LD .x6 .x21 0x000#12, .SD .x7 .x6 0x000#12,
              .LD .x6 .x21 0x008#12, .SD .x7 .x6 0x008#12,
              .LD .x6 .x21 0x010#12, .SD .x7 .x6 0x010#12,
              .LD .x6 .x21 0x018#12, .SD .x7 .x6 0x018#12]
            have hpre_mem : ∀ x, sPre.getMem x = (s323.setMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * nextLen)) (BitVec.ofNat 64 (u / 2))).getMem x := fun x => by
              simp only [sPre, blkPre, List.foldl_cons, List.foldl_nil, execInstrBr,
                setPC_getMem, setReg_getMem, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                h323_x9, h323_x18, h323_x19, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
                show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
              rw [show SCRATCH_IDX + nextLen * 2 ^ 3 = SCRATCH_IDX + 8 * nextLen by omega]
              exact ck_setMem_getMem_congr (fun y => by simp only [setPC_getMem, setReg_getMem]) _ _ x
            have hpre_x7 : sPre.getReg .x7 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * nextLen) := by
              simp only [sPre, blkPre, List.foldl_cons, List.foldl_nil, execInstrBr,
                MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                h323_x9, h323_x23, show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add]
              exact congrArg (BitVec.ofNat 64) (by omega)
            have hpre_x21 : sPre.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO := by
              simp only [sPre, blkPre, List.foldl_cons, List.foldl_nil, execInstrBr,
                MachineState.getReg_setPC, setMem_getReg, getReg_setReg_if, reduceCtorEq, ↓reduceIte, h323_x21]
            have hs337_eq : s337 = execInstrBr (blkCp.foldl execInstrBr sPre) (.ADDI .x9 .x9 0x001#12) := rfl
            rw [hs337_eq, getMem_execInstrBr_of_no_write _ _ a rfl]
            rw [ck_copy4_io_to_mem sPre (SCRATCH_VAL + 32 * nextLen) d hpre_x7 hpre_x21
              (fun k hk => by
                rw [hpre_mem, MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IO; omega)
                  (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IO SCRATCH_IDX; omega))]
                exact h323_io k hk)
              (fun k1 _ k2 _ => ck_bv64_ne (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_IO SCRATCH_VAL; omega))]
            apply ck_setMem_getMem_congr; intro x1
            apply ck_setMem_getMem_congr; intro x2
            apply ck_setMem_getMem_congr; intro x3
            exact ck_setMem_getMem_congr hpre_mem _ _ x3
          have hJ_mem_out : ∀ a, a < 2 ^ 64 → (a < SCRATCH_IO ∨ SCRATCH_SIB_LOW ≤ a) →
              sJ.getMem (BitVec.ofNat 64 a) = st.getMem (BitVec.ofNat 64 a) := fun a ha hout => by
            rw [hJ_mem]
            repeat rw [MachineState.getMem_setMem_ne (ck_bv64_ne ha (by unfold SCRATCH_VAL; omega)
              (by unfold SCRATCH_IO SCRATCH_VAL SCRATCH_SIB_LOW at *; omega))]
            rw [MachineState.getMem_setMem_ne (ck_bv64_ne ha (by unfold SCRATCH_IDX; omega)
              (by unfold SCRATCH_IO SCRATCH_IDX SCRATCH_SIB_LOW at *; omega)),
              h323_mem_out _ (fun k hk => ck_bv64_ne ha (by unfold SCRATCH_IO; omega)
                (by unfold SCRATCH_IO SCRATCH_SIB_LOW at *; omega)), h304_mem]
          have hJ_cur_val : readBuffer sJ (SCRATCH_VAL + 32 * nextLen) 32 = d := by
            apply ck_readBuffer_32_from_words sJ (SCRATCH_VAL + 32 * nextLen) d (by unfold SCRATCH_VAL; omega)
            intro w hw; rw [hJ_mem]; interval_cases w
            · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega)),
                  MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega)),
                  MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega)),
                  MachineState.getMem_setMem_eq]
            · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega)),
                  MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega)),
                  MachineState.getMem_setMem_eq]
            · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega)),
                  MachineState.getMem_setMem_eq]
            · exact MachineState.getMem_setMem_eq
          apply checkReach_linear checkBlk_323_336 cbm_323_336 (by decide) (by decide) s323 h323_pc h323_val
          apply checkReach_single (.JAL .x0 0x1ffef4#21) (by decide) cdm_337 (by simp) s337 h337_pc rfl
          have hcomp_eq : (specMergeStepQ (h + 1) (cur.drop pos')
                (if h < CAP_START then allLow.drop lowIdx' else allCap.drop capIdx') >>=
                fun res => cont (nextPre ++ (u / 2, d) :: res.1) res.2) =
              (specMergeStepQ (h + 1) (cur.drop pos') (if h < CAP_START then allLow.drop lowIdx' else allCap.drop capIdx') >>=
                fun res => cont ((nextPre ++ [(u / 2, d)]) ++ res.1) res.2) := by
            congr 1; funext res; simp [List.append_assoc]
          rw [hcomp_eq]
          exact ih (cur.length - pos') (by omega) pos' (nextLen + 1) lowIdx' capIdx' (nextPre ++ [(u / 2, d)]) sJ
            rfl hpos'_le hnl'_le (by simp [hnp_len])
            (fun p hp hlt => by simp only [List.mem_append, List.mem_singleton] at hp; rcases hp with hp | rfl; exact hnp_clean p hp hlt; exact hd_clean hlt)
            hlow'_bd hcap'_bd hJ_pc
            ((hJ_reg .x8 (by decide)).trans ((h323_reg .x8 (by decide)).trans h304_x8))
            hJ_x9
            ((hJ_reg .x19 (by decide)).trans h323_x19)
            ((hJ_reg .x20 (by decide)).trans ((h323_reg .x20 (by decide)).trans h304_x20))
            ((hJ_reg .x21 (by decide)).trans h323_x21)
            ((hJ_reg .x22 (by decide)).trans ((h323_reg .x22 (by decide)).trans h304_x22))
            ((hJ_reg .x23 (by decide)).trans h323_x23)
            ((hJ_reg .x24 (by decide)).trans ((h323_reg .x24 (by decide)).trans h304_x24))
            ((hJ_reg .x25 (by decide)).trans ((h323_reg .x25 (by decide)).trans h304_x25))
            ((hJ_reg .x27 (by decide)).trans ((h323_reg .x27 (by decide)).trans h304_x27))
            (fun i hi1 hi2 => by
              rw [hJ_mem]
              repeat rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_VAL; omega)
                (by unfold SCRATCH_IDX SCRATCH_VAL; omega))]
              rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega) (by omega)),
                h323_mem_out _ (fun k hk => ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IO; omega)
                  (by unfold SCRATCH_IO SCRATCH_IDX; omega)), h304_mem]
              exact hidx_rem i (by omega) hi2)
            (fun i hi1 hi2 => (read_digest_congr sJ st _ (by unfold SCRATCH_VAL; omega) (fun w hw => by
              rw [hJ_mem]
              repeat rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega))]
              rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_IDX; omega)
                (by unfold SCRATCH_IDX SCRATCH_VAL; omega)),
                h323_mem_out _ (fun k hk => ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_IO; omega)
                  (by unfold SCRATCH_IO SCRATCH_VAL; omega)), h304_mem])).trans (hval_rem i (by omega) hi2))
            (fun i hi => by
              rw [hJ_mem]
              repeat rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_VAL; omega)
                (by unfold SCRATCH_IDX SCRATCH_VAL; omega))]
              by_cases hie : i = nextLen
              · subst hie
                rw [MachineState.getMem_setMem_eq, List.getElem_append_right (by omega : nextPre.length ≤ i)]
                simp [hnp_len]
              · rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega) (by omega)),
                  h323_mem_out _ (fun k hk => ck_bv64_ne (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IO; omega)
                    (by unfold SCRATCH_IO SCRATCH_IDX; omega)), h304_mem,
                  List.getElem_append_left (by omega : i < nextPre.length)]
                exact hidx_pre i (by omega))
            (fun i hi => by
              by_cases hie : i = nextLen
              · subst hie
                rw [hJ_cur_val, List.getElem_append_right (by omega : nextPre.length ≤ i)]
                simp [hnp_len]
              · rw [List.getElem_append_left (by omega : i < nextPre.length)]
                refine (read_digest_congr sJ st _ (by unfold SCRATCH_VAL; omega) (fun w hw => by
                  rw [hJ_mem]
                  repeat rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega) (by omega))]
                  rw [MachineState.getMem_setMem_ne (ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_IDX; omega)
                    (by unfold SCRATCH_IDX SCRATCH_VAL; omega)),
                    h323_mem_out _ (fun k hk => ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_IO; omega)
                      (by unfold SCRATCH_IO SCRATCH_VAL; omega)), h304_mem])).trans (hval_pre i (by omega)))
            (fun s hs => (read_digest_congr sJ st _ (by unfold SCRATCH_SIB_LOW; omega)
              (fun w hw => hJ_mem_out _ (by unfold SCRATCH_SIB_LOW; omega) (Or.inr (by omega)))).trans (hlow_st s hs))
            (fun s hs => (read_digest_congr sJ st _ (by unfold SCRATCH_SIB_CAP; omega)
              (fun w hw => hJ_mem_out _ (by unfold SCRATCH_SIB_CAP; omega) (Or.inr (by unfold SCRATCH_SIB_LOW SCRATCH_SIB_CAP; omega)))).trans (hcap_st s hs))
            (fun nxt s' hnxt_fst hnxt_cl hpc' hx9' hx24' hx25' hreg' hidx' hval' hmem' => by
              have hfst_eq : nextPre.map Prod.fst ++ (octopusStep ((cur.drop pos).map Prod.fst)).1 =
                  (nextPre ++ [(u / 2, d)]).map Prod.fst ++ (octopusStep ((cur.drop pos').map Prod.fst)).1 := by
                rw [hoct_fst, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
              have hrem_eq : (if h < CAP_START then allLow.drop (lowIdx' + (octopusStep ((cur.drop pos').map Prod.fst)).2.length)
                    else allCap.drop (capIdx' + (octopusStep ((cur.drop pos').map Prod.fst)).2.length)) =
                  (if h < CAP_START then allLow.drop (lowIdx + (octopusStep ((cur.drop pos).map Prod.fst)).2.length)
                    else allCap.drop (capIdx + (octopusStep ((cur.drop pos).map Prod.fst)).2.length)) := by
                by_cases hc : h < CAP_START
                · simp only [hc, ↓reduceIte] at hlow_eq ⊢; rw [hlow_eq]
                · simp only [hc, ↓reduceIte] at hcap_eq ⊢; rw [hcap_eq]
              rw [hrem_eq]
              exact hcont_st nxt s' (hnxt_fst.trans hfst_eq.symm) hnxt_cl hpc' hx9'
                (by
                  rw [hx24']
                  by_cases hc : h < CAP_START
                  · simp only [hc, ↓reduceIte] at hlow_eq ⊢; rw [hlow_eq]
                  · simp only [hc, ↓reduceIte, Nat.add_zero] at hlow_eq ⊢; rw [hlow_eq])
                (by
                  rw [hx25']
                  by_cases hc : h < CAP_START
                  · simp only [hc, ↓reduceIte, Nat.add_zero] at hcap_eq ⊢; rw [hcap_eq]
                  · simp only [hc, ↓reduceIte] at hcap_eq ⊢; rw [hcap_eq])
                (fun r hr => (hreg' r hr).trans ((hJ_reg r (by
                  rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]])).trans
                  ((h323_reg r (ck_mem_subset _ _ (by decide) hr)).trans (h304_keep r hr))))
                hidx' hval'
                (fun a ha hout => (hmem' a ha hout).trans (hJ_mem_out a ha hout)))
        -- Unpaired helper from pc = 288
        have hunpaired : ∀ (s288 : MachineState),
            ((cur.drop (pos + 1) = [] ∨ ∃ v vv r', cur.drop (pos + 1) = (v, vv) :: r' ∧ ¬ (u % 2 = 0 ∧ v = u + 1))) →
            s288.pc = BitVec.ofNat 64 (0x1000 + 4 * 288) →
            s288.getReg .x7 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * pos) →
            s288.getReg .x8 = BitVec.ofNat 64 pos →
            s288.getReg .x9 = BitVec.ofNat 64 nextLen →
            s288.getReg .x12 = BitVec.ofNat 64 u →
            s288.getReg .x18 = BitVec.ofNat 64 (u / 2) →
            s288.getReg .x24 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * lowIdx) →
            s288.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * capIdx) →
            s288.getReg .x27 = BitVec.ofNat 64 cur.length →
            (∀ r, r ∈ [.x19, .x20, .x21, .x22, .x23, .x26] → s288.getReg r = st.getReg r) →
            (∀ a, s288.getMem a = st.getMem a) →
            CheckReach (133 + (150 * (cur.length - (pos + 1)) + 1 + b)) s288
              (specMergeStepQ (h + 1) (cur.drop pos) (if h < CAP_START then allLow.drop lowIdx else allCap.drop capIdx) >>= fun res => cont (nextPre ++ res.1) res.2)
              (costN * rem + c) := by
          intro s288 hunp h288_pc h288_x7 h288_x8 h288_x9 h288_x12 h288_x18 h288_x24 h288_x25 h288_x27 h288_keep h288_mem
          have hdrop_pos : cur.drop pos = (u, vu) :: cur.drop (pos + 1) := by
            rw [List.drop_eq_getElem_cons hpos_lt]
          have hoct_unp : octopusStep ((cur.drop pos).map Prod.fst) =
              (u / 2 :: (octopusStep ((cur.drop (pos + 1)).map Prod.fst)).1,
               (u ^^^ 1) :: (octopusStep ((cur.drop (pos + 1)).map Prod.fst)).2) := by
            rw [hdrop_pos, List.map_cons]
            exact octopusStep_unpaired u ((cur.drop (pos + 1)).map Prod.fst) (by
              rcases hunp with hnil | ⟨v, vv, r', hcons, hnot⟩
              · left; simp [hnil]
              · right; exact ⟨v, r'.map Prod.fst, by simp [hcons], hnot⟩)
          have hoct_fst : (octopusStep ((cur.drop pos).map Prod.fst)).1 = u / 2 :: (octopusStep ((cur.drop (pos + 1)).map Prod.fst)).1 := by
            rw [hoct_unp]
          have hoct_snd_len : (octopusStep ((cur.drop pos).map Prod.fst)).2.length =
              (octopusStep ((cur.drop (pos + 1)).map Prod.fst)).2.length + 1 := by
            rw [hoct_unp]; simp
          -- Helper from pc = 295 given sibling pointer `sibPtr` and digest `sDig`
          have h295_cont : ∀ (s295 : MachineState) (sibPtr lowIdx' capIdx' : Nat) (sDig : Digest),
              sibPtr % 8 = 0 → sibPtr + 32 ≤ MEMORY_BYTES →
              (∀ j < 4, ∀ k < 8, BitVec.ofNat 64 (sibPtr + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k)) →
              readBuffer s295 sibPtr 32 = sDig → sDig.extractLsb' 248 8 = 0#8 →
              lowIdx' + (if h < CAP_START then (octopusStep ((cur.drop (pos + 1)).map Prod.fst)).2.length else 0) ≤ allLow.length →
              capIdx' + (if h < CAP_START then 0 else (octopusStep ((cur.drop (pos + 1)).map Prod.fst)).2.length) ≤ allCap.length →
              (if h < CAP_START then lowIdx + (octopusStep ((cur.drop pos).map Prod.fst)).2.length else lowIdx) =
                (if h < CAP_START then lowIdx' + (octopusStep ((cur.drop (pos + 1)).map Prod.fst)).2.length else lowIdx') →
              (if h < CAP_START then capIdx else capIdx + (octopusStep ((cur.drop pos).map Prod.fst)).2.length) =
                (if h < CAP_START then capIdx' else capIdx' + (octopusStep ((cur.drop (pos + 1)).map Prod.fst)).2.length) →
              (if h < CAP_START then allLow.drop lowIdx else allCap.drop capIdx) =
                sDig :: (if h < CAP_START then allLow.drop lowIdx' else allCap.drop capIdx') →
              s295.pc = BitVec.ofNat 64 (0x1000 + 4 * 295) →
              s295.getReg .x7 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * pos) →
              s295.getReg .x8 = BitVec.ofNat 64 pos →
              s295.getReg .x9 = BitVec.ofNat 64 nextLen →
              s295.getReg .x11 = BitVec.ofNat 64 sibPtr →
              s295.getReg .x12 = BitVec.ofNat 64 u →
              s295.getReg .x18 = BitVec.ofNat 64 (u / 2) →
              s295.getReg .x24 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * lowIdx') →
              s295.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * capIdx') →
              s295.getReg .x27 = BitVec.ofNat 64 cur.length →
              (∀ r, r ∈ [.x19, .x20, .x21, .x22, .x23, .x26] → s295.getReg r = st.getReg r) →
              (∀ a, s295.getMem a = st.getMem a) →
              CheckReach (127 + (150 * (cur.length - (pos + 1)) + 1 + b)) s295
                (specMergeStepQ (h + 1) (cur.drop pos) (if h < CAP_START then allLow.drop lowIdx else allCap.drop capIdx) >>= fun res => cont (nextPre ++ res.1) res.2)
                (costN * rem + c) := by
            intro s295 sibPtr lowIdx' capIdx' sDig hsib_al hsib_rg hsib_disj hsib_rb hsib_cl
              hlow'_bd hcap'_bd hlow_eq hcap_eq hsibs_cons
              h295_pc h295_x7 h295_x8 h295_x9 h295_x11 h295_x12 h295_x18 h295_x24 h295_x25 h295_x27 h295_keep h295_mem
            rw [hdrop_pos, hsibs_cons, specMergeStepQ_unpaired (h + 1) u vu sDig _ _ hunp]
            simp only [bind_assoc, pure_bind]
            have hcost_eq : costN * rem + c = costN + (costN * (cur.length - (pos + 1)) + c) := by
              rw [show rem = (cur.length - (pos + 1)) + 1 by omega, Nat.mul_succ]; omega
            rw [hcost_eq]
            let s296 := execInstrBr s295 (.ANDI .x10 .x12 0x001#12)
            let sBr2 := execInstrBr s296 (.BNE .x10 .x0 0x0014#13)
            have h296_pc : s296.pc = BitVec.ofNat 64 (0x1000 + 4 * 296) := by simp only [s296, execInstrBr, setPC_pc, h295_pc, pc_add_4]
            have h296_x10 : s296.getReg .x10 = BitVec.ofNat 64 (u % 2) := by
              simp only [s296, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                h295_x12, show signExtend12 0x001#12 = 1#64 by decide, ck_and_1 u hu_lt64]
            have hBr2_reg : ∀ r, r ≠ .x10 → sBr2.getReg r = s295.getReg r := fun r hr =>
              (getReg_execInstrBr_of_ne s296 _ r (by simp [instrDestReg])).trans
                (getReg_execInstrBr_of_ne s295 _ r (by simp [instrDestReg, hr.symm]))
            have hBr2_mem : ∀ a, sBr2.getMem a = st.getMem a := fun a =>
              (getMem_execInstrBr_of_no_write s296 _ a rfl).trans ((getMem_execInstrBr_of_no_write s295 _ a rfl).trans (h295_mem a))
            have hvu_disj : ∀ j < 4, ∀ k < 8, BitVec.ofNat 64 (SCRATCH_VAL + 32 * pos + 8 * j) ≠ BitVec.ofNat 64 (SCRATCH_IO + 8 * k) :=
              fun j hj k hk => ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO SCRATCH_VAL; omega)
            rw [show 127 + (150 * (cur.length - (pos + 1)) + 1 + b) = 1 + (1 + (4 + (121 + (150 * (cur.length - (pos + 1)) + 1 + b)))) by omega]
            apply checkReach_single (.ANDI .x10 .x12 0x001#12) (by decide) cdm_295 (by simp) s295 h295_pc rfl
            apply checkReach_single (.BNE .x10 .x0 0x0014#13) (by decide) cdm_296 (by simp) s296 h296_pc rfl
            by_cases heven : u % 2 = 0
            · simp only [heven, ↓reduceIte]
              have hBr2_pc : sBr2.pc = BitVec.ofNat 64 (0x1000 + 4 * 297) := by
                have h10 : s296.getReg .x10 = 0#64 := by rw [h296_x10, heven]
                simp only [sBr2, execInstrBr, h10, getReg_x0, h296_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
              let s300 := checkBlk_297_299.foldl execInstrBr sBr2
              let s304 := execInstrBr s300 (.JAL .x0 0x000010#21)
              have h300_pc : s300.pc = BitVec.ofNat 64 (0x1000 + 4 * 300) := by
                rw [pc_foldl_linear checkBlk_297_299 sBr2 (by decide), hBr2_pc, ← BitVec.ofNat_add]; rfl
              have h304_pc : s304.pc = BitVec.ofNat 64 (0x1000 + 4 * 304) := by
                simp only [s304, execInstrBr, setPC_pc, h300_pc]
                rw [show signExtend21 0x000010#21 = BitVec.ofNat 64 16 by decide, ck_ofNat_add]
              have h304_mem : ∀ a, s304.getMem a = st.getMem a := fun a =>
                (getMem_execInstrBr_of_no_write s300 _ a rfl).trans
                  ((foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_297_299 sBr2 a (by decide) (by simp)).trans (hBr2_mem a))
              have h304_reg : ∀ r, r ∉ [.x8, .x15, .x16] → s304.getReg r = sBr2.getReg r := fun r hr =>
                (ck_getReg_jal_x0 s300 _ r).trans
                  (foldl_execInstrBr_getReg_preserved checkBlk_297_299 sBr2 r
                    (reg_not_in_block checkBlk_297_299 [.x8, .x15, .x16] (by decide) r hr))
              have h304_init : s304.getReg .x15 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * pos) ∧
                  s304.getReg .x16 = BitVec.ofNat 64 sibPtr ∧
                  s304.getReg .x8 = BitVec.ofNat 64 (pos + 1) := by
                have hx7b : sBr2.getReg .x7 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * pos) := (hBr2_reg .x7 (by decide)).trans h295_x7
                have hx11b : sBr2.getReg .x11 = BitVec.ofNat 64 sibPtr := (hBr2_reg .x11 (by decide)).trans h295_x11
                have hx8b : sBr2.getReg .x8 = BitVec.ofNat 64 pos := (hBr2_reg .x8 (by decide)).trans h295_x8
                refine ⟨?_, ?_, ?_⟩
                all_goals
                  rw [ck_getReg_jal_x0]
                  simp only [s300, checkBlk_297_299, List.foldl_cons, List.foldl_nil, execInstrBr,
                    MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                    hx7b, hx11b, hx8b, show signExtend12 0x000#12 = 0 by decide,
                    show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_bv64_add_zero, ck_ofNat_add]
              rw [show (4 : Nat) + (121 + (150 * (cur.length - (pos + 1)) + 1 + b)) = checkBlk_297_299.length + (1 + (121 + (150 * (cur.length - (pos + 1)) + 1 + b))) by
                change 4 + _ = 3 + (1 + _); omega]
              apply checkReach_linear checkBlk_297_299 cbm_297_299 (by decide) (by decide) sBr2 hBr2_pc
                (fun i hi => by simp only [checkBlk_297_299, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
              apply checkReach_single (.JAL .x0 0x000010#21) (by decide) cdm_300 (by simp) s300 h300_pc rfl
              exact hsuffix s304 (SCRATCH_VAL + 32 * pos) sibPtr (pos + 1) lowIdx' capIdx' vu sDig
                (by omega) (by omega) (by omega) (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega)
                hsib_al hsib_rg hvu_disj hsib_disj
                ((read_digest_congr s304 st _ (by unfold SCRATCH_VAL; omega) (fun _ _ => h304_mem _)).trans (hval_rem pos le_rfl hpos_lt))
                ((read_digest_congr s304 s295 _ hsib_al (fun _ _ => (h304_mem _).trans (h295_mem _).symm)).trans hsib_rb)
                hvu_clean hsib_cl hlow'_bd hcap'_bd hoct_fst hlow_eq hcap_eq h304_pc
                h304_init.2.2 ((h304_reg .x9 (by decide)).trans ((hBr2_reg .x9 (by decide)).trans h295_x9))
                h304_init.1 h304_init.2.1
                ((h304_reg .x18 (by decide)).trans ((hBr2_reg .x18 (by decide)).trans h295_x18))
                ((h304_reg .x19 (by decide)).trans ((hBr2_reg .x19 (by decide)).trans ((h295_keep .x19 (by decide)).trans hst_x19)))
                ((h304_reg .x20 (by decide)).trans ((hBr2_reg .x20 (by decide)).trans ((h295_keep .x20 (by decide)).trans hst_x20)))
                ((h304_reg .x21 (by decide)).trans ((hBr2_reg .x21 (by decide)).trans ((h295_keep .x21 (by decide)).trans hst_x21)))
                ((h304_reg .x22 (by decide)).trans ((hBr2_reg .x22 (by decide)).trans ((h295_keep .x22 (by decide)).trans hst_x22)))
                ((h304_reg .x23 (by decide)).trans ((hBr2_reg .x23 (by decide)).trans ((h295_keep .x23 (by decide)).trans hst_x23)))
                ((h304_reg .x24 (by decide)).trans ((hBr2_reg .x24 (by decide)).trans h295_x24))
                ((h304_reg .x25 (by decide)).trans ((hBr2_reg .x25 (by decide)).trans h295_x25))
                ((h304_reg .x27 (by decide)).trans ((hBr2_reg .x27 (by decide)).trans h295_x27))
                (fun r hr => (h304_reg r (by
                  rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]])).trans
                  ((hBr2_reg r (by
                    rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]])).trans (h295_keep r hr)))
                h304_mem
            · simp only [heven, ↓reduceIte]
              have hBr2_pc : sBr2.pc = BitVec.ofNat 64 (0x1000 + 4 * 301) := by
                have hneq : (BitVec.ofNat 64 (u % 2) != 0#64) = true := by
                  simp only [bne_iff_ne]; exact ck_bv64_ne (by omega) (by decide) heven
                simp only [sBr2, execInstrBr, h296_x10, getReg_x0, h296_pc, hneq, ↓reduceIte, setPC_pc]
                rw [show signExtend13 0x0014#13 = BitVec.ofNat 64 20 by decide, ck_ofNat_add]
              let s304 := checkBlk_301_303.foldl execInstrBr sBr2
              have h304_pc : s304.pc = BitVec.ofNat 64 (0x1000 + 4 * 304) := by
                rw [pc_foldl_linear checkBlk_301_303 sBr2 (by decide), hBr2_pc, ← BitVec.ofNat_add]; rfl
              have h304_mem : ∀ a, s304.getMem a = st.getMem a := fun a =>
                (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_301_303 sBr2 a (by decide) (by simp)).trans (hBr2_mem a)
              have h304_reg : ∀ r, r ∉ [.x8, .x15, .x16] → s304.getReg r = sBr2.getReg r := fun r hr =>
                foldl_execInstrBr_getReg_preserved checkBlk_301_303 sBr2 r
                  (reg_not_in_block checkBlk_301_303 [.x8, .x15, .x16] (by decide) r hr)
              have h304_init : s304.getReg .x15 = BitVec.ofNat 64 sibPtr ∧
                  s304.getReg .x16 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * pos) ∧
                  s304.getReg .x8 = BitVec.ofNat 64 (pos + 1) := by
                have hx7b : sBr2.getReg .x7 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * pos) := (hBr2_reg .x7 (by decide)).trans h295_x7
                have hx11b : sBr2.getReg .x11 = BitVec.ofNat 64 sibPtr := (hBr2_reg .x11 (by decide)).trans h295_x11
                have hx8b : sBr2.getReg .x8 = BitVec.ofNat 64 pos := (hBr2_reg .x8 (by decide)).trans h295_x8
                refine ⟨?_, ?_, ?_⟩
                all_goals
                  simp only [s304, checkBlk_301_303, List.foldl_cons, List.foldl_nil, execInstrBr,
                    MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                    hx7b, hx11b, hx8b, show signExtend12 0x000#12 = 0 by decide,
                    show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_bv64_add_zero, ck_ofNat_add]
              refine checkReach_mono (b1 := checkBlk_301_303.length + (121 + (150 * (cur.length - (pos + 1)) + 1 + b))) ?_
                (by change 3 + _ ≤ 4 + _; omega) le_rfl
              apply checkReach_linear checkBlk_301_303 cbm_301_303 (by decide) (by decide) sBr2 hBr2_pc
                (fun i hi => by simp only [checkBlk_301_303, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
              exact hsuffix s304 sibPtr (SCRATCH_VAL + 32 * pos) (pos + 1) lowIdx' capIdx' sDig vu
                (by omega) (by omega) (by omega) hsib_al hsib_rg (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega)
                hsib_disj hvu_disj
                ((read_digest_congr s304 s295 _ hsib_al (fun _ _ => (h304_mem _).trans (h295_mem _).symm)).trans hsib_rb)
                ((read_digest_congr s304 st _ (by unfold SCRATCH_VAL; omega) (fun _ _ => h304_mem _)).trans (hval_rem pos le_rfl hpos_lt))
                hsib_cl hvu_clean hlow'_bd hcap'_bd hoct_fst hlow_eq hcap_eq h304_pc
                h304_init.2.2 ((h304_reg .x9 (by decide)).trans ((hBr2_reg .x9 (by decide)).trans h295_x9))
                h304_init.1 h304_init.2.1
                ((h304_reg .x18 (by decide)).trans ((hBr2_reg .x18 (by decide)).trans h295_x18))
                ((h304_reg .x19 (by decide)).trans ((hBr2_reg .x19 (by decide)).trans ((h295_keep .x19 (by decide)).trans hst_x19)))
                ((h304_reg .x20 (by decide)).trans ((hBr2_reg .x20 (by decide)).trans ((h295_keep .x20 (by decide)).trans hst_x20)))
                ((h304_reg .x21 (by decide)).trans ((hBr2_reg .x21 (by decide)).trans ((h295_keep .x21 (by decide)).trans hst_x21)))
                ((h304_reg .x22 (by decide)).trans ((hBr2_reg .x22 (by decide)).trans ((h295_keep .x22 (by decide)).trans hst_x22)))
                ((h304_reg .x23 (by decide)).trans ((hBr2_reg .x23 (by decide)).trans ((h295_keep .x23 (by decide)).trans hst_x23)))
                ((h304_reg .x24 (by decide)).trans ((hBr2_reg .x24 (by decide)).trans h295_x24))
                ((h304_reg .x25 (by decide)).trans ((hBr2_reg .x25 (by decide)).trans h295_x25))
                ((h304_reg .x27 (by decide)).trans ((hBr2_reg .x27 (by decide)).trans h295_x27))
                (fun r hr => (h304_reg r (by
                  rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]])).trans
                  ((hBr2_reg r (by
                    rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]])).trans (h295_keep r hr)))
                h304_mem
          -- Execute `288..294` to select low vs cap sibling pointer
          let s289 := execInstrBr s288 (.ADDI .x10 .x0 0x011#12)
          let sBr1 := execInstrBr s289 (.BGEU .x20 .x10 0x0010#13)
          have h289_pc : s289.pc = BitVec.ofNat 64 (0x1000 + 4 * 289) := by simp only [s289, execInstrBr, setPC_pc, h288_pc, pc_add_4]
          have h289_x10 : s289.getReg .x10 = 17#64 := by
            simp only [s289, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
              show signExtend12 0x011#12 = 17#64 by decide, ck_bv64_zero64_add]
          have h289_x20 : s289.getReg .x20 = BitVec.ofNat 64 h :=
            (getReg_execInstrBr_of_ne s288 _ .x20 (by decide)).trans ((h288_keep .x20 (by decide)).trans hst_x20)
          have hBr1_reg : ∀ r, r ≠ .x10 → sBr1.getReg r = s288.getReg r := fun r hr =>
            (getReg_execInstrBr_of_ne s289 _ r (by simp [instrDestReg])).trans
              (getReg_execInstrBr_of_ne s288 _ r (by simp [instrDestReg, hr.symm]))
          have hBr1_mem : ∀ a, sBr1.getMem a = st.getMem a := fun a =>
            (getMem_execInstrBr_of_no_write s289 _ a rfl).trans ((getMem_execInstrBr_of_no_write s288 _ a rfl).trans (h288_mem a))
          rw [show 133 + (150 * (cur.length - (pos + 1)) + 1 + b) = 1 + (1 + (4 + (127 + (150 * (cur.length - (pos + 1)) + 1 + b)))) by omega]
          apply checkReach_single (.ADDI .x10 .x0 0x011#12) (by decide) cdm_288 (by simp) s288 h288_pc rfl
          apply checkReach_single (.BGEU .x20 .x10 0x0010#13) (by decide) cdm_289 (by simp) s289 h289_pc rfl
          by_cases hcap : h < CAP_START
          · have hlow_lt_all : lowIdx < allLow.length := by simp only [hcap, ↓reduceIte, hoct_snd_len] at hlow_bd; omega
            have hBr1_pc : sBr1.pc = BitVec.ofNat 64 (0x1000 + 4 * 290) := by
              have hult : BitVec.ult (BitVec.ofNat 64 h) 17#64 = true := ck_ult_of_lt (by omega) (by decide) (by omega)
              simp only [sBr1, execInstrBr, h289_x20, h289_x10, h289_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
            let s292 := checkBlk_290_291.foldl execInstrBr sBr1
            let s295 := execInstrBr s292 (.JAL .x0 0x00000c#21)
            have h292_pc : s292.pc = BitVec.ofNat 64 (0x1000 + 4 * 292) := by
              rw [pc_foldl_linear checkBlk_290_291 sBr1 (by decide), hBr1_pc, ← BitVec.ofNat_add]; rfl
            have h295_pc : s295.pc = BitVec.ofNat 64 (0x1000 + 4 * 295) := by
              simp only [s295, execInstrBr, setPC_pc, h292_pc]
              rw [show signExtend21 0x00000c#21 = BitVec.ofNat 64 12 by decide, ck_ofNat_add]
            have h295_mem : ∀ a, s295.getMem a = st.getMem a := fun a =>
              (getMem_execInstrBr_of_no_write s292 _ a rfl).trans
                ((foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_290_291 sBr1 a (by decide) (by simp)).trans (hBr1_mem a))
            have h295_reg : ∀ r, r ∉ [.x11, .x24] → s295.getReg r = sBr1.getReg r := fun r hr =>
              (ck_getReg_jal_x0 s292 _ r).trans
                (foldl_execInstrBr_getReg_preserved checkBlk_290_291 sBr1 r
                  (reg_not_in_block checkBlk_290_291 [.x11, .x24] (by decide) r hr))
            have h295_x11 : s295.getReg .x11 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * lowIdx) := by
              rw [ck_getReg_jal_x0]
              have h24 : sBr1.getReg .x24 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * lowIdx) := (hBr1_reg .x24 (by decide)).trans h288_x24
              simp only [s292, checkBlk_290_291, List.foldl_cons, List.foldl_nil, execInstrBr,
                MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                h24, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
            have h295_x24 : s295.getReg .x24 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * (lowIdx + 1)) := by
              rw [ck_getReg_jal_x0]
              have h24 : sBr1.getReg .x24 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * lowIdx) := (hBr1_reg .x24 (by decide)).trans h288_x24
              simp only [s292, checkBlk_290_291, List.foldl_cons, List.foldl_nil, execInstrBr,
                MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                h24, show signExtend12 0x020#12 = BitVec.ofNat 64 32 by decide, ck_ofNat_add]
              exact congrArg (BitVec.ofNat 64) (by omega)
            refine checkReach_mono (b1 := checkBlk_290_291.length + (1 + (127 + (150 * (cur.length - (pos + 1)) + 1 + b)))) ?_
              (by change 2 + (1 + _) ≤ 4 + _; omega) le_rfl
            apply checkReach_linear checkBlk_290_291 cbm_290_291 (by decide) (by decide) sBr1 hBr1_pc
              (fun i hi => by simp only [checkBlk_290_291, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
            apply checkReach_single (.JAL .x0 0x00000c#21) (by decide) cdm_292 (by simp) s292 h292_pc rfl
            exact h295_cont s295 (SCRATCH_SIB_LOW + 32 * lowIdx) (lowIdx + 1) capIdx (allLow[lowIdx]'hlow_lt_all)
              (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_SIB_LOW; omega)
              (fun j hj k hk => ck_bv64_ne (by unfold SCRATCH_SIB_LOW; omega) (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO SCRATCH_SIB_LOW; omega))
              ((read_digest_congr s295 st _ (by unfold SCRATCH_SIB_LOW; omega) (fun _ _ => h295_mem _)).trans (hlow_st lowIdx hlow_lt_all))
              (hlow_clean _ (List.getElem_mem hlow_lt_all))
              (by simp only [hcap, ↓reduceIte, hoct_snd_len] at hlow_bd ⊢; omega)
              (by simp only [hcap, ↓reduceIte] at hcap_bd ⊢; omega)
              (by simp only [hcap, ↓reduceIte, hoct_snd_len]; omega)
              (by simp only [hcap, ↓reduceIte])
              (by simp only [hcap, ↓reduceIte, List.drop_eq_getElem_cons hlow_lt_all])
              h295_pc
              ((h295_reg .x7 (by decide)).trans ((hBr1_reg .x7 (by decide)).trans h288_x7))
              ((h295_reg .x8 (by decide)).trans ((hBr1_reg .x8 (by decide)).trans h288_x8))
              ((h295_reg .x9 (by decide)).trans ((hBr1_reg .x9 (by decide)).trans h288_x9))
              h295_x11
              ((h295_reg .x12 (by decide)).trans ((hBr1_reg .x12 (by decide)).trans h288_x12))
              ((h295_reg .x18 (by decide)).trans ((hBr1_reg .x18 (by decide)).trans h288_x18))
              h295_x24
              ((h295_reg .x25 (by decide)).trans ((hBr1_reg .x25 (by decide)).trans h288_x25))
              ((h295_reg .x27 (by decide)).trans ((hBr1_reg .x27 (by decide)).trans h288_x27))
              (fun r hr => (h295_reg r (by
                rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]])).trans
                ((hBr1_reg r (by
                  rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]])).trans (h288_keep r hr)))
              h295_mem
          · have hcap_lt_all : capIdx < allCap.length := by simp only [hcap, ↓reduceIte, hoct_snd_len] at hcap_bd; omega
            have hBr1_pc : sBr1.pc = BitVec.ofNat 64 (0x1000 + 4 * 293) := by
              have hult : BitVec.ult (BitVec.ofNat 64 h) 17#64 = false := ck_ult_of_ge (by omega) (by decide) (by omega)
              simp only [sBr1, execInstrBr, h289_x20, h289_x10, h289_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
              rw [show signExtend13 0x0010#13 = BitVec.ofNat 64 16 by decide, ck_ofNat_add]
            let s295 := checkBlk_293_294.foldl execInstrBr sBr1
            have h295_pc : s295.pc = BitVec.ofNat 64 (0x1000 + 4 * 295) := by
              rw [pc_foldl_linear checkBlk_293_294 sBr1 (by decide), hBr1_pc, ← BitVec.ofNat_add]; rfl
            have h295_mem : ∀ a, s295.getMem a = st.getMem a := fun a =>
              (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_293_294 sBr1 a (by decide) (by simp)).trans (hBr1_mem a)
            have h295_reg : ∀ r, r ∉ [.x11, .x25] → s295.getReg r = sBr1.getReg r := fun r hr =>
              foldl_execInstrBr_getReg_preserved checkBlk_293_294 sBr1 r
                (reg_not_in_block checkBlk_293_294 [.x11, .x25] (by decide) r hr)
            have h295_x11 : s295.getReg .x11 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * capIdx) := by
              have h25 : sBr1.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * capIdx) := (hBr1_reg .x25 (by decide)).trans h288_x25
              simp only [s295, checkBlk_293_294, List.foldl_cons, List.foldl_nil, execInstrBr,
                MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                h25, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
            have h295_x25 : s295.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * (capIdx + 1)) := by
              have h25 : sBr1.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * capIdx) := (hBr1_reg .x25 (by decide)).trans h288_x25
              simp only [s295, checkBlk_293_294, List.foldl_cons, List.foldl_nil, execInstrBr,
                MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                h25, show signExtend12 0x020#12 = BitVec.ofNat 64 32 by decide, ck_ofNat_add]
              exact congrArg (BitVec.ofNat 64) (by omega)
            refine checkReach_mono (b1 := checkBlk_293_294.length + (127 + (150 * (cur.length - (pos + 1)) + 1 + b))) ?_
              (by change 2 + _ ≤ 4 + _; omega) le_rfl
            apply checkReach_linear checkBlk_293_294 cbm_293_294 (by decide) (by decide) sBr1 hBr1_pc
              (fun i hi => by simp only [checkBlk_293_294, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
            exact h295_cont s295 (SCRATCH_SIB_CAP + 32 * capIdx) lowIdx (capIdx + 1) (allCap[capIdx]'hcap_lt_all)
              (by unfold SCRATCH_SIB_CAP; omega) (by unfold SCRATCH_SIB_CAP; omega)
              (fun j hj k hk => ck_bv64_ne (by unfold SCRATCH_SIB_CAP; omega) (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO SCRATCH_SIB_CAP; omega))
              ((read_digest_congr s295 st _ (by unfold SCRATCH_SIB_CAP; omega) (fun _ _ => h295_mem _)).trans (hcap_st capIdx hcap_lt_all))
              (hcap_clean _ (List.getElem_mem hcap_lt_all))
              (by simp only [hcap, ↓reduceIte] at hlow_bd ⊢; omega)
              (by simp only [hcap, ↓reduceIte, hoct_snd_len] at hcap_bd ⊢; omega)
              (by simp only [hcap, ↓reduceIte])
              (by simp only [hcap, ↓reduceIte, hoct_snd_len]; omega)
              (by simp only [hcap, ↓reduceIte, List.drop_eq_getElem_cons hcap_lt_all])
              h295_pc
              ((h295_reg .x7 (by decide)).trans ((hBr1_reg .x7 (by decide)).trans h288_x7))
              ((h295_reg .x8 (by decide)).trans ((hBr1_reg .x8 (by decide)).trans h288_x8))
              ((h295_reg .x9 (by decide)).trans ((hBr1_reg .x9 (by decide)).trans h288_x9))
              h295_x11
              ((h295_reg .x12 (by decide)).trans ((hBr1_reg .x12 (by decide)).trans h288_x12))
              ((h295_reg .x18 (by decide)).trans ((hBr1_reg .x18 (by decide)).trans h288_x18))
              ((h295_reg .x24 (by decide)).trans ((hBr1_reg .x24 (by decide)).trans h288_x24))
              h295_x25
              ((h295_reg .x27 (by decide)).trans ((hBr1_reg .x27 (by decide)).trans h288_x27))
              (fun r hr => (h295_reg r (by
                rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]])).trans
                ((hBr1_reg r (by
                  rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]])).trans (h288_keep r hr)))
              h295_mem
        -- Main dispatch `270..287`
        let s271 := execInstrBr st (.BGEU .x8 .x27 0x0110#13)
        let s278 := checkBlk_271_277.foldl execInstrBr s271
        let sBr0 := execInstrBr s278 (.BNE .x10 .x0 0x0028#13)
        have h271_pc : s271.pc = BitVec.ofNat 64 (0x1000 + 4 * 271) := by
          have hult : BitVec.ult (BitVec.ofNat 64 pos) (BitVec.ofNat 64 cur.length) = true :=
            ck_ult_of_lt (by omega) (by omega) hpos_lt
          simp only [s271, execInstrBr, hst_x8, hst_x27, hst_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
        have h271_reg : ∀ r, s271.getReg r = st.getReg r := fun r => getReg_execInstrBr_of_ne st _ r (by simp [instrDestReg])
        have h271_mem : ∀ a, s271.getMem a = st.getMem a := fun a => getMem_execInstrBr_of_no_write st _ a rfl
        have h271_val : ∀ (k : Nat) (hk : k < checkBlk_271_277.length),
            memoryArgumentsValid ((checkBlk_271_277.take k).foldl execInstrBr s271) checkBlk_271_277[k] = true := by
          intro k hk
          simp only [checkBlk_271_277, List.length_cons, List.length_nil] at hk
          interval_cases k
          all_goals try rfl
          · simp only [checkBlk_271_277, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
              List.getElem_cons_succ, List.getElem_cons_zero, memoryArgumentsValid, memAccess, execInstrBr,
              MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
              h271_reg, hst_x8, hst_x19, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
              show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
            rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega]
            exact ck_accessValid_8 _ (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega)
        have h278_pc : s278.pc = BitVec.ofNat 64 (0x1000 + 4 * 278) := by
          rw [pc_foldl_linear checkBlk_271_277 s271 (by decide), h271_pc, ← BitVec.ofNat_add]; rfl
        have h278_mem : ∀ a, s278.getMem a = st.getMem a := fun a =>
          (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_271_277 s271 a (by decide) (by simp)).trans (h271_mem a)
        have h278_reg : ∀ r, r ∉ [.x6, .x7, .x10, .x12, .x18] → s278.getReg r = st.getReg r := fun r hr =>
          (foldl_execInstrBr_getReg_preserved checkBlk_271_277 s271 r
            (reg_not_in_block checkBlk_271_277 [.x6, .x7, .x10, .x12, .x18] (by decide) r hr)).trans (h271_reg r)
        have h278_x6 : s278.getReg .x6 = BitVec.ofNat 64 (SCRATCH_IDX + 8 * pos) := by
          simp only [s278, checkBlk_271_277, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            h271_reg, hst_x8, hst_x19, show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have h278_x7 : s278.getReg .x7 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * pos) := by
          simp only [s278, checkBlk_271_277, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            h271_reg, hst_x8, hst_x23, show (0x05#6).toNat = 5 from rfl, ck_ofNat_shl, ck_ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have h278_x12 : s278.getReg .x12 = BitVec.ofNat 64 u := by
          simp only [s278, checkBlk_271_277, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            setPC_getMem, setReg_getMem, h271_reg, h271_mem, hst_x8, hst_x19,
            show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
            show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
          rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega]
          exact hidx_rem pos le_rfl hpos_lt
        have h278_x18 : s278.getReg .x18 = BitVec.ofNat 64 (u / 2) := by
          simp only [s278, checkBlk_271_277, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            setPC_getMem, setReg_getMem, h271_reg, h271_mem, hst_x8, hst_x19,
            show (0x03#6).toNat = 3 from rfl, show (0x01#6).toNat = 1 from rfl, ck_ofNat_shl, ck_ofNat_add,
            show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
          rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega, hidx_rem pos le_rfl hpos_lt,
              ck_ofNat_shr u 1 hu_lt64]; rfl
        have h278_x10 : s278.getReg .x10 = BitVec.ofNat 64 (u % 2) := by
          simp only [s278, checkBlk_271_277, List.foldl_cons, List.foldl_nil, execInstrBr,
            MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
            setPC_getMem, setReg_getMem, h271_reg, h271_mem, hst_x8, hst_x19,
            show (0x03#6).toNat = 3 from rfl, ck_ofNat_shl, ck_ofNat_add,
            show signExtend12 0x000#12 = 0 by decide, show signExtend12 0x001#12 = 1#64 by decide, ck_bv64_add_zero]
          rw [show SCRATCH_IDX + pos * 2 ^ 3 = SCRATCH_IDX + 8 * pos by omega, hidx_rem pos le_rfl hpos_lt,
              ck_and_1 u hu_lt64]
        have hBr0_reg : ∀ r, sBr0.getReg r = s278.getReg r := fun r => getReg_execInstrBr_of_ne s278 _ r (by simp [instrDestReg])
        have hBr0_mem : ∀ a, sBr0.getMem a = st.getMem a := fun a => (getMem_execInstrBr_of_no_write s278 _ a rfl).trans (h278_mem a)
        have hkeep_not_278 : ∀ (r : Reg), r ∈ [.x19, .x20, .x21, .x22, .x23, .x26] → r ∉ [.x6, .x7, .x10, .x12, .x18] := fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]]
        refine checkReach_mono (b1 := 1 + (checkBlk_271_277.length + (1 + (141 + (150 * (cur.length - (pos + 1)) + 1 + b))))) ?_
          (by change 1 + (7 + (1 + (141 + (150 * (cur.length - (pos + 1)) + 1 + b)))) ≤ 150 * rem + 1 + b; omega) le_rfl
        apply checkReach_single (.BGEU .x8 .x27 0x0110#13) (by decide) cdm_270 (by simp) st hst_pc rfl
        apply checkReach_linear checkBlk_271_277 cbm_271_277 (by decide) (by decide) s271 h271_pc h271_val
        apply checkReach_single (.BNE .x10 .x0 0x0028#13) (by decide) cdm_278 (by simp) s278 h278_pc rfl
        by_cases heven0 : u % 2 = 0
        · have hBr0_pc : sBr0.pc = BitVec.ofNat 64 (0x1000 + 4 * 279) := by
            have h10 : s278.getReg .x10 = 0#64 := by rw [h278_x10, heven0]
            simp only [sBr0, execInstrBr, h10, getReg_x0, h278_pc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, pc_add_4]
          let s280 := execInstrBr sBr0 (.ADDI .x10 .x8 0x001#12)
          let sBr1 := execInstrBr s280 (.BGEU .x10 .x27 0x0020#13)
          have h280_pc : s280.pc = BitVec.ofNat 64 (0x1000 + 4 * 280) := by simp only [s280, execInstrBr, setPC_pc, hBr0_pc, pc_add_4]
          have h280_x10 : s280.getReg .x10 = BitVec.ofNat 64 (pos + 1) := by
            have hx8b : sBr0.getReg .x8 = BitVec.ofNat 64 pos := (hBr0_reg .x8).trans ((h278_reg .x8 (by decide)).trans hst_x8)
            simp only [s280, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
              hx8b, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
          have h280_x27 : s280.getReg .x27 = BitVec.ofNat 64 cur.length :=
            (getReg_execInstrBr_of_ne sBr0 _ .x27 (by decide)).trans ((hBr0_reg .x27).trans ((h278_reg .x27 (by decide)).trans hst_x27))
          have hBr1_reg : ∀ r, r ≠ .x10 → sBr1.getReg r = s278.getReg r := fun r hr =>
            (getReg_execInstrBr_of_ne s280 _ r (by simp [instrDestReg])).trans
              ((getReg_execInstrBr_of_ne sBr0 _ r (by simp [instrDestReg, hr.symm])).trans (hBr0_reg r))
          have hBr1_mem : ∀ a, sBr1.getMem a = st.getMem a := fun a =>
            (getMem_execInstrBr_of_no_write s280 _ a rfl).trans ((getMem_execInstrBr_of_no_write sBr0 _ a rfl).trans (hBr0_mem a))
          rw [show 141 + (150 * (cur.length - (pos + 1)) + 1 + b) = 1 + (1 + (139 + (150 * (cur.length - (pos + 1)) + 1 + b))) by omega]
          apply checkReach_single (.ADDI .x10 .x8 0x001#12) (by decide) cdm_279 (by simp) sBr0 hBr0_pc rfl
          apply checkReach_single (.BGEU .x10 .x27 0x0020#13) (by decide) cdm_280 (by simp) s280 h280_pc rfl
          by_cases hnext : pos + 1 < cur.length
          · have hBr1_pc : sBr1.pc = BitVec.ofNat 64 (0x1000 + 4 * 281) := by
              have hult : BitVec.ult (BitVec.ofNat 64 (pos + 1)) (BitVec.ofNat 64 cur.length) = true :=
                ck_ult_of_lt (by omega) (by omega) hnext
              simp only [sBr1, execInstrBr, h280_x10, h280_x27, h280_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
            let v := cur[pos + 1].1
            let vv := cur[pos + 1].2
            have hv_lt : v < 2 ^ (DEPTH - h) := hcur_lt cur[pos + 1] (List.getElem_mem hnext)
            have hv_lt64 : v < 2 ^ 64 := lt_trans hv_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show DEPTH - h ≤ 24 by omega)) (by decide))
            have hvv_clean : vv.extractLsb' 248 8 = 0#8 := hcur_clean cur[pos + 1] (List.getElem_mem hnext)
            let s283 := checkBlk_281_282.foldl execInstrBr sBr1
            let sBr2 := execInstrBr s283 (.BNE .x11 .x13 0x0014#13)
            have h281_val : ∀ (k : Nat) (hk : k < checkBlk_281_282.length),
                memoryArgumentsValid ((checkBlk_281_282.take k).foldl execInstrBr sBr1) checkBlk_281_282[k] = true := by
              intro k hk
              simp only [checkBlk_281_282, List.length_cons, List.length_nil] at hk
              interval_cases k
              · simp only [List.take_zero, List.foldl_nil, checkBlk_281_282, List.getElem_cons_zero, memoryArgumentsValid, memAccess,
                  hBr1_reg .x6 (by decide), h278_x6, show signExtend12 0x008#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add]
                exact ck_accessValid_8 _ (by unfold SCRATCH_IDX; omega) (by unfold SCRATCH_IDX; omega)
              · rfl
            have h283_pc : s283.pc = BitVec.ofNat 64 (0x1000 + 4 * 283) := by
              rw [pc_foldl_linear checkBlk_281_282 sBr1 (by decide), hBr1_pc, ← BitVec.ofNat_add]; rfl
            have h283_x11 : s283.getReg .x11 = BitVec.ofNat 64 v := by
              simp only [s283, checkBlk_281_282, List.foldl_cons, List.foldl_nil, execInstrBr,
                MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                hBr1_reg .x6 (by decide), h278_x6, hBr1_mem, show signExtend12 0x008#12 = BitVec.ofNat 64 8 by decide, ck_ofNat_add]
              rw [show SCRATCH_IDX + 8 * pos + 8 = SCRATCH_IDX + 8 * (pos + 1) by omega]
              exact hidx_rem (pos + 1) (by omega) hnext
            have h283_x13 : s283.getReg .x13 = BitVec.ofNat 64 (u + 1) := by
              simp only [s283, checkBlk_281_282, List.foldl_cons, List.foldl_nil, execInstrBr,
                MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                hBr1_reg .x12 (by decide), h278_x12, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
            have hBr2_reg : ∀ r, r ∉ [.x10, .x11, .x13] → sBr2.getReg r = s278.getReg r := fun r hr =>
              (getReg_execInstrBr_of_ne s283 _ r (by simp [instrDestReg])).trans
                ((foldl_execInstrBr_getReg_preserved checkBlk_281_282 sBr1 r
                  (reg_not_in_block checkBlk_281_282 [.x11, .x13] (by decide) r (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))).trans
                  (hBr1_reg r (fun hm => hr (by subst hm; decide))))
            have hBr2_mem : ∀ a, sBr2.getMem a = st.getMem a := fun a =>
              (getMem_execInstrBr_of_no_write s283 _ a rfl).trans
                ((foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_281_282 sBr1 a (by decide) (by simp)).trans (hBr1_mem a))
            rw [show 139 + (150 * (cur.length - (pos + 1)) + 1 + b) = checkBlk_281_282.length + (1 + (136 + (150 * (cur.length - (pos + 1)) + 1 + b))) by
              change 139 + _ = 2 + (1 + (136 + _)); omega]
            apply checkReach_linear checkBlk_281_282 cbm_281_282 (by decide) (by decide) sBr1 hBr1_pc h281_val
            apply checkReach_single (.BNE .x11 .x13 0x0014#13) (by decide) cdm_283 (by simp) s283 h283_pc rfl
            by_cases hpair : v = u + 1
            · -- Paired! `284..287` -> `304`
              have hBr2_pc : sBr2.pc = BitVec.ofNat 64 (0x1000 + 4 * 284) := by
                have heq : s283.getReg .x11 = s283.getReg .x13 := by rw [h283_x11, h283_x13, hpair]
                simp only [sBr2, execInstrBr, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, setPC_pc, h283_pc, pc_add_4]
              let s287 := checkBlk_284_286.foldl execInstrBr sBr2
              let s304 := execInstrBr s287 (.JAL .x0 0x000044#21)
              have h287_pc : s287.pc = BitVec.ofNat 64 (0x1000 + 4 * 287) := by
                rw [pc_foldl_linear checkBlk_284_286 sBr2 (by decide), hBr2_pc, ← BitVec.ofNat_add]; rfl
              have h304_pc : s304.pc = BitVec.ofNat 64 (0x1000 + 4 * 304) := by
                simp only [s304, execInstrBr, setPC_pc, h287_pc]
                rw [show signExtend21 0x000044#21 = BitVec.ofNat 64 68 by decide, ck_ofNat_add]
              have h304_mem : ∀ a, s304.getMem a = st.getMem a := fun a =>
                (getMem_execInstrBr_of_no_write s287 _ a rfl).trans
                  ((foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_284_286 sBr2 a (by decide) (by simp)).trans (hBr2_mem a))
              have h304_reg : ∀ r, r ∉ [.x8, .x15, .x16] → s304.getReg r = sBr2.getReg r := fun r hr =>
                (ck_getReg_jal_x0 s287 _ r).trans
                  (foldl_execInstrBr_getReg_preserved checkBlk_284_286 sBr2 r
                    (reg_not_in_block checkBlk_284_286 [.x8, .x15, .x16] (by decide) r hr))
              have h304_init : s304.getReg .x15 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * pos) ∧
                  s304.getReg .x16 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * (pos + 1)) ∧
                  s304.getReg .x8 = BitVec.ofNat 64 (pos + 2) := by
                have hx7b : sBr2.getReg .x7 = BitVec.ofNat 64 (SCRATCH_VAL + 32 * pos) := (hBr2_reg .x7 (by decide)).trans h278_x7
                have hx8b : sBr2.getReg .x8 = BitVec.ofNat 64 pos := (hBr2_reg .x8 (by decide)).trans ((h278_reg .x8 (by decide)).trans hst_x8)
                refine ⟨?_, ?_, ?_⟩
                all_goals
                  rw [ck_getReg_jal_x0]
                  simp only [s287, checkBlk_284_286, List.foldl_cons, List.foldl_nil, execInstrBr,
                    MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
                    hx7b, hx8b, show signExtend12 0x000#12 = 0 by decide,
                    show signExtend12 0x020#12 = BitVec.ofNat 64 32 by decide,
                    show signExtend12 0x002#12 = BitVec.ofNat 64 2 by decide, ck_bv64_add_zero, ck_ofNat_add]
                exact congrArg (BitVec.ofNat 64) (by omega)
              have hdrop2 : cur.drop pos = (u, vu) :: (v, vv) :: cur.drop (pos + 2) := by
                rw [List.drop_eq_getElem_cons hpos_lt, List.drop_eq_getElem_cons hnext]
              have hoct2 : octopusStep ((cur.drop pos).map Prod.fst) =
                  (u / 2 :: (octopusStep ((cur.drop (pos + 2)).map Prod.fst)).1,
                   (octopusStep ((cur.drop (pos + 2)).map Prod.fst)).2) := by
                rw [hdrop2, List.map_cons, List.map_cons]
                exact octopusStep_paired u v _ ⟨heven0, hpair⟩
              rw [hdrop2, specMergeStepQ_paired (h + 1) u v vu vv _ _ ⟨heven0, hpair⟩]
              simp only [bind_assoc, pure_bind]
              refine checkReach_mono (b1 := checkBlk_284_286.length + (1 + (121 + (150 * (cur.length - (pos + 2)) + 1 + b))))
                (c1 := costN + (costN * (cur.length - (pos + 2)) + c)) ?_
                (by change 3 + (1 + (121 + (150 * (cur.length - (pos + 2)) + 1 + b))) ≤ _; omega)
                (by have : 1 + (cur.length - (pos + 2)) ≤ rem := by omega
                    calc costN + (costN * (cur.length - (pos + 2)) + c)
                        = costN * (1 + (cur.length - (pos + 2))) + c := by ring
                      _ ≤ costN * rem + c := Nat.add_le_add_right (Nat.mul_le_mul_left _ this) c)
              apply checkReach_linear checkBlk_284_286 cbm_284_286 (by decide) (by decide) sBr2 hBr2_pc
                (fun i hi => by simp only [checkBlk_284_286, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
              apply checkReach_single (.JAL .x0 0x000044#21) (by decide) cdm_287 (by simp) s287 h287_pc rfl
              exact hsuffix s304 (SCRATCH_VAL + 32 * pos) (SCRATCH_VAL + 32 * (pos + 1)) (pos + 2) lowIdx capIdx vu vv
                (by omega) (by omega) (by omega)
                (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega)
                (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_VAL; omega)
                (fun j hj k hk => ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO SCRATCH_VAL; omega))
                (fun j hj k hk => ck_bv64_ne (by unfold SCRATCH_VAL; omega) (by unfold SCRATCH_IO; omega) (by unfold SCRATCH_IO SCRATCH_VAL; omega))
                ((read_digest_congr s304 st _ (by unfold SCRATCH_VAL; omega) (fun _ _ => h304_mem _)).trans (hval_rem pos le_rfl hpos_lt))
                ((read_digest_congr s304 st _ (by unfold SCRATCH_VAL; omega) (fun _ _ => h304_mem _)).trans (hval_rem (pos + 1) (by omega) hnext))
                hvu_clean hvv_clean
                (by rw [hoct2] at hlow_bd; exact hlow_bd)
                (by rw [hoct2] at hcap_bd; exact hcap_bd)
                (by rw [hoct2]) (by rw [hoct2]) (by rw [hoct2]) h304_pc
                h304_init.2.2
                ((h304_reg .x9 (by decide)).trans ((hBr2_reg .x9 (by decide)).trans ((h278_reg .x9 (by decide)).trans hst_x9)))
                h304_init.1 h304_init.2.1
                ((h304_reg .x18 (by decide)).trans ((hBr2_reg .x18 (by decide)).trans h278_x18))
                ((h304_reg .x19 (by decide)).trans ((hBr2_reg .x19 (by decide)).trans ((h278_reg .x19 (by decide)).trans hst_x19)))
                ((h304_reg .x20 (by decide)).trans ((hBr2_reg .x20 (by decide)).trans ((h278_reg .x20 (by decide)).trans hst_x20)))
                ((h304_reg .x21 (by decide)).trans ((hBr2_reg .x21 (by decide)).trans ((h278_reg .x21 (by decide)).trans hst_x21)))
                ((h304_reg .x22 (by decide)).trans ((hBr2_reg .x22 (by decide)).trans ((h278_reg .x22 (by decide)).trans hst_x22)))
                ((h304_reg .x23 (by decide)).trans ((hBr2_reg .x23 (by decide)).trans ((h278_reg .x23 (by decide)).trans hst_x23)))
                ((h304_reg .x24 (by decide)).trans ((hBr2_reg .x24 (by decide)).trans ((h278_reg .x24 (by decide)).trans hst_x24)))
                ((h304_reg .x25 (by decide)).trans ((hBr2_reg .x25 (by decide)).trans ((h278_reg .x25 (by decide)).trans hst_x25)))
                ((h304_reg .x27 (by decide)).trans ((hBr2_reg .x27 (by decide)).trans ((h278_reg .x27 (by decide)).trans hst_x27)))
                (fun r hr => (h304_reg r (by
                  rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]])).trans
                  ((hBr2_reg r (by
                    rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]])).trans
                    (h278_reg r (hkeep_not_278 r hr))))
                h304_mem
            · -- Unpaired: `v ≠ u + 1` -> branch to `288`
              have hBr2_pc : sBr2.pc = BitVec.ofNat 64 (0x1000 + 4 * 288) := by
                have hneq : (BitVec.ofNat 64 v != BitVec.ofNat 64 (u + 1)) = true := by
                  simp only [bne_iff_ne]; exact ck_bv64_ne hv_lt64 (by omega) hpair
                simp only [sBr2, execInstrBr, h283_x11, h283_x13, h283_pc, hneq, ↓reduceIte, setPC_pc]
                rw [show signExtend13 0x0014#13 = BitVec.ofNat 64 20 by decide, ck_ofNat_add]
              refine checkReach_mono (hunpaired sBr2
                (Or.inr ⟨v, vv, cur.drop (pos + 2), by rw [List.drop_eq_getElem_cons hnext], fun h' => hpair h'.2⟩)
                hBr2_pc ((hBr2_reg .x7 (by decide)).trans h278_x7)
                ((hBr2_reg .x8 (by decide)).trans ((h278_reg .x8 (by decide)).trans hst_x8))
                ((hBr2_reg .x9 (by decide)).trans ((h278_reg .x9 (by decide)).trans hst_x9))
                ((hBr2_reg .x12 (by decide)).trans h278_x12)
                ((hBr2_reg .x18 (by decide)).trans h278_x18)
                ((hBr2_reg .x24 (by decide)).trans ((h278_reg .x24 (by decide)).trans hst_x24))
                ((hBr2_reg .x25 (by decide)).trans ((h278_reg .x25 (by decide)).trans hst_x25))
                ((hBr2_reg .x27 (by decide)).trans ((h278_reg .x27 (by decide)).trans hst_x27))
                (fun r hr => (hBr2_reg r (by
                  rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]])).trans
                  (h278_reg r (hkeep_not_278 r hr)))
                hBr2_mem) (by omega) le_rfl
          · -- Unpaired: `pos + 1 = cur.length` -> branch to `288`
            have hBr1_pc : sBr1.pc = BitVec.ofNat 64 (0x1000 + 4 * 288) := by
              have hult : BitVec.ult (BitVec.ofNat 64 (pos + 1)) (BitVec.ofNat 64 cur.length) = false :=
                ck_ult_of_ge (by omega) (by omega) (by omega)
              simp only [sBr1, execInstrBr, h280_x10, h280_x27, h280_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
              rw [show signExtend13 0x0020#13 = BitVec.ofNat 64 32 by decide, ck_ofNat_add]
            refine checkReach_mono (hunpaired sBr1 (Or.inl (List.drop_eq_nil_of_le (by omega)))
              hBr1_pc ((hBr1_reg .x7 (by decide)).trans h278_x7)
              ((hBr1_reg .x8 (by decide)).trans ((h278_reg .x8 (by decide)).trans hst_x8))
              ((hBr1_reg .x9 (by decide)).trans ((h278_reg .x9 (by decide)).trans hst_x9))
              ((hBr1_reg .x12 (by decide)).trans h278_x12)
              ((hBr1_reg .x18 (by decide)).trans h278_x18)
              ((hBr1_reg .x24 (by decide)).trans ((h278_reg .x24 (by decide)).trans hst_x24))
              ((hBr1_reg .x25 (by decide)).trans ((h278_reg .x25 (by decide)).trans hst_x25))
              ((hBr1_reg .x27 (by decide)).trans ((h278_reg .x27 (by decide)).trans hst_x27))
              (fun r hr => (hBr1_reg r (by
                rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]]]]])).trans
                (h278_reg r (hkeep_not_278 r hr)))
              hBr1_mem) (by omega) le_rfl
        · -- Unpaired: `u % 2 ≠ 0` -> branch to `288`
          have hBr0_pc : sBr0.pc = BitVec.ofNat 64 (0x1000 + 4 * 288) := by
            have hneq : (BitVec.ofNat 64 (u % 2) != 0#64) = true := by
              simp only [bne_iff_ne]; exact ck_bv64_ne (by omega) (by decide) heven0
            simp only [sBr0, execInstrBr, h278_x10, getReg_x0, h278_pc, hneq, ↓reduceIte, setPC_pc]
            rw [show signExtend13 0x0028#13 = BitVec.ofNat 64 40 by decide, ck_ofNat_add]
          have hunp_odd : cur.drop (pos + 1) = [] ∨ ∃ v vv r', cur.drop (pos + 1) = (v, vv) :: r' ∧ ¬ (u % 2 = 0 ∧ v = u + 1) := by
            cases hd : cur.drop (pos + 1) with
            | nil => exact Or.inl rfl
            | cons p r' => exact Or.inr ⟨p.1, p.2, r', rfl, fun h' => heven0 h'.1⟩
          refine checkReach_mono (hunpaired sBr0 hunp_odd hBr0_pc
            ((hBr0_reg .x7).trans h278_x7)
            ((hBr0_reg .x8).trans ((h278_reg .x8 (by decide)).trans hst_x8))
            ((hBr0_reg .x9).trans ((h278_reg .x9 (by decide)).trans hst_x9))
            ((hBr0_reg .x12).trans h278_x12)
            ((hBr0_reg .x18).trans h278_x18)
            ((hBr0_reg .x24).trans ((h278_reg .x24 (by decide)).trans hst_x24))
            ((hBr0_reg .x25).trans ((h278_reg .x25 (by decide)).trans hst_x25))
            ((hBr0_reg .x27).trans ((h278_reg .x27 (by decide)).trans hst_x27))
            (fun r hr => (hBr0_reg r).trans (h278_reg r (hkeep_not_278 r hr)))
            hBr0_mem) (by omega) le_rfl
  simpa only [List.drop_zero, List.nil_append, Nat.sub_zero, List.map_nil] using
    hloop cur.length 0 0 lowIdx0 capIdx0 [] state (by omega) (Nat.zero_le _) le_rfl rfl
      (fun _ h => by simp at h)
      (by simpa using hlow_bd0) (by simpa using hcap_bd0)
      hpc hx8 hx9 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx27
      (fun i _ hi => hidx0 i hi) (fun i _ hi => hval0 i hi)
      (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
      hlow0 hcap0
      (fun nxt s' hfst hcl hpc' hx9' hx24' hx25' hreg' hidx' hval' hmem' =>
        hcont nxt s' (by simpa using hfst) hcl hpc' hx9' (by simpa using hx24') (by simpa using hx25')
          hreg' hidx' hval' hmem')

/-! ### Phase 5c: Outer 24-Level Merge Loop (`266..340`) -/

private theorem ck_phase5_outer_merge {b c : Nat}
    (active0 : List Nat) (hsort : active0.Pairwise (· < ·))
    (hlt : ∀ u ∈ active0, u < 2 ^ DEPTH) (hne : active0 ≠ [])
    (allLow allCap : List Digest)
    (hlow_len : allLow.length = mLow active0) (hcap_len : allCap.length = mHigh active0)
    (hlow_clean : ∀ d ∈ allLow, d.extractLsb' 248 8 = 0#8)
    (hcap_clean : ∀ d ∈ allCap, d.extractLsb' 248 8 = 0#8)
    (h hrem : Nat) (hsum : h + hrem = DEPTH)
    (cur : List (Nat × Digest)) (hcur_fst : cur.map Prod.fst = activeAt active0 h)
    (hcur_clean : h < DEPTH → ∀ p ∈ cur, p.2.extractLsb' 248 8 = 0#8)
    (state : MachineState)
    (hpc : state.pc = BitVec.ofNat 64 (0x1000 + 4 * 266))
    (hx19 : state.getReg .x19 = BitVec.ofNat 64 SCRATCH_IDX)
    (hx20 : state.getReg .x20 = BitVec.ofNat 64 h)
    (hx21 : state.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO)
    (hx22 : state.getReg .x22 = 17#64)
    (hx23 : state.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL)
    (hx24 : state.getReg .x24 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * ∑ d ∈ Finset.range (min h CAP_START), (sibsAt active0 d).length))
    (hx25 : state.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * ∑ d ∈ Finset.Ico CAP_START (max h CAP_START), (sibsAt active0 d).length))
    (hx27 : state.getReg .x27 = BitVec.ofNat 64 cur.length)
    (hidx : ∀ i (hi : i < cur.length), state.getMem (BitVec.ofNat 64 (SCRATCH_IDX + 8 * i)) = BitVec.ofNat 64 cur[i].1)
    (hval : ∀ i (hi : i < cur.length), readBuffer state (SCRATCH_VAL + 32 * i) 32 = cur[i].2)
    (hlow : ∀ s (hs : s < allLow.length), readBuffer state (SCRATCH_SIB_LOW + 32 * s) 32 = allLow[s])
    (hcap : ∀ s (hs : s < allCap.length), readBuffer state (SCRATCH_SIB_CAP + 32 * s) 32 = allCap[s])
    {cont : Digest → OracleComp World Bool}
    (hcont : ∀ rt s',
      s'.pc = BitVec.ofNat 64 (0x1000 + 4 * 341) →
      (∀ r, r ∈ [.x23, .x26] → s'.getReg r = state.getReg r) →
      readBuffer s' SCRATCH_VAL 32 = rt →
      (∀ a, a < 2 ^ 64 → (a < SCRATCH_IO ∨ SCRATCH_SIB_LOW ≤ a) → s'.getMem (BitVec.ofNat 64 a) = state.getMem (BitVec.ofNat 64 a)) →
      CheckReach b s' (cont rt) c) :
    CheckReach (150 * (∑ d ∈ Finset.range hrem, 2 ^ (DEPTH - (h + d))) + 8 * hrem + 2 + b) state
      (specMergeAllQGo h cur
        (allLow.drop (∑ d ∈ Finset.range (min h CAP_START), (sibsAt active0 d).length))
        (allCap.drop (∑ d ∈ Finset.Ico CAP_START (max h CAP_START), (sibsAt active0 d).length)) >>= cont)
      ((5 * (CAP_START - 1 - min h (CAP_START - 1)) + (DEPTH - max h (CAP_START - 1))) * active0.length + c) := by
  have hM := ck_mem_eq; have hL := ck_len_eq; have hD := ck_depth_eq; have hC := ck_cap_eq
  have hbounds := octopus_universal_bounds hsort hlt
  have hact0_le : active0.length ≤ LENGTH := by
    have := activeAt_length_le_pow hsort hlt 0 (Nat.zero_le _); simpa [activeAt, LENGTH, LOG_LENGTH, DEPTH] using this
  induction hrem generalizing h cur state with
  | zero =>
    have hhD : h = DEPTH := by omega
    subst hhD
    have hact_s : activeAt active0 DEPTH = [0] := activeAt_depth_eq_singleton hsort hlt hne
    rw [hact_s] at hcur_fst
    cases hcur_eq : cur with
    | nil => simp [hcur_eq] at hcur_fst
    | cons p rest =>
      cases rest with
      | cons _ _ => simp [hcur_eq] at hcur_fst
      | nil =>
        let s267 := execInstrBr state (.ADDI .x6 .x0 0x018#12)
        let sBr := execInstrBr s267 (.BGEU .x20 .x6 0x0128#13)
        have h267_pc : s267.pc = BitVec.ofNat 64 (0x1000 + 4 * 267) := by simp only [s267, execInstrBr, setPC_pc, hpc, pc_add_4]
        have h267_x6 : s267.getReg .x6 = 24#64 := by
          simp only [s267, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
            show signExtend12 0x018#12 = 24#64 by decide, ck_bv64_zero64_add]
        have h267_x20 : s267.getReg .x20 = 24#64 := (getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20
        have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 341) := by
          have hult : BitVec.ult 24#64 24#64 = false := by decide
          simp only [sBr, execInstrBr, h267_x20, h267_x6, h267_pc, hult, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, setPC_pc]
          rw [show signExtend13 0x0128#13 = BitVec.ofNat 64 296 by decide, ck_ofNat_add]
        have hBr_mem : ∀ a, sBr.getMem a = state.getMem a := fun a =>
          (getMem_execInstrBr_of_no_write s267 _ a rfl).trans (getMem_execInstrBr_of_no_write state _ a rfl)
        have hBr_reg : ∀ r, r ≠ .x6 → sBr.getReg r = state.getReg r := fun r hr =>
          (getReg_execInstrBr_of_ne s267 _ r (by simp [instrDestReg])).trans
            (getReg_execInstrBr_of_ne state _ r (by simp [instrDestReg, hr.symm]))
        unfold specMergeAllQGo
        simp only [ge_iff_le, le_refl, ↓reduceIte, pure_bind, Finset.sum_range_zero, Nat.mul_zero, Nat.zero_add]
        have hcall0 : (5 * (CAP_START - 1 - min DEPTH (CAP_START - 1)) + (DEPTH - max DEPTH (CAP_START - 1))) * active0.length + c = c := by
          rw [hD, hC]; simp
        rw [hcall0, show (2 : Nat) + b = 1 + (1 + b) by omega]
        apply checkReach_single (.ADDI .x6 .x0 0x018#12) (by decide) cdm_266 (by simp) state hpc rfl
        apply checkReach_single (.BGEU .x20 .x6 0x0128#13) (by decide) cdm_267 (by simp) s267 h267_pc rfl
        exact hcont p.2 sBr hBr_pc
          (fun r hr => hBr_reg r (by rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]]))
          (by
            have hv0 := hval 0 (by simp [hcur_eq])
            simp only [Nat.mul_zero, Nat.add_zero, hcur_eq, List.getElem_cons_zero] at hv0
            exact (read_digest_congr sBr state _ (by unfold SCRATCH_VAL; omega) (fun _ _ => hBr_mem _)).trans hv0)
          (fun a _ _ => hBr_mem _)
  | succ hrem' ih =>
    have hh_lt : h < DEPTH := by omega
    have hcur_len_eq : cur.length = (activeAt active0 h).length := by rw [← hcur_fst, List.length_map]
    have hcur_le_pow : cur.length ≤ 2 ^ (DEPTH - h) := by
      rw [hcur_len_eq]; exact activeAt_length_le_pow hsort hlt h (by omega)
    have hcur_le_k : cur.length ≤ active0.length := by rw [hcur_len_eq]; exact activeAt_length_le active0 h
    have hcur_leL : cur.length ≤ LENGTH := le_trans hcur_le_k hact0_le
    have hcur_lt : ∀ p ∈ cur, p.1 < 2 ^ (DEPTH - h) := fun p hp =>
      activeAt_lt hlt h (by omega) p.1 (by rw [← hcur_fst]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
    let lowIdx := ∑ d ∈ Finset.range (min h CAP_START), (sibsAt active0 d).length
    let capIdx := ∑ d ∈ Finset.Ico CAP_START (max h CAP_START), (sibsAt active0 d).length
    have hlow_step : lowIdx + (if h < CAP_START then (sibsAt active0 h).length else 0) =
        ∑ d ∈ Finset.range (min (h + 1) CAP_START), (sibsAt active0 d).length := by
      dsimp only [lowIdx]
      by_cases hc : h < CAP_START
      · simp only [hc, ↓reduceIte, show min h CAP_START = h by omega, show min (h + 1) CAP_START = h + 1 by omega, Finset.sum_range_succ]
      · simp only [hc, ↓reduceIte, Nat.add_zero, show min h CAP_START = CAP_START by omega, show min (h + 1) CAP_START = CAP_START by omega]
    have hcap_step : capIdx + (if h < CAP_START then 0 else (sibsAt active0 h).length) =
        ∑ d ∈ Finset.Ico CAP_START (max (h + 1) CAP_START), (sibsAt active0 d).length := by
      dsimp only [capIdx]
      by_cases hc : h < CAP_START
      · simp only [hc, ↓reduceIte, Nat.add_zero, show max h CAP_START = CAP_START by omega, show max (h + 1) CAP_START = CAP_START by omega]
      · simp only [hc, ↓reduceIte, show max h CAP_START = h by omega, show max (h + 1) CAP_START = h + 1 by omega]
        rw [Finset.sum_Ico_succ_top (by omega)]
    have hlow_bd : lowIdx + (if h < CAP_START then (octopusStep (cur.map Prod.fst)).2.length else 0) ≤ allLow.length := by
      rw [hcur_fst, show (octopusStep (activeAt active0 h)).2 = sibsAt active0 h from rfl, hlow_step, hlow_len]
      unfold mLow; exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.min_le_right _ _))
    have hcap_bd : capIdx + (if h < CAP_START then 0 else (octopusStep (cur.map Prod.fst)).2.length) ≤ allCap.length := by
      rw [hcur_fst, show (octopusStep (activeAt active0 h)).2 = sibsAt active0 h from rfl, hcap_step, hcap_len]
      unfold mHigh; exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))
    let s267 := execInstrBr state (.ADDI .x6 .x0 0x018#12)
    let sBr := execInstrBr s267 (.BGEU .x20 .x6 0x0128#13)
    let s270 := checkBlk_268_269.foldl execInstrBr sBr
    have h267_pc : s267.pc = BitVec.ofNat 64 (0x1000 + 4 * 267) := by simp only [s267, execInstrBr, setPC_pc, hpc, pc_add_4]
    have h267_x6 : s267.getReg .x6 = 24#64 := by
      simp only [s267, execInstrBr, MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x018#12 = 24#64 by decide, ck_bv64_zero64_add]
    have h267_x20 : s267.getReg .x20 = BitVec.ofNat 64 h := (getReg_execInstrBr_of_ne state _ .x20 (by decide)).trans hx20
    have hBr_pc : sBr.pc = BitVec.ofNat 64 (0x1000 + 4 * 268) := by
      have hult : BitVec.ult (BitVec.ofNat 64 h) 24#64 = true := ck_ult_of_lt (by omega) (by decide) (by omega)
      simp only [sBr, execInstrBr, h267_x20, h267_x6, h267_pc, hult, not_true_eq_false, ↓reduceIte, setPC_pc, pc_add_4]
    have h270_pc : s270.pc = BitVec.ofNat 64 (0x1000 + 4 * 270) := by
      rw [pc_foldl_linear checkBlk_268_269 sBr (by decide), hBr_pc, ← BitVec.ofNat_add]; rfl
    have h270_mem : ∀ a, s270.getMem a = state.getMem a := fun a =>
      (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_268_269 sBr a (by decide) (by simp)).trans
        ((getMem_execInstrBr_of_no_write s267 _ a rfl).trans (getMem_execInstrBr_of_no_write state _ a rfl))
    have h270_reg : ∀ r, r ∉ [.x6, .x8, .x9] → s270.getReg r = state.getReg r := fun r hr =>
      (foldl_execInstrBr_getReg_preserved checkBlk_268_269 sBr r
        (reg_not_in_block checkBlk_268_269 [.x8, .x9] (by decide) r (fun hm => hr (ck_mem_subset _ _ (by decide) hm)))).trans
        ((getReg_execInstrBr_of_ne s267 _ r (by simp [instrDestReg])).trans
          (getReg_execInstrBr_of_ne state _ r (by intro hm; simp only [instrDestReg, Option.some.injEq] at hm; subst hm; exact hr (by decide))))
    have h270_x8 : s270.getReg .x8 = BitVec.ofNat 64 0 := by
      simp only [s270, checkBlk_268_269, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    have h270_x9 : s270.getReg .x9 = BitVec.ofNat 64 0 := by
      simp only [s270, checkBlk_268_269, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
        show signExtend12 0x000#12 = 0 by decide]; rfl
    have hsum_split : ∑ d ∈ Finset.range (hrem' + 1), 2 ^ (DEPTH - (h + d)) =
        2 ^ (DEPTH - h) + ∑ d ∈ Finset.range hrem', 2 ^ (DEPTH - (h + 1 + d)) := by
      rw [Finset.sum_range_succ']; simp only [Nat.add_zero]; rw [Nat.add_comm]; congr 1
      apply Finset.sum_congr rfl; intro d _; rw [show h + (d + 1) = h + 1 + d by omega]
    have hcall_le : (if h + 1 < CAP_START then 5 else 1) * cur.length +
        ((5 * (CAP_START - 1 - min (h + 1) (CAP_START - 1)) + (DEPTH - max (h + 1) (CAP_START - 1))) * active0.length + c) ≤
        (5 * (CAP_START - 1 - min h (CAP_START - 1)) + (DEPTH - max h (CAP_START - 1))) * active0.length + c := by
      have h1 : (if h + 1 < CAP_START then 5 else 1) * cur.length ≤ (if h + 1 < CAP_START then 5 else 1) * active0.length :=
        Nat.mul_le_mul_left _ hcur_le_k
      have h2 : (if h + 1 < CAP_START then 5 else 1) +
          (5 * (CAP_START - 1 - min (h + 1) (CAP_START - 1)) + (DEPTH - max (h + 1) (CAP_START - 1))) =
          5 * (CAP_START - 1 - min h (CAP_START - 1)) + (DEPTH - max h (CAP_START - 1)) := by
        split_ifs <;> omega
      nlinarith
    have hunf_go : (specMergeAllQGo h cur (allLow.drop lowIdx) (allCap.drop capIdx) >>= cont) =
        (specMergeStepQ (h + 1) cur (if h < CAP_START then allLow.drop lowIdx else allCap.drop capIdx) >>= fun res =>
          if h < CAP_START then specMergeAllQGo (h + 1) res.1 res.2 (allCap.drop capIdx) >>= cont
          else specMergeAllQGo (h + 1) res.1 (allLow.drop lowIdx) res.2 >>= cont) := by
      conv_lhs => unfold specMergeAllQGo
      have hnotge : ¬ h ≥ DEPTH := by omega
      simp only [hnotge, ↓reduceIte]
      by_cases hc : h < CAP_START <;> simp only [hc, ↓reduceIte, bind_assoc]
    rw [hunf_go]
    refine checkReach_mono
      (b1 := 1 + (1 + (checkBlk_268_269.length + (150 * cur.length + 1 +
        (checkBlk_338_339.length + (1 + (150 * (∑ d ∈ Finset.range hrem', 2 ^ (DEPTH - (h + 1 + d))) + 8 * hrem' + 2 + b)))))))
      (c1 := (if h + 1 < CAP_START then 5 else 1) * cur.length +
        ((5 * (CAP_START - 1 - min (h + 1) (CAP_START - 1)) + (DEPTH - max (h + 1) (CAP_START - 1))) * active0.length + c))
      ?_ (by rw [hsum_split]; change 1 + (1 + (2 + (150 * cur.length + 1 + (2 + (1 + _))))) ≤ _; omega) hcall_le
    apply checkReach_single (.ADDI .x6 .x0 0x018#12) (by decide) cdm_266 (by simp) state hpc rfl
    apply checkReach_single (.BGEU .x20 .x6 0x0128#13) (by decide) cdm_267 (by simp) s267 h267_pc rfl
    apply checkReach_linear checkBlk_268_269 cbm_268_269 (by decide) (by decide) sBr hBr_pc
      (fun i hi => by simp only [checkBlk_268_269, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply ck_phase5_inner_merge
      (cont := fun nxt rem =>
        if h < CAP_START then specMergeAllQGo (h + 1) nxt rem (allCap.drop capIdx) >>= cont
        else specMergeAllQGo (h + 1) nxt (allLow.drop lowIdx) rem >>= cont)
      h hh_lt cur hcur_leL hcur_lt (hcur_clean hh_lt) allLow allCap
      (by rw [hlow_len]; exact hbounds.1) (by rw [hcap_len]; exact hbounds.2.1) hlow_clean hcap_clean
      lowIdx capIdx hlow_bd hcap_bd s270 h270_pc h270_x8 h270_x9
      ((h270_reg .x19 (by decide)).trans hx19) ((h270_reg .x20 (by decide)).trans hx20)
      ((h270_reg .x21 (by decide)).trans hx21) ((h270_reg .x22 (by decide)).trans hx22)
      ((h270_reg .x23 (by decide)).trans hx23) ((h270_reg .x24 (by decide)).trans hx24)
      ((h270_reg .x25 (by decide)).trans hx25) ((h270_reg .x27 (by decide)).trans hx27)
      (fun i hi => (h270_mem _).trans (hidx i hi))
      (fun i hi => (read_digest_congr s270 state _ (by unfold SCRATCH_VAL; omega) (fun _ _ => h270_mem _)).trans (hval i hi))
      (fun s hs => (read_digest_congr s270 state _ (by unfold SCRATCH_SIB_LOW; omega) (fun _ _ => h270_mem _)).trans (hlow s hs))
      (fun s hs => (read_digest_congr s270 state _ (by unfold SCRATCH_SIB_CAP; omega) (fun _ _ => h270_mem _)).trans (hcap s hs))
    intro nxt s338 hnxt_fst hnxt_clean h338_pc h338_x9 h338_x24 h338_x25 h338_reg h338_idx h338_val h338_mem
    let s340 := checkBlk_338_339.foldl execInstrBr s338
    let sJ := execInstrBr s340 (.JAL .x0 0x1ffed8#21)
    have h340_pc : s340.pc = BitVec.ofNat 64 (0x1000 + 4 * 340) := by
      rw [pc_foldl_linear checkBlk_338_339 s338 (by decide), h338_pc, ← BitVec.ofNat_add]; rfl
    have hJ_pc : sJ.pc = BitVec.ofNat 64 (0x1000 + 4 * 266) := by
      simp only [sJ, execInstrBr, setPC_pc, h340_pc]
      rw [show signExtend21 0x1ffed8#21 = BitVec.ofNat 64 (2 ^ 64 - 296) by decide, ck_ofNat_add]
      apply BitVec.eq_of_toNat_eq; decide
    have hJ_mem : ∀ a, sJ.getMem a = s338.getMem a := fun a =>
      (getMem_execInstrBr_of_no_write s340 _ a rfl).trans
        (foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_338_339 s338 a (by decide) (by simp))
    have hJ_reg : ∀ r, r ∉ [.x20, .x27] → sJ.getReg r = s338.getReg r := fun r hr =>
      (ck_getReg_jal_x0 s340 _ r).trans
        (foldl_execInstrBr_getReg_preserved checkBlk_338_339 s338 r
          (reg_not_in_block checkBlk_338_339 [.x20, .x27] (by decide) r hr))
    have hJ_x27 : sJ.getReg .x27 = BitVec.ofNat 64 nxt.length := by
      rw [ck_getReg_jal_x0]
      simp only [s340, checkBlk_338_339, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        h338_x9, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
    have hJ_x20 : sJ.getReg .x20 = BitVec.ofNat 64 (h + 1) := by
      rw [ck_getReg_jal_x0]
      have hx20_338 : s338.getReg .x20 = BitVec.ofNat 64 h := (h338_reg .x20 (by decide)).trans ((h270_reg .x20 (by decide)).trans hx20)
      simp only [s340, checkBlk_338_339, List.foldl_cons, List.foldl_nil, execInstrBr,
        MachineState.getReg_setPC, getReg_setReg_if, reduceCtorEq, ↓reduceIte,
        hx20_338, show signExtend12 0x001#12 = BitVec.ofNat 64 1 by decide, ck_ofNat_add]
    have hnxt_act : nxt.map Prod.fst = activeAt active0 (h + 1) := by rw [hnxt_fst, hcur_fst]; rfl
    have hlow_eq_sib : lowIdx + (if h < CAP_START then (octopusStep (cur.map Prod.fst)).2.length else 0) =
        ∑ d ∈ Finset.range (min (h + 1) CAP_START), (sibsAt active0 d).length := by
      rw [hcur_fst]; exact hlow_step
    have hcap_eq_sib : capIdx + (if h < CAP_START then 0 else (octopusStep (cur.map Prod.fst)).2.length) =
        ∑ d ∈ Finset.Ico CAP_START (max (h + 1) CAP_START), (sibsAt active0 d).length := by
      rw [hcur_fst]; exact hcap_step
    have hcomp_next : (if h < CAP_START then
          specMergeAllQGo (h + 1) nxt (if h < CAP_START then allLow.drop (lowIdx + (octopusStep (cur.map Prod.fst)).2.length)
            else allCap.drop (capIdx + (octopusStep (cur.map Prod.fst)).2.length)) (allCap.drop capIdx) >>= cont
        else
          specMergeAllQGo (h + 1) nxt (allLow.drop lowIdx) (if h < CAP_START then allLow.drop (lowIdx + (octopusStep (cur.map Prod.fst)).2.length)
            else allCap.drop (capIdx + (octopusStep (cur.map Prod.fst)).2.length)) >>= cont) =
        (specMergeAllQGo (h + 1) nxt
          (allLow.drop (∑ d ∈ Finset.range (min (h + 1) CAP_START), (sibsAt active0 d).length))
          (allCap.drop (∑ d ∈ Finset.Ico CAP_START (max (h + 1) CAP_START), (sibsAt active0 d).length)) >>= cont) := by
      by_cases hc : h < CAP_START
      · simp only [hc, ↓reduceIte] at hlow_eq_sib hcap_eq_sib ⊢
        rw [hlow_eq_sib]; simp only [Nat.add_zero] at hcap_eq_sib; rw [hcap_eq_sib]
      · simp only [hc, ↓reduceIte] at hlow_eq_sib hcap_eq_sib ⊢
        rw [hcap_eq_sib]; simp only [Nat.add_zero] at hlow_eq_sib; rw [hlow_eq_sib]
    rw [hcomp_next]
    apply checkReach_linear checkBlk_338_339 cbm_338_339 (by decide) (by decide) s338 h338_pc
      (fun i hi => by simp only [checkBlk_338_339, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
    apply checkReach_single (.JAL .x0 0x1ffed8#21) (by decide) cdm_340 (by simp) s340 h340_pc rfl
    exact ih (h + 1) (by omega) nxt hnxt_act (fun hlt p hp => hnxt_clean p hp hlt) sJ hJ_pc
      ((hJ_reg .x19 (by decide)).trans ((h338_reg .x19 (by decide)).trans ((h270_reg .x19 (by decide)).trans hx19)))
      hJ_x20
      ((hJ_reg .x21 (by decide)).trans ((h338_reg .x21 (by decide)).trans ((h270_reg .x21 (by decide)).trans hx21)))
      ((hJ_reg .x22 (by decide)).trans ((h338_reg .x22 (by decide)).trans ((h270_reg .x22 (by decide)).trans hx22)))
      ((hJ_reg .x23 (by decide)).trans ((h338_reg .x23 (by decide)).trans ((h270_reg .x23 (by decide)).trans hx23)))
      ((hJ_reg .x24 (by decide)).trans (by rw [h338_x24, hlow_eq_sib]))
      ((hJ_reg .x25 (by decide)).trans (by rw [h338_x25, hcap_eq_sib]))
      hJ_x27
      (fun i hi => (hJ_mem _).trans (h338_idx i hi))
      (fun i hi => (read_digest_congr sJ s338 _ (by unfold SCRATCH_VAL; omega) (fun _ _ => hJ_mem _)).trans (h338_val i hi))
      (fun s hs => (read_digest_congr sJ state _ (by unfold SCRATCH_SIB_LOW; omega)
        (fun w hw => (hJ_mem _).trans ((h338_mem _ (by unfold SCRATCH_SIB_LOW; omega) (Or.inr (by omega))).trans (h270_mem _)))).trans (hlow s hs))
      (fun s hs => (read_digest_congr sJ state _ (by unfold SCRATCH_SIB_CAP; omega)
        (fun w hw => (hJ_mem _).trans ((h338_mem _ (by unfold SCRATCH_SIB_CAP; omega) (Or.inr (by unfold SCRATCH_SIB_LOW SCRATCH_SIB_CAP; omega))).trans (h270_mem _)))).trans (hcap s hs))
      (fun rt s' hpc' hreg' hrt' hmem' =>
        hcont rt s' hpc'
          (fun r hr => (hreg' r hr).trans ((hJ_reg r (by rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]])).trans
            ((h338_reg r (ck_mem_subset _ _ (by decide) hr)).trans
              (h270_reg r (by rcases List.mem_cons.mp hr with rfl | hr <;> [decide; rcases List.mem_cons.mp hr with rfl | hr <;> [decide; simp at hr]])))))
          hrt'
          (fun a ha hout => (hmem' a ha hout).trans ((hJ_mem _).trans ((h338_mem a ha hout).trans (h270_mem _)))))

/-! ### Top-Level Checker Execution, Termination, and Deterministic Eval Theorems -/

private theorem ck_specDecodeProof_some {k ml mh : Nat} {proof : Proof} {salts : List Salt}
    {lowSibs capSibs : List Digest} (hk0 : k ≠ 0)
    (hdec : specDecodeProof k ml mh proof = some (salts, lowSibs, capSibs)) :
    salts = ((List.range k).map fun j =>
      BitVec.ofNat 120 (bytesToNatLE (((proof.take (15 * k)).drop (15 * j)).take 15))) ∧
    lowSibs.length = ml ∧ capSibs.length = mh ∧
    proof.length = expectedProofLen k ml mh := by
  unfold specDecodeProof at hdec
  simp only [hk0, ↓reduceIte] at hdec
  by_cases hlen : proof.length = expectedProofLen k ml mh
  · simp only [ne_eq, hlen, not_true_eq_false, ↓reduceIte] at hdec
    cases hunp : unpack5 _ _ with
    | none => rw [hunp] at hdec; cases hdec
    | some b5 =>
      rw [hunp] at hdec; dsimp only at hdec
      cases hch : (List.range ((ml + 10) / 11)).mapM (m := Option) _ with
      | none => rw [hch] at hdec; cases hdec
      | some dss =>
        rw [hch] at hdec; dsimp only at hdec
        injection hdec with ht; injection ht with hs hr; injection hr with hl hc
        subst hs; subst hl; subst hc
        exact ⟨rfl, by simp, by simp, hlen⟩
  · simp only [ne_eq, hlen, not_false_eq_true, ↓reduceIte] at hdec
    cases hdec

/-- Complete execution specification for `submission.run .check input` on EVERY `input : CheckInput`
(including oversized adversarial proofs):
1. Its boolean outcome distribution is identically equal to `specCheckQ`.
2. Every execution in its support finishes (`exit ≠ .unfinished`) with `oracleCalls ≤ CHECK_BUDGET input.positions.card`. -/
theorem check_exec_spec (input : CheckInput) :
    ((fun r => r.exit == .success) <$> submission.run .check input) =
      specCheckQ input.commitment input.positions input.values input.proof ∧
    ∀ r ∈ support (submission.run .check input),
      r.exit ≠ .unfinished ∧ r.oracleCalls ≤ CHECK_BUDGET input.positions.card := by
  have hM := ck_mem_eq; have hL := ck_len_eq; have hD := ck_depth_eq; have hC := ck_cap_eq
  have hpsize : submission.sizes.proof = 48 * LENGTH := rfl
  by_cases hplen : input.proof.length ≤ submission.sizes.proof
  · have hrun_eq : submission.run .check input =
        execute (submission.image .check) (submission.steps .check) (submission.initialState .check input) false := by
      simp only [Submission.run, hplen, decide_true, ↓reduceIte, bne_self_eq_false]
    rw [hrun_eq]
    have hbudget : 5000000000 + (checkBlk_202_214.length + (356 * LENGTH + 1 +
        (checkBlk_255_265.length + (150 * (∑ d ∈ Finset.range DEPTH, 2 ^ (DEPTH - (0 + d))) + 8 * DEPTH + 2 + 15)))) ≤
        submission.steps .check := by
      have hst : submission.steps .check = 50000000000 := rfl
      have hsum : ∑ d ∈ Finset.range 24, 2 ^ (24 - (0 + d)) ≤ 2 * 16777216 := by decide
      rw [hst, hD, hL]
      change 5000000000 + (13 + (356 * 16777216 + 1 + (11 + (150 * _ + 8 * 24 + 2 + 15)))) ≤ 50000000000
      omega
    have hcb : CHECK_BUDGET input.positions.card = 100 * input.positions.card := rfl
    have hcalls_eq : 12 * input.positions.card +
        ((5 * (CAP_START - 1 - min 0 (CAP_START - 1)) + (DEPTH - max 0 (CAP_START - 1))) * input.positions.card + 0) =
        CHECK_BUDGET input.positions.card := by
      rw [show 5 * (CAP_START - 1 - min 0 (CAP_START - 1)) + (DEPTH - max 0 (CAP_START - 1)) = 88 by decide, hcb]; omega
    have hreach : CheckReach
        (5000000000 + (checkBlk_202_214.length + (356 * LENGTH + 1 +
          (checkBlk_255_265.length + (150 * (∑ d ∈ Finset.range DEPTH, 2 ^ (DEPTH - (0 + d))) + 8 * DEPTH + 2 + 15)))))
        (submission.initialState .check input)
        (specCheckQ input.commitment input.positions input.values input.proof)
        (CHECK_BUDGET input.positions.card) := by
      rw [← hcalls_eq]
      let sorted := input.positions.attach.sort (fun i j => i.1 ≤ j.1)
      let active0 := sorted.map fun i => i.1.val
      have hlen_s : sorted.length = input.positions.card := by simp [sorted]
      have hlen_a : active0.length = input.positions.card := by simp [active0, hlen_s]
      have hcard_le : input.positions.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ input.positions
      have hsort : active0.Pairwise (· < ·) := ck_sorted_active_pairwise_lt input.positions
      have hlt_a : ∀ u ∈ active0, u < 2 ^ DEPTH := fun u hu => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact i.1.isLt
      have hbounds := octopus_universal_bounds hsort hlt_a
      have hml_lt : mLow active0 < LENGTH := hbounds.1
      have hmh_lt : mHigh active0 < 128 := hbounds.2.1
      have hreach0 := check_parse_spec (b := checkBlk_202_214.length + (356 * LENGTH + 1 +
          (checkBlk_255_265.length + (150 * (∑ d ∈ Finset.range DEPTH, 2 ^ (DEPTH - (0 + d))) + 8 * DEPTH + 2 + 15))))
        (c := 12 * input.positions.card +
          ((5 * (CAP_START - 1 - min 0 (CAP_START - 1)) + (DEPTH - max 0 (CAP_START - 1))) * input.positions.card + 0))
        input hplen
        (contComp := fun salts lowSibs capSibs => do
          let leaves ← (List.range input.positions.card).mapM fun j =>
            Option.casesOn (sorted[j]?) (pure (0, 0)) fun i => do
              let d ← leafDigestQ (salts.getD j 0) i.1 (input.values i); pure (i.1.val, d)
          let rt ← specMergeAllQ leaves lowSibs capSibs
          pure (rt == input.commitment))
        (by
          intro salts lowSibs capSibs
          dsimp only
          intro hk0 hdec s202 h202_pc hx18 hx19 hx24 hx25 hx26 hx27 _hx28 _hx29 _hx30 _hx31
            hroot_in hidx_in hval_in hproof_in hlow_in hcap_in
          have hclean := specDecodeProof_clean248 hdec
          obtain ⟨hsalts_eq, hlow_len, hcap_len, hplen_exp⟩ := ck_specDecodeProof_some hk0 hdec
          have hlow_lt : lowSibs.length < LENGTH := by rw [hlow_len]; exact hml_lt
          have hcap_lt : capSibs.length < 128 := by rw [hcap_len]; exact hmh_lt
          have hplen_ge : 15 * input.positions.card ≤ input.proof.length := by
            rw [hplen_exp]; unfold expectedProofLen; simp only [hk0, ↓reduceIte]; omega
          -- Phase 4 setup (`202..214`)
          let s215 := checkBlk_202_214.foldl execInstrBr s202
          have h215_pc : s215.pc = BitVec.ofNat 64 (0x1000 + 4 * 215) := by
            rw [pc_foldl_linear checkBlk_202_214 s202 (by decide), h202_pc, ← BitVec.ofNat_add]; rfl
          have h215_mem : ∀ a, s215.getMem a = s202.getMem a := fun a =>
            foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_202_214 s202 a (by decide) (by simp)
          have h215_reg : ∀ r, r ∉ [.x8, .x9, .x20, .x21, .x22, .x23] → s215.getReg r = s202.getReg r := fun r hr =>
            foldl_execInstrBr_getReg_preserved checkBlk_202_214 s202 r
              (reg_not_in_block checkBlk_202_214 [.x8, .x9, .x20, .x21, .x22, .x23] (by decide) r hr)
          have h215_init :
              s215.getReg .x21 = BitVec.ofNat 64 SCRATCH_IO ∧
              s215.getReg .x22 = 17#64 ∧
              s215.getReg .x23 = BitVec.ofNat 64 SCRATCH_VAL ∧
              s215.getReg .x8 = BitVec.ofNat 64 (CHECK_VAL_BASE + 256 * 0) ∧
              s215.getReg .x9 = BitVec.ofNat 64 (CHECK_PROOF_BASE + 15 * 0) ∧
              s215.getReg .x20 = BitVec.ofNat 64 0 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            all_goals
              simp only [s215, checkBlk_202_214, List.foldl_cons, List.foldl_nil, execInstrBr,
                MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
                hx18, hx25, show signExtend12 0x000#12 = 0 by decide, ck_bv64_add_zero]
              try decide
          apply checkReach_linear checkBlk_202_214 cbm_202_214 (by decide) (by decide) s202 h202_pc
            (fun i hi => by simp only [checkBlk_202_214, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
          refine checkReach_mono (b1 := 356 * input.positions.card + 1 +
            (checkBlk_255_265.length + (150 * (∑ d ∈ Finset.range DEPTH, 2 ^ (DEPTH - (0 + d))) + 8 * DEPTH + 2 + 15))) ?_
            (by omega) le_rfl
          let cont4 : List (Nat × Digest) → OracleComp World Bool := fun leaves => do
            let rt ← specMergeAllQ leaves lowSibs capSibs
            pure (rt == input.commitment)
          rw [hsalts_eq]
          change CheckReach _ s215 ((((List.range input.positions.card).drop 0).mapM fun u =>
            Option.casesOn ((input.positions.attach.sort (fun a b => a.1 ≤ b.1))[u]?) (pure (0, 0)) fun i => do
              let d ← leafDigestQ ((((List.range input.positions.card).map fun k =>
                BitVec.ofNat 120 (bytesToNatLE (((input.proof.take (15 * input.positions.card)).drop (15 * k)).take 15))).getD u 0)) i.1 (input.values i)
              pure (i.1.val, d)) >>= fun tail => cont4 ([] ++ tail)) _
          apply ck_phase4_leaf_loop (cont := cont4) input.positions input.values input.proof hplen_ge (by omega)
            0 input.positions.card (Nat.zero_add _) [] rfl (by simp) (fun _ h => by simp at h)
            s215 h215_pc h215_init.2.2.2.1 h215_init.2.2.2.2.1
            ((h215_reg .x19 (by decide)).trans hx19) h215_init.2.2.2.2.2 h215_init.1 h215_init.2.1 h215_init.2.2.1
            ((h215_reg .x24 (by decide)).trans hx24) ((h215_reg .x27 (by decide)).trans hx27)
            (fun i hi => (h215_mem _).trans (hidx_in i hi))
            (fun i hi w hw => (h215_mem _).trans (hval_in i hi w hw))
            (fun j hj => (ck_getByte_of_getMem_eq s215 s202 _ (h215_mem _)).trans (hproof_in j hj))
            (fun _ h => absurd h (Nat.not_lt_zero _))
            (fun _ h => absurd h (Nat.not_lt_zero _))
          intro leaves hleaves_len hleaves_fst hleaves_clean s255 h255_pc h255_reg h255_idx h255_val h255_mem
          dsimp only [cont4]
          -- Phase 5 setup (`255..265`)
          let s266 := checkBlk_255_265.foldl execInstrBr s255
          have h266_pc : s266.pc = BitVec.ofNat 64 (0x1000 + 4 * 266) := by
            rw [pc_foldl_linear checkBlk_255_265 s255 (by decide), h255_pc, ← BitVec.ofNat_add]; rfl
          have h266_mem : ∀ a, s266.getMem a = s255.getMem a := fun a =>
            foldl_execInstrBr_getMem_outside_sd .x0 [] checkBlk_255_265 s255 a (by decide) (by simp)
          have h266_reg : ∀ r, r ∉ [.x20, .x24, .x25] → s266.getReg r = s255.getReg r := fun r hr =>
            foldl_execInstrBr_getReg_preserved checkBlk_255_265 s255 r
              (reg_not_in_block checkBlk_255_265 [.x20, .x24, .x25] (by decide) r hr)
          have h266_init :
              s266.getReg .x24 = BitVec.ofNat 64 (SCRATCH_SIB_LOW + 32 * ∑ d ∈ Finset.range (min 0 CAP_START), (sibsAt active0 d).length) ∧
              s266.getReg .x25 = BitVec.ofNat 64 (SCRATCH_SIB_CAP + 32 * ∑ d ∈ Finset.Ico CAP_START (max 0 CAP_START), (sibsAt active0 d).length) ∧
              s266.getReg .x20 = BitVec.ofNat 64 0 := by
            refine ⟨?_, ?_, ?_⟩
            all_goals
              simp only [s266, checkBlk_255_265, List.foldl_cons, List.foldl_nil, execInstrBr,
                MachineState.getReg_setPC, getReg_setReg_if, getReg_x0, reduceCtorEq, ↓reduceIte,
                Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (Nat.zero_le _), Finset.sum_range_zero,
                Finset.Ico_self, Finset.sum_empty, Nat.mul_zero, Nat.add_zero]
              try decide
          have h266_out : ∀ a, a < 2 ^ 64 → (a < SCRATCH_IO ∨ SCRATCH_SIB_LOW ≤ a) →
              s266.getMem (BitVec.ofNat 64 a) = s202.getMem (BitVec.ofNat 64 a) := fun a ha hout =>
            (h266_mem _).trans ((h255_mem a ha hout).trans (h215_mem _))
          apply checkReach_linear checkBlk_255_265 cbm_255_265 (by decide) (by decide) s255 h255_pc
            (fun i hi => by simp only [checkBlk_255_265, List.length_cons, List.length_nil] at hi; interval_cases i <;> rfl)
          have hmerge_eq : (specMergeAllQ leaves lowSibs capSibs >>= fun rt => pure (rt == input.commitment)) =
              (specMergeAllQGo 0 leaves
                (lowSibs.drop (∑ d ∈ Finset.range (min 0 CAP_START), (sibsAt active0 d).length))
                (capSibs.drop (∑ d ∈ Finset.Ico CAP_START (max 0 CAP_START), (sibsAt active0 d).length)) >>=
                fun rt => pure (rt == input.commitment)) := by
            simp [specMergeAllQ]
          rw [hmerge_eq, ← hlen_a]
          apply ck_phase5_outer_merge active0 hsort hlt_a (by intro h; have := congrArg List.length h; rw [hlen_a, List.length_nil] at this; exact hk0 this)
            lowSibs capSibs hlow_len hcap_len hclean.1 hclean.2 0 DEPTH (Nat.zero_add _) leaves
            (by simpa [activeAt, active0, sorted, hlen_s] using hleaves_fst)
            (fun _ => hleaves_clean) s266 h266_pc
            ((h266_reg .x19 (by decide)).trans ((h255_reg .x19 (by decide)).trans ((h215_reg .x19 (by decide)).trans hx19)))
            h266_init.2.2
            ((h266_reg .x21 (by decide)).trans ((h255_reg .x21 (by decide)).trans h215_init.1))
            ((h266_reg .x22 (by decide)).trans ((h255_reg .x22 (by decide)).trans h215_init.2.1))
            ((h266_reg .x23 (by decide)).trans ((h255_reg .x23 (by decide)).trans h215_init.2.2.1))
            h266_init.1 h266_init.2.1
            ((h266_reg .x27 (by decide)).trans ((h255_reg .x27 (by decide)).trans ((h215_reg .x27 (by decide)).trans (by rw [hx27, hleaves_len]))))
            (fun i hi => (h266_mem _).trans (h255_idx i hi))
            (fun i hi => (read_digest_congr s266 s255 _ (by unfold SCRATCH_VAL; omega) (fun _ _ => h266_mem _)).trans (h255_val i hi))
            (fun s hs => (read_digest_congr s266 s202 _ (by unfold SCRATCH_SIB_LOW; omega)
              (fun w hw => h266_out _ (by unfold SCRATCH_SIB_LOW; omega) (Or.inr (by omega)))).trans (hlow_in s hs))
            (fun s hs => (read_digest_congr s266 s202 _ (by unfold SCRATCH_SIB_CAP; omega)
              (fun w hw => h266_out _ (by unfold SCRATCH_SIB_CAP; omega) (Or.inr (by unfold SCRATCH_SIB_LOW SCRATCH_SIB_CAP; omega)))).trans (hcap_in s hs))
          intro rt s341 h341_pc h341_reg h341_rt h341_mem
          exact ck_phase6_root_cmp rt input.commitment s341 h341_pc
            ((h341_reg .x23 (by decide)).trans ((h266_reg .x23 (by decide)).trans ((h255_reg .x23 (by decide)).trans h215_init.2.2.1)))
            ((h341_reg .x26 (by decide)).trans ((h266_reg .x26 (by decide)).trans ((h255_reg .x26 (by decide)).trans ((h215_reg .x26 (by decide)).trans hx26))))
            h341_rt
            ((read_digest_congr s341 s202 _ (by unfold CHECK_ROOT_BASE; omega)
              (fun w hw => (h341_mem _ (by unfold CHECK_ROOT_BASE; omega) (Or.inl (by unfold CHECK_ROOT_BASE SCRATCH_IO; omega))).trans
                (h266_out _ (by unfold CHECK_ROOT_BASE; omega) (Or.inl (by unfold CHECK_ROOT_BASE SCRATCH_IO; omega))))).trans hroot_in))
      refine Eq.mp (congrArg (fun comp => CheckReach _ (submission.initialState .check input) comp _) ?_) hreach0
      unfold specCheckQ
      dsimp only [active0, sorted]
      split_ifs
      · rfl
      · cases specDecodeProof input.positions.card
            (mLow ((input.positions.attach.sort (fun i j => i.1 ≤ j.1)).map fun i => i.1.val))
            (mHigh ((input.positions.attach.sort (fun i j => i.1 ≤ j.1)).map fun i => i.1.val))
            input.proof with
        | none => rfl
        | some res =>
          rcases res with ⟨salts, lowSibs, capSibs⟩
          dsimp only
          congr 1
          apply congrArg (fun f => (List.range input.positions.card).mapM f)
          funext j
          cases (input.positions.attach.sort (fun i j => i.1 ≤ j.1))[j]? <;> rfl
    exact hreach (submission.steps .check) hbudget
  · -- Oversized adversarial proof (`input.proof.length > 48 * LENGTH`)
    have hrun_eq : submission.run .check input = pure ⟨.failure, Riscv.initialMachine, 0, 0⟩ := by
      simp only [Submission.run, hplen, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hrun_eq]
    refine ⟨?_, fun r hr => ?_⟩
    · simp only [map_pure]
      change pure false = specCheckQ input.commitment input.positions input.values input.proof
      unfold specCheckQ
      dsimp only
      by_cases hk0 : input.positions.card = 0
      · simp only [hk0, ↓reduceIte]
        have hne_nil : input.proof.isEmpty = false := by
          cases hp : input.proof with
          | nil => exfalso; rw [hp, List.length_nil, hpsize] at hplen; omega
          | cons _ _ => rfl
        rw [hne_nil]
      · simp only [hk0, ↓reduceIte]
        have hbounds := octopus_universal_bounds (ck_sorted_active_pairwise_lt input.positions)
          (fun u hu => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
            have hp : 2 ^ DEPTH = LENGTH := rfl; rw [hp]; exact i.1.isLt)
        have hlen_a : ((input.positions.attach.sort (fun i j => i.1 ≤ j.1)).map fun i => i.1.val).length = input.positions.card := by simp
        have hexp_le : expectedProofLen input.positions.card
            (mLow ((input.positions.attach.sort (fun i j => i.1 ≤ j.1)).map fun i => i.1.val))
            (mHigh ((input.positions.attach.sort (fun i j => i.1 ≤ j.1)).map fun i => i.1.val)) ≤ 48 * LENGTH := by
          simpa [hlen_a] using hbounds.2.2
        have hdec_none : specDecodeProof input.positions.card
            (mLow ((input.positions.attach.sort (fun i j => i.1 ≤ j.1)).map fun i => i.1.val))
            (mHigh ((input.positions.attach.sort (fun i j => i.1 ≤ j.1)).map fun i => i.1.val)) input.proof = none := by
          unfold specDecodeProof
          simp only [hk0, ↓reduceIte]
          split_ifs with hne_exp
          · rfl
          · omega
        rw [hdec_none]
    · simp only [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨by decide, Nat.zero_le _⟩

/-- Helper: every result in `support (oracle.run comp)` projects to `support comp`. -/
private theorem oracle_run_fst_mem_support (oracle : Oracle) {α : Type}
    (comp : OracleComp World α) (r : α × Nat) (hr : r ∈ support (oracle.run comp)) :
    r.1 ∈ support comp := by
  induction comp using OracleComp.inductionOn generalizing r with
  | pure x =>
    rw [oracle_run_pure, support_pure, Set.mem_singleton_iff] at hr
    rw [hr]; simp
  | query_bind q f ih =>
    cases q with
    | inl n =>
      rw [oracle_run_bind] at hr
      simp only [mem_support_bind_iff] at hr
      obtain ⟨⟨v, _⟩, _, ⟨r', c'⟩, hr', heq⟩ := hr
      simp only [support_pure, Set.mem_singleton_iff] at heq
      have h1 : r.1 = r' := congrArg Prod.fst heq
      rw [h1]
      exact (mem_support_bind_iff _ _ _).mpr ⟨v, mem_support_query _ _, ih v (r', c') hr'⟩
    | inr pq =>
      rw [oracle_run_public_bind] at hr
      simp only [mem_support_bind_iff] at hr
      obtain ⟨⟨r', c'⟩, hr', heq⟩ := hr
      simp only [support_pure, Set.mem_singleton_iff] at heq
      have h1 : r.1 = r' := congrArg Prod.fst heq
      rw [h1]
      exact (mem_support_bind_iff _ _ _).mpr ⟨oracle.answer (m := Id) pq, mem_support_query _ _, ih _ (r', c') hr'⟩

/-- Every `check` execution terminates within fuel on every oracle and every (honest or adversarial) input. -/
theorem check_termination (oracle : Oracle) (input : CheckInput) :
    Pr{let r ← oracle.run (submission.run .check input)}[r.1.exit ≠ .unfinished] = 1 := by
  have hall : ∀ r ∈ support (oracle.run (submission.run .check input)), r.1.exit ≠ .unfinished := fun r hr =>
    ((check_exec_spec input).2 r.1 (oracle_run_fst_mem_support oracle _ r hr)).1
  have hcongr : Pr{let r ← oracle.run (submission.run .check input)}[r.1.exit ≠ .unfinished] =
      Pr{let _ ← oracle.run (submission.run .check input)}[True] :=
    prEvent_congr_of_support _ _ (fun _ => True) fun r hr => ⟨fun _ => trivial, fun _ => hall r hr⟩
  rw [hcongr]
  have hadd := prEvent_true_add_prFail (oracle.run (submission.run .check input))
  rw [OracleComp.prFail_eq_zero, add_zero] at hadd
  exact hadd

private theorem oracle_eval_pure (oracle : Oracle) {α : Type} (x : α) :
    oracle.eval (pure x : OracleComp PublicSpec α) = (x, 0) := rfl

private theorem oracle_eval_bind (oracle : Oracle) {α β : Type} (c : OracleComp PublicSpec α)
    (f : α → OracleComp PublicSpec β) :
    oracle.eval (c >>= f) =
      let (a, c1) := oracle.eval c
      let (b, c2) := oracle.eval (f a)
      (b, c1 + c2) := by
  simp only [Oracle.eval, simulateQ_bind, WriterT.run_bind]
  rfl

private theorem oracle_eval_query (oracle : Oracle) (q : PublicSpec.Domain) :
    oracle.eval (PublicSpec.query q : OracleComp PublicSpec (PublicSpec.Range q)) =
      (oracle.answer (m := Id) q, 1) := by
  rcases q with x | (x | y) <;>
    simp [Oracle.eval, Oracle.answer, QueryImpl.withAddCost, QueryImpl.withCost] <;> rfl

/-- Deterministic `checkHandler` evaluation lands inside `support (fixedOracleRun oracle comp)`. -/
private theorem eval_checkHandler_mem_fixed (oracle : Oracle) {α : Type} (comp : OracleComp World α) :
    (oracle.eval (simulateQ checkHandler comp)).1 ∈ support (fixedOracleRun oracle comp) := by
  induction comp using OracleComp.inductionOn with
  | pure x =>
    rw [simulateQ_pure, oracle_eval_pure, fixed_oracle_run_pure]
    simp
  | query_bind q f ih =>
    rw [simulateQ_bind, simulateQ_query]
    cases q with
    | inl n =>
      rw [fixed_oracle_run_private]
      change (oracle.eval (pure (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) >>= fun a => simulateQ checkHandler (f a))).1 ∈ _
      rw [pure_bind]
      exact (mem_support_bind_iff _ _ _).mpr ⟨⟨0, Nat.zero_lt_succ n⟩, mem_support_query _ _, ih ⟨0, Nat.zero_lt_succ n⟩⟩
    | inr pq =>
      rw [fixed_oracle_run_public]
      change (oracle.eval ((PublicSpec.query pq : OracleComp PublicSpec _) >>= fun a => simulateQ checkHandler (f a))).1 ∈ _
      rw [oracle_eval_bind, oracle_eval_query]
      exact ih (oracle.answer (m := Id) pq)

/-- Deterministic `checkHandler` evaluation respects any `PublicQueryBound` on `comp`. -/
private theorem eval_checkHandler_cost_le (oracle : Oracle) {α : Type} (comp : OracleComp World α) (B : Nat)
    (hb : PublicQueryBound comp B) :
    (oracle.eval (simulateQ checkHandler comp)).2 ≤ B := by
  induction comp using OracleComp.inductionOn generalizing B with
  | pure x =>
    rw [simulateQ_pure, oracle_eval_pure]; exact Nat.zero_le _
  | query_bind q f ih =>
    change Oracle.callCost q ≤ B ∧ (∀ y, PublicQueryBound (f y) (B - Oracle.callCost q)) at hb
    rw [simulateQ_bind, simulateQ_query]
    cases q with
    | inl n =>
      change (oracle.eval (pure (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) >>= fun a => simulateQ checkHandler (f a))).2 ≤ B
      rw [pure_bind]
      exact ih ⟨0, Nat.zero_lt_succ n⟩ B (by simpa [Oracle.callCost] using hb.2 ⟨0, Nat.zero_lt_succ n⟩)
    | inr pq =>
      change (oracle.eval ((PublicSpec.query pq : OracleComp PublicSpec _) >>= fun a => simulateQ checkHandler (f a))).2 ≤ B
      rw [oracle_eval_bind, oracle_eval_query]
      dsimp only
      have h1 : 1 ≤ B := by simpa [Oracle.callCost] using hb.1
      have h2 := ih (oracle.answer (m := Id) pq) (B - 1) (by simpa [Oracle.callCost] using hb.2 (oracle.answer (m := Id) pq))
      omega

/-- Exact equivalence between the submitted machine's deterministic `scheme.check` and `specCheckEval`,
plus the exact `CHECK_BUDGET` query bound! -/
theorem check_scheme_eval (oracle : Oracle) (root : Commitment) (positions : Positions)
    (values : Values positions) (proof : Proof) :
    (oracle.eval (submission.scheme.check root positions values proof)).1 =
      specCheckEval oracle.compression root positions values proof ∧
    (oracle.eval (submission.scheme.check root positions values proof)).2 ≤ CHECK_BUDGET positions.card := by
  have hcheck_eq : submission.scheme.check root positions values proof =
      simulateQ checkHandler (specCheckQ root positions values proof) := by
    simp only [Submission.scheme, ← simulateQ_map, (check_exec_spec ⟨root, positions, values, proof⟩).1]
  rw [hcheck_eq]
  constructor
  · have hmem := eval_checkHandler_mem_fixed oracle (specCheckQ root positions values proof)
    rw [specCheckQ_fixed_eq oracle root positions values proof, support_pure, Set.mem_singleton_iff] at hmem
    exact hmem
  · exact eval_checkHandler_cost_le oracle (specCheckQ root positions values proof) (CHECK_BUDGET positions.card)
      (specCheckQ_query_bound root positions values proof)

end CommitGolfCandidate
