import CommitGolfCandidate.W64C7CheckLoop

/-! # Composed record loop (`wordPC 1306` -> `wordPC 1828`)

Chains `CheckLoop.unpack_rec_run_framed` -> `CheckRecord.leaf_to_group_run` ->
`CheckRec2.group_check_run_exact` into:
- `record_step_run` (one record, `92` oracle calls, `≤ 9400` cycles)
- `jump_22_to_1306` (loop back-edge `ch[22]`, 1 cycle) -/
namespace CommitGolfCandidate.W64C7.CheckLoop2
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedParent
open TwoPermutationPrototype.Grouped (wordPC)
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckRec
open CommitGolfCandidate.W64C7.CheckCompose CommitGolfCandidate.W64C7.CheckRecord
open CommitGolfCandidate.W64C7.CheckLoop

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer

/-! ### Exact buffer constants (non-ambiguous aliases) -/

abbrev REC_B : Nat := CheckUnpack.REC_BUF
abbrev NODE_BUF : Nat := 16384
abbrev MARK_BUF : Nat := 4096
abbrev IND_B : Nat := 9395245088
abbrev VAL_B : Nat := 9529462880
abbrev PRF_B : Nat := 13824430176

private theorem readBuffer_eq_of_bytes_eq {s t : MachineState} {base len : Nat}
    (h : ∀ b, base ≤ b → b < base + len → t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) :
    readBuffer t base len = readBuffer s base len := by
  unfold readBuffer
  congr 1; apply Finset.sum_congr rfl; intro j hj
  rw [h (base + j) (by omega) (by have := Finset.mem_range.mp hj; omega)]

/-! ### Helper lemmas -/

private theorem exec_charge_eval_lift (oracle : Oracle) (s t : MachineState)
    (steps cyc fuel : Nat)
    (h : execute cimg steps s false = (do let z ← execute cimg fuel t false; pure (z.charge cyc 0))) :
    let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
    checkEvaluation oracle (recordRows (execute cimg steps s false)) =
      ((rest.1.1.charge cyc 0, rest.1.2), rest.2) := by
  intro rest
  rw [h, record_rows_bind, check_evaluation_bind]
  rcases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with ⟨⟨ex, rs⟩, k⟩
  cases ex
  simp only [rest, hres, record_rows_pure, check_evaluation_pure, pure_bind, List.append_nil, Nat.add_zero,
    Execution.charge]

private theorem exec_pure_eval_lift (oracle : Oracle) (s : MachineState)
    (steps : Nat) (z : Execution)
    (h : execute cimg steps s false = pure z) :
    checkEvaluation oracle (recordRows (execute cimg steps s false)) = ((z, []), 0) := by
  rw [h, record_rows_pure, check_evaluation_pure]

private theorem getByte_eq_of_mem_frame {s t : MachineState} {b : Nat}
    (hb : b < 2 ^ 64)
    (hrec : b < REC_B ∨ REC_B + 560 ≤ b)
    (hsb : b < STATE_BUF ∨ STATE_BUF + 32 ≤ b)
    (hfr : ∀ a : BitVec 64, (a.toNat < REC_B ∨ REC_B + 560 ≤ a.toNat) →
      (a.toNat < STATE_BUF ∨ STATE_BUF + 32 ≤ a.toNat) → t.getMem a = s.getMem a) :
    t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b) := by
  unfold MachineState.getByte
  have hal_val : (alignToDword (BitVec.ofNat 64 b)).toNat = b - b % 8 := by
    rw [CheckHard.alignToDword_ofNat_lt b hb]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hfr (alignToDword (BitVec.ofNat 64 b))
        (by rw [hal_val]; unfold REC_B CheckUnpack.REC_BUF at hrec ⊢; rcases hrec with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by rw [hal_val]; unfold STATE_BUF at hsb ⊢; rcases hsb with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]

private theorem getMem_eq_of_getByte_frame {s t : MachineState} {a : Nat}
    (ha : a % 8 = 0) (ha_lt : a + 8 ≤ 2 ^ 64)
    (hbyte : ∀ j < 8, t.getByte (BitVec.ofNat 64 (a + j)) = s.getByte (BitVec.ofNat 64 (a + j))) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hget : ∀ st : MachineState,
      (st.getMem (BitVec.ofNat 64 a)).getLsbD k =
        (st.getByte (BitVec.ofNat 64 (a + k / 8))).getLsbD (k % 8) := fun st => by
    unfold MachineState.getByte
    have hal : alignToDword (BitVec.ofNat 64 (a + k / 8)) = BitVec.ofNat 64 a := by
      apply BitVec.eq_of_toNat_eq
      rw [CheckHard.alignToDword_ofNat_lt (a + k / 8) (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a + k / 8 - (a + k / 8) % 8 < 2 ^ 64)]
      change a + k / 8 - (a + k / 8) % 8 = a % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]; omega
    have hsh : (BitVec.ofNat 64 (a + k / 8) &&& (7 : BitVec 64)).toNat * 8 = 8 * (k / 8) := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h7 : (7 : BitVec 64).toNat = 7 := rfl
      rw [h7, Nat.and_two_pow_sub_one_eq_mod _ 3]; omega
    rw [hal]
    change (st.getMem (BitVec.ofNat 64 a)).getLsbD k =
      ((st.getMem (BitVec.ofNat 64 a) >>> ((BitVec.ofNat 64 (a + k / 8) &&& (7 : BitVec 64)).toNat * 8)).setWidth 8).getLsbD (k % 8)
    rw [hsh, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    simp only [show k % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (k / 8) + k % 8 = k by omega]
  rw [hget t, hget s, hbyte (k / 8) (by omega)]

/-! ### `C7PartialOpening`: the record-loop contribution to `C7Opening` -/

/-- Verified per-record opening prefix emitted during the `1306 -> 1828` loop. -/
def C7PartialOpening (oracle : Oracle) (pos : Index) (val : Entry)
    (groupNode : BitVec 256) (rows : List PublicRow) : Prop :=
  ∃ (nonce : Fin 2 → BitVec 64) (qPayload : BitVec 1024) (qReply : Block),
    let r1 := CheckRecord.pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)
    let r2 := CheckRecord.pinnedSecondRow oracle.permutation pos nonce r1.2 (CheckRec.entryWords val)
    PublicRow.permutation r1.1 r1.2 ∈ rows ∧
    PublicRow.permutation r2.1 r2.2 ∈ rows ∧
    PublicRow.permutation (CheckRecord.quartetEncode qPayload) qReply ∈ rows ∧
    qPayload.extractLsb' (256 * (pos.val % 4)) 256 = CheckRecord.outputDigest r2.2 ∧
    GradedParent.C2.T.Rows.Path (C7Step rows) (4194304 + (pos.val / 4 ^^^ 1)) 0 14
      (CheckRecord.quartetNode (pos.val / 4) qReply) groupNode

private theorem path_mono_c7 {a c : List PublicRow} (hinc : ∀ v ∈ a, v ∈ c)
    {node d0 d1 : Nat} {x y : BitVec 256}
    (hp : GradedParent.C2.T.Rows.Path (C7Step a) node d0 d1 x y) :
    GradedParent.C2.T.Rows.Path (C7Step c) node d0 d1 x y := by
  induction hp with
  | done n ht v => exact .done n ht v
  | next hs _ ih => exact .next (c7Step_mono hinc hs) ih

theorem C7PartialOpening.mono {oracle : Oracle} {pos : Index} {val : Entry}
    {gn : BitVec 256} {a c : List PublicRow}
    (hinc : ∀ v ∈ a, v ∈ c) (hp : C7PartialOpening oracle pos val gn a) :
    C7PartialOpening oracle pos val gn c := by
  obtain ⟨nonce, qPay, qRep, h1, h2, h3, h4, h5⟩ := hp
  exact ⟨nonce, qPay, qRep, hinc _ h1, hinc _ h2, hinc _ h3, h4, path_mono_c7 hinc h5⟩

/-! ### Step 1: `record_step_run` (`wordPC 1306` -> fail | `wordPC 22` | `wordPC 1828`) -/

theorem record_step_run (oracle : Oracle) (s : MachineState)
    (idx rem recPtr streamBase startBit proofLen : Nat) (origX1 : Word)
    (pos : Index) (val : Entry) (streamBytes : List Byte) (fuel : Nat)
    (hrem : 1 ≤ rem) (hrem_lt : rem < 2 ^ 64) (hidx : idx < LENGTH)
    (hpc : s.pc = wordPC 1306)
    (hx1 : s.getReg .x1 = origX1)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 SALT_BUF)
    (hx5 : s.getReg .x5 = 0)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (IND_B + 8 * idx))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 PRF_B)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 rem)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (VAL_B + 256 * idx - 40))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 QUART_BASE)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hpos_mem : s.getMem (BitVec.ofNat 64 (IND_B + 8 * idx)) = BitVec.ofNat 64 pos.val)
    (hval : readEntry s (VAL_B + 256 * idx) = val)
    (hrec : s.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 recPtr)
    (hxs : s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase)
    (hxb : s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 startBit)
    (hstream_end : PRF_B + proofLen = streamBase + streamBytes.length)
    (hbytes : ∀ k < streamBytes.length, s.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0)
    (hrec_al : recPtr % 8 = 0) (hrec_hi : recPtr + 488 ≤ MEM_CAP)
    (hrec_disj_rec : recPtr + 488 ≤ REC_B ∨ REC_B + 560 ≤ recPtr)
    (hrec_disj_sb : recPtr + 488 ≤ STATE_BUF ∨ STATE_BUF + 32 ≤ recPtr)
    (hs_ge : STATE_BUF + 32 ≤ streamBase)
    (hs_ge_val : VAL_B + 256 * LENGTH ≤ streamBase)
    (hs_disj_rec : streamBase + streamBytes.length ≤ REC_B ∨ REC_B + 560 ≤ streamBase)
    (hend_fit : PRF_B + proofLen + 8 ≤ MEM_CAP)
    (hbw_fit : startBit + 334 + 7 < 2 ^ 64)
    (hbp_le : startBit ≤ 8 * streamBytes.length)
    (hqzero : ∀ j < 72, s.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0)
    (hmark_bin : ∀ g, 256 ≤ g → g < 512 →
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0 ∨
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 1) :
    let g := 256 + pos.val / 65536
    let stepBound := 8253
    (∃ ex : Execution, ∃ rows : List PublicRow,
      checkEvaluation oracle (recordRows (execute cimg (stepBound + fuel) s false)) = ((ex, rows), ex.oracleCalls) ∧
      ex.exit = .failure ∧ ex.cycles ≤ 9400 ∧ ex.oracleCalls ≤ 92) ∨
    (startBit + 334 ≤ 8 * streamBytes.length ∧
      ∃ (t : MachineState) (rows : List PublicRow) (cy : Nat),
        t.pc = (if rem = 1 then wordPC 1828 else wordPC 22) ∧
        t.getReg .x1 = origX1 ∧
        t.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE ∧
        t.getReg .x4 = BitVec.ofNat 64 SALT_BUF ∧
        t.getReg .x5 = 0 ∧
        t.getReg .x8 = BitVec.ofNat 64 (IND_B + 8 * (idx + 1)) ∧
        t.getReg .x9 = s.getReg .x9 ∧
        t.getReg .x15 = BitVec.ofNat 64 PRF_B ∧
        t.getReg .x17 = BitVec.ofNat 64 proofLen ∧
        t.getReg .x18 = BitVec.ofNat 64 (rem - 1) ∧
        t.getReg .x19 = BitVec.ofNat 64 (VAL_B + 256 * (idx + 1) - 40) ∧
        t.getReg .x20 = BitVec.ofNat 64 QUART_BASE ∧
        t.getReg .x23 = BitVec.ofNat 64 OUT_BUF ∧
        t.getReg .x24 = BitVec.ofNat 64 PAIR_BUF ∧
        t.getReg .x25 = BitVec.ofNat 64 NODE_BUF ∧
        t.getReg .x26 = BitVec.ofNat 64 MARK_BUF ∧
        t.getReg .x27 = s.getReg .x27 ∧
        readBuf32 t 4294971392 = readBuf32 s 4294971392 ∧
        t.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 (recPtr + 488) ∧
        t.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase ∧
        t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (startBit + 334) ∧
        (∀ k < streamBytes.length, t.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0) ∧
        (∀ j < 72, t.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0) ∧
        t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 1 ∧
        (s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) ≠ 0 →
          readBuf32 t (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g)) ∧
        GradedParent.C2.T.Rows.Canonical (readBuf32 t (NODE_BUF + 32 * g)) ∧
        (∀ n, 256 ≤ n → n < 512 → n ≠ g →
          t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) ∧
          readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n)) ∧
        (∀ n, 1 ≤ n → n < 256 →
          readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n)) ∧
        (∀ j, idx + 1 ≤ j → j < LENGTH →
          t.getMem (BitVec.ofNat 64 (IND_B + 8 * j)) = s.getMem (BitVec.ofNat 64 (IND_B + 8 * j)) ∧
          readEntry t (VAL_B + 256 * j) = readEntry s (VAL_B + 256 * j)) ∧
        C7PartialOpening oracle pos val (readBuf32 t (NODE_BUF + 32 * g)) rows ∧
        cy ≤ 9400 ∧
        (∃ slack : Nat,
          let rest := checkEvaluation oracle (recordRows (execute cimg (fuel + slack) t false))
          checkEvaluation oracle (recordRows (execute cimg (stepBound + fuel) s false)) =
            ((rest.1.1.charge cy 92, rows ++ rest.1.2), 92 + rest.2))) := by
  intro g stepBound
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hlen : LENGTH = 2 ^ 24 := rfl
  have hpos_lt : pos.val < 2 ^ 24 := by have := pos.isLt; unfold LENGTH LOG_LENGTH at this; exact this
  have hg1 : 256 ≤ g := by dsimp only [g]; omega
  have hg2 : g < 512 := by dsimp only [g]; omega
  have hpos_al : (IND_B + 8 * idx) % 8 = 0 := by unfold IND_B; omega
  have hpos_fit : (IND_B + 8 * idx) + 8 ≤ MEM_CAP := by unfold IND_B MEM_CAP LENGTH LOG_LENGTH at *; omega
  have hpos_disj_rec : (IND_B + 8 * idx) + 8 ≤ REC_B ∨ REC_B + 560 ≤ IND_B + 8 * idx := Or.inr (by unfold REC_B CheckUnpack.REC_BUF IND_B; omega)
  have hpos_disj_sb : (IND_B + 8 * idx) + 8 ≤ STATE_BUF ∨ STATE_BUF + 32 ≤ IND_B + 8 * idx := Or.inr (by unfold STATE_BUF IND_B; omega)
  obtain ⟨hfail_u, hok_u⟩ := unpack_rec_run_framed s (IND_B + 8 * idx) pos.val recPtr streamBase startBit
    PRF_B proofLen origX1 streamBytes (7513 + fuel) hpc hx1 hx8 hx15 hx17 hpos_mem hrec hxs hxb
    hstream_end hbytes hpos_al hpos_fit hpos_disj_rec hpos_disj_sb hrec_al hrec_hi hrec_disj_rec hrec_disj_sb
    hs_ge hend_fit hbw_fit hbp_le
  by_cases hbits : startBit + 334 ≤ 8 * streamBytes.length
  · obtain ⟨u, cy0, hcy0, hu_pc, hu_1, hu_21, hu_sb0, hu_sb16, _, _, _, _, _, _, _, _, _, hu_reg, hu_mem, hu_exec⟩ :=
      hok_u hbits
    have hu_bframe : ∀ b < 2 ^ 64, (b < REC_B ∨ REC_B + 560 ≤ b) → (b < STATE_BUF ∨ STATE_BUF + 32 ≤ b) →
        u.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b) :=
      fun b hb hr hs => getByte_eq_of_mem_frame hb hr hs (fun a har has => hu_mem a har (Or.inl has))
    have hu_x3 := (hu_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx3
    have hu_x4 := (hu_reg .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4
    have hu_x5 := (hu_reg .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5
    have hu_x8 := (hu_reg .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx8
    have hu_x15 := (hu_reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15
    have hu_x17 := (hu_reg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx17
    have hu_x18 := (hu_reg .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx18
    have hu_x19 := (hu_reg .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19
    have hu_x20 := (hu_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20
    have hu_x23 := (hu_reg .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx23
    have hu_x24 := (hu_reg .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx24
    have hu_x25 := (hu_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25
    have hu_x26 := (hu_reg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx26
    have hu_pos : u.getMem (BitVec.ofNat 64 (IND_B + 8 * idx)) = BitVec.ofNat 64 pos.val := by
      rw [hu_mem _
            (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold IND_B; omega)]; unfold CheckUnpack.REC_BUF IND_B; omega))
            (Or.inl (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold IND_B; omega)]; unfold STATE_BUF IND_B; omega)))]
      exact hpos_mem
    have hu_val : readEntry u (VAL_B + 256 * idx) = val := by
      rw [← hval]; unfold readEntry
      exact readBuffer_eq_of_bytes_eq (fun b hb1 hb2 =>
        hu_bframe b (by unfold VAL_B at hb2; omega)
          (Or.inr (by unfold REC_B CheckUnpack.REC_BUF VAL_B at *; omega))
          (Or.inr (by unfold STATE_BUF VAL_B at *; omega)))
    have hu_q0 : ∀ j < 72, u.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0 := fun j hj => by
      rw [hu_bframe (QUART_BUF + j) (by unfold QUART_BUF; omega)
            (Or.inl (by unfold QUART_BUF REC_B CheckUnpack.REC_BUF; omega))
            (Or.inl (by unfold QUART_BUF STATE_BUF; omega))]
      exact hqzero j hj
    obtain ⟨v, qPay, qRep, rows_c, st1, cy1, hv_pc, hv_6, hqpay, hv_path, hv_can, hv_q0,
            hst1, hcy1, hv_reg, hv_bframe, hv_exec⟩ :=
      leaf_to_group_run oracle u (IND_B + 8 * idx) idx pos val 0 hidx hu_pc
        hu_x3 hu_x4 hu_x5 hu_x8 hu_x19 hu_x20 hu_21 hu_x23 hu_x24 hu_x26
        hu_pos hpos_al hpos_fit hu_val hu_q0
    have hv_x1 := (hv_reg .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_1
    have hv_x3 := (hv_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_x3
    have hv_x4 := (hv_reg .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_x4
    have hv_x5 := (hv_reg .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_x5
    have hv_x8 := (hv_reg .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_x8
    have hv_x15 := (hv_reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_x15
    have hv_x17 := (hv_reg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_x17
    have hv_x18 := (hv_reg .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_x18
    have hv_x19 := (hv_reg .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_x19
    have hv_x20 := (hv_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_x20
    have hv_x23 := (hv_reg .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_x23
    have hv_x24 := (hv_reg .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_x24
    have hv_x25 := (hv_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_x25
    have hv_x26 := (hv_reg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu_x26
    have hsv_byte : ∀ b < 2 ^ 64,
        (b < SCRATCH_A ∨ SCRATCH_A + 344 ≤ b) →
        (b < 12120 ∨ QUART_BUF + 200 ≤ b) →
        (b < VAL_B + 256 * idx - 32 ∨ VAL_B + 256 * idx + 168 ≤ b) →
        (b < REC_B ∨ REC_B + 560 ≤ b) →
        (b < STATE_BUF ∨ STATE_BUF + 32 ≤ b) →
        v.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b) :=
      fun b hb h1 h2 h3 h4 h5 => (hv_bframe b hb h1 h2 h3).trans (hu_bframe b hb h4 h5)
    have hv_mark_eq : ∀ n, 256 ≤ n → n < 512 →
        v.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) :=
      fun n h1 h2 => getMem_eq_of_getByte_frame (by unfold MARK_BUF; omega) (by unfold MARK_BUF; omega)
        (fun j hj => hsv_byte (MARK_BUF + 8 * n + j) (by unfold MARK_BUF; omega)
          (Or.inl (by unfold MARK_BUF SCRATCH_A; omega))
          (Or.inl (by unfold MARK_BUF; omega))
          (Or.inl (by unfold MARK_BUF VAL_B; omega))
          (Or.inl (by unfold MARK_BUF REC_B CheckUnpack.REC_BUF; omega))
          (Or.inl (by unfold MARK_BUF STATE_BUF; omega)))
    have hv_mark_bin : v.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0 ∨
        v.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 1 := by
      rw [hv_mark_eq g hg1 hg2]; exact hmark_bin g hg1 hg2
    have h0_v : checkEvaluation oracle (recordRows (execute cimg 0 v false)) =
        (({ exit := .unfinished, state := v, cycles := 0, oracleCalls := 0 }, []), 0) := by
      have : execute cimg 0 v false = pure { exit := .unfinished, state := v, cycles := 0, oracleCalls := 0 } := by
        simp [execute]
      rw [this, record_rows_pure, check_evaluation_pure]
    set emitted : List PublicRow :=
      PublicRow.permutation (CheckRecord.pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)).1
        (CheckRecord.pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)).2 ::
      PublicRow.permutation (CheckRecord.pinnedSecondRow oracle.permutation pos (readNonce2 u REC_B)
        (CheckRecord.pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)).2 (CheckRec.entryWords val)).1
        (CheckRecord.pinnedSecondRow oracle.permutation pos (readNonce2 u REC_B)
        (CheckRecord.pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)).2 (CheckRec.entryWords val)).2 ::
      PublicRow.permutation (CheckRecord.quartetEncode qPay) qRep :: rows_c
    have hv_exec' : checkEvaluation oracle (recordRows (execute cimg st1 u false)) =
        (({ exit := .unfinished, state := v, cycles := cy1, oracleCalls := 92 }, emitted), 92) := by
      simpa only [Nat.add_zero, List.append_nil, h0_v, Execution.charge, emitted] using hv_exec
    have hrem_fuel : 7513 + fuel + (740 - cy0) = st1 + (7513 + fuel + (740 - cy0) - st1) := by omega
    have hstep1 : checkEvaluation oracle (recordRows (execute cimg (stepBound + fuel) s false)) =
        let r := checkEvaluation oracle (recordRows (execute cimg (7513 + fuel + (740 - cy0) - st1) v false))
        ((r.1.1.charge (cy0 + cy1) 92, emitted ++ r.1.2), 92 + r.2) := by
      have hu_e := exec_charge_eval_lift oracle s u (stepBound + fuel) cy0 (7513 + fuel + (740 - cy0))
        (by rw [show stepBound + fuel = 740 + (7513 + fuel) by omega]; exact hu_exec)
      rw [hu_e, hrem_fuel, checkEval_execute_unfinished_add oracle st1 _ u v cy1 92 92 emitted hv_exec']
      have hsub : st1 + (7513 + fuel + (740 - cy0) - st1) - st1 = 7513 + fuel + (740 - cy0) - st1 := by omega
      rw [hsub]
      rcases hres : checkEvaluation oracle (recordRows (execute cimg (7513 + fuel + (740 - cy0) - st1) v false)) with
        ⟨⟨ex, rs⟩, k⟩
      cases ex
      simp only [Execution.charge, Nat.add_assoc, Nat.zero_add]
    by_cases hbad : v.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) ≠ 0 ∧
        ¬ (readBuf32 v (NODE_BUF + 32 * g) = readBuf32 v OUT_BUF)
    · left
      let f_gc := 7513 + fuel + (740 - cy0) - st1 - 21
      obtain ⟨hgc_fail, _⟩ := CheckRec2.group_check_run_exact oracle v g idx rem f_gc
        hg1 hg2 hrem hidx hrem_lt hv_mark_bin hv_pc hv_6 hv_x8 hv_x18 hv_x19 hv_x23 hv_x25 hv_x26
      obtain ⟨ex, hex_eq, hex_f, hex_c, hex_o⟩ := hgc_fail hbad
      rw [show 7513 + fuel + (740 - cy0) - st1 = 21 + f_gc by omega] at hstep1
      rw [hex_eq] at hstep1
      refine ⟨ex.charge (cy0 + cy1) 92, emitted, ?_, by simp [Execution.charge, hex_f],
        by simp [Execution.charge]; omega, by simp [Execution.charge, hex_o]⟩
      simpa only [Execution.charge, hex_o, List.append_nil, Nat.add_zero] using hstep1
    · right
      have hok_cond : ¬ (v.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) ≠ 0) ∨
          readBuf32 v (NODE_BUF + 32 * g) = readBuf32 v OUT_BUF := by
        by_cases h1 : v.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) ≠ 0
        · exact Or.inr (Classical.not_not.mp (fun hn => hbad ⟨h1, hn⟩))
        · exact Or.inl h1
      obtain ⟨_, hgc_ok⟩ := CheckRec2.group_check_run_exact oracle v g idx rem 0
        hg1 hg2 hrem hidx hrem_lt hv_mark_bin hv_pc hv_6 hv_x8 hv_x18 hv_x19 hv_x23 hv_x25 hv_x26
      obtain ⟨t, st2, cy2, ht_pc, ht_x8, ht_x18, ht_x19, ht_mg, ht_ng, ht_other,
              ht_bframe, hst2, hcy2, ht_reg, ht_exec⟩ := hgc_ok hok_cond
      have hnode_g_eq : readBuf32 t (NODE_BUF + 32 * g) = readBuf32 v OUT_BUF := ht_ng
      have ht_sb : ∀ off, (off = 0 ∨ off = 8 ∨ off = 16) →
          t.getMem (BitVec.ofNat 64 (STATE_BUF + off)) = u.getMem (BitVec.ofNat 64 (STATE_BUF + off)) := by
        intro off hoff
        apply getMem_eq_of_getByte_frame (by rcases hoff with rfl|rfl|rfl <;> unfold STATE_BUF <;> omega)
          (by rcases hoff with rfl|rfl|rfl <;> unfold STATE_BUF <;> omega)
        intro j hj
        have htv := ht_bframe (STATE_BUF + off + j) (by rcases hoff with rfl|rfl|rfl <;> unfold STATE_BUF <;> omega)
          (Or.inr (by rcases hoff with rfl|rfl|rfl <;> unfold CheckCap.MARK_BUF STATE_BUF <;> omega))
          (Or.inr (by rcases hoff with rfl|rfl|rfl <;> unfold CheckCap.NODE_BUF STATE_BUF <;> omega))
        have hvu := hv_bframe (STATE_BUF + off + j) (by rcases hoff with rfl|rfl|rfl <;> unfold STATE_BUF <;> omega)
          (Or.inr (by rcases hoff with rfl|rfl|rfl <;> unfold STATE_BUF SCRATCH_A <;> omega))
          (Or.inr (by rcases hoff with rfl|rfl|rfl <;> unfold STATE_BUF QUART_BUF <;> omega))
          (Or.inl (by rcases hoff with rfl|rfl|rfl <;> unfold VALUES_BASE STATE_BUF <;> omega))
        exact htv.trans hvu
      have ht_sb8_s : u.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase := by
        rw [hu_mem _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STATE_BUF; omega)]; unfold CheckUnpack.REC_BUF STATE_BUF; omega)) (Or.inr rfl)]
        exact hxs
      refine ⟨hbits, t, emitted, cy0 + cy1 + cy2, ht_pc,
        (ht_reg .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hv_x1,
        (ht_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hv_x3,
        (ht_reg .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hv_x4,
        (ht_reg .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hv_x5,
        ht_x8,
        (ht_reg .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hv_reg .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            (hu_reg .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))),
        (ht_reg .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hv_x15,
        (ht_reg .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hv_x17,
        ht_x18, ht_x19,
        (ht_reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hv_x20,
        (ht_reg .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hv_x23,
        (ht_reg .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hv_x24,
        (ht_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hv_x25,
        (ht_reg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hv_x26,
        (ht_reg .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hv_reg .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            (hu_reg .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))),
        readBuffer_eq_of_bytes_eq (fun b hb1 hb2 =>
          (ht_bframe b (by omega)
            (Or.inr (by unfold CheckCap.MARK_BUF; omega))
            (Or.inr (by unfold CheckCap.NODE_BUF; omega))).trans
          (hsv_byte b (by omega)
            (Or.inr (by unfold SCRATCH_A; omega))
            (Or.inr (by unfold QUART_BUF; omega))
            (Or.inl (by unfold VAL_B; omega))
            (Or.inr (le_trans (by decide : REC_B + 560 ≤ 4294971392) hb1))
            (Or.inr (by unfold STATE_BUF; omega)))),
        (ht_sb 0 (Or.inl rfl)).trans hu_sb0,
        (ht_sb 8 (Or.inr (Or.inl rfl))).trans ht_sb8_s,
        (ht_sb 16 (Or.inr (Or.inr rfl))).trans hu_sb16,
        fun k hk => ?_,
        fun j hj => ?_,
        ht_mg,
        fun hm_ne => ?_,
        by rwa [hnode_g_eq],
        fun n h1 h2 hne => ?_,
        fun n h1 h2 => ?_,
        fun j hj1 hj2 => ?_,
        ?_, by omega, ?_⟩
      · have htv := ht_bframe (streamBase + k) (by omega)
          (Or.inr (by unfold CheckCap.MARK_BUF STATE_BUF at *; omega))
          (Or.inr (by unfold CheckCap.NODE_BUF STATE_BUF at *; omega))
        exact htv.trans ((hsv_byte (streamBase + k) (by omega)
          (Or.inr (by unfold SCRATCH_A STATE_BUF at *; omega))
          (Or.inr (by unfold QUART_BUF STATE_BUF at *; omega))
          (Or.inr (by unfold VALUES_BASE VAL_B at *; omega))
          (by rcases hs_disj_rec with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
          (Or.inr (by unfold STATE_BUF at *; omega))).trans (hbytes k hk))
      · have htv := ht_bframe (QUART_BUF + j) (by unfold QUART_BUF; omega)
          (Or.inr (by unfold QUART_BUF CheckCap.MARK_BUF; omega))
          (Or.inl (by unfold QUART_BUF CheckCap.NODE_BUF; omega))
        exact htv.trans (hv_q0 j hj)
      · have hne_v : v.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) ≠ 0 := by
          rw [hv_mark_eq g hg1 hg2]; exact hm_ne
        have heq_v : readBuf32 v (NODE_BUF + 32 * g) = readBuf32 v OUT_BUF :=
          hok_cond.resolve_left (not_not.mpr hne_v)
        rw [hnode_g_eq, ← heq_v]
        exact readBuffer_eq_of_bytes_eq (fun b hb1 hb2 => hsv_byte b (by unfold NODE_BUF at hb2; omega)
          (Or.inr (by unfold NODE_BUF SCRATCH_A at *; omega))
          (Or.inr (by unfold NODE_BUF QUART_BUF at *; omega))
          (Or.inl (by unfold NODE_BUF VAL_B at *; omega))
          (Or.inl (by unfold NODE_BUF REC_B CheckUnpack.REC_BUF at *; omega))
          (Or.inl (by unfold NODE_BUF STATE_BUF at *; omega)))
      · obtain ⟨hm_o, hn_o⟩ := ht_other n h1 h2 hne
        exact ⟨hm_o.trans (hv_mark_eq n h1 h2),
               hn_o.trans (readBuffer_eq_of_bytes_eq (fun b hb1 hb2 => hsv_byte b (by unfold CheckCap.NODE_BUF at hb2; omega)
                 (Or.inr (by unfold CheckCap.NODE_BUF SCRATCH_A at *; omega))
                 (Or.inr (by unfold CheckCap.NODE_BUF QUART_BUF at *; omega))
                 (Or.inl (by unfold CheckCap.NODE_BUF VAL_B at *; omega))
                 (Or.inl (by unfold CheckCap.NODE_BUF REC_B CheckUnpack.REC_BUF at *; omega))
                 (Or.inl (by unfold CheckCap.NODE_BUF STATE_BUF at *; omega))))⟩
      · exact readBuffer_eq_of_bytes_eq (fun b hb1 hb2 =>
          (ht_bframe b (by unfold NODE_BUF at hb2; omega)
            (Or.inr (by unfold NODE_BUF at hb1; unfold CheckCap.MARK_BUF; omega))
            (Or.inl (by unfold NODE_BUF at hb2; unfold CheckCap.NODE_BUF; omega))).trans
          (hsv_byte b (by unfold NODE_BUF at hb2; omega)
            (Or.inr (by unfold NODE_BUF at hb1; unfold SCRATCH_A; omega))
            (Or.inr (by unfold NODE_BUF at hb1; unfold QUART_BUF; omega))
            (Or.inl (by unfold NODE_BUF at hb2; unfold VAL_B; omega))
            (Or.inl (by unfold NODE_BUF at hb2; unfold REC_B CheckUnpack.REC_BUF; omega))
            (Or.inl (by unfold NODE_BUF at hb2; unfold STATE_BUF; omega))))
      · refine ⟨?_, ?_⟩
        · apply getMem_eq_of_getByte_frame (by unfold IND_B; omega) (by unfold IND_B; omega)
          intro k hk
          exact (ht_bframe (IND_B + 8 * j + k) (by unfold IND_B; omega)
            (Or.inr (by unfold IND_B CheckCap.MARK_BUF; omega))
            (Or.inr (by unfold IND_B CheckCap.NODE_BUF; omega))).trans
            (hsv_byte (IND_B + 8 * j + k) (by unfold IND_B; omega)
              (Or.inr (by unfold IND_B SCRATCH_A; omega))
              (Or.inr (by unfold IND_B QUART_BUF; omega))
              (Or.inl (by unfold IND_B VAL_B; omega))
              (Or.inr (by unfold IND_B REC_B CheckUnpack.REC_BUF; omega))
              (Or.inr (by unfold IND_B STATE_BUF; omega)))
        · unfold readEntry
          exact readBuffer_eq_of_bytes_eq (fun b hb1 hb2 =>
            (ht_bframe b (by unfold VAL_B at hb2; omega)
              (Or.inr (by unfold VAL_B CheckCap.MARK_BUF at *; omega))
              (Or.inr (by unfold VAL_B CheckCap.NODE_BUF at *; omega))).trans
            (hsv_byte b (by unfold VAL_B at hb2; omega)
              (Or.inr (by unfold VAL_B SCRATCH_A at *; omega))
              (Or.inr (by unfold VAL_B QUART_BUF at *; omega))
              (Or.inr (by unfold VALUES_BASE VAL_B at *; omega))
              (Or.inr (by unfold VAL_B REC_B CheckUnpack.REC_BUF at *; omega))
              (Or.inr (by unfold VAL_B STATE_BUF at *; omega))))
      · refine ⟨readNonce2 u REC_B, qPay, qRep, List.mem_cons_self,
          List.mem_cons_of_mem _ List.mem_cons_self,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hqpay, ?_⟩
        rw [hnode_g_eq]
        exact path_mono_c7
          (fun r hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) hv_path
      · refine ⟨7513 - st1 - st2 + (740 - cy0), ?_⟩
        have hfuel_eq : 7513 + fuel + (740 - cy0) - st1 = st2 + (fuel + (7513 - st1 - st2 + (740 - cy0))) := by omega
        rw [hstep1, hfuel_eq, ht_exec (fuel + (7513 - st1 - st2 + (740 - cy0)))]
        rcases hres : checkEvaluation oracle (recordRows (execute cimg (fuel + (7513 - st1 - st2 + (740 - cy0))) t false)) with
          ⟨⟨ex, rs⟩, k⟩
        cases ex
        simp only [Execution.charge, Nat.add_assoc, Nat.zero_add]
  · left
    obtain ⟨z, hz_eq, hz_f, hz_c, hz_o⟩ := hfail_u hbits
    refine ⟨z, [], ?_, hz_f, by omega, by omega⟩
    rw [show stepBound + fuel = 740 + (7513 + fuel) by omega, hz_o]
    exact exec_pure_eval_lift oracle s _ z hz_eq

/-! ### Step 2: loop back-edge `ch[22]` (`JAL x0 5136`: `wordPC 22 -> wordPC 1306`) -/

theorem jump_22_to_1306 (oracle : Oracle) (s : MachineState) (fuel : Nat)
    (hpc : s.pc = wordPC 22) :
    ∃ t : MachineState,
      t.pc = wordPC 1306 ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (1 + fuel) s false)) =
         ((rest.1.1.charge 1 0, rest.1.2), rest.2)) := by
  let t := execInstrBr s (.JAL .x0 (BitVec.ofNat 21 5136))
  have ht_pc : t.pc = wordPC 1306 := by
    dsimp only [t, execInstrBr]
    rw [pc_setPC, hpc]
    exact CheckRec.se21_pos_at 22 5136 1306 (by decide) (by decide) (by decide) (by decide)
  have ht_reg : ∀ r, t.getReg r = s.getReg r := fun r => by
    dsimp only [t, execInstrBr]
    rw [getReg_setPC]
    by_cases h0 : r = .x0
    · subst h0; rfl
    · simp only [MachineState.getReg, MachineState.setReg]
  have ht_mem : t.mem = s.mem := by dsimp only [t, execInstrBr]; rw [mem_setPC, mem_setReg]
  refine ⟨t, ht_pc, ht_reg, ht_mem, ?_⟩
  rw [CheckHard.eval_record_step_one oracle s t _ _ (fetch_base_22 s hpc) (ord_jal s _ _)]
  have hcyc : instructionCycles (.base (.JAL .x0 (BitVec.ofNat 21 5136))) = 1 := rfl
  rw [hcyc]

end CommitGolfCandidate.W64C7.CheckLoop2
