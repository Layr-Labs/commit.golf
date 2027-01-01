import CommitGolfCandidate.W64C7CheckInitBufs

/-! # Top-level `Check.CheckContracts` assembly for `W64-C7+d14+d8`

Chains:
- `Check.entry_head_run` (`0 -> 1297`)
- `CheckTop.skipL2Post_props` (`1297 -> 1`)
- `CheckCompose.entry_{reject,empty,ok}_run` (`1 -> fail | 360 | 1306`)
- `CheckLoop3.record_loop_run` (`1306 -> fail | 1828`)
- `CheckCap.unpack_cap_run` (`1828 -> fail | 285`)
- `CheckFrontier.frontier_walk_sound` (`285 -> accept | fail`, for `proofLen ≠ 72160`)
- `CheckFrontier.grind_1167_sound` (`1163 -> accept | fail`, for `proofLen = 72160`)

to prove `c7_check_contracts : Check.CheckContracts`. -/
namespace CommitGolfCandidate.W64C7.CheckMain
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedParent
open TwoPermutationPrototype.Grouped (wordPC)
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckRec
open CommitGolfCandidate.W64C7.CheckCompose CommitGolfCandidate.W64C7.CheckRecord
open CommitGolfCandidate.W64C7.CheckLoop CommitGolfCandidate.W64C7.CheckLoop2
open CommitGolfCandidate.W64C7.CheckLoop3 CommitGolfCandidate.W64C7.CheckTop
open CommitGolfCandidate.W64C7.CheckContractsProof CommitGolfCandidate.W64C7.CheckInitBufs
open GradedParent.C2.T (swapW23)

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode
  Artifact.commitCode Artifact.openingCode Artifact.checkCode
  Artifact.commitData Artifact.openingData Artifact.checkData
  Artifact.submission

/-! ### Section 1: Small helper lemmas -/

private theorem readBuffer_eq_of_bytes_eq {s t : MachineState} {base len : Nat}
    (h : ∀ b, base ≤ b → b < base + len → t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) :
    readBuffer t base len = readBuffer s base len := by
  unfold readBuffer
  congr 1; apply Finset.sum_congr rfl; intro j hj
  have hj_lt : j < len := Finset.mem_range.mp hj
  rw [h (base + j) (Nat.le_add_right _ _) (by omega)]

private theorem readEntry_eq_of_bytes_eq {s t : MachineState} {base : Nat}
    (h : ∀ b, base ≤ b → b < base + 256 → t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) :
    CheckRec.readEntry t base = CheckRec.readEntry s base := by
  unfold CheckRec.readEntry
  exact readBuffer_eq_of_bytes_eq h

private theorem readBuf32_eq_of_bytes_eq {s t : MachineState} {base : Nat}
    (h : ∀ b, base ≤ b → b < base + 32 → t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) :
    readBuf32 t base = readBuf32 s base := by
  unfold readBuf32
  exact readBuffer_eq_of_bytes_eq h

private theorem initialState_reg_x1 (s : Submission) (input : Input s.sizes .check) :
    (s.initialState .check input).getReg .x1 = 0 := by
  simp [Submission.initialState, MachineState.getReg, MachineState.setReg]; rfl

private theorem skipL2Post_x1 (s : MachineState) : (skipL2Post s).getReg .x1 = s.getReg .x1 := by
  unfold skipL2Post execInstrBr
  simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.setMem]

private theorem eval_head_lift (oracle : Oracle) (input : CheckInput) (fuel : Nat) :
    let s := Artifact.submission.initialState .check input
    let t := skipL2Post (execInstrBr s (.JAL .x0 (BitVec.ofNat 21 5188)))
    let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
    checkEvaluation oracle (recordRows (execute cimg (10 + fuel) s false)) =
      ((rest.1.1.charge 13 0, rest.1.2), rest.2) := by
  intro s t rest
  have h := Check.entry_head_run s (init_pc input) fuel
  rw [h, record_rows_bind, check_evaluation_bind]
  rcases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with ⟨⟨ex, rs⟩, k⟩
  cases ex
  simp only [rest, hres, record_rows_pure, check_evaluation_pure, pure_bind, List.append_nil,
    Nat.add_zero, Execution.charge]

theorem hi16_zero_of_canonical {v : BitVec 256} (hc : GradedParent.C2.T.Rows.Canonical v) :
    (swapW23 v).extractLsb' 240 16 = 0 := by
  rw [← hc]
  unfold swapW23
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, BitVec.getLsbD_append]
  have hge : ¬ 240 + i < 238 := by omega
  simp [hge]

theorem hi16_zero_of_lt_240 (n : Nat) (hn : n < 2 ^ 240) :
    (swapW23 (BitVec.ofNat 256 n)).extractLsb' 240 16 = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
  have hsw : swapW23 (BitVec.ofNat 256 n) = BitVec.ofNat 256 n := rfl
  rw [hsw, BitVec.getLsbD_ofNat]
  simp only [show 240 + i < 256 by omega, decide_true, Bool.true_and]
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp

theorem natOfBits_lt (bs : List Bool) : natOfBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [natOfBits]
  | cons b t ih =>
    simp only [natOfBits, List.length_cons, Nat.pow_succ']
    cases b <;> simp <;> omega

theorem markOf_group_iff (ordered : List Index) (g : Nat) (hg1 : 256 ≤ g) (hg2 : g < 512) :
    markOf ordered g = true ↔ ∃ i ∈ ordered, 256 + i.val / 65536 = g := by
  unfold markOf
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩
    have hlog : Nat.log2 g = 8 := by
      rw [Nat.log2_eq_iff (by omega)]; exact ⟨by omega, by omega⟩
    simp only [hlog, le_refl, ↓reduceIte, Nat.sub_self, Nat.shiftRight_zero, beq_iff_eq] at h
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    have hlog : Nat.log2 g = 8 := by
      rw [Nat.log2_eq_iff (by omega)]; exact ⟨by omega, by omega⟩
    simp only [hlog, le_refl, ↓reduceIte, Nat.sub_self, Nat.shiftRight_zero, beq_iff_eq]
    exact h

theorem markOf_parent (ordered : List Index) (n : Nat) (hn1 : 1 ≤ n) (hn2 : n < 256)
    (hm : markOf ordered n = true) :
    markOf ordered (2 * n) = true ∨ markOf ordered (2 * n + 1) = true := by
  unfold markOf at hm ⊢
  rw [List.any_eq_true] at hm
  obtain ⟨i, hi, h⟩ := hm
  set g := 256 + i.val / 65536
  have hlog_n : Nat.log2 n ≤ 7 := by
    by_contra hgt; push Not at hgt
    have : 2 ^ 8 ≤ n := (Nat.le_log2 (by omega)).mp (by omega)
    omega
  simp only [show Nat.log2 n ≤ 8 by omega, ↓reduceIte, beq_iff_eq] at h
  have hlog_2n : Nat.log2 (2 * n) = Nat.log2 n + 1 := by
    rw [Nat.log2_eq_iff (by omega)]
    have ⟨hlo, hhi⟩ := (Nat.log2_eq_iff (by omega : n ≠ 0)).mp rfl
    exact ⟨by rw [Nat.pow_succ']; omega, by rw [Nat.pow_succ']; omega⟩
  have hlog_2n1 : Nat.log2 (2 * n + 1) = Nat.log2 n + 1 := by
    rw [Nat.log2_eq_iff (by omega)]
    have ⟨hlo, hhi⟩ := (Nat.log2_eq_iff (by omega : n ≠ 0)).mp rfl
    exact ⟨by rw [Nat.pow_succ']; omega, by rw [Nat.pow_succ']; omega⟩
  have hsh : g >>> (8 - (Nat.log2 n + 1)) = 2 * n ∨ g >>> (8 - (Nat.log2 n + 1)) = 2 * n + 1 := by
    have heq : (g >>> (8 - (Nat.log2 n + 1))) / 2 = g >>> (8 - Nat.log2 n) := by
      rw [← Nat.shiftRight_one, ← Nat.shiftRight_add]
      congr 1; omega
    omega
  rcases hsh with hs | hs
  · left
    rw [List.any_eq_true]
    exact ⟨i, hi, by simp only [hlog_2n, show Nat.log2 n + 1 ≤ 8 by omega, ↓reduceIte, beq_iff_eq]; exact hs⟩
  · right
    rw [List.any_eq_true]
    exact ⟨i, hi, by simp only [hlog_2n1, show Nat.log2 n + 1 ≤ 8 by omega, ↓reduceIte, beq_iff_eq]; exact hs⟩

theorem path_mono_c7 {a c : List PublicRow} (inc : ∀ v ∈ a, v ∈ c)
    {node height len : Nat} {x y : BitVec 256}
    (hp : GradedParent.C2.T.Rows.Path (CheckRec.C7Step a) node height len x y) :
    GradedParent.C2.T.Rows.Path (CheckRec.C7Step c) node height len x y := by
  induction hp with
  | done n ht v => exact .done n ht v
  | next hs _ ih => exact .next (CheckRec.c7Step_mono inc hs) ih

theorem partial_and_frontier_to_opening (oracle : Oracle) (pos : Index) (val : Entry)
    (qNode root : BitVec 256) (rows1 rows2 : List PublicRow)
    (hp : C7PartialOpening oracle pos val qNode rows1)
    (hf : GradedParent.C2.T.Rows.Path (CheckRec.C7Step rows2) (256 + pos.val / 65536) 14 8 qNode root) :
    Check.C7Opening oracle pos val root (rows1 ++ rows2) := by
  obtain ⟨nonce, qPayload, qReply, h1, h2, hq, hs, hpath1⟩ := hp
  have inc1 : ∀ v ∈ rows1, v ∈ rows1 ++ rows2 := fun _ h => List.mem_append_left rows2 h
  have inc2 : ∀ v ∈ rows2, v ∈ rows1 ++ rows2 := fun _ h => List.mem_append_right rows1 h
  refine ⟨nonce, CheckRecord.outputDigest (CheckRecord.pinnedSecondRow oracle.permutation pos nonce
      (CheckRecord.pinnedFirstRow oracle.permutation pos (CheckRec.entryWords val)).2 (CheckRec.entryWords val)).2,
    qPayload, qReply, CheckRecord.quartetNode (pos.val / 4) qReply,
    inc1 _ h1, inc1 _ h2, rfl, inc1 _ hq, hs, rfl, ?_⟩
  have hdiv : (4194304 + (pos.val / 4 ^^^ 1)) / 2 ^ 14 = 256 + pos.val / 65536 := by
    have hi : pos.val < 2 ^ 24 := by
      have := pos.isLt; unfold LENGTH LOG_LENGTH at this; exact this
    have hqb : (4194304 : Nat) = 256 * 2 ^ 14 := by decide
    have hdiv_xor : (pos.val / 4 ^^^ 1) / 2 ^ 14 = pos.val / 65536 := by
      rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib,
          show (1 : Nat) >>> 14 = 0 by decide, Nat.xor_zero, Nat.shiftRight_eq_div_pow]
      omega
    rw [hqb, Nat.mul_comm 256 (2 ^ 14), Nat.mul_add_div (by decide : 0 < 2 ^ 14), hdiv_xor]
  have hpath1' := path_mono_c7 inc1 hpath1
  have hpath2' := path_mono_c7 inc2 hf
  rw [← hdiv] at hpath2'
  have hcomb := CheckRec.path_append hpath1' hpath2'
  simpa using hcomb

theorem path_graded_to_c7 {rows : List PublicRow} {node height len : Nat} {x y : BitVec 256}
    (hge : 14 ≤ height)
    (hp : GradedParent.C2.T.Rows.Path (GradedParent.C2.T.Rows.GradedStep rows) node height len x y) :
    GradedParent.C2.T.Rows.Path (CheckRec.C7Step rows) node height len x y := by
  induction hp with
  | done n ht v => exact .done n ht v
  | @next n ht k a b c hs _ ih =>
    have hg : CheckRec.c7Grade (ht + 1) = GradedParent.C2.T.Rows.grade (ht + 1) := by
      unfold CheckRec.c7Grade GradedParent.C2.T.Rows.grade
      have h15 : ¬ (8 ≤ ht + 1 ∧ ht + 1 ≤ 14) := by omega
      rw [dite_eq_right h15]
      have hge15 : 15 ≤ ht + 1 := by omega
      split <;> first | rfl | omega
    have hs' : CheckRec.C7Step rows n ht a b := by
      unfold CheckRec.C7Step; rw [hg]; exact hs
    exact .next hs' (ih (by omega))

private theorem checkEval_done_add (oracle : Oracle) (a b : Nat) (s : MachineState)
    (ex : Execution) (rs : List PublicRow) (k : Nat)
    (hfin : ex.exit ≠ .unfinished)
    (h : checkEvaluation oracle (recordRows (execute cimg a s false)) = ((ex, rs), k)) :
    checkEvaluation oracle (recordRows (execute cimg (a + b) s false)) = ((ex, rs), k) := by
  induction a generalizing s ex rs k with
  | zero =>
    have h0 : execute cimg 0 s false = pure { exit := .unfinished, state := s, cycles := 0, oracleCalls := 0 } := by
      simp [execute]
    rw [h0, record_rows_pure, check_evaluation_pure] at h
    cases h
    exact absurd rfl hfin
  | succ a ih =>
    rw [Nat.succ_add]
    have hstep_eq : ∀ (n : Nat), execute cimg (n + 1) s false =
        match fetch cimg s with
        | none => (pure { exit := .failure, state := s, cycles := 0, oracleCalls := 0 } : OracleComp World Execution)
        | some (.base .ECALL) =>
          if s.getReg .x5 = 0 then
            match oracleInput s with
            | none => pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 }
            | some input => do
              let answer ← (liftM (World.query (.inr input)) : OracleComp World _)
              let result ← execute cimg n (writeOracleAnswer s (s.getReg .x12) input answer) false
              return result.charge (oracleCycles input) 1
          else if s.getReg .x5 = 1 then
            pure { exit := if s.getReg .x10 = 0 then .success else .failure, state := s,
                   cycles := 1, oracleCalls := 0 }
          else pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 }
        | some instruction =>
          match ordinaryStep s instruction with
          | none => pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 }
          | some next => do
              let result ← execute cimg n next false
              return result.charge (instructionCycles instruction) 0 := fun n => by
      simp [execute]
      cases hf0 : fetch cimg s with
      | none => rfl
      | some ins0 =>
        cases ins0 with
        | base bi0 => cases bi0 <;> rfl
        | _ => rfl
    rw [hstep_eq a] at h
    rw [hstep_eq (a + b)]
    cases hf : fetch cimg s with
    | none => rw [hf] at h; exact h
    | some ins =>
      rw [hf] at h
      by_cases hec : ins = .base .ECALL
      · subst hec
        dsimp only at h ⊢
        by_cases hx5 : s.getReg .x5 = 0
        · rw [ite_eq_left hx5] at h ⊢
          cases hi : oracleInput s with
          | none => rw [hi] at h; exact h
          | some inp =>
            rw [hi] at h
            rw [record_rows_query, check_evaluation_bind, check_evaluation_public] at h ⊢
            simp only [check_evaluation_map, record_rows_bind, record_rows_pure,
              check_evaluation_pure, check_evaluation_bind, List.append_nil, Nat.add_zero] at h ⊢
            rcases hres : checkEvaluation oracle (recordRows (execute cimg a
                (writeOracleAnswer s (s.getReg .x12) inp (oracle.answer (m := Id) inp)) false)) with
              ⟨⟨ex1, rs1⟩, k1⟩
            rw [hres] at h
            have hfin1 : ex1.exit ≠ .unfinished := by
              have heq_ex := congrArg (fun x => x.1.1.exit) h
              dsimp only [Execution.charge] at heq_ex
              rwa [heq_ex]
            rw [ih _ ex1 rs1 k1 hfin1 hres]
            exact h
        · rw [ite_eq_right hx5] at h ⊢
          exact h
      · have hord_step : ∀ n, (match (some ins : Option Instruction) with
            | none => (pure { exit := .failure, state := s, cycles := 0, oracleCalls := 0 } : OracleComp World Execution)
            | some (.base .ECALL) =>
              if s.getReg .x5 = 0 then
                match oracleInput s with
                | none => pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 }
                | some input => do
                  let answer ← (liftM (World.query (.inr input)) : OracleComp World _)
                  let result ← execute cimg n (writeOracleAnswer s (s.getReg .x12) input answer) false
                  return result.charge (oracleCycles input) 1
              else if s.getReg .x5 = 1 then
                pure { exit := if s.getReg .x10 = 0 then .success else .failure, state := s,
                       cycles := 1, oracleCalls := 0 }
              else pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 }
            | some instruction =>
              match ordinaryStep s instruction with
              | none => pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 }
              | some next => do
                  let result ← execute cimg n next false
                  return result.charge (instructionCycles instruction) 0) =
            (match ordinaryStep s ins with
            | none => (pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 } : OracleComp World Execution)
            | some next => do
                let result ← execute cimg n next false
                return result.charge (instructionCycles ins) 0) := fun n => by
          cases ins with
          | base bi => cases bi <;> first | exact absurd rfl hec | rfl
          | _ => rfl
        have h' : checkEvaluation oracle (recordRows (match ordinaryStep s ins with
            | none => (pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 } : OracleComp World Execution)
            | some next => do
                let result ← execute cimg a next false
                return result.charge (instructionCycles ins) 0)) = ((ex, rs), k) := by
          rw [← hord_step a]; exact h
        rw [hord_step (a + b)]
        cases ho : ordinaryStep s ins with
        | none =>
          have h0 : (match ordinaryStep s ins with
            | none => (pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 } : OracleComp World Execution)
            | some next => do
                let result ← execute cimg a next false
                return result.charge (instructionCycles ins) 0) =
              pure { exit := .failure, state := s, cycles := 1, oracleCalls := 0 } := by rw [ho]
          rw [h0] at h'
          exact h'
        | some next =>
          rw [ho] at h'
          simp only [record_rows_bind, check_evaluation_bind, record_rows_pure, check_evaluation_pure,
            List.append_nil] at h' ⊢
          rcases hres : checkEvaluation oracle (recordRows (execute cimg a next false)) with
            ⟨⟨ex1, rs1⟩, k1⟩
          rw [hres] at h'
          have hfin1 : ex1.exit ≠ .unfinished := by
            have heq_ex := congrArg (fun x => x.1.1.exit) h'
            dsimp only [Execution.charge] at heq_ex
            rwa [heq_ex]
          rw [ih _ ex1 rs1 k1 hfin1 hres]
          exact h'

theorem eval_charge_exec_lift (oracle : Oracle) (s t : MachineState) (steps cyc fuel : Nat)
    (h : execute cimg steps s false = (do let z ← execute cimg fuel t false; pure (z.charge cyc 0))) :
    let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
    checkEvaluation oracle (recordRows (execute cimg steps s false)) =
      ((rest.1.1.charge cyc 0, rest.1.2), rest.2) := by
  intro rest
  rw [h, record_rows_bind, check_evaluation_bind]
  rcases hres : checkEvaluation oracle (recordRows (execute cimg fuel t false)) with ⟨⟨ex, rs⟩, k⟩
  cases ex
  simp only [rest, hres, record_rows_pure, check_evaluation_pure, pure_bind, List.append_nil,
    Execution.charge, Nat.add_zero]

/-! ### Section 2: Main check execution theorem (`count ≥ 1`, `proofLen ≠ 72160`) -/

private theorem check_from_1828_not_grind (oracle : Oracle)
    (input : CheckInput) (t1 : MachineState) (rows1 : List PublicRow) (cy1 f_rem : Nat)
    (hcnt_le : input.positions.card ≤ LENGTH)
    (hpl_le : input.proof.length ≤ PROOF_CAP)
    (hge : 488 * input.positions.card ≤ input.proof.length)
    (hpos : 1 ≤ input.positions.card)
    (hneq_grind : input.proof.length ≠ 72160)
    (hf_ge : 158134 + 15354 + 255 ≤ f_rem)
    (hbits : 334 * input.positions.card ≤ 8 * (input.proof.length - 488 * input.positions.card))
    (ht1_pc : t1.pc = wordPC 1828)
    (ht1_x1 : t1.getReg .x1 = 0)
    (ht1_x9 : t1.getReg .x9 = BitVec.ofNat 64 ROOT_B)
    (ht1_x15 : t1.getReg .x15 = BitVec.ofNat 64 PRF_B)
    (ht1_x17 : t1.getReg .x17 = BitVec.ofNat 64 input.proof.length)
    (ht1_x25 : t1.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (ht1_x26 : t1.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (ht1_x27 : t1.getReg .x27 = BitVec.ofNat 64 256)
    (ht1_root : readBuf32 t1 ROOT_B = input.commitment)
    (ht1_sb8 : t1.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 (PRF_B + 488 * input.positions.card))
    (ht1_sb16 : t1.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (334 * input.positions.card))
    (ht1_bytes : ∀ k < (input.proof.drop (488 * input.positions.card)).length,
      t1.getByte (BitVec.ofNat 64 (PRF_B + 488 * input.positions.card + k)) =
        (input.proof.drop (488 * input.positions.card)).getD k 0)
    (hmarks_d8 : ∀ g, 256 ≤ g → g < 512 →
      t1.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = if markOf (input.positions.sort (· ≤ ·)) g then 1 else 0)
    (hcan_t1 : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 t1 (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0)
    (ht1_parts : ∀ j, j < input.positions.card →
      C7PartialOpening oracle
        ((input.positions.sort (· ≤ ·)).getD j ⟨0, by unfold LENGTH LOG_LENGTH; omega⟩)
        (match (input.positions.attach.sort (fun i₁ i₂ => i₁.val ≤ i₂.val))[j]? with
         | some i => input.values i | none => 0)
        (readBuf32 t1 (NODE_BUF + 32 * (256 + ((input.positions.sort (· ≤ ·)).getD j ⟨0, by unfold LENGTH LOG_LENGTH; omega⟩).val / 65536)))
        rows1) :
    ∃ (ex : Execution) (rows : List PublicRow),
      checkEvaluation oracle (recordRows (execute cimg f_rem t1 false)) =
        ((ex, rows), ex.oracleCalls) ∧
      ex.exit ≠ .unfinished ∧
      ex.oracleCalls ≤ 255 ∧
      (ex.exit = .success →
        ∀ index : {i // i ∈ input.positions},
          Check.C7Opening oracle index.val (input.values index) input.commitment (rows1 ++ rows)) := by
  let ordered := input.positions.sort (· ≤ ·)
  let attached := input.positions.attach.sort (fun i₁ i₂ => i₁.val ≤ i₂.val)
  let count := input.positions.card
  let proofLen := input.proof.length
  let streamBase := PRF_B + 488 * count
  let streamBytes := input.proof.drop (488 * count)
  have hord_len : ordered.length = count := Finset.length_sort _
  have hord_eq : attached.map Subtype.val = ordered := by
    have hperm : (attached.map Subtype.val).Perm ordered := by
      refine List.Perm.trans ?_ (Finset.sort_perm_toList input.positions (· ≤ ·)).symm
      have hp' := (Finset.sort_perm_toList input.positions.attach (fun i j => i.val ≤ j.val)).map Subtype.val
      refine hp'.trans ?_
      rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.coe_toList]
      have h := congrArg Finset.val (Finset.attach_map_val (s := input.positions))
      simpa [Finset.map_val] using h
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (List.Pairwise.map _ (fun _ _ h => h) (Finset.pairwise_sort input.positions.attach (fun i j => i.val ≤ j.val)))
      (Finset.pairwise_sort input.positions (· ≤ ·)) hperm
  have hsb_len : streamBytes.length = proofLen - 488 * count := List.length_drop
  have hstream_end : PRF_B + proofLen = streamBase + streamBytes.length := by omega
  have hend_fit : PRF_B + proofLen + 8 ≤ MEM_CAP := by
    unfold PRF_B PROOF_CAP MEM_CAP at *; omega
  let zIdx : Index := ⟨0, by unfold LENGTH LOG_LENGTH; omega⟩
  let f3 := f_rem - 158134
  have hcap_f : f_rem = 158134 + f3 := by dsimp only [f3]; omega
  have hcap := CheckCap.unpack_cap_run t1 ordered streamBase (334 * count) PRF_B proofLen 0 streamBytes f3
    ht1_pc ht1_x1 ht1_x15 ht1_x17 ht1_x25 ht1_x26 ht1_sb8 ht1_sb16 hmarks_d8 hstream_end ht1_bytes
    (by dsimp only [streamBase]; unfold PRF_B STATE_BUF; omega) hend_fit (by omega)
  by_cases hok :
      (334 * count + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length ≤ 8 * streamBytes.length ∧
       streamBase + (334 * count + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length + 7) / 8 = PRF_B + proofLen ∧
       ((334 * count + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length) % 8 ≠ 0 →
         (t1.getByte (BitVec.ofNat 64 (streamBase + (334 * count + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length) / 8))).toNat >>>
           ((334 * count + 229 * (capD8Nodes ordered).length + 238 * (capHiNodes ordered).length) % 8) = 0))
  · obtain ⟨t2, cy2, hcy2, ht2_pc, ht2_x1, ht2_x5, ht2_x11, ht2_x13, ht2_x21, ht2_x22, ht2_x25, ht2_x26,
            ht2_marks, ht2_d8, ht2_hi, ht2_gkeep, ht2_keep_other, ht2_root, ht2_reg, ht2_exec⟩ := hcap.2 hok
    have ht2_x9 : t2.getReg .x9 = BitVec.ofNat 64 ROOT_B :=
      (ht2_reg .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans ht1_x9
    have ht2_x27 : t2.getReg .x27 = BitVec.ofNat 64 256 :=
      (ht2_reg .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans ht1_x27
    have hx22_ne : t2.getReg .x22 ≠ BitVec.ofNat 64 13824502336 := by
      clear hok
      rw [ht2_x22]; intro heq; have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold PRF_B PROOF_CAP at *; omega),
          Nat.mod_eq_of_lt (by decide : 13824502336 < 2 ^ 64)] at this
      have hprfb : PRF_B = 13824430176 := rfl
      have hne : proofLen ≠ 72160 := hneq_grind
      rw [hprfb] at this
      exact hne (by linarith)
    have hcan_nodes : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 t2 (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 := by
      intro n hn1 hn2
      by_cases hd : n ∈ capD8Nodes ordered
      · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hd
        have heq := ht2_d8 idx hidx
        rw [List.getD_eq_getElem _ _ hidx, hget] at heq
        change (swapW23 (readBuf32 t2 (CheckCap.NODE_BUF + 32 * n))).extractLsb' 240 16 = 0
        rw [heq]
        apply hi16_zero_of_lt_240
        exact lt_of_lt_of_le (natOfBits_lt _)
          (Nat.pow_le_pow_right (by decide) (le_trans (by unfold CheckCap.capNodeBits; exact List.length_take_le _ _) (by decide)))
      · by_cases hh : n ∈ capHiNodes ordered
        · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hh
          have heq := ht2_hi idx hidx
          rw [List.getD_eq_getElem _ _ hidx, hget] at heq
          change (swapW23 (readBuf32 t2 (CheckCap.NODE_BUF + 32 * n))).extractLsb' 240 16 = 0
          rw [heq]
          apply hi16_zero_of_lt_240
          exact lt_of_lt_of_le (natOfBits_lt _)
            (Nat.pow_le_pow_right (by decide) (le_trans (by unfold CheckCap.capNodeBits; exact List.length_take_le _ _) (by decide)))
        · change (swapW23 (readBuf32 t2 (CheckCap.NODE_BUF + 32 * n))).extractLsb' 240 16 = 0
          rw [ht2_keep_other n hn1 hn2 hd hh]
          exact hcan_t1 n hn1 hn2
    have hwalk := CheckFrontier.frontier_walk_sound oracle ordered t2 ROOT_B 0
      ht2_pc ht2_x5 ht2_x9 ht2_x11 hx22_ne ht2_x25 ht2_x26 ht2_x27
      (by unfold ROOT_B; omega) (by unfold ROOT_B MEM_CAP; omega)
      (Or.inr (by unfold ROOT_B CheckCap.NODE_BUF; omega))
      ht2_marks (fun n h1 h2 hm => markOf_parent ordered n h1 h2 hm) hcan_nodes
    obtain ⟨exW, rowsW, cyW, hlenW, hm255, hm8K, hcyW, hevalW, hexW_cyc, hexW_oc, hexW_fin, haccW⟩ := hwalk
    have hfw_eq : f3 + (158134 - cy2) = cyW + CheckFrontier.countMarkedInternal ordered 1 +
        (f3 + (158134 - cy2) - (cyW + CheckFrontier.countMarkedInternal ordered 1)) := by
      clear hok; dsimp only [f3]; omega
    refine ⟨exW.charge cy2 0, rowsW, ?_, by simp [Execution.charge, hexW_fin],
      by simp [Execution.charge, hexW_oc]; omega, ?_⟩
    · rw [hcap_f, eval_charge_exec_lift oracle t1 t2 _ cy2 _ ht2_exec]
      rw [hfw_eq, checkEval_done_add oracle (cyW + CheckFrontier.countMarkedInternal ordered 1) _ t2 exW rowsW _ hexW_fin
        (by simpa only [Nat.add_zero] using hevalW)]
      rcases exW with ⟨exw, stw, cyw, ocw⟩
      dsimp only at hexW_oc; subst hexW_oc
      simp [Execution.charge]
    · intro hacc
      simp only [Execution.charge] at hacc
      obtain ⟨_, hpaths⟩ := haccW hacc
      have hm1 : markOf ordered 1 = true := by
        unfold markOf; rw [List.any_eq_true]
        have hi0 : ordered.getD 0 zIdx ∈ ordered := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        refine ⟨ordered.getD 0 zIdx, hi0, ?_⟩
        have hlt := (ordered.getD 0 zIdx).isLt; unfold LENGTH LOG_LENGTH at hlt
        simp only [show Nat.log2 1 = 0 by decide, show 0 ≤ 8 by decide, ↓reduceIte, Nat.sub_zero, beq_iff_eq]
        omega
      intro index
      have hmem_ord : index.val ∈ ordered := by
        rw [← hord_eq, List.mem_map]; exact ⟨index, (Finset.mem_sort _).mpr (Finset.mem_attach _ index), rfl⟩
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem_ord
      have hpos_j : ordered.getD j zIdx = index.val := by rw [List.getD_eq_getElem _ _ (by omega)]; exact hje
      have hval_j : (match attached[j]? with | some i => input.values i | none => 0) = input.values index := by
        have h_at : attached[j]? = some index := by
          have := congrArg (fun l => l[j]?) hord_eq
          rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : j < ordered.length), hje] at this
          cases ha : attached[j]? with
          | none => simp [ha] at this
          | some a => simp [ha] at this; rw [this]
        rw [h_at]
      have hpart := ht1_parts j (by omega)
      rw [hpos_j, hval_j] at hpart
      set g := 256 + index.val.val / 65536
      have hg1 : 256 ≤ g := by have := index.val.isLt; unfold LENGTH LOG_LENGTH at this; omega
      have hg2 : g < 512 := by have := index.val.isLt; unfold LENGTH LOG_LENGTH at this; omega
      have hmg : markOf ordered g = true :=
        (markOf_group_iff ordered g hg1 hg2).mpr ⟨index.val, hmem_ord, rfl⟩
      have hp_w := hpaths hm1 g hg1 hg2 hmg
      rw [ht2_gkeep g hg1 hg2 hmg] at hp_w
      have hrt_eq : readBuf32 t2 ROOT_B = input.commitment :=
        (ht2_root ROOT_B (by unfold STATE_BUF ROOT_B; omega) (by unfold ROOT_B MEM_CAP; omega)).trans ht1_root
      rw [hrt_eq] at hp_w
      exact partial_and_frontier_to_opening oracle index.val (input.values index)
        (readBuf32 t1 (NODE_BUF + 32 * g)) input.commitment rows1 rowsW hpart (path_graded_to_c7 (Nat.le_refl 14) hp_w)
  · obtain ⟨exC, hexC, hfC, hcC, hoC⟩ := hcap.1 hok
    refine ⟨exC, [], ?_, by rw [hfC]; nofun, by omega, fun h => by rw [hfC] at h; cases h⟩
    rw [hcap_f, hexC, record_rows_pure, check_evaluation_pure]
    rcases exC with ⟨exc, stc, cyc, occ⟩
    dsimp only at hoC; subst hoC
    simp [Execution.charge]

private theorem check_from_1306_not_grind (oracle : Oracle)
    (input : CheckInput) (s3 : MachineState) (f1 : Nat)
    (hcnt_le : input.positions.card ≤ LENGTH)
    (hpl_le : input.proof.length ≤ PROOF_CAP)
    (hge : 488 * input.positions.card ≤ input.proof.length)
    (hpos : 1 ≤ input.positions.card)
    (hneq_grind : input.proof.length ≠ 72160)
    (hf1_ge : CHECK_STEPS - 32 ≤ f1)
    (hp3 : s3.pc = wordPC 1306)
    (hx1_3 : s3.getReg .x1 = 0)
    (hx3_3 : s3.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE)
    (hx4_3 : s3.getReg .x4 = BitVec.ofNat 64 SALT_BUF)
    (hx5_3 : s3.getReg .x5 = 0)
    (hx8_3 : s3.getReg .x8 = BitVec.ofNat 64 IND_B)
    (hx9_3 : s3.getReg .x9 = BitVec.ofNat 64 ROOT_B)
    (hx15_3 : s3.getReg .x15 = BitVec.ofNat 64 PRF_B)
    (hx17_3 : s3.getReg .x17 = BitVec.ofNat 64 input.proof.length)
    (hx18_3 : s3.getReg .x18 = BitVec.ofNat 64 input.positions.card)
    (hx19_3 : s3.getReg .x19 = BitVec.ofNat 64 (VAL_B - 40))
    (hx20_3 : s3.getReg .x20 = BitVec.ofNat 64 QUART_BASE)
    (hx23_3 : s3.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24_3 : s3.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx25_3 : s3.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx26_3 : s3.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hx27_3 : s3.getReg .x27 = BitVec.ofNat 64 256)
    (hsb0 : s3.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 PRF_B)
    (hsb8 : s3.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 (PRF_B + 488 * input.positions.card))
    (hsb16 : s3.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = 0)
    (hroot : readBuf32 s3 ROOT_B = input.commitment)
    (hpos_init : ∀ j, j < input.positions.card →
      s3.getMem (BitVec.ofNat 64 (IND_B + 8 * j)) =
        BitVec.ofNat 64 (((input.positions.sort (· ≤ ·)).getD j ⟨0, by unfold LENGTH LOG_LENGTH; omega⟩).val))
    (hval_init : ∀ j, j < input.positions.card →
      CheckRec.readEntry s3 (VAL_B + 256 * j) =
        match (input.positions.attach.sort (fun i₁ i₂ => i₁.val ≤ i₂.val))[j]? with
        | some i => input.values i | none => 0)
    (hbytes_init : ∀ k, k < input.proof.length - 488 * input.positions.card →
      s3.getByte (BitVec.ofNat 64 (PRF_B + 488 * input.positions.card + k)) =
        (input.proof.drop (488 * input.positions.card)).getD k 0)
    (hqzero : ∀ j, j < 72 → s3.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0)
    (hmark_zero : ∀ g, 256 ≤ g → g < 512 → s3.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0)
    (hnode_zero : ∀ n, 1 ≤ n → n < 512 → readBuf32 s3 (NODE_BUF + 32 * n) = 0) :
    ∃ (ex : Execution) (rows : List PublicRow),
      checkEvaluation oracle (recordRows (execute cimg f1 s3 false)) =
        ((ex, rows), ex.oracleCalls) ∧
      ex.exit ≠ .unfinished ∧
      ex.oracleCalls ≤ 92 * input.positions.card + 255 ∧
      (ex.exit = .success →
        ∀ index : {i // i ∈ input.positions},
          Check.C7Opening oracle index.val (input.values index) input.commitment rows) := by
  let ordered := input.positions.sort (· ≤ ·)
  let attached := input.positions.attach.sort (fun i₁ i₂ => i₁.val ≤ i₂.val)
  let count := input.positions.card
  let proofLen := input.proof.length
  let streamBase := PRF_B + 488 * count
  let streamBytes := input.proof.drop (488 * count)
  have hcnt_lt : count < 2 ^ 64 := by unfold LENGTH LOG_LENGTH at hcnt_le; omega
  have hord_len : ordered.length = count := Finset.length_sort _
  have hsb_len : streamBytes.length = proofLen - 488 * count := List.length_drop
  have hstream_end : PRF_B + proofLen = streamBase + streamBytes.length := by omega
  have hend_fit : PRF_B + proofLen + 8 ≤ MEM_CAP := by
    unfold PRF_B PROOF_CAP MEM_CAP at *; omega
  let zIdx : Index := ⟨0, by unfold LENGTH LOG_LENGTH; omega⟩
  let posFn : Nat → Index := fun j => ordered.getD j zIdx
  let valFn : Nat → Entry := fun j => match attached[j]? with | some i => input.values i | none => 0
  have hf1_eq : f1 = LOOP_STEP_BOUND * count + (f1 - LOOP_STEP_BOUND * count) := by
    have hc : count ≤ 16777216 := hcnt_le
    have hstep_b : LOOP_STEP_BOUND = 8254 := rfl
    have hchk_s : CHECK_STEPS = 2199023255552 := rfl
    rw [hchk_s] at hf1_ge; rw [hstep_b]; omega
  let f2 := f1 - LOOP_STEP_BOUND * count
  have hloop := CheckLoop3.record_loop_run oracle count s3 0 PRF_B streamBase 0 proofLen 0
    posFn valFn streamBytes f2 hpos hcnt_lt (by omega) hp3 hx1_3
    hx3_3 hx4_3 hx5_3 (by simpa using hx8_3) hx15_3 hx17_3 hx18_3 (by simpa using hx19_3)
    hx20_3 hx23_3 hx24_3 hx25_3 hx26_3
    (fun j _ hj => ⟨hpos_init j (by omega), hval_init j (by omega)⟩)
    hsb0 hsb8 hsb16 hstream_end
    (fun k hk => hbytes_init k (by omega))
    (by unfold PRF_B; omega)
    (by unfold PRF_B PROOF_CAP MEM_CAP at *; omega)
    (Or.inr (by unfold PRF_B CheckLoop2.REC_B CheckUnpack.REC_BUF; omega))
    (Or.inr (by unfold PRF_B STATE_BUF; omega))
    (by dsimp only [streamBase]; unfold PRF_B STATE_BUF; omega)
    (by dsimp only [streamBase]; unfold PRF_B VAL_B LENGTH LOG_LENGTH; omega)
    (Or.inr (by dsimp only [streamBase]; unfold PRF_B CheckLoop2.REC_B CheckUnpack.REC_BUF; omega))
    hend_fit
    (by unfold LENGTH LOG_LENGTH at hcnt_le; omega)
    (by omega)
    hqzero
    (fun g hg1 hg2 => Or.inl (hmark_zero g hg1 hg2))
  rcases hloop with ⟨exL, rowsL, hexL, hfL, hcL, hoL⟩ |
    ⟨hbits, t1, rows1, cy1, ht1_pc, ht1_x1, ht1_x9, ht1_x15, ht1_x17, ht1_x25, ht1_x26, ht1_x27, ht1_root,
     ht1_sb0, ht1_sb8, ht1_sb16, ht1_bytes, ht1_gn, ht1_lo_nd, ht1_parts, hcy1, slack1, ht1_exec⟩
  · refine ⟨exL, rowsL, ?_, by rw [hfL]; nofun, by omega, fun h => by rw [hfL] at h; cases h⟩
    rw [hf1_eq, hexL]
  · have hmarks_d8 : ∀ g, 256 ≤ g → g < 512 →
        t1.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = if markOf ordered g then 1 else 0 := by
      intro g hg1 hg2
      rw [(ht1_gn g hg1 hg2).1]
      have hhit_iff : (∃ j, 0 ≤ j ∧ j < 0 + count ∧ 256 + (posFn j).val / 65536 = g) ↔ markOf ordered g = true := by
        rw [markOf_group_iff ordered g hg1 hg2]
        constructor
        · rintro ⟨j, _, hj2, hje⟩
          exact ⟨posFn j, by dsimp only [posFn]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _, hje⟩
        · rintro ⟨i, hi, hie⟩
          obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hi
          exact ⟨j, Nat.zero_le _, by omega, by dsimp only [posFn]; rw [List.getD_eq_getElem _ _ (by omega)]; simpa [hje] using hie⟩
      by_cases hm : markOf ordered g = true
      · rw [ite_eq_left (hhit_iff.mpr hm), ite_eq_left hm]
      · rw [ite_eq_right (fun h => hm (hhit_iff.mp h)), ite_eq_right hm, hmark_zero g hg1 hg2]
    have hf_ge : 158134 + 15354 + 255 ≤ f2 + slack1 := by
      have hc : count ≤ 16777216 := hcnt_le
      have hstep_b : LOOP_STEP_BOUND = 8254 := rfl
      have hchk_s : CHECK_STEPS = 2199023255552 := rfl
      rw [hchk_s] at hf1_ge; dsimp only [f2]; rw [hstep_b]; omega
    have hcan_t1 : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 t1 (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 := by
      intro n hn1 hn2
      by_cases hhi : 256 ≤ n
      · obtain ⟨hmg, hnh, _, hcan_g⟩ := ht1_gn n hhi hn2
        by_cases hhit : ∃ j, 0 ≤ j ∧ j < 0 + count ∧ 256 + (posFn j).val / 65536 = n
        · exact hi16_zero_of_canonical (hcan_g hhit (hmark_zero n hhi hn2))
        · rw [hnh hhit, hnode_zero n hn1 hn2]
          exact hi16_zero_of_lt_240 0 (by decide)
      · rw [ht1_lo_nd n hn1 (by omega), hnode_zero n hn1 hn2]
        exact hi16_zero_of_lt_240 0 (by decide)
    obtain ⟨ex2, rows2, hev2, hfin2, hoc2, hacc2⟩ :=
      check_from_1828_not_grind oracle input t1 rows1 cy1 (f2 + slack1)
        hcnt_le hpl_le hge hpos hneq_grind hf_ge (by omega)
        ht1_pc ht1_x1 (ht1_x9.trans hx9_3) ht1_x15 ht1_x17 ht1_x25 ht1_x26 (ht1_x27.trans hx27_3)
        (ht1_root.trans hroot) ht1_sb8 (by simpa only [Nat.zero_add] using ht1_sb16)
        ht1_bytes hmarks_d8 hcan_t1 (fun j hj => ht1_parts j (Nat.zero_le _) (by omega))
    refine ⟨ex2.charge cy1 (92 * count), rows1 ++ rows2, ?_,
      by simp [Execution.charge, hfin2],
      by simp [Execution.charge]; omega,
      fun h => hacc2 (by simpa [Execution.charge] using h)⟩
    rw [hf1_eq, ht1_exec, hev2]
    rcases ex2 with ⟨ex2e, ex2s, ex2c, ex2o⟩
    simp only [Execution.charge]

theorem check_main_nonempty_not_grind (oracle : Oracle) (input : CheckInput)
    (hpl_le : input.proof.length ≤ PROOF_CAP)
    (hge : 488 * input.positions.card ≤ input.proof.length)
    (hpos : 1 ≤ input.positions.card)
    (hneq_grind : input.proof.length ≠ 72160) :
    ∃ (ex : Execution) (rows : List PublicRow),
      checkEvaluation oracle (recordRows (execute cimg CHECK_STEPS
        (Artifact.submission.initialState .check input) false)) =
        ((ex, rows), ex.oracleCalls) ∧
      ex.exit ≠ .unfinished ∧
      ex.oracleCalls ≤ 2 ^ 31 ∧
      (ex.exit = .success →
        ∀ index : {i // i ∈ input.positions},
          Check.C7Opening oracle index.val (input.values index) input.commitment rows) := by
  let s0 := Artifact.submission.initialState .check input
  let s1 := execInstrBr s0 (.JAL .x0 (BitVec.ofNat 21 5188))
  have hcnt_le : input.positions.card ≤ LENGTH := by
    have := Finset.card_le_univ input.positions
    simpa [Fintype.card_fin, LENGTH, LOG_LENGTH] using this
  have hpl_lt : input.proof.length < 2 ^ 64 := by unfold PROOF_CAP at hpl_le; omega
  have p1 : s1.pc = wordPC 1297 := by
    dsimp only [s1, execInstrBr]; rw [pc_setPC, init_pc input]
    exact CheckRec.se21_pos_at 0 5188 1297 (by decide) (by decide) (by decide) (by decide)
  have hjal_reg : ∀ r, s1.getReg r = s0.getReg r := fun r => by
    dsimp only [s1, execInstrBr]; rw [getReg_setPC]
    by_cases h0 : r = .x0
    · subst h0; rfl
    · simp only [MachineState.getReg, MachineState.setReg]
  have hjal_mem : s1.mem = s0.mem := by dsimp only [s1, execInstrBr]; rw [mem_setPC, mem_setReg]
  obtain ⟨tp, tx6, tx11, tx13, tx14, tx15, tx16, tx17, tsb0, tsb8, tsb16, tmem_fr⟩ :=
    skipL2Post_props s1 input.positions.card input.proof.length p1
      ((hjal_reg .x11).trans (init_reg_x11 input))
      ((hjal_reg .x13).trans (init_reg_x13 input))
      ((hjal_reg .x14).trans (init_reg_x14 input))
      ((hjal_reg .x15).trans (init_reg_x15 input))
      ((hjal_reg .x16).trans (init_reg_x16 input))
      ((hjal_reg .x17).trans (init_reg_x17 input))
      hcnt_le
  let f1 := CHECK_STEPS - 32
  have hsteps1 : CHECK_STEPS = 10 + (22 + f1) := by dsimp only [f1]; unfold CHECK_STEPS; omega
  obtain ⟨s3, hp3, hx3_3, hx4_3, hx5_3, hx8_3, hx9_3, hx18_3, hx19_3, hx20_3,
          hx21_3, hx22_3, hx23_3, hx24_3, hx25_3, hx26_3, hx27_3,
          hx15_3, hx16_3, hx17_3, hx1_3, hmem3, heval3⟩ :=
    CheckCompose.entry_ok_run oracle (skipL2Post s1) input.positions.card input.proof.length ROOT_B IND_B VAL_B PRF_B f1
      tp tx6 tx11 tx13 tx14 tx15 tx16 tx17 hcnt_le hpl_lt
      (by unfold VAL_B; omega) (by unfold VAL_B; omega) (by unfold PRF_B PROOF_CAP at *; omega) hge hpos
  have hmem_s3_fr : ∀ a : BitVec 64,
      a ≠ BitVec.ofNat 64 (STATE_BUF + 0) →
      a ≠ BitVec.ofNat 64 (STATE_BUF + 8) →
      a ≠ BitVec.ofNat 64 (STATE_BUF + 16) →
      s3.getMem a = s0.getMem a := fun a h0 h8 h16 => by
    simp only [MachineState.getMem, hmem3]
    exact (tmem_fr a h0 h8 h16).trans (by simp [MachineState.getMem, hjal_mem])
  have hbyte_s3_fr : ∀ b : Nat, b < 2 ^ 64 → (b < STATE_BUF ∨ STATE_BUF + 24 ≤ b) →
      s3.getByte (BitVec.ofNat 64 b) = s0.getByte (BitVec.ofNat 64 b) := fun b hb hdis => by
    unfold MachineState.getByte
    have hne : ∀ off, (off = 0 ∨ off = 8 ∨ off = 16) →
        alignToDword (BitVec.ofNat 64 b) ≠ BitVec.ofNat 64 (STATE_BUF + off) := by
      intro off hoff heq; have := congrArg BitVec.toNat heq
      rw [CheckHard.alignToDword_ofNat_lt b hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : b - b % 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by unfold STATE_BUF; omega : STATE_BUF + off < 2 ^ 64)] at this
      rcases hoff with rfl | rfl | rfl <;> unfold STATE_BUF at this hdis <;> omega
    rw [hmem_s3_fr _ (hne 0 (Or.inl rfl)) (hne 8 (Or.inr (Or.inl rfl))) (hne 16 (Or.inr (Or.inr rfl)))]
  obtain ⟨ex, rows, hev, hfin, hoc, hacc⟩ :=
    check_from_1306_not_grind oracle input s3 f1 hcnt_le hpl_le hge hpos hneq_grind (Nat.le_refl _)
      hp3 (by rw [hx1_3]; exact (skipL2Post_x1 s1).trans ((hjal_reg .x1).trans (initialState_reg_x1 Artifact.submission input)))
      hx3_3 hx4_3 hx5_3 hx8_3 hx9_3 hx15_3 hx17_3 hx18_3 hx19_3 hx20_3 hx23_3 hx24_3 hx25_3 hx26_3 hx27_3
      (by simp only [MachineState.getMem, hmem3]; exact tsb0)
      (by simp only [MachineState.getMem, hmem3]; exact tsb8)
      (by simp only [MachineState.getMem, hmem3]; exact tsb16)
      ((readBuf32_eq_of_bytes_eq (fun b hb1 hb2 => hbyte_s3_fr b (by unfold ROOT_B at *; omega) (Or.inr (by unfold ROOT_B STATE_BUF at *; omega)))).trans (init_root_eq input))
      (fun j hj => by
        have hne : ∀ off, (off = 0 ∨ off = 8 ∨ off = 16) →
            BitVec.ofNat 64 (IND_B + 8 * j) ≠ BitVec.ofNat 64 (STATE_BUF + off) := by
          intro off hoff heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold IND_B LENGTH LOG_LENGTH at *; omega),
              Nat.mod_eq_of_lt (by unfold STATE_BUF; omega)] at this
          rcases hoff with rfl | rfl | rfl <;> unfold IND_B STATE_BUF at this <;> omega
        rw [hmem_s3_fr _ (hne 0 (Or.inl rfl)) (hne 8 (Or.inr (Or.inl rfl))) (hne 16 (Or.inr (Or.inr rfl)))]
        exact init_positions_mem input j hj)
      (fun j hj =>
        (readEntry_eq_of_bytes_eq (fun b hb1 hb2 => hbyte_s3_fr b (by unfold VAL_B LENGTH LOG_LENGTH at *; omega) (Or.inr (by unfold VAL_B STATE_BUF at *; omega)))).trans
          (init_values_read input j hj))
      (fun k hk => by
        rw [hbyte_s3_fr (PRF_B + 488 * input.positions.card + k) (by unfold PRF_B PROOF_CAP at *; omega) (Or.inr (by unfold STATE_BUF PRF_B; omega))]
        have hgb := init_proof_bytes input hpl_le (488 * input.positions.card + k) (by omega)
        rw [show PRF_B + (488 * input.positions.card + k) = PRF_B + 488 * input.positions.card + k by omega] at hgb
        rw [hgb, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop])
      (fun j hj => by
        rw [hbyte_s3_fr (QUART_BUF + j) (by unfold QUART_BUF; omega) (Or.inl (by unfold QUART_BUF STATE_BUF; omega))]
        exact init_quart_zero input j hj)
      (fun g _ hg2 => by
        have hne : ∀ off, (off = 0 ∨ off = 8 ∨ off = 16) →
            BitVec.ofNat 64 (MARK_BUF + 8 * g) ≠ BitVec.ofNat 64 (STATE_BUF + off) := by
          intro off hoff heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold MARK_BUF; omega),
              Nat.mod_eq_of_lt (by unfold STATE_BUF; omega)] at this
          rcases hoff with rfl | rfl | rfl <;> unfold MARK_BUF STATE_BUF at this <;> omega
        rw [hmem_s3_fr _ (hne 0 (Or.inl rfl)) (hne 8 (Or.inr (Or.inl rfl))) (hne 16 (Or.inr (Or.inr rfl)))]
        exact init_mark_zero input g hg2)
      (fun n _ hn2 => by
        rw [readBuf32_eq_of_bytes_eq (fun b hb1 hb2 =>
          hbyte_s3_fr b (by unfold NODE_BUF at hb2; omega)
            (Or.inl (by unfold NODE_BUF at hb2; unfold STATE_BUF; omega)))]
        unfold readBuf32 readBuffer
        have hsum : ∑ j ∈ Finset.range 32, (s0.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * n + j))).toNat * 2 ^ (8 * j) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hjl : j < 32 := Finset.mem_range.mp hj
          have hal : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 * n + j)) =
              BitVec.ofNat 64 (NODE_BUF + 32 * n + j - (NODE_BUF + 32 * n + j) % 8) := by
            apply BitVec.eq_of_toNat_eq
            rw [CheckHard.alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega), BitVec.toNat_ofNat]
          have hgb : s0.getByte (BitVec.ofNat 64 (NODE_BUF + 32 * n + j)) = 0 := by
            unfold MachineState.getByte
            rw [hal, init_mem_below_root input _ (by unfold NODE_BUF ROOT_B; omega)]
            have h0 : ∀ m : Nat, BitVec.setWidth 8 ((0 : BitVec 64) >>> m) = 0 := fun m => by
              rw [show (0 : BitVec 64) >>> m = (0 : BitVec 64) by apply BitVec.eq_of_toNat_eq; simp]; rfl
            exact h0 _
          simp [hgb]
        rw [hsum]; rfl)
  refine ⟨ex.charge 38 0, rows, ?_, by simp [Execution.charge, hfin],
    by simp [Execution.charge]; unfold LENGTH LOG_LENGTH at hcnt_le; omega,
    fun h => hacc (by simpa [Execution.charge] using h)⟩
  rw [hsteps1, eval_head_lift oracle input (22 + f1), heval3, hev]
  rcases ex with ⟨ex0, st0, cy0, oc0⟩
  simp only [Execution.charge]
  exact Prod.ext (Prod.ext (by simp [Execution.mk.injEq]; ring) rfl) (by simp)

end CommitGolfCandidate.W64C7.CheckMain
