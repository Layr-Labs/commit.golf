import CommitGolfCandidate.W64C7CheckMain

/-! # Grind fallback path (`proofLen = 72160`) for `W64-C7+d14+d8`

Handles the reachable `input.proof.length = 72160` (`x22 = PRF_B + 72160 = 13824502336`)
branch using `CheckFrontier.frontier_subtree_run` (with its `q`-paths conjunct) plus
either `CheckFrontier.root_check_accept_run` (if `NODE[1] = rootPtr`) or
`CheckFrontier.grind_1167_sound` (if any doubleword of `NODE[1]` differs from `rootPtr`). -/
namespace CommitGolfCandidate.W64C7.CheckGrind
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedParent
open TwoPermutationPrototype.Grouped (wordPC)
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open GradedParent.C2.T (swapW23)
open GradedParent.C2.T.Rows (GradedStep)
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckRec
open CommitGolfCandidate.W64C7.CheckCompose CommitGolfCandidate.W64C7.CheckRecord
open CommitGolfCandidate.W64C7.CheckLoop CommitGolfCandidate.W64C7.CheckLoop2
open CommitGolfCandidate.W64C7.CheckLoop3 CommitGolfCandidate.W64C7.CheckTop
open CommitGolfCandidate.W64C7.CheckContractsProof CommitGolfCandidate.W64C7.CheckInitBufs
open CommitGolfCandidate.W64C7.CheckMain CommitGolfCandidate.W64C7.CheckFrontier

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode
  Artifact.commitCode Artifact.openingCode Artifact.checkCode
  Artifact.commitData Artifact.openingData Artifact.checkData
  Artifact.submission

/-! ### Section 1: Small local helpers -/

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

private theorem cyc_frontierTail_local (k : Nat) (hk : k < 37) :
    instructionCycles (.base (frontierTailInstrs.getD k .EBREAK)) = 1 := by
  interval_cases k <;> rfl

private theorem cyc_frontierHead_local (k : Nat) (hk : k < 10) :
    instructionCycles (.base (frontierHeadInstrs.getD k .EBREAK)) = 1 := by
  interval_cases k <;> rfl

private theorem readBuf32_mem_congr_local (s t : MachineState) (base : Nat) (h : s.mem = t.mem) :
    readBuf32 s base = readBuf32 t base :=
  readBuffer_congr s t base 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, h])

private theorem q_witness (q : Nat)
    (hq : q = 254 ∨ q = 126 ∨ q = 62 ∨ q = 30 ∨ q = 14 ∨ q = 6 ∨ q = 2) :
    ∃ k : Nat, q = 2 * (2 ^ k * (1 + 1) - 1) := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨6, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

private theorem q_lt_512 (q : Nat)
    (hq : q = 254 ∨ q = 126 ∨ q = 62 ∨ q = 30 ∨ q = 14 ∨ q = 6 ∨ q = 2) :
    q < 512 := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Section 2: `frontier_walk_grind_sound` (`x22 = 13824502336`) -/

private theorem root_check_grind_sound (oracle : Oracle) (ordered : List Index) (rows0 : List PublicRow)
    (s : MachineState) (rootPtr fuel : Nat)
    (hpc : s.pc = wordPC 344)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 rootPtr)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 13824502336)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hroot_al : rootPtr % 8 = 0) (hroot_fit : rootPtr + 32 ≤ MEM_CAP)
    (hroot_out : rootPtr + 32 ≤ NODE_BUF ∨ NODE_BUF + 16384 ≤ rootPtr)
    (hmarks : ∀ n, 1 ≤ n → n < 512 →
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0)
    (htags : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0)
    (hnode_paths : ∀ q, (q = 254 ∨ q = 126 ∨ q = 62 ∨ q = 30 ∨ q = 14 ∨ q = 6 ∨ q = 2) →
      markOf ordered q = true →
      ∀ g, 256 ≤ g → g < 512 → inSubtree q g → markOf ordered g = true →
        GradedParent.C2.T.Rows.Path (GradedStep rows0) g 14 (8 - Nat.log2 q)
          (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 s (NODE_BUF + 32 * q))) :
    ∃ (ex : Execution) (rows : List PublicRow) (cyc oc : Nat),
      rows.length = oc ∧ oc ≤ 2040 ∧ cyc ≤ 31020 ∧ cyc + oc ≤ 31020 ∧
      checkEvaluation oracle (recordRows (execute cimg (cyc + oc + fuel) s false)) =
        ((ex, rows), oc) ∧
      ex.cycles = cyc + oc * COMPRESSION_CYCLES ∧ ex.oracleCalls = oc ∧
      ex.exit ≠ .unfinished ∧
      (ex.exit = .success →
        s.getReg .x21 = s.getReg .x22 ∧
        (readBuf32 s (NODE_BUF + 32) = readBuf32 s rootPtr ∨
          (¬ (markOf ordered 511 = true ∧ markOf ordered 510 = true) ∧
           ∀ g, 256 ≤ g → g < 512 → markOf ordered g = true →
             GradedParent.C2.T.Rows.Path (GradedStep (rows0 ++ rows)) g 14 8
               (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 s rootPtr)))) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  let s1 := execInstrBr s (.BNE .x21 .x22 (BitVec.ofNat 13 80))
  by_cases hx2122 : s.getReg .x21 = s.getReg .x22
  · have hnb : ¬ ((s.getReg .x21 != s.getReg .x22) = true) := by rw [bne_iff_ne, not_not]; exact hx2122
    have hs1_eq : s1 = s.setPC (s.pc + 4) := by dsimp only [s1, execInstrBr]; exact ite_eq_right hnb
    have p1 : s1.pc = wordPC 345 := by rw [hs1_eq, pc_setPC, hpc, wordPC_add4]
    have h1_9 : s1.getReg .x9 = BitVec.ofNat 64 rootPtr := by rw [hs1_eq, getReg_setPC, hx9]
    have h1_22 : s1.getReg .x22 = BitVec.ofNat 64 13824502336 := by rw [hs1_eq, getReg_setPC, hx22]
    have h1_25 : s1.getReg .x25 = BitVec.ofNat 64 NODE_BUF := by rw [hs1_eq, getReg_setPC, hx25]
    have h1_26 : s1.getReg .x26 = BitVec.ofNat 64 MARK_BUF := by rw [hs1_eq, getReg_setPC, hx26]
    have h1_mem : s1.mem = s.mem := by rw [hs1_eq, mem_setPC]
    by_cases hall : ∀ kw < 4, s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) =
        s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw))
    · obtain ⟨t, ht⟩ := root_check_accept_run oracle s rootPtr fuel hpc hx9 hx25 hx2122 hroot_al hroot_fit hall
      have hbuf : readBuf32 s (NODE_BUF + 32) = readBuf32 s rootPtr := by
        apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
        by_cases hi : i < 256
        · rw [readBuf32, readBuf32, readBuffer_testBit s (NODE_BUF + 32) 32 i (by omega),
              readBuffer_testBit s rootPtr 32 i (by omega)]
          have hkw : i / 8 / 8 < 4 := by omega
          have hn_al : alignToDword (BitVec.ofNat 64 (NODE_BUF + 32 + i / 8)) = BitVec.ofNat 64 (NODE_BUF + 32 + 8 * (i / 8 / 8)) := by
            rw [alignToDword_ofNat_lt _ (by unfold NODE_BUF; omega)]; congr 1; unfold NODE_BUF; omega
          have hr_al : alignToDword (BitVec.ofNat 64 (rootPtr + i / 8)) = BitVec.ofNat 64 (rootPtr + 8 * (i / 8 / 8)) := by
            rw [alignToDword_ofNat_lt _ (by omega)]; congr 1; omega
          have hn_bo : byteOffset (BitVec.ofNat 64 (NODE_BUF + 32 + i / 8)) = i / 8 % 8 := by
            rw [CheckHard.byteOffset_ofNat_lt _ (by unfold NODE_BUF; omega)]; unfold NODE_BUF; omega
          have hr_bo : byteOffset (BitVec.ofNat 64 (rootPtr + i / 8)) = i / 8 % 8 := by
            rw [CheckHard.byteOffset_ofNat_lt _ (by omega)]; omega
          have hgb : s.getByte (BitVec.ofNat 64 (NODE_BUF + 32 + i / 8)) = s.getByte (BitVec.ofNat 64 (rootPtr + i / 8)) := by
            unfold MachineState.getByte
            rw [hn_al, hr_al, hn_bo, hr_bo, hall (i / 8 / 8) hkw]
          rw [hgb]
        · rw [readBuf32, readBuf32, readBuffer_toNat, readBuffer_toNat,
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (readBuffer_lt s (NODE_BUF + 32) 32) (Nat.pow_le_pow_right (by norm_num) (by omega))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (readBuffer_lt s rootPtr 32) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      exact ⟨⟨.success, t, 16, 0⟩, [], 16, 0, rfl, by omega, by omega, by omega, by simpa using ht, rfl, rfl, by simp,
        fun _ => ⟨hx2122, Or.inl hbuf⟩⟩
    · have hex_ne : ∃ kw < 4, s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) ≠
          s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw)) := by
        by_contra h; push_neg at h; exact hall h
      have hchk_step : ∀ (u : MachineState) (kw f : Nat), kw < 4 →
          u.pc = wordPC (345 + 3 * kw) → u.getReg .x9 = BitVec.ofNat 64 rootPtr →
          u.getReg .x22 = BitVec.ofNat 64 13824502336 →
          u.getReg .x25 = BitVec.ofNat 64 NODE_BUF →
          u.getReg .x26 = BitVec.ofNat 64 MARK_BUF → u.mem = s.mem →
          (s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw)) →
            ∃ v : MachineState, v.pc = wordPC (345 + 3 * kw + 3) ∧ v.mem = s.mem ∧
              (∀ r, r ≠ .x29 → r ≠ .x30 → v.getReg r = u.getReg r) ∧
              (∀ g : Nat,
               let rest := checkEvaluation oracle (recordRows (execute cimg g v false))
               checkEvaluation oracle (recordRows (execute cimg (3 + g) u false)) =
                 ((rest.1.1.charge 3 0, rest.1.2), rest.2))) ∧
          (s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) ≠ s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw)) →
            ∃ (ex : Execution) (rows : List PublicRow) (cyc oc : Nat),
              rows.length = oc ∧ oc ≤ 2040 ∧ cyc ≤ 31000 ∧ cyc + oc ≤ 31000 ∧
              checkEvaluation oracle (recordRows (execute cimg (3 + (cyc + oc + f)) u false)) =
                ((ex.charge 3 0, rows), oc) ∧
              ex.cycles = cyc + oc * COMPRESSION_CYCLES ∧ ex.oracleCalls = oc ∧
              ex.exit ≠ .unfinished ∧
              (ex.exit = .success →
                ¬ (markOf ordered 511 = true ∧ markOf ordered 510 = true) ∧
                ∀ g, 256 ≤ g → g < 512 → markOf ordered g = true →
                  GradedParent.C2.T.Rows.Path (GradedStep (rows0 ++ rows)) g 14 8
                    (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 s rootPtr))) :=
        fun u kw f hkw upc u9 u22 u25 u26 umem => by
          let u1 := execInstrBr u (.LD .x29 .x25 (BitVec.ofNat 12 (32 + 8 * kw)))
          let u2 := execInstrBr u1 (.LD .x30 .x9 (BitVec.ofNat 12 (8 * kw)))
          let imm : Nat := 3264 - 12 * kw
          let u3 := execInstrBr u2 (.BNE .x29 .x30 (BitVec.ofNat 13 imm))
          have hp1' : u1.pc = wordPC (345 + 3 * kw + 1) := by dsimp only [u1, execInstrBr]; rw [pc_setPC, upc, wordPC_add4]
          have hp2' : u2.pc = wordPC (345 + 3 * kw + 2) := by dsimp only [u2, execInstrBr]; rw [pc_setPC, hp1', wordPC_add4]
          have hn_addr : u.getReg .x25 + signExtend12 (BitVec.ofNat 12 (32 + 8 * kw)) = BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw) := by
            rw [u25, se12_ofNat_lt (32 + 8 * kw) (by omega), ← BitVec.ofNat_add]; congr 1; omega
          have hr_addr : u1.getReg .x9 + signExtend12 (BitVec.ofNat 12 (8 * kw)) = BitVec.ofNat 64 (rootPtr + 8 * kw) := by
            have : u1.getReg .x9 = BitVec.ofNat 64 rootPtr := by dsimp only [u1, execInstrBr]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x9 ≠ .x29), u9]
            rw [this, se12_ofNat_lt (8 * kw) (by omega), ← BitVec.ofNat_add]
          have h29_2 : u2.getReg .x29 = s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * kw)) := by
            dsimp only [u2, u1, execInstrBr]
            rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x29 ≠ .x30),
                getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x29 ≠ .x0), hn_addr]
            simp [MachineState.getMem, umem]
          have h30_2 : u2.getReg .x30 = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * kw)) := by
            dsimp only [u2, execInstrBr]
            rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x30 ≠ .x0), hr_addr]
            simp only [MachineState.getMem, u1, execInstrBr, mem_setPC, mem_setReg, umem]
          have hfa : fetch cimg u = some (.base (.LD .x29 .x25 (BitVec.ofNat 12 (32 + 8 * kw)))) := by
            have hf := fetch_frontierTail (15 + 3 * kw) (by omega) u (by rw [upc]; congr 1; omega)
            interval_cases kw <;> simpa [frontierTailInstrs] using hf
          have hfb : fetch cimg u1 = some (.base (.LD .x30 .x9 (BitVec.ofNat 12 (8 * kw)))) := by
            have hf := fetch_frontierTail (15 + 3 * kw + 1) (by omega) u1 (by rw [hp1']; congr 1; omega)
            interval_cases kw <;> simpa [frontierTailInstrs] using hf
          have hfc : fetch cimg u2 = some (.base (.BNE .x29 .x30 (BitVec.ofNat 13 imm))) := by
            have hf := fetch_frontierTail (15 + 3 * kw + 2) (by omega) u2 (by rw [hp2']; congr 1; omega)
            dsimp only [imm] at hf ⊢; interval_cases kw <;> simpa [frontierTailInstrs] using hf
          have hrun_ld : ∀ (g : Nat) (next : MachineState), next = u3 →
              let rest := checkEvaluation oracle (recordRows (execute cimg g next false))
              checkEvaluation oracle (recordRows (execute cimg (3 + g) u false)) =
                ((rest.1.1.charge 3 0, rest.1.2), rest.2) := by
            intro g next hnext; subst hnext
            rw [show 3 + g = 1 + (1 + (1 + g)) by omega,
                eval_record_step_one oracle u u1 _ _ hfa (ord_ld u _ _ _ (by rw [hn_addr, BitVec.toNat_ofNat]; unfold NODE_BUF; omega) (by rw [hn_addr, BitVec.toNat_ofNat]; unfold NODE_BUF; omega)),
                eval_record_step_one oracle u1 u2 _ _ hfb (ord_ld u1 _ _ _ (by rw [hr_addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rootPtr + 8 * kw < 2 ^ 64 by omega)]; omega) (by rw [hr_addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rootPtr + 8 * kw < 2 ^ 64 by omega)]; omega)),
                eval_record_step_one oracle u2 u3 _ _ hfc (ord_bne u2 _ _ _)]
            cases hres : checkEvaluation oracle (recordRows (execute cimg g u3 false)) with
            | mk pq n => cases pq with | mk ex rs => cases ex; simp only [Execution.charge, instructionCycles, Nat.add_zero, Nat.zero_add, Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]; omega
          constructor
          · intro heq
            have hnb' : ¬ ((u2.getReg .x29 != u2.getReg .x30) = true) := by rw [bne_iff_ne, not_not, h29_2, h30_2]; exact heq
            have hu3_eq : u3 = u2.setPC (u2.pc + 4) := by dsimp only [u3, execInstrBr]; exact ite_eq_right hnb'
            refine ⟨u3, by rw [hu3_eq, pc_setPC, hp2', wordPC_add4], by rw [hu3_eq, mem_setPC]; exact umem,
              fun r h29 h30 => by rw [hu3_eq, getReg_setPC]; dsimp only [u2, u1, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h30, getReg_setReg_ne _ _ _ _ h29],
              fun g => hrun_ld g u3 rfl⟩
          · intro hne
            have hb' : (u2.getReg .x29 != u2.getReg .x30) = true := by rw [bne_iff_ne, h29_2, h30_2]; exact hne
            have hu3_eq : u3 = u2.setPC (u2.pc + signExtend13 (BitVec.ofNat 13 imm)) := by dsimp only [u3, execInstrBr]; exact ite_eq_left hb'
            have hp3' : u3.pc = wordPC 1163 := by rw [hu3_eq, pc_setPC, hp2']; exact se13_347_to_1163 kw hkw
            have hu3_mem : u3.mem = s.mem := by rw [hu3_eq, mem_setPC]; dsimp only [u2, u1, execInstrBr]; simp only [mem_setPC, mem_setReg]; exact umem
            have hu3_reg : ∀ r, r ≠ .x29 → r ≠ .x30 → u3.getReg r = u.getReg r := fun r h29 h30 => by
              rw [hu3_eq, getReg_setPC]; dsimp only [u2, u1, execInstrBr]; simp only [getReg_setPC, getReg_setReg_ne _ _ _ _ h30, getReg_setReg_ne _ _ _ _ h29]
            have hbuf_eq : ∀ base, readBuf32 u3 base = readBuf32 s base := fun base =>
              readBuffer_congr u3 s base 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hu3_mem])
            obtain ⟨ex, rows, cyc, oc, hrl, hoc, hcyc, hstep, hrun, hxc, hxoc, hfin, hacc⟩ :=
              grind_1167_sound oracle ordered rows0 u3 rootPtr f hp3'
                ((hu3_reg .x9 (by decide) (by decide)).trans u9)
                ((hu3_reg .x22 (by decide) (by decide)).trans u22)
                ((hu3_reg .x25 (by decide) (by decide)).trans u25)
                ((hu3_reg .x26 (by decide) (by decide)).trans u26)
                hroot_al hroot_fit hroot_out
                (fun n h1 h2 => by change u3.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = _; rw [show u3.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, hu3_mem]]; exact hmarks n h1 h2)
                (fun n h1 h2 => by rw [hbuf_eq]; exact htags n h1 h2)
                (fun q hq hmq g hg1 hg2 hsub hmg => by rw [hbuf_eq, hbuf_eq]; exact hnode_paths q hq hmq g hg1 hg2 hsub hmg)
            refine ⟨ex, rows, cyc, oc, hrl, hoc, hcyc, hstep, ?_, hxc, hxoc, hfin, ?_⟩
            · rw [hrun_ld (cyc + oc + f) u3 rfl, hrun]
            · intro hok; obtain ⟨hnm, hps⟩ := hacc hok
              refine ⟨hnm, fun g hg1 hg2 hmg => ?_⟩
              have hp := hps g hg1 hg2 hmg
              rwa [hbuf_eq, hbuf_eq] at hp
      have hlift : ∀ (k : Nat), k ≤ 12 → ∀ (ex : Execution) (rows : List PublicRow) (cyc oc : Nat),
          checkEvaluation oracle (recordRows (execute cimg (1 + k + (cyc + oc + fuel)) s false)) =
            ((ex.charge (1 + k) 0, rows), oc) →
          ex.cycles = cyc + oc * COMPRESSION_CYCLES → ex.oracleCalls = oc → ex.exit ≠ .unfinished →
          rows.length = oc → oc ≤ 2040 → cyc ≤ 31000 → cyc + oc ≤ 31000 →
          (ex.exit = .success →
            ¬ (markOf ordered 511 = true ∧ markOf ordered 510 = true) ∧
            ∀ g, 256 ≤ g → g < 512 → markOf ordered g = true →
              GradedParent.C2.T.Rows.Path (GradedStep (rows0 ++ rows)) g 14 8
                (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 s rootPtr)) →
          ∃ (ex' : Execution) (rows' : List PublicRow) (cyc' oc' : Nat),
            rows'.length = oc' ∧ oc' ≤ 2040 ∧ cyc' ≤ 31020 ∧ cyc' + oc' ≤ 31020 ∧
            checkEvaluation oracle (recordRows (execute cimg (cyc' + oc' + fuel) s false)) =
              ((ex', rows'), oc') ∧
            ex'.cycles = cyc' + oc' * COMPRESSION_CYCLES ∧ ex'.oracleCalls = oc' ∧
            ex'.exit ≠ .unfinished ∧
            (ex'.exit = .success →
              s.getReg .x21 = s.getReg .x22 ∧
              (readBuf32 s (NODE_BUF + 32) = readBuf32 s rootPtr ∨
                (¬ (markOf ordered 511 = true ∧ markOf ordered 510 = true) ∧
                 ∀ g, 256 ≤ g → g < 512 → markOf ordered g = true →
                   GradedParent.C2.T.Rows.Path (GradedStep (rows0 ++ rows')) g 14 8
                     (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 s rootPtr)))) :=
        fun k hk ex rows cyc oc hrun hxc hxoc hfin hrl hoc hcyc hstep hacc =>
          ⟨ex.charge (1 + k) 0, rows, 1 + k + cyc, oc, hrl, hoc, by omega, by omega,
           by rw [show 1 + k + cyc + oc + fuel = 1 + k + (cyc + oc + fuel) by omega]; exact hrun,
           by simp [Execution.charge, hxc]; omega,
           by simp [Execution.charge, hxoc],
           by simp [Execution.charge, hfin],
           fun hok => ⟨hx2122, Or.inr (hacc (by simpa [Execution.charge] using hok))⟩⟩
      by_cases h0 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * 0)) = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * 0))
      · by_cases h1 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * 1)) = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * 1))
        · by_cases h2 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * 2)) = s.getMem (BitVec.ofNat 64 (rootPtr + 8 * 2))
          · have h3 : s.getMem (BitVec.ofNat 64 (NODE_BUF + 32 + 8 * 3)) ≠ s.getMem (BitVec.ofNat 64 (rootPtr + 8 * 3)) := by
              intro h3; obtain ⟨kw, hkw, hne⟩ := hex_ne
              have : kw = 0 ∨ kw = 1 ∨ kw = 2 ∨ kw = 3 := by omega
              rcases this with rfl | rfl | rfl | rfl
              · exact hne h0
              · exact hne h1
              · exact hne h2
              · exact hne h3
            obtain ⟨c1, pc1, m1, r1, run0⟩ := (hchk_step s1 0 0 (by decide) p1 h1_9 h1_22 h1_25 h1_26 h1_mem).1 h0
            have r1_9 := (r1 .x9 (by decide) (by decide)).trans h1_9
            have r1_22 := (r1 .x22 (by decide) (by decide)).trans h1_22
            have r1_25 := (r1 .x25 (by decide) (by decide)).trans h1_25
            have r1_26 := (r1 .x26 (by decide) (by decide)).trans h1_26
            obtain ⟨c2, pc2, m2, r2, run1⟩ := (hchk_step c1 1 0 (by decide) pc1 r1_9 r1_22 r1_25 r1_26 m1).1 h1
            have r2_9 := (r2 .x9 (by decide) (by decide)).trans r1_9
            have r2_22 := (r2 .x22 (by decide) (by decide)).trans r1_22
            have r2_25 := (r2 .x25 (by decide) (by decide)).trans r1_25
            have r2_26 := (r2 .x26 (by decide) (by decide)).trans r1_26
            obtain ⟨c3, pc3, m3, r3, run2⟩ := (hchk_step c2 2 0 (by decide) pc2 r2_9 r2_22 r2_25 r2_26 m2).1 h2
            have r3_9 := (r3 .x9 (by decide) (by decide)).trans r2_9
            have r3_22 := (r3 .x22 (by decide) (by decide)).trans r2_22
            have r3_25 := (r3 .x25 (by decide) (by decide)).trans r2_25
            have r3_26 := (r3 .x26 (by decide) (by decide)).trans r2_26
            obtain ⟨ex, rows, cyc, oc, hrl, hoc, hcyc, hstep, run3, hxc, hxoc, hfin, hacc⟩ :=
              (hchk_step c3 3 fuel (by decide) pc3 r3_9 r3_22 r3_25 r3_26 m3).2 h3
            apply hlift 12 (le_refl 12) ex rows cyc oc _ hxc hxoc hfin hrl hoc hcyc hstep hacc
            rw [show 1 + 12 + (cyc + oc + fuel) = 1 + (3 + (3 + (3 + (3 + (cyc + oc + fuel))))) by omega,
                eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 14 (by decide) s (by rw [hpc])) (ord_bne s _ _ _),
                run0, run1, run2, run3]
            cases ex; simp only [Execution.charge, cyc_frontierTail_local 14 (by decide), Nat.zero_add]; refine Prod.ext (Prod.ext (by simp [Execution.mk.injEq]; omega) rfl) rfl
          · obtain ⟨c1, pc1, m1, r1, run0⟩ := (hchk_step s1 0 0 (by decide) p1 h1_9 h1_22 h1_25 h1_26 h1_mem).1 h0
            have r1_9 := (r1 .x9 (by decide) (by decide)).trans h1_9
            have r1_22 := (r1 .x22 (by decide) (by decide)).trans h1_22
            have r1_25 := (r1 .x25 (by decide) (by decide)).trans h1_25
            have r1_26 := (r1 .x26 (by decide) (by decide)).trans h1_26
            obtain ⟨c2, pc2, m2, r2, run1⟩ := (hchk_step c1 1 0 (by decide) pc1 r1_9 r1_22 r1_25 r1_26 m1).1 h1
            have r2_9 := (r2 .x9 (by decide) (by decide)).trans r1_9
            have r2_22 := (r2 .x22 (by decide) (by decide)).trans r1_22
            have r2_25 := (r2 .x25 (by decide) (by decide)).trans r1_25
            have r2_26 := (r2 .x26 (by decide) (by decide)).trans r1_26
            obtain ⟨ex, rows, cyc, oc, hrl, hoc, hcyc, hstep, run2, hxc, hxoc, hfin, hacc⟩ :=
              (hchk_step c2 2 fuel (by decide) pc2 r2_9 r2_22 r2_25 r2_26 m2).2 h2
            apply hlift 9 (by omega) ex rows cyc oc _ hxc hxoc hfin hrl hoc hcyc hstep hacc
            rw [show 1 + 9 + (cyc + oc + fuel) = 1 + (3 + (3 + (3 + (cyc + oc + fuel)))) by omega,
                eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 14 (by decide) s (by rw [hpc])) (ord_bne s _ _ _),
                run0, run1, run2]
            cases ex; simp only [Execution.charge, cyc_frontierTail_local 14 (by decide), Nat.zero_add]; refine Prod.ext (Prod.ext (by simp [Execution.mk.injEq]; omega) rfl) rfl
        · obtain ⟨c1, pc1, m1, r1, run0⟩ := (hchk_step s1 0 0 (by decide) p1 h1_9 h1_22 h1_25 h1_26 h1_mem).1 h0
          have r1_9 := (r1 .x9 (by decide) (by decide)).trans h1_9
          have r1_22 := (r1 .x22 (by decide) (by decide)).trans h1_22
          have r1_25 := (r1 .x25 (by decide) (by decide)).trans h1_25
          have r1_26 := (r1 .x26 (by decide) (by decide)).trans h1_26
          obtain ⟨ex, rows, cyc, oc, hrl, hoc, hcyc, hstep, run1, hxc, hxoc, hfin, hacc⟩ :=
            (hchk_step c1 1 fuel (by decide) pc1 r1_9 r1_22 r1_25 r1_26 m1).2 h1
          apply hlift 6 (by omega) ex rows cyc oc _ hxc hxoc hfin hrl hoc hcyc hstep hacc
          rw [show 1 + 6 + (cyc + oc + fuel) = 1 + (3 + (3 + (cyc + oc + fuel))) by omega,
              eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 14 (by decide) s (by rw [hpc])) (ord_bne s _ _ _),
              run0, run1]
          cases ex; simp only [Execution.charge, cyc_frontierTail_local 14 (by decide), Nat.zero_add]; refine Prod.ext (Prod.ext (by simp [Execution.mk.injEq]; omega) rfl) rfl
      · obtain ⟨ex, rows, cyc, oc, hrl, hoc, hcyc, hstep, run0, hxc, hxoc, hfin, hacc⟩ :=
          (hchk_step s1 0 fuel (by decide) p1 h1_9 h1_22 h1_25 h1_26 h1_mem).2 h0
        apply hlift 3 (by omega) ex rows cyc oc _ hxc hxoc hfin hrl hoc hcyc hstep hacc
        rw [show 1 + 3 + (cyc + oc + fuel) = 1 + (3 + (cyc + oc + fuel)) by omega,
            eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 14 (by decide) s (by rw [hpc])) (ord_bne s _ _ _)]
        simp only [run0]
        cases ex; simp only [Execution.charge, cyc_frontierTail_local 14 (by decide), Nat.add_zero, Nat.zero_add]; refine Prod.ext (Prod.ext (by simp [Execution.mk.injEq]; omega) rfl) rfl
  · have hb : (s.getReg .x21 != s.getReg .x22) = true := by rw [bne_iff_ne]; exact hx2122
    have hs1_eq : s1 = s.setPC (s.pc + signExtend13 (BitVec.ofNat 13 80)) := by dsimp only [s1, execInstrBr]; exact ite_eq_left hb
    have p1 : s1.pc = wordPC 364 := by rw [hs1_eq, pc_setPC, hpc]; exact se13_344_to_364
    obtain ⟨t, ht⟩ := reject_364_run oracle s1 fuel p1
    refine ⟨⟨.failure, t, 4, 0⟩, [], 4, 0, rfl, by omega, by omega, by omega, ?_, rfl, rfl, by simp,
      fun h => by cases h⟩
    rw [show 4 + 0 + fuel = 1 + (3 + fuel) by omega,
        eval_record_step_one oracle s s1 _ _ (fetch_frontierTail 14 (by decide) s (by rw [hpc])) (ord_bne s _ _ _),
        ht]
    simp only [Execution.charge, cyc_frontierTail_local 14 (by decide), Nat.zero_add]

theorem frontier_walk_grind_sound (oracle : Oracle) (ordered : List Index) (s : MachineState) (rootPtr fuel : Nat)
    (hpc : s.pc = wordPC 285)
    (hx5 : s.getReg .x5 = 0)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 rootPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 13824502336)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 NODE_BUF)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 MARK_BUF)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 256)
    (hroot_al : rootPtr % 8 = 0) (hroot_fit : rootPtr + 32 ≤ MEM_CAP)
    (hroot_out : rootPtr + 32 ≤ NODE_BUF ∨ NODE_BUF + 16384 ≤ rootPtr)
    (hmarks : ∀ n, 1 ≤ n → n < 512 →
      s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0)
    (hmark_parent : ∀ n, 1 ≤ n → n < 256 → markOf ordered n = true →
      markOf ordered (2 * n) = true ∨ markOf ordered (2 * n + 1) = true)
    (hcan_nodes : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0) :
    ∃ (ex : Execution) (rows : List PublicRow) (cyc oc : Nat),
      rows.length = oc ∧ oc ≤ 255 + 2040 ∧ cyc + oc ≤ 15384 + 255 + 31020 ∧
      checkEvaluation oracle (recordRows (execute cimg (cyc + oc + fuel) s false)) =
        ((ex, rows), oc) ∧
      ex.cycles = cyc + oc * COMPRESSION_CYCLES ∧ ex.oracleCalls = oc ∧
      ex.exit ≠ .unfinished ∧
      (ex.exit = .success →
        markOf ordered 1 = true →
        ∀ g, 256 ≤ g → g < 512 → markOf ordered g = true →
          GradedParent.C2.T.Rows.Path (GradedStep rows) g 14 8
            (readBuf32 s (NODE_BUF + 32 * g)) (readBuf32 s rootPtr)) := by
  let s1 := execInstrBr s (.ADDI .x13 .x0 (BitVec.ofNat 12 0))
  let s2 := execInstrBr s1 (.ADDI .x6 .x0 (BitVec.ofNat 12 1))
  have p1 : s1.pc = wordPC 286 := by dsimp only [s1, execInstrBr]; rw [pc_setPC, hpc, wordPC_add4]
  have p2 : s2.pc = wordPC 287 := by dsimp only [s2, execInstrBr]; rw [pc_setPC, p1, wordPC_add4]
  have hs2_reg : ∀ r, r ≠ .x6 → r ≠ .x13 → s2.getReg r = s.getReg r := fun r h6 h13 => by
    dsimp only [s2, s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h6, getReg_setPC, getReg_setReg_ne _ _ _ _ h13]
  have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 1 := by
    dsimp only [s2, execInstrBr]
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x6 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
  have hs2_13 : s2.getReg .x13 = 0 := by
    dsimp only [s2, s1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x13 ≠ .x6),
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x13 ≠ .x0), se12_ofNat_lt 0 (by omega)]; rfl
  have hs2_mem : s2.mem = s.mem := by dsimp only [s2, s1, execInstrBr]; rw [mem_setPC, mem_setReg, mem_setPC, mem_setReg]
  have hmarks2 : ∀ n, 1 ≤ n → n < 512 →
      s2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = if markOf ordered n then 1 else 0 :=
    fun n h1 h2 => by rw [show s2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, hs2_mem]]; exact hmarks n h1 h2
  have hcan2 : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 s2 (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 :=
    fun n h1 h2 => by
      rw [show readBuf32 s2 (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n) from readBuffer_congr s2 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs2_mem])]
      exact hcan_nodes n h1 h2
  obtain ⟨t, rows_sub, csub, ht_pc, ht_6, hr_len, ht_paths, ht_qpaths, ht_can, ht_fr, ht_mk, ht_out_fr, ht_reg, hcsub_le, ht_run⟩ :=
    frontier_subtree_run oracle ordered s2 1 (by decide) (by decide) p2
      ((hs2_reg .x5 (by decide) (by decide)).trans hx5) hs2_6
      ((hs2_reg .x11 (by decide) (by decide)).trans hx11) hs2_13
      ((hs2_reg .x25 (by decide) (by decide)).trans hx25)
      ((hs2_reg .x26 (by decide) (by decide)).trans hx26)
      ((hs2_reg .x27 (by decide) (by decide)).trans hx27)
      hmarks2 hmark_parent hcan2
  let t1 := execInstrBr t (.ADDI .x7 .x0 (BitVec.ofNat 12 1))
  let t2 := execInstrBr t1 (.BEQ .x6 .x7 (BitVec.ofNat 13 52))
  have pt1 : t1.pc = wordPC 331 := by dsimp only [t1, execInstrBr]; rw [pc_setPC, ht_pc, wordPC_add4]
  have hbeq : (t1.getReg .x6 == t1.getReg .x7) = true := by
    rw [beq_iff_eq]
    dsimp only [t1, execInstrBr]
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide : Reg.x6 ≠ .x7), ht_6,
        getReg_setPC, getReg_setReg_eq _ _ _ (by decide : Reg.x7 ≠ .x0), se12_ofNat_lt 1 (by omega)]; rfl
  have ht2_eq : t2 = t1.setPC (t1.pc + signExtend13 (BitVec.ofNat 13 52)) := by dsimp only [t2, execInstrBr]; exact ite_eq_left hbeq
  have pt2 : t2.pc = wordPC 344 := by rw [ht2_eq, pc_setPC, pt1]; exact se13_331_to_344
  have ht2_reg : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x28 → r ≠ .x31 → t2.getReg r = s.getReg r :=
    fun r h6 h7 h10 h12 h13 h28 h31 => by
      rw [ht2_eq, getReg_setPC]; dsimp only [t1, execInstrBr]
      rw [getReg_setPC, getReg_setReg_ne _ _ _ _ h7]
      exact (ht_reg r h6 h7 h10 h12 h28 h31).trans (hs2_reg r h6 h13)
  have ht2_mem : t2.mem = t.mem := by rw [ht2_eq, mem_setPC]; dsimp only [t1, execInstrBr]; rw [mem_setPC, mem_setReg]
  have h_rt_eq : readBuf32 t2 rootPtr = readBuf32 s rootPtr := by
    rw [show readBuf32 t2 rootPtr = readBuf32 t rootPtr from readBuffer_congr t2 t _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht2_mem]),
        ht_out_fr rootPtr hroot_out hroot_fit,
        show readBuf32 s2 rootPtr = readBuf32 s rootPtr from readBuffer_congr s2 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs2_mem])]
  have h_g_eq : ∀ g, 256 ≤ g → g < 512 → readBuf32 t2 (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g) :=
    fun g hg1 hg2 => by
      change readBuf32 t2 (CheckCap.NODE_BUF + 32 * g) = readBuf32 s (CheckCap.NODE_BUF + 32 * g)
      rw [show readBuf32 t2 _ = readBuf32 t _ from readBuffer_congr t2 t _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht2_mem]),
          ht_fr g hg2 (by omega),
          show readBuf32 s2 _ = readBuf32 s _ from readBuffer_congr s2 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs2_mem])]
  obtain ⟨ex, rows_g, cyc_g, oc_g, hrg_len, hoc_g, hcyc_g, hstep_g, hrun_g, hxc_g, hxoc_g, hfin_g, hacc_g⟩ :=
    root_check_grind_sound oracle ordered rows_sub t2 rootPtr fuel pt2
      ((ht2_reg .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9)
      ((ht2_reg .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx22)
      ((ht2_reg .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25)
      ((ht2_reg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx26)
      hroot_al hroot_fit hroot_out
      (fun n h1 h2 => by rw [show t2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) = t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * n)) by simp [MachineState.getMem, ht2_mem]]; exact ht_mk n h1 h2)
      (fun n h1 h2 => by rw [show readBuf32 t2 _ = readBuf32 t _ from readBuffer_congr t2 t _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht2_mem])]; exact ht_can n h1 h2)
      (fun q hq hmq g hg1 hg2 hsub hmg => by
        rw [h_g_eq g hg1 hg2,
            show readBuf32 t2 (NODE_BUF + 32 * q) = readBuf32 t (NODE_BUF + 32 * q) from readBuffer_congr t2 t _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht2_mem])]
        have hp := ht_qpaths q (q_witness q hq) (q_lt_512 q hq) hmq g hg1 hg2 hsub hmg
        change GradedParent.C2.T.Rows.Path (GradedStep rows_sub) g 14 (8 - Nat.log2 q) (readBuf32 s2 (NODE_BUF + 32 * g)) (readBuf32 t (NODE_BUF + 32 * q)) at hp
        rwa [show readBuf32 s2 (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g) from readBuffer_congr s2 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs2_mem])] at hp)
  have hm255 := countMarkedInternal_le_255 ordered
  have hm8K := countMarkedInternal_le_8K ordered
  refine ⟨ex.charge (2 + csub + 2 + countMarkedInternal ordered 1 * COMPRESSION_CYCLES) (countMarkedInternal ordered 1),
    rows_sub ++ rows_g, 2 + csub + 2 + cyc_g, countMarkedInternal ordered 1 + oc_g,
    by simp [hr_len, hrg_len], by omega,
    by have : Nat.log2 1 = 0 := rfl; rw [this] at hcsub_le; omega, ?_,
    by simp [Execution.charge, hxc_g, Nat.add_mul]; omega,
    by simp [Execution.charge, hxoc_g],
    by simp [Execution.charge, hfin_g], ?_⟩
  · rw [show (2 + csub + 2 + cyc_g) + (countMarkedInternal ordered 1 + oc_g) + fuel =
          1 + (1 + (csub + countMarkedInternal ordered 1 + (1 + (1 + (cyc_g + oc_g + fuel))))) by omega,
        eval_record_step_one oracle s s1 _ _ (fetch_frontierHead 0 (by decide) s (by rw [hpc])) (ord_addi s _ _ _),
        eval_record_step_one oracle s1 s2 _ _ (fetch_frontierHead 1 (by decide) s1 (by rw [p1])) (ord_addi s1 _ _ _),
        ht_run,
        eval_record_step_one oracle t t1 _ _ (fetch_frontierTail 0 (by decide) t (by rw [ht_pc])) (ord_addi t _ _ _),
        eval_record_step_one oracle t1 t2 _ _ (fetch_frontierTail 1 (by decide) t1 (by rw [pt1])) (ord_beq t1 _ _ _),
        hrun_g]
    cases ex; simp only [Execution.charge, cyc_frontierHead_local 0 (by decide), cyc_frontierHead_local 1 (by decide), cyc_frontierTail_local 0 (by decide), cyc_frontierTail_local 1 (by decide), Nat.add_zero, Nat.zero_add, Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]
    omega
  · intro hok hm1 g hg1 hg2 hmg
    simp only [Execution.charge] at hok
    obtain ⟨_, hcases⟩ := hacc_g hok
    rcases hcases with hbuf | ⟨_, hps⟩
    · have hlog1 : Nat.log2 1 = 0 := rfl
      have hsub1 : inSubtree 1 g := ⟨8, by omega⟩
      have hp := ht_paths hm1 g hg1 hg2 hsub1 hmg
      rw [hlog1, Nat.sub_zero] at hp
      have h_n1_eq : readBuf32 t (NODE_BUF + 32 * 1) = readBuf32 t2 (NODE_BUF + 32) :=
        readBuffer_congr t t2 _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ht2_mem])
      have h_gs2 : readBuf32 s2 (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g) :=
        readBuffer_congr s2 s _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hs2_mem])
      change GradedParent.C2.T.Rows.Path (GradedStep rows_sub) g 14 8 (readBuf32 s2 (NODE_BUF + 32 * g)) (readBuf32 t (NODE_BUF + 32 * 1)) at hp
      rw [h_gs2, h_n1_eq, hbuf, h_rt_eq] at hp
      exact GradedParent.C2.T.Rows.Path.mono_step
        (fun _ _ _ _ => GradedParent.C2.T.Rows.gradedStep_mono (fun v hv => List.mem_append_left rows_g hv)) hp
    · have hp := hps g hg1 hg2 hmg
      rwa [h_g_eq g hg1 hg2, h_rt_eq] at hp

/-! ### Section 3: Main check execution theorem (`count ≥ 1`, `proofLen = 72160`) -/

private theorem check_from_1828_grind (oracle : Oracle)
    (input : CheckInput) (t1 : MachineState) (rows1 : List PublicRow) (cy1 f_rem : Nat)
    (hcnt_le : input.positions.card ≤ LENGTH)
    (hpl_le : input.proof.length ≤ PROOF_CAP)
    (hge : 488 * input.positions.card ≤ input.proof.length)
    (hpos : 1 ≤ input.positions.card)
    (heq_grind : input.proof.length = 72160)
    (hf_ge : 158134 + 15384 + 255 + 31020 ≤ f_rem)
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
      ex.oracleCalls ≤ 255 + 2040 ∧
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
    have hx22_eq : t2.getReg .x22 = BitVec.ofNat 64 13824502336 := by
      rw [ht2_x22]
      have hprfb : PRF_B = 13824430176 := rfl
      congr 1; dsimp only [proofLen]; omega
    have hcan_nodes : ∀ n, 1 ≤ n → n < 512 → (swapW23 (readBuf32 t2 (NODE_BUF + 32 * n))).extractLsb' 240 16 = 0 := by
      intro n hn1 hn2
      by_cases hd : n ∈ capD8Nodes ordered
      · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hd
        have heq := ht2_d8 idx hidx
        rw [List.getD_eq_getElem _ _ hidx, hget] at heq
        change (swapW23 (readBuf32 t2 (CheckCap.NODE_BUF + 32 * n))).extractLsb' 240 16 = 0
        rw [heq]
        apply hi16_zero_of_lt_240
        exact lt_of_lt_of_le (CheckMain.natOfBits_lt _)
          (Nat.pow_le_pow_right (by decide) (le_trans (by unfold CheckCap.capNodeBits; exact List.length_take_le _ _) (by decide)))
      · by_cases hh : n ∈ capHiNodes ordered
        · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hh
          have heq := ht2_hi idx hidx
          rw [List.getD_eq_getElem _ _ hidx, hget] at heq
          change (swapW23 (readBuf32 t2 (CheckCap.NODE_BUF + 32 * n))).extractLsb' 240 16 = 0
          rw [heq]
          apply hi16_zero_of_lt_240
          exact lt_of_lt_of_le (CheckMain.natOfBits_lt _)
            (Nat.pow_le_pow_right (by decide) (le_trans (by unfold CheckCap.capNodeBits; exact List.length_take_le _ _) (by decide)))
        · change (swapW23 (readBuf32 t2 (CheckCap.NODE_BUF + 32 * n))).extractLsb' 240 16 = 0
          rw [ht2_keep_other n hn1 hn2 hd hh]
          exact hcan_t1 n hn1 hn2
    obtain ⟨exW, rowsW, cyW, ocW, hlenW, hocW, hstepW, hevalW, hexW_cyc, hexW_oc, hexW_fin, haccW⟩ :=
      frontier_walk_grind_sound oracle ordered t2 ROOT_B 0
        ht2_pc ht2_x5 ht2_x9 ht2_x11 hx22_eq ht2_x25 ht2_x26 ht2_x27
        (by unfold ROOT_B; omega) (by unfold ROOT_B MEM_CAP; omega)
        (Or.inr (by change CheckCap.NODE_BUF + 16384 ≤ ROOT_B; unfold ROOT_B CheckCap.NODE_BUF; omega))
        ht2_marks (fun n h1 h2 hm => markOf_parent ordered n h1 h2 hm) hcan_nodes
    have hfw_eq : f3 + (158134 - cy2) = cyW + ocW + (f3 + (158134 - cy2) - (cyW + ocW)) := by
      clear hok; dsimp only [f3]; omega
    refine ⟨exW.charge cy2 0, rowsW, ?_, by simp [Execution.charge, hexW_fin],
      by simp [Execution.charge, hexW_oc]; omega, ?_⟩
    · rw [hcap_f, eval_charge_exec_lift oracle t1 t2 _ cy2 _ ht2_exec]
      rw [hfw_eq, checkEval_done_add oracle (cyW + ocW) _ t2 exW rowsW _ hexW_fin
        (by simpa only [Nat.add_zero] using hevalW)]
      rcases exW with ⟨exw, stw, cyw, ocw⟩
      dsimp only at hexW_oc; subst hexW_oc
      simp [Execution.charge]
    · intro hacc
      simp only [Execution.charge] at hacc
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
      have hp_w := haccW hacc hm1 g hg1 hg2 hmg
      change GradedParent.C2.T.Rows.Path (GradedStep rowsW) g 14 8 (readBuf32 t2 (CheckCap.NODE_BUF + 32 * g)) (readBuf32 t2 ROOT_B) at hp_w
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

private theorem check_from_1306_grind (oracle : Oracle)
    (input : CheckInput) (s3 : MachineState) (f1 : Nat)
    (hcnt_le : input.positions.card ≤ LENGTH)
    (hpl_le : input.proof.length ≤ PROOF_CAP)
    (hge : 488 * input.positions.card ≤ input.proof.length)
    (hpos : 1 ≤ input.positions.card)
    (heq_grind : input.proof.length = 72160)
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
      ex.oracleCalls ≤ 92 * input.positions.card + 255 + 2040 ∧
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
    have hf_ge : 158134 + 15384 + 255 + 31020 ≤ f2 + slack1 := by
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
      check_from_1828_grind oracle input t1 rows1 cy1 (f2 + slack1)
        hcnt_le hpl_le hge hpos heq_grind hf_ge (by omega)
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

theorem check_main_nonempty_grind (oracle : Oracle) (input : CheckInput)
    (hpl_le : input.proof.length ≤ PROOF_CAP)
    (hge : 488 * input.positions.card ≤ input.proof.length)
    (hpos : 1 ≤ input.positions.card)
    (heq_grind : input.proof.length = 72160) :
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
          _, _, hx23_3, hx24_3, hx25_3, hx26_3, hx27_3,
          hx15_3, _, hx17_3, hx1_3, hmem3, heval3⟩ :=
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
    check_from_1306_grind oracle input s3 f1 hcnt_le hpl_le hge hpos heq_grind (Nat.le_refl _)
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

end CommitGolfCandidate.W64C7.CheckGrind
