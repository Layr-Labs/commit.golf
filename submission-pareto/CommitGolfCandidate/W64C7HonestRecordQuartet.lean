import CommitGolfCandidate.W64C7HonestRecordHelpers

namespace CommitGolfCandidate.W64C7.HonestSteps
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open GradedParent.C2.T
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7.Format
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckUnpack
open CommitGolfCandidate.W64C7.CheckCap CommitGolfCandidate.W64C7.CheckFrontier
open CommitGolfCandidate.W64C7.CheckRec

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 900000
attribute [local irreducible] ArtifactEncoding.decode execute readBuffer writeBits

/-! ### Section 3: `quartet_run_value` (`ch[367..493]` + `ch[567..572]`, `132`/`133` steps, `139`/`140` cycles) -/

theorem quartet_run_value (oracle : Oracle) (s : MachineState) (pos : Index) (leafDigest : BitVec 256)
    (hpc : s.pc = wordPC 367)
    (hx5 : s.getReg .x5 = 0)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 pos.val)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 200)
    (hx13 : s.getReg .x13 = 1)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 QUART_BASE)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hleaf : readBuf32 s OUT_BUF = leafDigest)
    (hqzero : ∀ j < 72, s.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0) :
    ∃ (t : MachineState) (qPayload : BitVec 1024) (qReply : Block) (steps cyc : Nat),
      t.pc = wordPC 60 ∧
      t.getReg .x6 = BitVec.ofNat 64 (QUART_BASE + (pos.val / 4 ^^^ 1)) ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112) ∧
      qPayload.extractLsb' (256 * (pos.val % 4)) 256 = leafDigest ∧
      qReply = oracle.permutation (quartetEncode qPayload) ∧
      (∀ k, 1 ≤ k → k ≤ 3 → qPayload.extractLsb' (256 * ((pos.val % 4) ^^^ k)) 256 =
        readBuf32 s (REC_BUF + 16 + 32 * (k - 1))) ∧
      readBuf32 t OUT_BUF = quartetNode (pos.val / 4) qReply ∧
      (∀ j < 72, t.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0) ∧
      steps ≤ 133 ∧ cyc ≤ 140 ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
            r ≠ .x21 → r ≠ .x28 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < 12120 ∨ QUART_BUF + 200 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (∀ f : Nat,
        let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
        checkEvaluation oracle (recordRows (execute cimg (steps + f) s false)) =
          ((rest.1.1.charge cyc 1,
            PublicRow.permutation (quartetEncode qPayload) qReply :: rest.1.2),
           1 + rest.2)) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  have hpos_lt : pos.val < 2 ^ 24 := by have := pos.isLt; unfold LENGTH LOG_LENGTH at this; exact this
  have hr_lt : pos.val % 4 < 4 := Nat.mod_lt _ (by decide)
  -- 0..5: x10 = QUART_BUF; x7 = pos % 4; x28 = QUART_BUF + 32 * (pos % 4)
  let p1 := execInstrBr s (.LUI .x10 (BitVec.ofNat 20 3))
  let p2 := execInstrBr p1 (.ADDI .x10 .x10 (BitVec.ofNat 12 1024))
  let p3 := execInstrBr p2 (.ANDI .x7 .x6 (BitVec.ofNat 12 3))
  let p4 := execInstrBr p3 (.XORI .x28 .x7 (BitVec.ofNat 12 0))
  let p5 := execInstrBr p4 (.SLLI .x28 .x28 (BitVec.ofNat 6 5))
  let p6 := execInstrBr p5 (.ADD .x28 .x10 .x28)
  have pp1 : p1.pc = wordPC 368 := pc_lui s _ _ 367 hpc
  have pp2 : p2.pc = wordPC 369 := pc_addi p1 _ _ _ 368 pp1
  have pp3 : p3.pc = wordPC 370 := pc_andi p2 _ _ _ 369 pp2
  have pp4 : p4.pc = wordPC 371 := pc_xori p3 _ _ _ 370 pp3
  have pp5 : p5.pc = wordPC 372 := pc_slli p4 _ _ _ 371 pp4
  have pp6 : p6.pc = wordPC 373 := pc_add_reg p5 _ _ _ 372 pp5
  have hp2_10 : p2.getReg .x10 = BitVec.ofNat 64 QUART_BUF := by
    have h1 : p1.getReg .x10 = BitVec.ofNat 64 (3 * 4096) := by
      rw [reg_lui_eq s .x10 _ (by decide)]; exact lui_val 3 (by decide)
    rw [reg_addi_eq p1 .x10 .x10 _ (by decide), h1, se12_ofNat_lt 1024 (by omega),
        bv_add_ofNat (3 * 4096) 1024 (by norm_num)]
  have hp3_7 : p3.getReg .x7 = BitVec.ofNat 64 (pos.val % 4) := by
    have h6 : p2.getReg .x6 = BitVec.ofNat 64 pos.val :=
      (reg_addi_ne p1 .x10 .x10 _ .x6 (by decide)).trans ((reg_lui_ne s .x10 _ .x6 (by decide)).trans hx6)
    rw [reg_andi_eq p2 .x7 .x6 _ (by decide), h6, se12_ofNat_lt 3 (by omega),
        bv_and_ofNat pos.val 3 (by omega) (by decide)]
    congr 1; exact Nat.and_two_pow_sub_one_eq_mod pos.val 2
  have hp6_10 : p6.getReg .x10 = BitVec.ofNat 64 QUART_BUF :=
    (reg_add_ne p5 .x28 .x10 .x28 .x10 (by decide)).trans
      ((reg_slli_ne p4 .x28 .x28 _ .x10 (by decide)).trans
        ((reg_xori_ne p3 .x28 .x7 _ .x10 (by decide)).trans
          ((reg_andi_ne p2 .x7 .x6 _ .x10 (by decide)).trans hp2_10)))
  have hp6_7 : p6.getReg .x7 = BitVec.ofNat 64 (pos.val % 4) :=
    (reg_add_ne p5 .x28 .x10 .x28 .x7 (by decide)).trans
      ((reg_slli_ne p4 .x28 .x28 _ .x7 (by decide)).trans
        ((reg_xori_ne p3 .x28 .x7 _ .x7 (by decide)).trans hp3_7))
  have hp6_28 : p6.getReg .x28 = BitVec.ofNat 64 (QUART_BUF + 32 * (pos.val % 4)) := by
    have h28_4 : p4.getReg .x28 = BitVec.ofNat 64 (pos.val % 4) := by
      rw [reg_xori_eq p3 .x28 .x7 _ (by decide), hp3_7, se12_ofNat_lt 0 (by omega)]; simp
    have h28_5 : p5.getReg .x28 = BitVec.ofNat 64 (32 * (pos.val % 4)) := by
      rw [reg_slli_eq p4 .x28 .x28 _ (by decide), h28_4, show (BitVec.ofNat 6 5).toNat = 5 from rfl,
          bv_shl_ofNat (pos.val % 4) 5 (by omega)]
      congr 1; ring
    have h10_5 : p5.getReg .x10 = BitVec.ofNat 64 QUART_BUF :=
      (reg_slli_ne p4 .x28 .x28 _ .x10 (by decide)).trans
        ((reg_xori_ne p3 .x28 .x7 _ .x10 (by decide)).trans
          ((reg_andi_ne p2 .x7 .x6 _ .x10 (by decide)).trans hp2_10))
    rw [reg_add_eq p5 .x28 .x10 .x28 (by decide), h10_5, h28_5]
    exact bv_add_ofNat QUART_BUF (32 * (pos.val % 4)) (by unfold QUART_BUF; omega)
  have hp6_reg : ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x28 → p6.getReg r = s.getReg r := fun r h7 h10 h28 =>
    (reg_add_ne p5 .x28 .x10 .x28 r h28).trans
      ((reg_slli_ne p4 .x28 .x28 _ r h28).trans
        ((reg_xori_ne p3 .x28 .x7 _ r h28).trans
          ((reg_andi_ne p2 .x7 .x6 _ r h7).trans
            ((reg_addi_ne p1 .x10 .x10 _ r h10).trans (reg_lui_ne s .x10 _ r h10)))))
  have hp6_mem : p6.mem = s.mem :=
    (mem_add p5 _ _ _).trans ((mem_slli p4 _ _ _).trans ((mem_xori p3 _ _ _).trans
      ((mem_andi p2 _ _ _).trans ((mem_addi p1 _ _ _).trans (mem_lui s _ _)))))
  -- 6..13: copy 4 dwords OUT_BUF -> QUART_BUF + 72 + 32 * (pos % 4)
  have hf_d0 : ∀ j < 8, ∀ u : MachineState, u.pc = wordPC (373 + j) →
      fetch cimg u = some (.base ((dwordCopySeq .x23 .x28 0 72 4).getD j .EBREAK)) := fun j hj u hu => by
    have hf := fetch_quartetCopyInstrs (6 + j) (by omega) u (by rw [hu]; congr 1; omega)
    have aux : ∀ k : Fin 8, quartetCopyInstrs.getD (6 + k.val) .EBREAK = (dwordCopySeq .x23 .x28 0 72 4).getD k.val .EBREAK := by
      decide +kernel
    rwa [aux ⟨j, hj⟩] at hf
  obtain ⟨c0, hc0_pc, hc0_reg, hc0_in, hc0_out, hc0_run⟩ :=
    copy_dwords_run_all p6 .x23 .x28 OUT_BUF (QUART_BUF + 32 * (pos.val % 4)) 0 72 4 373
      (by decide) (by decide) ((hp6_reg .x23 (by decide) (by decide) (by decide)).trans hx23) hp6_28 pp6
      (by unfold OUT_BUF CheckHard.OUT_BUF; decide) (by unfold QUART_BUF; omega) (by decide) (by decide)
      (by decide) (by decide) (by unfold OUT_BUF CheckHard.OUT_BUF MEM_CAP; norm_num)
      (by unfold QUART_BUF MEM_CAP; omega) (Or.inl (by unfold OUT_BUF CheckHard.OUT_BUF QUART_BUF; omega)) hf_d0
  -- Sibling slot copy helper (`k = 1, 2, 3`, `36` steps each)
  have hslot_step : ∀ (u : MachineState) (k pBase : Nat),
      (k = 1 ∨ k = 2 ∨ k = 3) →
      u.pc = wordPC pBase →
      u.getReg .x7 = BitVec.ofNat 64 (pos.val % 4) →
      u.getReg .x10 = BitVec.ofNat 64 QUART_BUF →
      u.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16 + 32 * (k - 1)) →
      (∀ w : MachineState, w.pc = wordPC pBase → fetch cimg w = some (.base (.XORI .x28 .x7 (BitVec.ofNat 12 k)))) →
      (∀ w : MachineState, w.pc = wordPC (pBase + 1) → fetch cimg w = some (.base (.SLLI .x28 .x28 (BitVec.ofNat 6 5)))) →
      (∀ w : MachineState, w.pc = wordPC (pBase + 2) → fetch cimg w = some (.base (.ADD .x28 .x10 .x28))) →
      (∀ j < 32, ∀ w : MachineState, w.pc = wordPC (pBase + 3 + j) →
        fetch cimg w = some (.base ((hwordCopySeq .x21 .x28 0 72 16).getD j .EBREAK))) →
      (∀ w : MachineState, w.pc = wordPC (pBase + 35) → fetch cimg w = some (.base (.ADDI .x21 .x21 (BitVec.ofNat 12 32)))) →
      ∃ v : MachineState,
        v.pc = wordPC (pBase + 36) ∧
        v.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16 + 32 * k) ∧
        (∀ r, r ≠ .x21 → r ≠ .x28 → r ≠ .x31 → v.getReg r = u.getReg r) ∧
        (∀ b < 2 ^ 64, (b < QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k) ∨
                        QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k) + 32 ≤ b) →
          v.getByte (BitVec.ofNat 64 b) = u.getByte (BitVec.ofNat 64 b)) ∧
        (∀ j < 32, v.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k) + j)) =
          u.getByte (BitVec.ofNat 64 (REC_BUF + 16 + 32 * (k - 1) + j))) ∧
        (∀ f : Nat, execute cimg (36 + f) u false =
          (do let z ← execute cimg f v false; pure (z.charge 36 0))) := by
    intro u k pBase hk upc hu7 hu10 hu21 hf0 hf1 hf2 hf_hw hf35
    let u1 := execInstrBr u (.XORI .x28 .x7 (BitVec.ofNat 12 k))
    let u2 := execInstrBr u1 (.SLLI .x28 .x28 (BitVec.ofNat 6 5))
    let u3 := execInstrBr u2 (.ADD .x28 .x10 .x28)
    have pu1 : u1.pc = wordPC (pBase + 1) := pc_xori u _ _ _ pBase upc
    have pu2 : u2.pc = wordPC (pBase + 2) := pc_slli u1 _ _ _ (pBase + 1) pu1
    have pu3 : u3.pc = wordPC (pBase + 3) := pc_add_reg u2 _ _ _ (pBase + 2) pu2
    have hx_lt : (pos.val % 4) ^^^ k < 4 := by
      have hp4 : pos.val % 4 < 4 := Nat.mod_lt _ (by decide)
      rcases hk with rfl|rfl|rfl <;> interval_cases (pos.val % 4) <;> decide
    have h28_1 : u1.getReg .x28 = BitVec.ofNat 64 ((pos.val % 4) ^^^ k) := by
      rw [reg_xori_eq u .x28 .x7 _ (by decide), hu7,
          se12_ofNat_lt k (by rcases hk with rfl|rfl|rfl <;> omega),
          bv_xor_ofNat (pos.val % 4) k (by omega) (by rcases hk with rfl|rfl|rfl <;> omega) (by omega)]
    have h28_2 : u2.getReg .x28 = BitVec.ofNat 64 (32 * ((pos.val % 4) ^^^ k)) := by
      rw [reg_slli_eq u1 .x28 .x28 _ (by decide), h28_1, show (BitVec.ofNat 6 5).toNat = 5 from rfl,
          bv_shl_ofNat ((pos.val % 4) ^^^ k) 5 (by omega)]
      congr 1; ring
    have h10_2 : u2.getReg .x10 = BitVec.ofNat 64 QUART_BUF :=
      (reg_slli_ne u1 .x28 .x28 _ .x10 (by decide)).trans ((reg_xori_ne u .x28 .x7 _ .x10 (by decide)).trans hu10)
    have h28_3 : u3.getReg .x28 = BitVec.ofNat 64 (QUART_BUF + 32 * ((pos.val % 4) ^^^ k)) := by
      rw [reg_add_eq u2 .x28 .x10 .x28 (by decide), h10_2, h28_2]
      exact bv_add_ofNat QUART_BUF (32 * ((pos.val % 4) ^^^ k)) (by unfold QUART_BUF; omega)
    have hu3_reg : ∀ r, r ≠ .x28 → u3.getReg r = u.getReg r := fun r h28 =>
      (reg_add_ne u2 .x28 .x10 .x28 r h28).trans
        ((reg_slli_ne u1 .x28 .x28 _ r h28).trans (reg_xori_ne u .x28 .x7 _ r h28))
    have hu3_mem : u3.mem = u.mem :=
      (mem_add u2 _ _ _).trans ((mem_slli u1 _ _ _).trans (mem_xori u _ _ _))
    obtain ⟨m, hm_pc, hm_reg, hm_in, hm_out, hm_run⟩ :=
      copy_hwords_run_all u3 .x21 .x28 (REC_BUF + 16 + 32 * (k - 1))
        (QUART_BUF + 32 * ((pos.val % 4) ^^^ k)) 0 72 16 (pBase + 3)
        (by decide) (by decide) ((hu3_reg .x21 (by decide)).trans hu21) h28_3 pu3
        (by unfold REC_BUF CheckUnpack.REC_BUF; omega) (by unfold QUART_BUF; omega) (by decide) (by decide)
        (by decide) (by decide) (by unfold REC_BUF CheckUnpack.REC_BUF MEM_CAP; omega) (by unfold QUART_BUF MEM_CAP; omega)
        (Or.inr (by unfold QUART_BUF REC_BUF CheckUnpack.REC_BUF; omega)) hf_hw
    let v := execInstrBr m (.ADDI .x21 .x21 (BitVec.ofNat 12 32))
    have pm : m.pc = wordPC (pBase + 35) := by rw [hm_pc]
    have pv : v.pc = wordPC (pBase + 36) := by rw [pc_addi m _ _ _ (pBase + 35) pm]
    have hv21 : v.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16 + 32 * k) := by
      rw [reg_addi_eq m .x21 .x21 _ (by decide), hm_reg .x21 (by decide),
          hu3_reg .x21 (by decide), hu21, se12_ofNat_lt 32 (by omega),
          bv_add_ofNat (REC_BUF + 16 + 32 * (k - 1)) 32 (by unfold REC_BUF CheckUnpack.REC_BUF; omega)]
      congr 1; omega
    refine ⟨v, pv, hv21,
      fun r h21 h28 h31 => (reg_addi_ne m .x21 .x21 _ r h21).trans ((hm_reg r h31).trans (hu3_reg r h28)),
      fun b hb hbd => by
        have hvm : v.mem = m.mem := mem_addi m _ _ _
        have hg : v.getByte (BitVec.ofNat 64 b) = m.getByte (BitVec.ofNat 64 b) := by
          simp [MachineState.getByte, MachineState.getMem, hvm]
        rw [hg, hm_out b hb (by omega)]
        simp [MachineState.getByte, MachineState.getMem, hu3_mem],
      fun j hj => by
        have hi := hm_in j hj
        rw [show QUART_BUF + 32 * ((pos.val % 4) ^^^ k) + 72 + j =
          QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k) + j by omega] at hi
        have hvm : v.mem = m.mem := mem_addi m _ _ _
        simp only [MachineState.getByte, MachineState.getMem, hu3_mem, hvm] at hi ⊢
        exact hi,
      fun f => ?_⟩
    rw [show 36 + f = 1 + (1 + (1 + (32 + (1 + f)))) by omega,
        exec_step_one u u1 _ _ (hf0 u upc) (ord_xori u _ _ _),
        exec_step_one u1 u2 _ _ (hf1 u1 pu1) (ord_slli u1 _ _ _),
        exec_step_one u2 u3 _ _ (hf2 u2 pu2) (ord_add u2 _ _ _),
        hm_run (1 + f),
        exec_step_one m v _ _ (hf35 m pm) (ord_addi m _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]
  have hc0_7 : c0.getReg .x7 = BitVec.ofNat 64 (pos.val % 4) := (hc0_reg .x7 (by decide)).trans hp6_7
  have hc0_10 : c0.getReg .x10 = BitVec.ofNat 64 QUART_BUF := (hc0_reg .x10 (by decide)).trans hp6_10
  have hc0_21 : c0.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 16) :=
    (hc0_reg .x21 (by decide)).trans ((hp6_reg .x21 (by decide) (by decide) (by decide)).trans hx21)
  obtain ⟨c1, hc1_pc, hc1_21, hc1_reg, hc1_out, hc1_in, hc1_run⟩ :=
    hslot_step c0 1 381 (Or.inl rfl) (by rw [hc0_pc]) hc0_7 hc0_10 (by simpa using hc0_21)
      (fun w hw => fetch_quartetCopyInstrs 14 (by decide) w (by rw [hw]))
      (fun w hw => fetch_quartetCopyInstrs 15 (by decide) w (by rw [hw]))
      (fun w hw => fetch_quartetCopyInstrs 16 (by decide) w (by rw [hw]))
      (fun j hj w hw => by
        have hf := fetch_quartetCopyInstrs (17 + j) (by omega) w (by rw [hw]; congr 1; omega)
        have aux : ∀ i : Fin 32, quartetCopyInstrs.getD (17 + i.val) .EBREAK =
          (hwordCopySeq .x21 .x28 0 72 16).getD i.val .EBREAK := by decide +kernel
        rwa [aux ⟨j, hj⟩] at hf)
      (fun w hw => fetch_quartetCopyInstrs 49 (by decide) w (by rw [hw]))
  obtain ⟨c2, hc2_pc, hc2_21, hc2_reg, hc2_out, hc2_in, hc2_run⟩ :=
    hslot_step c1 2 417 (Or.inr (Or.inl rfl)) (by rw [hc1_pc])
      ((hc1_reg .x7 (by decide) (by decide) (by decide)).trans hc0_7)
      ((hc1_reg .x10 (by decide) (by decide) (by decide)).trans hc0_10)
      (by simpa using hc1_21)
      (fun w hw => fetch_quartetCopyInstrs 50 (by decide) w (by rw [hw]))
      (fun w hw => fetch_quartetCopyInstrs 51 (by decide) w (by rw [hw]))
      (fun w hw => fetch_quartetCopyInstrs 52 (by decide) w (by rw [hw]))
      (fun j hj w hw => by
        have hf := fetch_quartetCopyInstrs (53 + j) (by omega) w (by rw [hw]; congr 1; omega)
        have aux : ∀ i : Fin 32, quartetCopyInstrs.getD (53 + i.val) .EBREAK =
          (hwordCopySeq .x21 .x28 0 72 16).getD i.val .EBREAK := by decide +kernel
        rwa [aux ⟨j, hj⟩] at hf)
      (fun w hw => fetch_quartetCopyInstrs 85 (by decide) w (by rw [hw]))
  obtain ⟨c3, hc3_pc, hc3_21, hc3_reg, hc3_out, hc3_in, hc3_run⟩ :=
    hslot_step c2 3 453 (Or.inr (Or.inr rfl)) (by rw [hc2_pc])
      ((hc2_reg .x7 (by decide) (by decide) (by decide)).trans ((hc1_reg .x7 (by decide) (by decide) (by decide)).trans hc0_7))
      ((hc2_reg .x10 (by decide) (by decide) (by decide)).trans ((hc1_reg .x10 (by decide) (by decide) (by decide)).trans hc0_10))
      (by simpa using hc2_21)
      (fun w hw => fetch_quartetCopyInstrs 86 (by decide) w (by rw [hw]))
      (fun w hw => fetch_quartetCopyInstrs 87 (by decide) w (by rw [hw]))
      (fun w hw => fetch_quartetCopyInstrs 88 (by decide) w (by rw [hw]))
      (fun j hj w hw => by
        have hf := fetch_quartetCopyInstrs (89 + j) (by omega) w (by rw [hw]; congr 1; omega)
        have aux : ∀ i : Fin 32, quartetCopyInstrs.getD (89 + i.val) .EBREAK =
          (hwordCopySeq .x21 .x28 0 72 16).getD i.val .EBREAK := by decide +kernel
        rwa [aux ⟨j, hj⟩] at hf)
      (fun w hw => fetch_quartetCopyInstrs 121 (by decide) w (by rw [hw]))
  let qPayload : BitVec 1024 := readBuffer c3 (QUART_BUF + 72) 128
  let qReply : Block := oracle.permutation (quartetEncode qPayload)
  -- ch[489..490]: XORI x6, x6, 4; JAL x0, 567
  let q1 := execInstrBr c3 (.XORI .x6 .x6 (BitVec.ofNat 12 4))
  let q2 := execInstrBr q1 (.JAL .x0 (BitVec.ofNat 21 308))
  have pq1 : q1.pc = wordPC 490 := pc_xori c3 _ _ _ 489 (by rw [hc3_pc])
  have pq2 : q2.pc = wordPC 567 := by
    rw [pc_jal_x0 q1, pq1]
    exact se21_pos_at 490 308 567 (by decide) (by decide) (by decide) (by decide)
  have hc3_reg_s : ∀ r, r ≠ .x7 → r ≠ .x10 → r ≠ .x21 → r ≠ .x28 → r ≠ .x31 → c3.getReg r = s.getReg r :=
    fun r h7 h10 h21 h28 h31 =>
      (hc3_reg r h21 h28 h31).trans ((hc2_reg r h21 h28 h31).trans
        ((hc1_reg r h21 h28 h31).trans ((hc0_reg r h31).trans (hp6_reg r h7 h10 h28))))
  have hq2_6 : q2.getReg .x6 = BitVec.ofNat 64 (pos.val ^^^ 4) := by
    have hpx_lt : pos.val ^^^ 4 < 2 ^ 24 := Nat.xor_lt_two_pow hpos_lt (by decide)
    rw [getReg_jal_x0 q1, reg_xori_eq c3 .x6 .x6 _ (by decide),
        hc3_reg_s .x6 (by decide) (by decide) (by decide) (by decide) (by decide), hx6,
        se12_ofNat_lt 4 (by omega), bv_xor_ofNat pos.val 4 (by omega) (by decide) (by omega)]
  have hq2_reg_ne : ∀ r, r ≠ .x6 → q2.getReg r = c3.getReg r := fun r h6 =>
    (getReg_jal_x0 q1 _ r).trans (reg_xori_ne c3 .x6 .x6 _ r h6)
  have hq2_mem : q2.mem = c3.mem := (mem_jal_x0 q1 _).trans (mem_xori c3 _ _ _)
  -- Bytes `0..72` of `QUART_BUF` stay zero; `readBuffer c3 QUART_BUF 200 = quartetEncode qPayload`.
  have hqzero3 : ∀ j < 72, c3.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0 := fun j hj => by
    have hb : QUART_BUF + j < 2 ^ 64 := by unfold QUART_BUF; omega
    exact (hc3_out _ hb (Or.inl (by omega))).trans ((hc2_out _ hb (Or.inl (by omega))).trans
      ((hc1_out _ hb (Or.inl (by omega))).trans ((hc0_out _ hb (Or.inl (by omega))).trans
        ((by simp [MachineState.getByte, MachineState.getMem, hp6_mem] : p6.getByte _ = s.getByte _).trans (hqzero j hj)))))
  have hqkey : readBuffer c3 QUART_BUF 200 = quartetEncode qPayload := by
    apply BitVec.eq_of_toNat_eq
    rw [readBuffer_toNat, quartetEncode, TwoPermutationPrototype.Sampling.quartetEncode, BitVec.toNat_append,
        show (0 : BitVec 576).toNat = 0 from rfl, Nat.or_zero, Nat.shiftLeft_eq,
        show (200 : Nat) = 72 + 128 by decide, Finset.sum_range_add]
    have hzsum : (∑ j ∈ Finset.range 72, (c3.getByte (BitVec.ofNat 64 (QUART_BUF + j))).toNat * 2 ^ (8 * j)) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hqzero3 j (Finset.mem_range.mp hj)]; simp
    rw [hzsum, Nat.zero_add]
    change _ = qPayload.toNat * 2 ^ 576
    rw [show qPayload.toNat = _ from readBuffer_toNat c3 (QUART_BUF + 72) 128, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [show QUART_BUF + (72 + j) = QUART_BUF + 72 + j by omega,
        show 8 * (72 + j) = 8 * j + 576 by omega, Nat.pow_add]; ring
  -- Slot `pos % 4` in `qPayload` equals `leafDigest`
  have hslot_eq : qPayload.extractLsb' (256 * (pos.val % 4)) 256 = leafDigest := by
    have hrb_eq : readBuf32 c3 (QUART_BUF + 72 + 32 * (pos.val % 4)) = leafDigest := by
      have hc3_c0 : readBuf32 c3 (QUART_BUF + 72 + 32 * (pos.val % 4)) =
          readBuf32 c0 (QUART_BUF + 72 + 32 * (pos.val % 4)) :=
        readBuffer_eq_of_bytes c3 c0 _ _ 32 fun j hj => by
          have hb : QUART_BUF + 72 + 32 * (pos.val % 4) + j < 2 ^ 64 := by unfold QUART_BUF; omega
          have hd : ∀ k, (k = 1 ∨ k = 2 ∨ k = 3) →
              QUART_BUF + 72 + 32 * (pos.val % 4) + j < QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k) ∨
              QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k) + 32 ≤ QUART_BUF + 72 + 32 * (pos.val % 4) + j :=
            fun k hk => by
              have aux : ∀ a < 4, ∀ k, (k = 1 ∨ k = 2 ∨ k = 3) → ∀ j < 32,
                  QUART_BUF + 72 + 32 * a + j < QUART_BUF + 72 + 32 * (a ^^^ k) ∨
                  QUART_BUF + 72 + 32 * (a ^^^ k) + 32 ≤ QUART_BUF + 72 + 32 * a + j := by
                intro a ha k hk j hj
                have hne : a ≠ a ^^^ k := by
                  rcases hk with rfl|rfl|rfl <;> interval_cases a <;> decide
                omega
              exact aux (pos.val % 4) (Nat.mod_lt _ (by decide)) k hk j hj
          exact (hc3_out _ hb (hd 3 (Or.inr (Or.inr rfl)))).trans
            ((hc2_out _ hb (hd 2 (Or.inr (Or.inl rfl)))).trans (hc1_out _ hb (hd 1 (Or.inl rfl))))
      rw [hc3_c0, ← hleaf]
      apply readBuffer_eq_of_bytes; intro j hj
      have hin := hc0_in j hj
      rw [show QUART_BUF + 32 * (pos.val % 4) + 72 + j = QUART_BUF + 72 + 32 * (pos.val % 4) + j by omega] at hin
      exact hin.trans (by simp [MachineState.getByte, MachineState.getMem, hp6_mem])
    rw [← hrb_eq]
    apply BitVec.eq_of_toNat_eq
    unfold qPayload readBuf32
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, readBuffer_toNat, readBuffer_toNat]
    have hsplit : ∀ k (hk : k ≤ 128),
        (∑ j ∈ Finset.range 128, (c3.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + j))).toNat * 2 ^ (8 * j)) =
        (∑ j ∈ Finset.range k, (c3.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + j))).toNat * 2 ^ (8 * j)) +
        2 ^ (8 * k) * (∑ j ∈ Finset.range (128 - k), (c3.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + k + j))).toNat * 2 ^ (8 * j)) := by
      intro k hk
      rw [Finset.mul_sum, show (128 : Nat) = k + (128 - k) by omega, Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr (congrArg Finset.range (by omega)); intro j _
      rw [show QUART_BUF + 72 + (k + j) = QUART_BUF + 72 + k + j by omega,
          show 8 * (k + j) = 8 * k + 8 * j by omega, Nat.pow_add]; ring
    rw [hsplit (32 * (pos.val % 4)) (by omega),
        show 8 * (32 * (pos.val % 4)) = 256 * (pos.val % 4) by omega,
        Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ (256 * (pos.val % 4))),
        Nat.div_eq_of_lt (by rw [show 256 * (pos.val % 4) = 8 * (32 * (pos.val % 4)) by omega]
                             exact sum_range_bytes_lt (fun j => c3.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + j))) _),
        Nat.zero_add,
        show 128 - 32 * (pos.val % 4) = 32 + (96 - 32 * (pos.val % 4)) by omega,
        Finset.sum_range_add]
    have hdiv32 : (∑ j ∈ Finset.range (96 - 32 * (pos.val % 4)),
        (c3.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + 32 * (pos.val % 4) + (32 + j)))).toNat * 2 ^ (8 * (32 + j))) =
        2 ^ 256 * (∑ j ∈ Finset.range (96 - 32 * (pos.val % 4)),
          (c3.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + 32 * (pos.val % 4) + (32 + j)))).toNat * 2 ^ (8 * j)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [show 8 * (32 + j) = 256 + 8 * j by omega, Nat.pow_add]; ring
    rw [hdiv32, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (sum_range_bytes_lt (fun j => c3.getByte (BitVec.ofNat 64 (QUART_BUF + 72 + 32 * (pos.val % 4) + j))) 32)]
  have hsiblings : ∀ k, 1 ≤ k → k ≤ 3 → qPayload.extractLsb' (256 * ((pos.val % 4) ^^^ k)) 256 =
        readBuf32 s (REC_BUF + 16 + 32 * (k - 1)) := by
    intro k hk hk'
    have hl : (pos.val % 4) ^^^ k < 4 := Nat.xor_lt_two_pow (n := 2) hr_lt (by omega)
    have hrb_eq : readBuf32 c3 (QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k)) =
        readBuf32 s (REC_BUF + 16 + 32 * (k - 1)) := by
      apply readBuffer_eq_of_bytes
      intro j hj
      have hb : QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k) + j < 2 ^ 64 := by unfold QUART_BUF; omega
      have hs : REC_BUF + 16 + 32 * (k - 1) + j < 2 ^ 64 := by unfold REC_BUF CheckUnpack.REC_BUF; omega
      have hs0 : REC_BUF + 16 + 32 * (k - 1) + j ≥ QUART_BUF + 200 := by
        unfold REC_BUF CheckUnpack.REC_BUF QUART_BUF; omega
      have hdst : ∀ l, 1 ≤ l → l ≤ 3 → l ≠ k →
          QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k) + j < QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ l) ∨
          QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ l) + 32 ≤ QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k) + j := by
        intro l _ _ hne
        have he : ((pos.val % 4) ^^^ l) ≠ ((pos.val % 4) ^^^ k) := by
          intro eq
          have := congrArg (fun x => pos.val % 4 ^^^ x) eq
          simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
          exact hne this
        omega
      have hs' : ∀ l, 1 ≤ l → l ≤ 3 → QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ l) + 32 ≤
          REC_BUF + 16 + 32 * (k - 1) + j := by
        intro l _ hl'
        have : (pos.val % 4) ^^^ l < 4 := Nat.xor_lt_two_pow (n := 2) hr_lt (by omega)
        omega
      have hc0eq : c0.getByte (BitVec.ofNat 64 (REC_BUF + 16 + 32 * (k - 1) + j)) =
          s.getByte (BitVec.ofNat 64 (REC_BUF + 16 + 32 * (k - 1) + j)) := by
        rw [hc0_out _ hs (Or.inr (by omega))]
        simp [MachineState.getByte, MachineState.getMem, hp6_mem]
      interval_cases k
      · exact (hc3_out _ hb (hdst 3 (by decide) (by decide) (by decide))).trans
          ((hc2_out _ hb (hdst 2 (by decide) (by decide) (by decide))).trans ((hc1_in j hj).trans hc0eq))
      · exact (hc3_out _ hb (hdst 3 (by decide) (by decide) (by decide))).trans
          ((hc2_in j hj).trans ((hc1_out _ hs (Or.inr (hs' 1 (by decide) (by decide)))).trans hc0eq))
      · exact (hc3_in j hj).trans ((hc2_out _ hs (Or.inr (hs' 2 (by decide) (by decide)))).trans
          ((hc1_out _ hs (Or.inr (hs' 1 (by decide) (by decide)))).trans hc0eq))
    rw [← hrb_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change i < 256 at hi
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
    change qPayload.toNat.testBit _ = (readBuffer c3 _ 32).toNat.testBit _
    rw [show qPayload = readBuffer c3 (QUART_BUF + 72) 128 from rfl,
        readBuffer_testBit _ _ _ _ (by omega), readBuffer_testBit _ _ _ _ (by omega)]
    rw [show QUART_BUF + 72 + (256 * ((pos.val % 4) ^^^ k) + i) / 8 =
          QUART_BUF + 72 + 32 * ((pos.val % 4) ^^^ k) + i / 8 by omega,
        show (256 * ((pos.val % 4) ^^^ k) + i) % 8 = i % 8 by omega]
  -- Byte frame of `c3` back to `s`: outside `[QUART_BUF, QUART_BUF + 200)` unchanged.
  have hx_lt4 : ∀ k, (k = 1 ∨ k = 2 ∨ k = 3) → (pos.val % 4) ^^^ k < 4 := by
    have aux : ∀ a < 4, ∀ k, (k = 1 ∨ k = 2 ∨ k = 3) → a ^^^ k < 4 := by
      intro a ha k hk; rcases hk with rfl|rfl|rfl <;> interval_cases a <;> decide
    exact fun k hk => aux (pos.val % 4) (Nat.mod_lt _ (by decide)) k hk
  have hc3_frame : ∀ b < 2 ^ 64, (b < QUART_BUF ∨ QUART_BUF + 200 ≤ b) →
      c3.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b) := fun b hb hbd =>
    (hc3_out b hb (by have := hx_lt4 3 (Or.inr (Or.inr rfl)); omega)).trans
      ((hc2_out b hb (by have := hx_lt4 2 (Or.inr (Or.inl rfl)); omega)).trans
        ((hc1_out b hb (by have := hx_lt4 1 (Or.inl rfl); omega)).trans
          ((hc0_out b hb (by omega)).trans
            (by simp [MachineState.getByte, MachineState.getMem, hp6_mem]))))
  -- ch[567..568]: ANDI x28, x6, 4; ADDI x12, x23, 0 (`126` steps total from `367` to `569`)
  let u1 := execInstrBr q2 (.ANDI .x28 .x6 (BitVec.ofNat 12 4))
  let u2 := execInstrBr u1 (.ADDI .x12 .x23 (BitVec.ofNat 12 0))
  let u3 := execInstrBr u2 (.BNE .x28 .x0 (BitVec.ofNat 13 8))
  have pu1 : u1.pc = wordPC 568 := pc_andi q2 _ _ _ 567 pq2
  have pu2 : u2.pc = wordPC 569 := pc_addi u1 _ _ _ 568 pu1
  have h28_u1 : u1.getReg .x28 = BitVec.ofNat 64 ((pos.val ^^^ 4) &&& 4) := by
    have hpx_lt : pos.val ^^^ 4 < 2 ^ 24 := Nat.xor_lt_two_pow hpos_lt (by decide)
    rw [reg_andi_eq q2 .x28 .x6 _ (by decide), hq2_6, se12_ofNat_lt 4 (by omega),
        bv_and_ofNat (pos.val ^^^ 4) 4 (by omega) (by decide)]
  have hu2_reg_ne : ∀ r, r ≠ .x12 → r ≠ .x28 → u2.getReg r = q2.getReg r := fun r h12 h28 =>
    (reg_addi_ne u1 .x12 .x23 _ r h12).trans (reg_andi_ne q2 .x28 .x6 _ r h28)
  have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 ((pos.val ^^^ 4) &&& 4) :=
    (reg_addi_ne u1 .x12 .x23 _ .x28 (by decide)).trans h28_u1
  have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 OUT_BUF := by
    rw [reg_addi_eq u1 .x12 .x23 _ (by decide), reg_andi_ne q2 .x28 .x6 _ .x23 (by decide),
        hq2_reg_ne .x23 (by decide),
        hc3_reg_s .x23 (by decide) (by decide) (by decide) (by decide) (by decide),
        hx23, se12_ofNat_lt 0 (by omega), BitVec.add_zero]
  have hu2_5 : u2.getReg .x5 = 0 :=
    (hu2_reg_ne .x5 (by decide) (by decide)).trans ((hq2_reg_ne .x5 (by decide)).trans
      ((hc3_reg_s .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5))
  have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 (pos.val ^^^ 4) :=
    (hu2_reg_ne .x6 (by decide) (by decide)).trans hq2_6
  have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 QUART_BUF :=
    (hu2_reg_ne .x10 (by decide) (by decide)).trans ((hq2_reg_ne .x10 (by decide)).trans
      ((hc3_reg .x10 (by decide) (by decide) (by decide)).trans
        ((hc2_reg .x10 (by decide) (by decide) (by decide)).trans
          ((hc1_reg .x10 (by decide) (by decide) (by decide)).trans hc0_10))))
  have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 200 :=
    (hu2_reg_ne .x11 (by decide) (by decide)).trans ((hq2_reg_ne .x11 (by decide)).trans
      ((hc3_reg_s .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11))
  have hu2_13 : u2.getReg .x13 = 1 :=
    (hu2_reg_ne .x13 (by decide) (by decide)).trans ((hq2_reg_ne .x13 (by decide)).trans
      ((hc3_reg_s .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13))
  have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 QUART_BASE :=
    (hu2_reg_ne .x20 (by decide) (by decide)).trans ((hq2_reg_ne .x20 (by decide)).trans
      ((hc3_reg_s .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20))
  have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112) := by
    rw [hu2_reg_ne .x21 (by decide) (by decide), hq2_reg_ne .x21 (by decide), hc3_21]
  have hu2_23 : u2.getReg .x23 = BitVec.ofNat 64 OUT_BUF :=
    (hu2_reg_ne .x23 (by decide) (by decide)).trans ((hq2_reg_ne .x23 (by decide)).trans
      ((hc3_reg_s .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx23))
  have hu2_mem : u2.mem = c3.mem := (mem_addi u1 _ _ _).trans ((mem_andi q2 _ _ _).trans hq2_mem)
  have hrun_pre : ∀ f : Nat, execute cimg (126 + f) s false =
      (do let z ← execute cimg f u2 false; pure (z.charge 126 0)) := fun f => by
    rw [show 126 + f = 1 + (1 + (1 + (1 + (1 + (1 + (8 + (36 + (36 + (36 + (1 + (1 + (1 + (1 + f))))))))))))) by omega,
        exec_step_one s p1 _ _ (fetch_quartetCopyInstrs 0 (by decide) s (by rw [hpc])) (ord_lui s _ _),
        exec_step_one p1 p2 _ _ (fetch_quartetCopyInstrs 1 (by decide) p1 (by rw [pp1])) (ord_addi p1 _ _ _),
        exec_step_one p2 p3 _ _ (fetch_quartetCopyInstrs 2 (by decide) p2 (by rw [pp2])) (ord_andi p2 _ _ _),
        exec_step_one p3 p4 _ _ (fetch_quartetCopyInstrs 3 (by decide) p3 (by rw [pp3])) (ord_xori p3 _ _ _),
        exec_step_one p4 p5 _ _ (fetch_quartetCopyInstrs 4 (by decide) p4 (by rw [pp4])) (ord_slli p4 _ _ _),
        exec_step_one p5 p6 _ _ (fetch_quartetCopyInstrs 5 (by decide) p5 (by rw [pp5])) (ord_add p5 _ _ _),
        hc0_run, hc1_run, hc2_run, hc3_run,
        exec_step_one c3 q1 _ _ (fetch_quartetCopyInstrs 122 (by decide) c3 (by rw [hc3_pc])) (ord_xori c3 _ _ _),
        exec_step_one q1 q2 _ _ (fetch_quartetCopyInstrs 123 (by decide) q1 (by rw [pq1])) (ord_jal q1 _ _),
        exec_step_one q2 u1 _ _ (fetch_quartetTailInstrs 0 (by decide) q2 (by rw [pq2])) (ord_andi q2 _ _ _),
        exec_step_one u1 u2 _ _ (fetch_quartetTailInstrs 1 (by decide) u1 (by rw [pu1])) (ord_addi u1 _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  -- Shared exit tail `ch[571..572]` + `ch[491..493]` (`5` steps, `12` cycles, `1` perm call)
  have htail_exit : ∀ (ec : MachineState) (dst : Nat),
      dst = (if pos.val / 4 % 2 = 0 then OUT_BUF else 12120) →
      ec.pc = wordPC 571 →
      ec.getReg .x5 = 0 → ec.getReg .x6 = BitVec.ofNat 64 (pos.val ^^^ 4) →
      ec.getReg .x10 = BitVec.ofNat 64 QUART_BUF → ec.getReg .x11 = BitVec.ofNat 64 200 →
      ec.getReg .x12 = BitVec.ofNat 64 dst → ec.getReg .x13 = 1 →
      ec.getReg .x20 = BitVec.ofNat 64 QUART_BASE → ec.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112) →
      ec.mem = c3.mem →
      let w := writeBits ec (BitVec.ofNat 64 dst) qReply
      let e1 := execInstrBr w (.JAL .x0 (BitVec.ofNat 21 2096828))
      let e2 := execInstrBr e1 (.SRLI .x6 .x6 (BitVec.ofNat 6 2))
      let e3 := execInstrBr e2 (.ADD .x6 .x6 .x20)
      let t := execInstrBr e3 (.JAL .x0 (BitVec.ofNat 21 2095420))
      t.pc = wordPC 60 ∧
      t.getReg .x6 = BitVec.ofNat 64 (QUART_BASE + (pos.val / 4 ^^^ 1)) ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112) ∧
      readBuf32 t OUT_BUF = quartetNode (pos.val / 4) qReply ∧
      (∀ j < 72, t.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0) ∧
      (∀ r, r ≠ .x6 → t.getReg r = ec.getReg r) ∧
      (∀ b < 2 ^ 64, (b < 12120 ∨ QUART_BUF + 200 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (∀ f : Nat,
        let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
        checkEvaluation oracle (recordRows (execute cimg (5 + f) ec false)) =
          ((rest.1.1.charge 12 1, PublicRow.permutation (quartetEncode qPayload) qReply :: rest.1.2), 1 + rest.2)) := by
    intro ec dst hdst epc ec5 ec6 ec10 ec11 ec12 ec13 ec20 ec21 ecmem
    let w := writeBits ec (BitVec.ofNat 64 dst) qReply
    let e1 := execInstrBr w (.JAL .x0 (BitVec.ofNat 21 2096828))
    let e2 := execInstrBr e1 (.SRLI .x6 .x6 (BitVec.ofNat 6 2))
    let e3 := execInstrBr e2 (.ADD .x6 .x6 .x20)
    let t := execInstrBr e3 (.JAL .x0 (BitVec.ofNat 21 2095420))
    have pw : w.pc = wordPC 572 := by dsimp only [w]; rw [writeBits_pc, epc]; rfl
    have pe1 : e1.pc = wordPC 491 := by
      rw [pc_jal_x0 w, pw]
      exact se21_neg_at 572 324 491 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    have pe2 : e2.pc = wordPC 492 := pc_srli e1 _ _ _ 491 pe1
    have pe3 : e3.pc = wordPC 493 := pc_add_reg e2 _ _ _ 492 pe2
    have pt : t.pc = wordPC 60 := by
      rw [pc_jal_x0 e3, pe3]
      exact se21_neg_at 493 1732 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    have h6_t : t.getReg .x6 = BitVec.ofNat 64 (QUART_BASE + (pos.val / 4 ^^^ 1)) := by
      have h6_e2 : e2.getReg .x6 = BitVec.ofNat 64 (pos.val / 4 ^^^ 1) := by
        have hpx_lt : pos.val ^^^ 4 < 2 ^ 24 := Nat.xor_lt_two_pow hpos_lt (by decide)
        rw [reg_srli_eq e1 .x6 .x6 _ (by decide), getReg_jal_x0 w, CheckRec.writeBits_getReg ec _ qReply .x6,
            ec6, show (BitVec.ofNat 6 2).toNat = 2 from rfl, bv_shr_ofNat (pos.val ^^^ 4) 2 (by omega)]
        congr 1; apply Nat.eq_of_testBit_eq; intro i
        rw [show (4 : Nat) = 2 ^ 2 by decide, Nat.testBit_div_two_pow,
            Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two_pow,
            Nat.testBit_two_pow,
            show (1 : Nat) = 2 ^ 0 by decide, Nat.testBit_two_pow]
        simp [show (2 = i + 2) ↔ (0 = i) by omega]; exact eq_comm
      have h20_e2 : e2.getReg .x20 = BitVec.ofNat 64 QUART_BASE :=
        (reg_srli_ne e1 .x6 .x6 _ .x20 (by decide)).trans
          ((getReg_jal_x0 w _ .x20).trans ((CheckRec.writeBits_getReg ec _ qReply .x20).trans ec20))
      have hd4x_lt : pos.val / 4 ^^^ 1 < 2 ^ 22 := Nat.xor_lt_two_pow (by omega) (by decide)
      rw [getReg_jal_x0 e3, reg_add_eq e2 .x6 .x6 .x20 (by decide), h6_e2, h20_e2,
          bv_add_ofNat (pos.val / 4 ^^^ 1) QUART_BASE (by unfold QUART_BASE; omega)]
      congr 1; exact Nat.add_comm _ _
    have ht_reg : ∀ r, r ≠ .x6 → t.getReg r = ec.getReg r := fun r hr =>
      (getReg_jal_x0 e3 _ r).trans
        ((reg_add_ne e2 .x6 .x6 .x20 r hr).trans
          ((reg_srli_ne e1 .x6 .x6 _ r hr).trans
            ((getReg_jal_x0 w _ r).trans (CheckRec.writeBits_getReg ec _ qReply r))))
    have htm : t.mem = w.mem :=
      (mem_jal_x0 e3 _).trans ((mem_add e2 _ _ _).trans ((mem_srli e1 _ _ _).trans (mem_jal_x0 w _)))
    have hdst_al : dst % 8 = 0 := by rw [hdst]; split <;> norm_num [OUT_BUF, CheckHard.OUT_BUF]
    have hdst_fit : dst + 200 ≤ MEM_CAP := by rw [hdst]; split <;> norm_num [OUT_BUF, CheckHard.OUT_BUF, MEM_CAP]
    have hdst_u64 : dst + (PERMUTATION_WIDTH + 7) / 8 ≤ 2 ^ 64 := by
      rw [hdst]; split <;> norm_num [OUT_BUF, CheckHard.OUT_BUF, PERMUTATION_WIDTH]
    have hkey_ec : readBuffer ec QUART_BUF 200 = quartetEncode qPayload :=
      (readBuffer_eq_of_bytes ec c3 _ _ 200 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, ecmem])).trans hqkey
    have hout_t : readBuf32 t OUT_BUF = quartetNode (pos.val / 4) qReply := by
      have htw : readBuf32 t OUT_BUF = readBuffer w OUT_BUF 32 :=
        readBuffer_congr t w OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, htm])
      rw [htw]; unfold quartetNode TwoPermutationPrototype.Sampling.quartetNode
      by_cases he : pos.val / 4 % 2 = 0
      · have hd' : dst = OUT_BUF := by rw [hdst, if_pos he]
        rw [if_pos he]
        dsimp only [w]
        rw [hd',
            show readBuffer (writeBits ec (BitVec.ofNat 64 OUT_BUF) qReply) OUT_BUF 32 =
              readBuffer (writeBits ec (BitVec.ofNat 64 OUT_BUF) qReply) (OUT_BUF + 0) 32 by congr 1,
            writeBits_readBuffer_extract ec OUT_BUF 0 32 qReply (by norm_num [OUT_BUF, CheckHard.OUT_BUF, PERMUTATION_WIDTH]) (by decide)]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]
      · have hd' : dst = 12120 := by rw [hdst, if_neg he]
        rw [if_neg he]
        dsimp only [w]
        rw [hd',
            show readBuffer (writeBits ec (BitVec.ofNat 64 12120) qReply) OUT_BUF 32 =
              readBuffer (writeBits ec (BitVec.ofNat 64 12120) qReply) (12120 + 168) 32 by congr 1,
            writeBits_readBuffer_extract ec 12120 168 32 qReply (by norm_num [PERMUTATION_WIDTH]) (by decide)]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    refine ⟨pt, h6_t, (ht_reg .x21 (by decide)).trans ec21, hout_t,
      fun j hj => by
        have hgb : t.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = w.getByte (BitVec.ofNat 64 (QUART_BUF + j)) := by
          simp [MachineState.getByte, MachineState.getMem, htm]
        rw [hgb, writeBits_getByte_lt ec dst qReply (QUART_BUF + j) hdst_u64 (by unfold QUART_BUF; omega),
            if_neg (by rw [hdst]; split <;> (norm_num [OUT_BUF, CheckHard.OUT_BUF, QUART_BUF, PERMUTATION_WIDTH]; omega))]
        exact (by simp [MachineState.getByte, MachineState.getMem, ecmem] : ec.getByte _ = c3.getByte _).trans (hqzero3 j hj),
      ht_reg,
      fun b hb hbd => by
        have hgb : t.getByte (BitVec.ofNat 64 b) = w.getByte (BitVec.ofNat 64 b) := by
          simp [MachineState.getByte, MachineState.getMem, htm]
        rw [hgb, writeBits_getByte_lt ec dst qReply b hdst_u64 hb,
            if_neg (by rw [hdst]; split <;> (norm_num [OUT_BUF, CheckHard.OUT_BUF, QUART_BUF, PERMUTATION_WIDTH] at hbd ⊢; omega))]
        exact (by simp [MachineState.getByte, MachineState.getMem, ecmem] : ec.getByte _ = c3.getByte _).trans
          (hc3_frame b hb (by unfold QUART_BUF at hbd ⊢; omega)),
      fun f => ?_⟩
    rw [show 5 + f = 1 + (1 + (1 + (1 + (1 + f)))) by omega,
        eval_record_perm_ecall oracle ec _ QUART_BUF dst
          (fetch_quartetTailInstrs 4 (by decide) ec (by rw [epc]))
          ec5 ec10 ec11 ec12 ec13 (by unfold QUART_BUF; decide) (by unfold QUART_BUF MEM_CAP; norm_num) hdst_al hdst_fit,
        hkey_ec,
        eval_record_step_one oracle w e1 _ _ (fetch_quartetTailInstrs 5 (by decide) w (by rw [pw])) (ord_jal w _ _),
        eval_record_step_one oracle e1 e2 _ _ (fetch_quartetCopyInstrs 124 (by decide) e1 (by rw [pe1])) (ord_srli e1 _ _ _),
        eval_record_step_one oracle e2 e3 _ _ (fetch_quartetCopyInstrs 125 (by decide) e2 (by rw [pe2])) (ord_add e2 _ _ _),
        eval_record_step_one oracle e3 t _ _ (fetch_quartetCopyInstrs 126 (by decide) e3 (by rw [pe3])) (ord_jal e3 _ _)]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
    | mk pq m =>
      rcases pq with ⟨ex, rs⟩; cases ex
      simp only [Execution.charge, PERMUTATION_CYCLES, List.cons_append,
        show instructionCycles (.base (quartetTailInstrs.getD 5 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (quartetCopyInstrs.getD 124 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (quartetCopyInstrs.getD 125 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (quartetCopyInstrs.getD 126 .EBREAK)) = 1 by decide +kernel]
      exact Prod.ext (Prod.ext (by simp only [Execution.charge]; congr 1 <;> omega) rfl) (by omega)
  have hf569 := fetch_quartetTailInstrs 2 (by decide) u2 (by rw [pu2])
  have hbit_eq : ∀ (n : Nat), (n ^^^ 4) &&& 4 = if n / 4 % 2 = 0 then 4 else 0 := fun n => by
    have hm : ((n ^^^ 4) &&& 4) = ((n % 8) ^^^ 4) &&& 4 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
          show (4 : Nat) = 2 ^ 2 by decide, Nat.testBit_two_pow]
      by_cases hi : i = 2
      · subst hi; rw [show (8 : Nat) = 2 ^ 3 by decide, Nat.testBit_mod_two_pow]; rfl
      · rw [decide_eq_false (Ne.symm hi)]; simp
    rw [hm, show n / 4 % 2 = (n % 8) / 4 by omega]
    have hlt8 : n % 8 < 8 := Nat.mod_lt n (by decide)
    interval_cases (n % 8) <;> decide
  by_cases he : pos.val / 4 % 2 = 0
  · -- Even `q`: `(pos ^^^ 4) &&& 4 = 4 ≠ 0`, `BNE` taken -> `571`, `132` steps / `139` cycles.
    have hbit : (pos.val ^^^ 4) &&& 4 = 4 := by rw [hbit_eq, if_pos he]
    have hne : u2.getReg .x28 ≠ u2.getReg .x0 := by
      rw [hu2_28, hbit, getReg_x0]; intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat] at ht; change 4 % 2 ^ 64 = 0 at ht; omega
    have hu3_eq : u3 = u2.setPC (u2.pc + signExtend13 (BitVec.ofNat 13 8)) := bne_taken_eq u2 .x28 .x0 _ hne
    have pu3 : u3.pc = wordPC 571 := by
      rw [hu3_eq, pc_setPC, pu2, se13_ofNat_lt 8 (by omega)]; rfl
    have htail := htail_exit u3 OUT_BUF (by rw [if_pos he]) pu3
      (by rw [hu3_eq, getReg_pc4, hu2_5]) (by rw [hu3_eq, getReg_pc4, hu2_6])
      (by rw [hu3_eq, getReg_pc4, hu2_10]) (by rw [hu3_eq, getReg_pc4, hu2_11])
      (by rw [hu3_eq, getReg_pc4, hu2_12]) (by rw [hu3_eq, getReg_pc4, hu2_13])
      (by rw [hu3_eq, getReg_pc4, hu2_20]) (by rw [hu3_eq, getReg_pc4, hu2_21])
      (by rw [hu3_eq, mem_setPC, hu2_mem])
    refine ⟨_, qPayload, qReply, 132, 139, htail.1, htail.2.1, htail.2.2.1, hslot_eq, rfl, hsiblings,
      htail.2.2.2.1, htail.2.2.2.2.1, by decide, by decide,
      fun r h6 h7 h10 h11 h12 h13 h21 h28 h31 =>
        (htail.2.2.2.2.2.1 r h6).trans (by
          rw [hu3_eq, getReg_pc4, hu2_reg_ne r h12 h28, hq2_reg_ne r h6]
          exact hc3_reg_s r h7 h10 h21 h28 h31),
      htail.2.2.2.2.2.2.1,
      fun f => ?_⟩
    rw [show 132 + f = 126 + (1 + (5 + f)) by omega,
        eval_record_exec_bind oracle s u2 126 0 126 hrun_pre,
        eval_record_step_one oracle u2 u3 _ _ hf569 (ord_bne u2 _ _ _),
        htail.2.2.2.2.2.2.2 f]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f _ false)) with
    | mk pq m =>
      rcases pq with ⟨ex, rs⟩; cases ex
      simp only [Execution.charge, show instructionCycles (.base (quartetTailInstrs.getD 2 .EBREAK)) = 1 by decide +kernel]
      exact Prod.ext (Prod.ext (by simp only [Nat.zero_add, ← Nat.add_assoc]) rfl) rfl
  · -- Odd `q`: `(pos ^^^ 4) &&& 4 = 0`, `BNE` not taken -> `570: x12 = 12120` -> `571`, `133` steps / `140` cycles.
    have hbit : (pos.val ^^^ 4) &&& 4 = 0 := by rw [hbit_eq, if_neg he]
    have heq : u2.getReg .x28 = u2.getReg .x0 := by
      rw [hu2_28, hbit, getReg_x0]; rfl
    have hu3_eq : u3 = u2.setPC (u2.pc + 4) := bne_not_eq u2 .x28 .x0 _ heq
    have pu3 : u3.pc = wordPC 570 := by rw [hu3_eq, pc_setPC, pu2, wordPC_add4]
    let u4 := execInstrBr u3 (.ADDI .x12 .x23 (BitVec.ofNat 12 3928))
    have pu4 : u4.pc = wordPC 571 := pc_addi u3 _ _ _ 570 pu3
    have hu4_12 : u4.getReg .x12 = BitVec.ofNat 64 12120 := by
      rw [reg_addi_eq u3 .x12 .x23 _ (by decide), hu3_eq, getReg_pc4, hu2_23,
          bv_sub_ofNat OUT_BUF 168 (by unfold OUT_BUF CheckHard.OUT_BUF; decide) (by unfold OUT_BUF CheckHard.OUT_BUF; norm_num) (by decide) (by decide)]
      rfl
    have htail := htail_exit u4 12120 (by rw [if_neg he]) pu4
      ((reg_addi_ne u3 .x12 .x23 _ .x5 (by decide)).trans (by rw [hu3_eq, getReg_pc4, hu2_5]))
      ((reg_addi_ne u3 .x12 .x23 _ .x6 (by decide)).trans (by rw [hu3_eq, getReg_pc4, hu2_6]))
      ((reg_addi_ne u3 .x12 .x23 _ .x10 (by decide)).trans (by rw [hu3_eq, getReg_pc4, hu2_10]))
      ((reg_addi_ne u3 .x12 .x23 _ .x11 (by decide)).trans (by rw [hu3_eq, getReg_pc4, hu2_11]))
      hu4_12
      ((reg_addi_ne u3 .x12 .x23 _ .x13 (by decide)).trans (by rw [hu3_eq, getReg_pc4, hu2_13]))
      ((reg_addi_ne u3 .x12 .x23 _ .x20 (by decide)).trans (by rw [hu3_eq, getReg_pc4, hu2_20]))
      ((reg_addi_ne u3 .x12 .x23 _ .x21 (by decide)).trans (by rw [hu3_eq, getReg_pc4, hu2_21]))
      ((mem_addi u3 _ _ _).trans (by rw [hu3_eq, mem_setPC, hu2_mem]))
    refine ⟨_, qPayload, qReply, 133, 140, htail.1, htail.2.1, htail.2.2.1, hslot_eq, rfl, hsiblings,
      htail.2.2.2.1, htail.2.2.2.2.1, by decide, by decide,
      fun r h6 h7 h10 h11 h12 h13 h21 h28 h31 =>
        (htail.2.2.2.2.2.1 r h6).trans ((reg_addi_ne u3 .x12 .x23 _ r h12).trans (by
          rw [hu3_eq, getReg_pc4, hu2_reg_ne r h12 h28, hq2_reg_ne r h6]
          exact hc3_reg_s r h7 h10 h21 h28 h31)),
      htail.2.2.2.2.2.2.1,
      fun f => ?_⟩
    rw [show 133 + f = 126 + (1 + (1 + (5 + f))) by omega,
        eval_record_exec_bind oracle s u2 126 0 126 hrun_pre,
        eval_record_step_one oracle u2 u3 _ _ hf569 (ord_bne u2 _ _ _),
        eval_record_step_one oracle u3 u4 _ _ (fetch_quartetTailInstrs 3 (by decide) u3 (by rw [pu3])) (ord_addi u3 _ _ _),
        htail.2.2.2.2.2.2.2 f]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f _ false)) with
    | mk pq m =>
      rcases pq with ⟨ex, rs⟩; cases ex
      simp only [Execution.charge,
        show instructionCycles (.base (quartetTailInstrs.getD 2 .EBREAK)) = 1 by decide +kernel,
        show instructionCycles (.base (quartetTailInstrs.getD 3 .EBREAK)) = 1 by decide +kernel]
      exact Prod.ext (Prod.ext (by simp only [Nat.zero_add, ← Nat.add_assoc]) rfl) rfl


end CommitGolfCandidate.W64C7.HonestSteps
