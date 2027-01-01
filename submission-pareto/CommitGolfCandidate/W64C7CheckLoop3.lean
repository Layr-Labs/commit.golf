import CommitGolfCandidate.W64C7CheckLoop2

/-! # Full record loop induction (`wordPC 1306` -> `wordPC 1828`)

Inducts on `rem` using `CheckLoop2.record_step_run` and `CheckLoop2.jump_22_to_1306`.
Every iteration either halts cleanly with `.failure` (≤ `9400` cycles, ≤ `92` calls)
or advances `(idx, rem, recPtr, startBit)` -> `(idx + 1, rem - 1, recPtr + 488, startBit + 334)`,
emitting a `C7PartialOpening` agreeing with `NODE_BUF + 32 * g` and preserving all
`MARK_BUF`, `NODE_BUF`, `QUART_BUF`, `IND_B`, `VAL_B`, and `streamBytes` invariants. -/
namespace CommitGolfCandidate.W64C7.CheckLoop3
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec GradedParent
open TwoPermutationPrototype.Grouped (wordPC)
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7.Format CommitGolfCandidate.W64C7.FormatReal
open CommitGolfCandidate.W64C7.CheckCode CommitGolfCandidate.W64C7.CheckBits
open CommitGolfCandidate.W64C7.CheckHard CommitGolfCandidate.W64C7.CheckRec
open CommitGolfCandidate.W64C7.CheckCompose CommitGolfCandidate.W64C7.CheckRecord
open CommitGolfCandidate.W64C7.CheckLoop CommitGolfCandidate.W64C7.CheckLoop2

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer

/-- Exact per-iteration step bound (`8253` for `record_step_run` + `1` for `JAL 22 -> 1306`). -/
def LOOP_STEP_BOUND : Nat := 8254

/-- Exact per-iteration cycle bound (`9400` + `1`). -/
def LOOP_CYC_BOUND : Nat := 9401

/-- Group mark predicate for a list of opened indices. -/
def groupMarked (opened : List Index) (g : Nat) : Prop :=
  ∃ p ∈ opened, 256 + p.val / 65536 = g

private theorem readBuffer_eq_of_mem_eq_raw {s t : MachineState} {base len : Nat}
    (h : t.mem = s.mem) : readBuffer t base len = readBuffer s base len := by
  unfold readBuffer; congr 1; apply Finset.sum_congr rfl; intro k _
  simp only [MachineState.getByte, MachineState.getMem, h]

private theorem readEntry_eq_of_mem_eq_raw {s t : MachineState} {base : Nat}
    (h : t.mem = s.mem) : readEntry t base = readEntry s base := by
  unfold readEntry; exact readBuffer_eq_of_mem_eq_raw h

open scoped Classical in
/-- Full record loop theorem: from `wordPC 1306` with `rem ≥ 1` remaining records,
either halts cleanly with `.failure` within `LOOP_STEP_BOUND * rem` steps,
`LOOP_CYC_BOUND * rem` cycles, and `92 * rem` oracle calls, OR lands at `wordPC 1828`
with exact `92 * rem` oracle calls, updated `MARK_BUF`/`NODE_BUF`/`STATE_BUF`, and
a `C7PartialOpening` for every opened record agreeing with `NODE_BUF + 32 * g`. -/
theorem record_loop_run (oracle : Oracle) (rem : Nat) :
    ∀ (s : MachineState) (idx recPtr streamBase startBit proofLen : Nat) (origX1 : Word)
      (positions : Nat → Index) (values : Nat → Entry) (streamBytes : List Byte) (fuel : Nat),
      1 ≤ rem → rem < 2 ^ 64 → idx + rem ≤ LENGTH →
      s.pc = wordPC 1306 →
      s.getReg .x1 = origX1 →
      s.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE →
      s.getReg .x4 = BitVec.ofNat 64 SALT_BUF →
      s.getReg .x5 = 0 →
      s.getReg .x8 = BitVec.ofNat 64 (IND_B + 8 * idx) →
      s.getReg .x15 = BitVec.ofNat 64 PRF_B →
      s.getReg .x17 = BitVec.ofNat 64 proofLen →
      s.getReg .x18 = BitVec.ofNat 64 rem →
      s.getReg .x19 = BitVec.ofNat 64 (VAL_B + 256 * idx - 40) →
      s.getReg .x20 = BitVec.ofNat 64 QUART_BASE →
      s.getReg .x23 = BitVec.ofNat 64 OUT_BUF →
      s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF →
      s.getReg .x25 = BitVec.ofNat 64 NODE_BUF →
      s.getReg .x26 = BitVec.ofNat 64 MARK_BUF →
      (∀ j, idx ≤ j → j < idx + rem →
        s.getMem (BitVec.ofNat 64 (IND_B + 8 * j)) = BitVec.ofNat 64 (positions j).val ∧
        readEntry s (VAL_B + 256 * j) = values j) →
      s.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 recPtr →
      s.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase →
      s.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 startBit →
      PRF_B + proofLen = streamBase + streamBytes.length →
      (∀ k < streamBytes.length, s.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0) →
      recPtr % 8 = 0 → recPtr + 488 * rem ≤ MEM_CAP →
      (recPtr + 488 * rem ≤ REC_B ∨ REC_B + 560 ≤ recPtr) →
      (recPtr + 488 * rem ≤ STATE_BUF ∨ STATE_BUF + 32 ≤ recPtr) →
      STATE_BUF + 32 ≤ streamBase →
      VAL_B + 256 * LENGTH ≤ streamBase →
      (streamBase + streamBytes.length ≤ REC_B ∨ REC_B + 560 ≤ streamBase) →
      PRF_B + proofLen + 8 ≤ MEM_CAP →
      startBit + 334 * rem + 7 < 2 ^ 64 →
      startBit ≤ 8 * streamBytes.length →
      (∀ j < 72, s.getByte (BitVec.ofNat 64 (QUART_BUF + j)) = 0) →
      (∀ g, 256 ≤ g → g < 512 →
        s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0 ∨
        s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 1) →
      (∃ ex : Execution, ∃ rows : List PublicRow,
        checkEvaluation oracle (recordRows (execute cimg (LOOP_STEP_BOUND * rem + fuel) s false)) =
          ((ex, rows), ex.oracleCalls) ∧
        ex.exit = .failure ∧ ex.cycles ≤ LOOP_CYC_BOUND * rem ∧ ex.oracleCalls ≤ 92 * rem) ∨
      (startBit + 334 * rem ≤ 8 * streamBytes.length ∧
        ∃ (t : MachineState) (rows : List PublicRow) (cy : Nat),
          t.pc = wordPC 1828 ∧
          t.getReg .x1 = origX1 ∧
          t.getReg .x9 = s.getReg .x9 ∧
          t.getReg .x15 = BitVec.ofNat 64 PRF_B ∧
          t.getReg .x17 = BitVec.ofNat 64 proofLen ∧
          t.getReg .x25 = BitVec.ofNat 64 NODE_BUF ∧
          t.getReg .x26 = BitVec.ofNat 64 MARK_BUF ∧
          t.getReg .x27 = s.getReg .x27 ∧
          readBuf32 t 4294971392 = readBuf32 s 4294971392 ∧
          t.getMem (BitVec.ofNat 64 (STATE_BUF + 0)) = BitVec.ofNat 64 (recPtr + 488 * rem) ∧
          t.getMem (BitVec.ofNat 64 (STATE_BUF + 8)) = BitVec.ofNat 64 streamBase ∧
          t.getMem (BitVec.ofNat 64 (STATE_BUF + 16)) = BitVec.ofNat 64 (startBit + 334 * rem) ∧
          (∀ k < streamBytes.length, t.getByte (BitVec.ofNat 64 (streamBase + k)) = streamBytes.getD k 0) ∧
          (∀ g, 256 ≤ g → g < 512 →
            let hit := ∃ j, idx ≤ j ∧ j < idx + rem ∧ 256 + (positions j).val / 65536 = g
            t.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) =
              (if hit then 1 else s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g))) ∧
            (¬ hit → readBuf32 t (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g)) ∧
            (s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) ≠ 0 →
              readBuf32 t (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g)) ∧
            (hit → s.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0 →
              GradedParent.C2.T.Rows.Canonical (readBuf32 t (NODE_BUF + 32 * g)))) ∧
          (∀ n, 1 ≤ n → n < 256 →
            readBuf32 t (NODE_BUF + 32 * n) = readBuf32 s (NODE_BUF + 32 * n)) ∧
          (∀ j, idx ≤ j → j < idx + rem →
            C7PartialOpening oracle (positions j) (values j)
              (readBuf32 t (NODE_BUF + 32 * (256 + (positions j).val / 65536))) rows) ∧
          cy ≤ LOOP_CYC_BOUND * rem ∧
          (∃ slack : Nat,
            let rest := checkEvaluation oracle (recordRows (execute cimg (fuel + slack) t false))
            checkEvaluation oracle (recordRows (execute cimg (LOOP_STEP_BOUND * rem + fuel) s false)) =
              ((rest.1.1.charge cy (92 * rem), rows ++ rest.1.2), 92 * rem + rest.2))) := by
  classical
  induction rem with
  | zero => intro s idx recPtr streamBase startBit proofLen origX1 positions values streamBytes fuel h1; omega
  | succ r ih =>
    intro s idx recPtr streamBase startBit proofLen origX1 positions values streamBytes fuel
      hrem hrem_lt hidx_rem hpc hx1 hx3 hx4 hx5 hx8 hx15 hx17 hx18 hx19 hx20 hx23 hx24 hx25 hx26
      hposvals hrec hxs hxb hstream_end hbytes hrec_al hrec_hi hrec_disj_rec hrec_disj_sb
      hs_ge hs_ge_val hs_disj_rec hend_fit hbw_fit hbp_le hqzero hmark_bin
    have hidx : idx < LENGTH := by omega
    obtain ⟨hpos_i, hval_i⟩ := hposvals idx (Nat.le_refl _) (by omega)
    have hstep := record_step_run oracle s idx (r + 1) recPtr streamBase startBit proofLen origX1
      (positions idx) (values idx) streamBytes (LOOP_STEP_BOUND * r + 1 + fuel)
      hrem hrem_lt hidx hpc hx1 hx3 hx4 hx5 hx8 hx15 hx17 hx18 hx19 hx20 hx23 hx24 hx25 hx26
      hpos_i hval_i hrec hxs hxb hstream_end hbytes
      hrec_al (by omega)
      (by rcases hrec_disj_rec with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      (by rcases hrec_disj_sb with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
      hs_ge hs_ge_val hs_disj_rec hend_fit (by omega) hbp_le hqzero hmark_bin
    have htot_eq : LOOP_STEP_BOUND * (r + 1) + fuel = 8253 + (LOOP_STEP_BOUND * r + 1 + fuel) := by
      unfold LOOP_STEP_BOUND; omega
    rcases hstep with ⟨ex, rows, hex_eq, hex_f, hex_c, hex_o⟩ |
      ⟨hbits, t1, rows1, cy1, ht1_pc, ht1_x1, ht1_x3, ht1_x4, ht1_x5, ht1_x8, ht1_x9, ht1_x15, ht1_x17, ht1_x18,
       ht1_x19, ht1_x20, ht1_x23, ht1_x24, ht1_x25, ht1_x26, ht1_x27, ht1_root, ht1_sb0, ht1_sb8, ht1_sb16,
       ht1_bytes, ht1_q0, ht1_mg, ht1_ng_keep, ht1_ng_can, ht1_other, ht1_lo_nd, ht1_pv, hpart1, hcy1, slack1, ht1_exec⟩
    · left
      refine ⟨ex, rows, ?_, hex_f, by unfold LOOP_CYC_BOUND; omega, by omega⟩
      rwa [htot_eq]
    · by_cases hr0 : r = 0
      · subst hr0
        right
        simp only [Nat.add_zero] at hbits ht1_sb0 ht1_sb16 htot_eq ht1_exec ⊢
        refine ⟨by omega, t1, rows1, cy1, ?_, ht1_x1, ht1_x9, ht1_x15, ht1_x17, ht1_x25, ht1_x26, ht1_x27, ht1_root,
          by simpa using ht1_sb0, ht1_sb8, by simpa using ht1_sb16, ht1_bytes,
          ?_, ?_, ?_, by unfold LOOP_CYC_BOUND; omega, slack1 + 1, ?_⟩
        · simpa using ht1_pc
        · intro g hg1 hg2
          set g0 := 256 + (positions idx).val / 65536
          by_cases heq : g0 = g
          · subst heq
            have hhit : ∃ j, idx ≤ j ∧ j < idx + 1 ∧ 256 + (positions j).val / 65536 = g0 :=
              ⟨idx, Nat.le_refl _, by omega, rfl⟩
            exact ⟨by simp only [hhit, ↓reduceIte, ht1_mg], fun hn => absurd hhit hn, ht1_ng_keep, fun _ _ => ht1_ng_can⟩
          · have hnhit : ¬ ∃ j, idx ≤ j ∧ j < idx + 1 ∧ 256 + (positions j).val / 65536 = g := by
              rintro ⟨j, hj1, hj2, hje⟩
              have : j = idx := by omega
              subst this; exact heq hje
            obtain ⟨hm_o, hn_o⟩ := ht1_other g hg1 hg2 (fun h => heq h.symm)
            exact ⟨by simp only [hnhit, ↓reduceIte, hm_o], fun _ => hn_o, fun _ => hn_o, fun hh => absurd hh hnhit⟩
        · intro n hn1 hn2; exact ht1_lo_nd n hn1 hn2
        · intro j hj1 hj2
          have : j = idx := by omega
          subst this; exact hpart1
        · rw [htot_eq]
          have hfx0 : fuel + (slack1 + 1) = (1 + fuel) + slack1 := by omega
          rw [hfx0]
          have hlhs : 8253 + (LOOP_STEP_BOUND * 0 + 1 + fuel) = 8253 + (1 + fuel) := by omega
          rw [hlhs]
          simpa only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, show 0 + 1 = 1 by decide] using ht1_exec
      · have hpc22 : t1.pc = wordPC 22 := by
          rw [ht1_pc]; simp [hr0]
        obtain ⟨t2, ht2_pc, ht2_reg, ht2_mem, ht2_exec⟩ :=
          jump_22_to_1306 oracle t1 (LOOP_STEP_BOUND * r + (fuel + slack1)) hpc22
        have hrec_next : recPtr + 488 + 488 * r = recPtr + 488 * (r + 1) := by omega
        have hsb_next : startBit + 334 + 334 * r = startBit + 334 * (r + 1) := by omega
        have ht2_mk_bin : ∀ g, 256 ≤ g → g < 512 →
            t2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0 ∨
            t2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 1 := fun g hg1 hg2 => by
          have hm_eq : t2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = t1.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) := by
            simp [MachineState.getMem, ht2_mem]
          rw [hm_eq]
          by_cases hgg : g = 256 + (positions idx).val / 65536
          · subst hgg; exact Or.inr ht1_mg
          · rw [(ht1_other g hg1 hg2 hgg).1]; exact hmark_bin g hg1 hg2
        have ht2_step := ih t2 (idx + 1) (recPtr + 488) streamBase (startBit + 334) proofLen origX1
          positions values streamBytes (fuel + slack1)
          (by omega) (by omega) (by omega) ht2_pc
          ((ht2_reg .x1).trans ht1_x1)
          ((ht2_reg .x3).trans ht1_x3) ((ht2_reg .x4).trans ht1_x4) ((ht2_reg .x5).trans ht1_x5)
          ((ht2_reg .x8).trans ht1_x8) ((ht2_reg .x15).trans ht1_x15) ((ht2_reg .x17).trans ht1_x17)
          (by rw [ht2_reg .x18, ht1_x18]; simp) ((ht2_reg .x19).trans ht1_x19)
          ((ht2_reg .x20).trans ht1_x20) ((ht2_reg .x23).trans ht1_x23)
          ((ht2_reg .x24).trans ht1_x24) ((ht2_reg .x25).trans ht1_x25)
          ((ht2_reg .x26).trans ht1_x26)
          (fun j hj1 hj2 => by
            have ⟨hp_j, hv_j⟩ := ht1_pv j hj1 (by omega)
            have ⟨hp_s, hv_s⟩ := hposvals j (by omega) (by omega)
            exact ⟨by simp only [MachineState.getMem, ht2_mem]; exact hp_j.trans hp_s,
                   by rw [readEntry_eq_of_mem_eq_raw ht2_mem]; exact hv_j.trans hv_s⟩)
          (by simp only [MachineState.getMem, ht2_mem]; exact ht1_sb0)
          (by simp only [MachineState.getMem, ht2_mem]; exact ht1_sb8)
          (by simp only [MachineState.getMem, ht2_mem]; exact ht1_sb16)
          hstream_end
          (fun k hk => by simp only [MachineState.getByte, MachineState.getMem, ht2_mem]; exact ht1_bytes k hk)
          (by omega) (by omega)
          (by rcases hrec_disj_rec with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
          (by rcases hrec_disj_sb with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
          hs_ge hs_ge_val hs_disj_rec hend_fit (by omega) hbits
          (fun j hj => by simp only [MachineState.getByte, MachineState.getMem, ht2_mem]; exact ht1_q0 j hj)
          ht2_mk_bin
        have hjoin : checkEvaluation oracle (recordRows (execute cimg (LOOP_STEP_BOUND * (r + 1) + fuel) s false)) =
            let rest := checkEvaluation oracle (recordRows (execute cimg (LOOP_STEP_BOUND * r + (fuel + slack1)) t2 false))
            ((rest.1.1.charge (cy1 + 1) 92, rows1 ++ rest.1.2), 92 + rest.2) := by
          rw [htot_eq, ht1_exec]
          have hfx : LOOP_STEP_BOUND * r + 1 + fuel + slack1 = 1 + (LOOP_STEP_BOUND * r + (fuel + slack1)) := by omega
          rw [hfx, ht2_exec]
          rcases hres : checkEvaluation oracle (recordRows (execute cimg (LOOP_STEP_BOUND * r + (fuel + slack1)) t2 false)) with
            ⟨⟨ex, rs⟩, k⟩
          cases ex
          simp only [Execution.charge, Nat.add_assoc, Nat.zero_add]
        rcases ht2_step with ⟨ex2, rows2, hex2_eq, hex2_f, hex2_c, hex2_o⟩ |
          ⟨hbits2, tf, rows2, cy2, htf_pc, htf_x1, htf_x9, htf_x15, htf_x17, htf_x25, htf_x26, htf_x27, htf_root,
           htf_sb0, htf_sb8, htf_sb16, htf_bytes, htf_gn, htf_lo_nd, htf_parts, hcy2, slack2, htf_exec⟩
        · left
          rw [hex2_eq] at hjoin
          refine ⟨ex2.charge (cy1 + 1) 92, rows1 ++ rows2, ?_,
            by simp [Execution.charge, hex2_f],
            by simp [Execution.charge]; unfold LOOP_CYC_BOUND at *; omega,
            by simp [Execution.charge]; omega⟩
          simpa [Execution.charge] using hjoin
        · right
          refine ⟨by omega, tf, rows1 ++ rows2, cy1 + 1 + cy2, htf_pc, htf_x1,
            htf_x9.trans ((ht2_reg .x9).trans ht1_x9), htf_x15, htf_x17, htf_x25, htf_x26,
            htf_x27.trans ((ht2_reg .x27).trans ht1_x27),
            htf_root.trans ((readBuffer_eq_of_mem_eq_raw ht2_mem).trans ht1_root),
            by rwa [hrec_next] at htf_sb0, htf_sb8, by rwa [hsb_next] at htf_sb16, htf_bytes,
            ?_, ?_, ?_, by unfold LOOP_CYC_BOUND at *; omega, slack1 + slack2, ?_⟩
          · intro g hg1 hg2
            obtain ⟨hmg_f, hng_nh, hng_mk, hng_can⟩ := htf_gn g hg1 hg2
            have hm_t2 : t2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = t1.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) := by
              simp [MachineState.getMem, ht2_mem]
            have hn_t2 : readBuf32 t2 (NODE_BUF + 32 * g) = readBuf32 t1 (NODE_BUF + 32 * g) :=
              readBuffer_eq_of_mem_eq_raw ht2_mem
            set hit1 : Prop := 256 + (positions idx).val / 65536 = g
            set hit2 : Prop := ∃ j, idx + 1 ≤ j ∧ j < idx + 1 + r ∧ 256 + (positions j).val / 65536 = g
            have hhit_iff : (∃ j, idx ≤ j ∧ j < idx + (r + 1) ∧ 256 + (positions j).val / 65536 = g) ↔ (hit1 ∨ hit2) := by
              constructor
              · rintro ⟨j, hj1, hj2, hje⟩
                by_cases hj : j = idx
                · exact Or.inl (by subst hj; exact hje)
                · exact Or.inr ⟨j, by omega, by omega, hje⟩
              · rintro (h | ⟨j, hj1, hj2, hje⟩)
                · exact ⟨idx, Nat.le_refl _, by omega, h⟩
                · exact ⟨j, by omega, by omega, hje⟩
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [hmg_f]
              by_cases h2 : hit2
              · have hall : ∃ j, idx ≤ j ∧ j < idx + (r + 1) ∧ 256 + (positions j).val / 65536 = g := hhit_iff.mpr (Or.inr h2)
                rw [if_pos h2, if_pos hall]
              · by_cases h1 : hit1
                · have hall : ∃ j, idx ≤ j ∧ j < idx + (r + 1) ∧ 256 + (positions j).val / 65536 = g := hhit_iff.mpr (Or.inl h1)
                  rw [if_neg h2, if_pos hall, hm_t2, ← h1, ht1_mg]
                · have hnh : ¬ ∃ j, idx ≤ j ∧ j < idx + (r + 1) ∧ 256 + (positions j).val / 65536 = g :=
                    fun h => (hhit_iff.mp h).elim h1 h2
                  rw [if_neg h2, if_neg hnh, hm_t2, (ht1_other g hg1 hg2 (fun h => h1 h.symm)).1]
            · intro hnh
              have h1 : ¬ hit1 := fun h => hnh (hhit_iff.mpr (Or.inl h))
              have h2 : ¬ hit2 := fun h => hnh (hhit_iff.mpr (Or.inr h))
              exact (hng_nh h2).trans (hn_t2.trans (ht1_other g hg1 hg2 (fun h => h1 h.symm)).2)
            · intro hm_ne
              have hm_t1 : t1.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) ≠ 0 := by
                by_cases h1 : hit1
                · rw [← h1, ht1_mg]; decide
                · rw [(ht1_other g hg1 hg2 (fun h => h1 h.symm)).1]; exact hm_ne
              have hm_t2_ne : t2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) ≠ 0 := by rwa [hm_t2]
              have hkeep_t1 : readBuf32 t1 (NODE_BUF + 32 * g) = readBuf32 s (NODE_BUF + 32 * g) := by
                by_cases h1 : hit1
                · rw [← h1]; exact ht1_ng_keep (by rwa [h1])
                · exact (ht1_other g hg1 hg2 (fun h => h1 h.symm)).2
              exact (hng_mk hm_t2_ne).trans (hn_t2.trans hkeep_t1)
            · intro hhit hm_z
              by_cases h1 : hit1
              · have hm_t2_ne : t2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) ≠ 0 := by
                  rw [hm_t2, ← h1, ht1_mg]; decide
                rw [hng_mk hm_t2_ne, hn_t2, ← h1]
                exact ht1_ng_can
              · have h2 : hit2 := (hhit_iff.mp hhit).resolve_left h1
                have hm_t2_z : t2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * g)) = 0 := by
                  rw [hm_t2, (ht1_other g hg1 hg2 (fun h => h1 h.symm)).1]; exact hm_z
                exact hng_can h2 hm_t2_z
          · intro n hn1 hn2
            exact (htf_lo_nd n hn1 hn2).trans ((readBuffer_eq_of_mem_eq_raw ht2_mem).trans (ht1_lo_nd n hn1 hn2))
          · intro j hj1 hj2
            by_cases hj : j = idx
            · subst hj
              set gi := 256 + (positions j).val / 65536
              have hgi1 : 256 ≤ gi := by have := (positions j).isLt; unfold LENGTH LOG_LENGTH at this; omega
              have hgi2 : gi < 512 := by have := (positions j).isLt; unfold LENGTH LOG_LENGTH at this; omega
              have hnode_eq : readBuf32 tf (NODE_BUF + 32 * gi) = readBuf32 t1 (NODE_BUF + 32 * gi) := by
                have hm_t2_ne : t2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * gi)) ≠ 0 := by
                  have hmt : t2.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * gi)) = t1.getMem (BitVec.ofNat 64 (MARK_BUF + 8 * gi)) := by
                    simp [MachineState.getMem, ht2_mem]
                  rw [hmt, ht1_mg]; decide
                exact ((htf_gn gi hgi1 hgi2).2.2.1 hm_t2_ne).trans (readBuffer_eq_of_mem_eq_raw ht2_mem)
              rw [hnode_eq]
              exact hpart1.mono (fun x hx => List.mem_append_left rows2 hx)
            · exact (htf_parts j (by omega) (by omega)).mono (fun x hx => List.mem_append_right rows1 hx)
          · have hfx_eq : fuel + slack1 + slack2 = fuel + (slack1 + slack2) := by omega
            dsimp only at htf_exec ⊢
            rw [hfx_eq] at htf_exec
            rw [hjoin, htf_exec]
            rcases hres : checkEvaluation oracle (recordRows (execute cimg (fuel + (slack1 + slack2)) tf false)) with
              ⟨⟨ex, rs⟩, k⟩
            cases ex
            simp only [Execution.charge, List.append_assoc, Nat.add_assoc]
            refine Prod.ext (Prod.ext ?_ rfl) (by ring)
            simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, trivial, by ring⟩

end CommitGolfCandidate.W64C7.CheckLoop3
