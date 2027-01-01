import CommitGolfCandidate.W64C7HonestRecordHard
import CommitGolfCandidate.W64C7HonestRecordDispatch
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

open CommitGolfCandidate.W64C7.CheckRec2 (pair_copy_low_run pair_copy_high_run)
/-! The exact parent of an honestly supplied pair.
The checker uses x29 = parent depth - 7 throughout the per-record climb. -/
def siblingWidth (n : Nat) : Nat :=
  if hn : n ≤ 7 then sibBits ⟨n - 1, by omega⟩
  else if n = 8 then 238 else if n ≤ 12 then 240 else 256

def parentValue (oracle : Oracle) (n node : Nat) (child sibling : State) : State :=
  if hn : n ≤ 7 then
    let h : H := ⟨n - 1, by omega⟩
    let r := Rows.hardKey h node (Rows.c238 child) (Rows.c238 sibling)
    hardStore h (oracle.compression (keyAt oracle.compression h r (k h - 1)))
  else
    let ans := oracle.compression (pathPair node child sibling)
    if n = 14 then ans else if 10 ≤ n then wideStore ans else narrowStore ans

theorem wide_of_lt (x : State) (hx : x.toNat < 2 ^ 240) : wideStore x = x := by
  apply BitVec.eq_of_toNat_eq
  rw [wideStore, swapW23, BitVec.toNat_append, drop240, swapW23, BitVec.extractLsb'_toNat,
    show (0 : BitVec 16).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or,
    Nat.shiftRight_zero, Nat.mod_eq_of_lt hx]

theorem narrow_of_lt (x : State) (hx : x.toNat < 2 ^ 238) :
    BitVec.ofNat 256 (low 238 x) = x := by
  rw [low, swapW23, Nat.mod_eq_of_lt hx, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem wide_of_width (n : Nat) (hn : n ≤ 12) (x : State) (hx : x.toNat < 2 ^ siblingWidth n) :
    wideStore x = x := by
  apply wide_of_lt
  apply lt_of_lt_of_le hx
  apply Nat.pow_le_pow_right (by decide)
  unfold siblingWidth
  split
  · exact le_trans (sibBits_bounds _).2 (by decide)
  · split <;> simp [hn]
/-- Complete `level_step_run` (`ch[63..239]`, `x29 ∈ 1..14`, composing `hard_dispatch_d15_framed`,
`hard_dispatch_run`, and `narrow_tail_run`, exact `COMPRESSION_CYCLES = 8`). -/
theorem level_step_value (oracle : Oracle) (s : MachineState) (x29 node : Nat)
    (hlo : 1 ≤ x29) (hhi : x29 ≤ 14)
    (hcan : x29 ≤ 8 → Canonical (readBuf32 s OUT_BUF))
    (h9_hi16 : x29 = 9 → (readBuf32 s OUT_BUF).extractLsb' 240 16 = 0)
    (hpc : s.pc = wordPC 63)
    (hx5 : s.getReg .x5 = 0)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 node)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 64)
    (hx13 : s.getReg .x13 = 0)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112 + 32 * (14 - x29)))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 OUT_BUF)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 x29)
    (hnode : node < 2 ^ 23) :
    ∃ (t : MachineState) (rows_l : List PublicRow) (steps cyc : Nat),
      t.pc = (if x29 = 1 then wordPC 240 else wordPC 63) ∧
      t.getReg .x6 = BitVec.ofNat 64 (node / 2) ∧
      t.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112 + 32 * (14 - x29 + 1)) ∧
      t.getReg .x29 = BitVec.ofNat 64 (x29 - 1) ∧
      C7Step rows_l node (14 - x29) (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) ∧
      (let sibling := readBuf32 s (REC_BUF + 112 + 32 * (14 - x29))
       sibling.toNat < 2 ^ siblingWidth x29 →
       readBuf32 t OUT_BUF = parentValue oracle x29 node (readBuf32 s OUT_BUF) sibling) ∧
      (x29 = 10 → (readBuf32 t OUT_BUF).extractLsb' 240 16 = 0) ∧
      (x29 ≤ 9 → Canonical (readBuf32 t OUT_BUF)) ∧
      steps ≤ 520 ∧ cyc ≤ 600 ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x21 → r ≠ .x28 → r ≠ .x29 →
            r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ b < 2 ^ 64, (b < OUT_BUF ∨ PAIR_BUF + 64 ≤ b) →
        t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
      (∀ f : Nat,
        let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
        checkEvaluation oracle (recordRows (execute cimg (steps + f) s false)) =
          ((rest.1.1.charge cyc (levelCalls x29), rows_l ++ rest.1.2),
           levelCalls x29 + rest.2)) := by
  have hmc : MEM_CAP = 2 ^ 36 := rfl
  let sibSrc := REC_BUF + 112 + 32 * (14 - x29)
  let h1 := execInstrBr s (.ADDI .x30 .x0 (BitVec.ofNat 12 13))
  let h2 := execInstrBr h1 (.BGEU .x29 .x30 (BitVec.ofNat 13 336))
  have ph1 : h1.pc = wordPC 64 := pc_addi s _ _ _ 63 hpc
  have hh1_29 : h1.getReg .x29 = BitVec.ofNat 64 x29 := (reg_addi_ne s .x30 .x0 _ .x29 (by decide)).trans hx29
  have hh1_30 : h1.getReg .x30 = BitVec.ofNat 64 13 := by
    rw [reg_addi_eq s .x30 .x0 _ (by decide), getReg_x0, se12_ofNat_lt 13 (by omega)]; rfl
  have hh1_reg : ∀ r, r ≠ .x30 → h1.getReg r = s.getReg r := fun r hr => reg_addi_ne s .x30 .x0 _ r hr
  have hh1_mem : h1.mem = s.mem := mem_addi s _ _ _
  have hf63 := fetch_levelHeadInstrs 3 (by decide) s (by rw [hpc])
  have hf64 := fetch_levelHeadInstrs 4 (by decide) h1 (by rw [ph1])
  have hhead_run : ∀ f : Nat, execute cimg (2 + f) s false =
      (do let z ← execute cimg f h2 false; pure (z.charge 2 0)) := fun f => by
    rw [show 2 + f = 1 + (1 + f) by omega,
        exec_step_one s h1 _ _ hf63 (ord_addi s _ _ _),
        exec_step_one h1 h2 _ _ hf64 (ord_bgeu h1 _ _ _)]
    simp only [bind_assoc, pure_bind, charge_eq, instructionCycles]; rfl
  by_cases h13 : 13 ≤ x29
  · -- High arm: `x29 = 14` (`.full`) or `x29 = 13` (`.wide`).
    have hge : BitVec.ult (h1.getReg .x29) (h1.getReg .x30) ≠ true := by
      rw [hh1_29, hh1_30, ne_eq, bv_ult_iff_nat x29 13 (by omega) (by decide)]; omega
    have hh2_eq : h2 = h1.setPC (h1.pc + signExtend13 (BitVec.ofNat 13 336)) := bgeu_taken_eq h1 .x29 .x30 _ hge
    have ph2 : h2.pc = wordPC 148 := by rw [hh2_eq, pc_setPC, ph1, se13_ofNat_lt 336 (by omega)]; rfl
    have hh2_reg : ∀ r, r ≠ .x30 → h2.getReg r = s.getReg r := fun r hr => by rw [hh2_eq, getReg_pc4]; exact hh1_reg r hr
    have hh2_mem : h2.mem = s.mem := by rw [hh2_eq, mem_setPC, hh1_mem]
    obtain ⟨cp, st_cp, cp_pc, cp_30, cp_key, hst_cp, cp_reg, cp_fr, cp_run⟩ :=
      pair_copy_high_run h2 node sibSrc ph2
        ((hh2_reg .x6 (by decide)).trans hx6) ((hh2_reg .x21 (by decide)).trans hx21)
        ((hh2_reg .x23 (by decide)).trans hx23) ((hh2_reg .x24 (by decide)).trans hx24)
        (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF; omega)
        (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF CheckRec2.PAIR_BUF CheckHard.PAIR_BUF; omega)
        (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF MEM_CAP; omega) (by omega)
    have hkey_s : readBuf64 cp PAIR_BUF = pathPair node (readBuf32 s OUT_BUF) (readBuf32 s sibSrc) := by
      rw [cp_key]; unfold readBuf32
      rw [readBuffer_congr h2 s OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hh2_mem]),
          readBuffer_congr h2 s sibSrc 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hh2_mem])]
    obtain ⟨ec, st_ec, cy_ec, ec_pc, ec_out, hst_ec, hcy_ec, ec_reg, ec_fr, ec_run⟩ :=
      high_compress_run oracle cp x29 (by omega) hhi cp_pc
        ((cp_reg .x5 (by decide) (by decide) (by decide)).trans ((hh2_reg .x5 (by decide)).trans hx5))
        ((cp_reg .x11 (by decide) (by decide) (by decide)).trans ((hh2_reg .x11 (by decide)).trans hx11))
        ((cp_reg .x13 (by decide) (by decide) (by decide)).trans ((hh2_reg .x13 (by decide)).trans hx13))
        ((cp_reg .x23 (by decide) (by decide) (by decide)).trans ((hh2_reg .x23 (by decide)).trans hx23))
        ((cp_reg .x24 (by decide) (by decide) (by decide)).trans ((hh2_reg .x24 (by decide)).trans hx24))
        ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29))
    obtain ⟨t, t_pc, t_6, t_21, t_29, t_reg, t_mem, t_run⟩ :=
      level_tail_step ec x29 node sibSrc hlo hhi (by omega)
        (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF; omega) ec_pc
        ((ec_reg .x6 (by decide) (by decide) (by decide)).trans ((cp_reg .x6 (by decide) (by decide) (by decide)).trans ((hh2_reg .x6 (by decide)).trans hx6)))
        ((ec_reg .x21 (by decide) (by decide) (by decide)).trans ((cp_reg .x21 (by decide) (by decide) (by decide)).trans ((hh2_reg .x21 (by decide)).trans hx21)))
        ((ec_reg .x29 (by decide) (by decide) (by decide)).trans ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29)))
        ((ec_reg .x30 (by decide) (by decide) (by decide)).trans cp_30)
    let ans := oracle.compression (readBuf64 cp PAIR_BUF)
    have htout : readBuf32 t OUT_BUF = (if x29 = 14 then ans else wideStore ans) :=
      (readBuffer_congr t ec OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, t_mem])).trans ec_out
    have hstep : C7Step [PublicRow.compression (readBuf64 cp PAIR_BUF) ans] node (14 - x29)
        (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) := by
      unfold C7Step
      have hcases : x29 = 14 ∨ x29 = 13 := by omega
      rcases hcases with rfl | rfl
      · change StepAt _ .full node _ _
        refine ⟨readBuf32 s sibSrc, ans, by rw [hkey_s]; exact List.Mem.head _, ?_⟩
        exact htout.trans (if_pos rfl)
      · change StepAt _ .wide node _ _
        refine ⟨readBuf32 s sibSrc, ans, by rw [hkey_s]; exact List.Mem.head _, ?_⟩
        exact htout.trans (if_neg (by decide))
    have hlc : levelCalls x29 = 1 := by unfold levelCalls; rw [dif_neg (by omega)]
    refine ⟨t, [PublicRow.compression (readBuf64 cp PAIR_BUF) ans], 2 + st_cp + st_ec + 4, 2 + st_cp + cy_ec + 4,
      t_pc, t_6, by rw [t_21]; congr 1, t_29, hstep, by
        intro sibling _
        rw [htout, parentValue, dite_eq_right (by omega)]
        dsimp only [ans]
        rw [hkey_s, ite_eq_left (by omega : 10 ≤ x29)]
        rfl,
      fun h => by omega, fun h => by omega, by omega, by omega,
      fun r h6 h7 h10 h12 h21 h28 h29 h30 h31 =>
        (t_reg r h6 h21 h29).trans ((ec_reg r h7 h10 h12).trans ((cp_reg r h7 h30 h31).trans (hh2_reg r h30))),
      fun b hb hbd =>
        (by simp [MachineState.getByte, MachineState.getMem, t_mem] : t.getByte _ = ec.getByte _).trans
          ((ec_fr b hb (by dsimp only [OUT_BUF, CheckHard.OUT_BUF, PAIR_BUF, CheckHard.PAIR_BUF] at hbd ⊢; omega)).trans
            ((cp_fr b hb (by dsimp only [OUT_BUF, CheckHard.OUT_BUF, PAIR_BUF, CheckRec2.PAIR_BUF, CheckHard.PAIR_BUF] at hbd ⊢; omega)).trans
              (by simp [MachineState.getByte, MachineState.getMem, hh2_mem]))),
      fun f => ?_⟩
    rw [hlc, show 2 + st_cp + st_ec + 4 + f = 2 + (st_cp + (st_ec + (4 + f))) by omega,
        eval_record_exec_bind oracle s h2 2 0 2 hhead_run,
        eval_record_exec_bind oracle h2 cp st_cp 0 st_cp cp_run,
        ec_run (4 + f),
        eval_record_exec_bind oracle ec t 4 0 4 t_run]
    cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
    | mk pq m =>
      rcases pq with ⟨ex, rs⟩; cases ex
      simp only [Execution.charge, List.singleton_append]
      exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩) rfl) (by omega)
  · -- Low arm: `1 ≤ x29 ≤ 12`.
    have hlt13 : BitVec.ult (h1.getReg .x29) (h1.getReg .x30) = true := by
      rw [hh1_29, hh1_30, bv_ult_iff_nat x29 13 (by omega) (by decide)]; omega
    have hh2_eq : h2 = h1.setPC (h1.pc + 4) := bgeu_not_eq h1 .x29 .x30 _ hlt13
    have ph2 : h2.pc = wordPC 65 := by rw [hh2_eq, pc_setPC, ph1, wordPC_add4]
    have hh2_reg : ∀ r, r ≠ .x30 → h2.getReg r = s.getReg r := fun r hr => by rw [hh2_eq, getReg_pc4]; exact hh1_reg r hr
    have hh2_mem : h2.mem = s.mem := by rw [hh2_eq, mem_setPC, hh1_mem]
    obtain ⟨cp, cp_pc, cp_30, cp_ch, cp_sb, cp_key, cp_reg, cp_fr, cp_run⟩ :=
      pair_copy_low_run h2 node sibSrc ph2
        ((hh2_reg .x6 (by decide)).trans hx6) ((hh2_reg .x21 (by decide)).trans hx21)
        ((hh2_reg .x23 (by decide)).trans hx23) ((hh2_reg .x24 (by decide)).trans hx24)
        (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF; omega)
        (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF CheckRec2.PAIR_BUF CheckHard.PAIR_BUF; omega)
        (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF MEM_CAP; omega) (by omega)
    have hch_s : readBuf32 cp (PAIR_BUF + (if node % 2 = 1 then 32 else 0)) = readBuf32 s OUT_BUF :=
      cp_ch.trans (readBuffer_congr h2 s OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hh2_mem]))
    have hsb_s : readBuf32 cp (PAIR_BUF + (if node % 2 = 1 then 0 else 32)) = wideStore (readBuf32 s sibSrc) :=
      cp_sb.trans (congrArg wideStore (readBuffer_congr h2 s sibSrc 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hh2_mem])))
    have hkey_s : readBuf64 cp PAIR_BUF = pathPair node (readBuf32 s OUT_BUF) (wideStore (readBuf32 s sibSrc)) := by
      rw [cp_key]; unfold readBuf32
      rw [readBuffer_congr h2 s OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hh2_mem]),
          readBuffer_congr h2 s sibSrc 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hh2_mem])]
    by_cases h10 : 10 ≤ x29
    · -- `x29 ∈ {10, 11, 12}`: `.wide` via `high_compress_run`.
      obtain ⟨ec, st_ec, cy_ec, ec_pc, ec_out, hst_ec, hcy_ec, ec_reg, ec_fr, ec_run⟩ :=
        high_compress_run oracle cp x29 h10 hhi cp_pc
          ((cp_reg .x5 (by decide) (by decide) (by decide)).trans ((hh2_reg .x5 (by decide)).trans hx5))
          ((cp_reg .x11 (by decide) (by decide) (by decide)).trans ((hh2_reg .x11 (by decide)).trans hx11))
          ((cp_reg .x13 (by decide) (by decide) (by decide)).trans ((hh2_reg .x13 (by decide)).trans hx13))
          ((cp_reg .x23 (by decide) (by decide) (by decide)).trans ((hh2_reg .x23 (by decide)).trans hx23))
          ((cp_reg .x24 (by decide) (by decide) (by decide)).trans ((hh2_reg .x24 (by decide)).trans hx24))
          ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29))
      obtain ⟨t, t_pc, t_6, t_21, t_29, t_reg, t_mem, t_run⟩ :=
        level_tail_step ec x29 node sibSrc hlo hhi (by omega)
          (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF; omega) ec_pc
          ((ec_reg .x6 (by decide) (by decide) (by decide)).trans ((cp_reg .x6 (by decide) (by decide) (by decide)).trans ((hh2_reg .x6 (by decide)).trans hx6)))
          ((ec_reg .x21 (by decide) (by decide) (by decide)).trans ((cp_reg .x21 (by decide) (by decide) (by decide)).trans ((hh2_reg .x21 (by decide)).trans hx21)))
          ((ec_reg .x29 (by decide) (by decide) (by decide)).trans ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29)))
          ((ec_reg .x30 (by decide) (by decide) (by decide)).trans cp_30)
      let ans := oracle.compression (readBuf64 cp PAIR_BUF)
      have htout : readBuf32 t OUT_BUF = wideStore ans := by
        have h := (readBuffer_congr t ec OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, t_mem])).trans ec_out
        simpa [readBuf32, ans, show x29 ≠ 14 by omega] using h
      have hstep : C7Step [PublicRow.compression (readBuf64 cp PAIR_BUF) ans] node (14 - x29)
          (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) := by
        unfold C7Step
        have hcases : x29 = 10 ∨ x29 = 11 ∨ x29 = 12 := by omega
        rcases hcases with rfl | rfl | rfl
        · change StepAt _ .wide node _ _; exact ⟨wideStore (readBuf32 s sibSrc), ans, by rw [hkey_s]; exact List.Mem.head _, htout⟩
        · change StepAt _ .wide node _ _; exact ⟨wideStore (readBuf32 s sibSrc), ans, by rw [hkey_s]; exact List.Mem.head _, htout⟩
        · change StepAt _ .wide node _ _; exact ⟨wideStore (readBuf32 s sibSrc), ans, by rw [hkey_s]; exact List.Mem.head _, htout⟩
      have hlc : levelCalls x29 = 1 := by unfold levelCalls; rw [dif_neg (by omega)]
      refine ⟨t, [PublicRow.compression (readBuf64 cp PAIR_BUF) ans], 2 + 43 + st_ec + 4, 2 + 43 + cy_ec + 4,
        t_pc, t_6, by rw [t_21]; congr 1, t_29, hstep, by
          intro sibling hs
          have hw := wide_of_width x29 (by omega) (readBuf32 s sibSrc) hs
          rw [htout, parentValue, dite_eq_right (by omega)]
          dsimp only [ans]
          rw [hkey_s, hw]
          interval_cases x29 <;> rfl,
        fun _ => by rw [htout]; exact wideStore_hi16_zero ans, fun h => by omega, by omega, by omega,
        fun r h6 h7 h10r h12 h21 h28 h29 h30 h31 =>
          (t_reg r h6 h21 h29).trans ((ec_reg r h7 h10r h12).trans ((cp_reg r h7 h30 h31).trans (hh2_reg r h30))),
        fun b hb hbd =>
          (by simp [MachineState.getByte, MachineState.getMem, t_mem] : t.getByte _ = ec.getByte _).trans
            ((ec_fr b hb (by dsimp only [OUT_BUF, CheckHard.OUT_BUF, PAIR_BUF, CheckHard.PAIR_BUF] at hbd ⊢; omega)).trans
              ((cp_fr b hb (by dsimp only [OUT_BUF, CheckHard.OUT_BUF, PAIR_BUF, CheckRec2.PAIR_BUF, CheckHard.PAIR_BUF] at hbd ⊢; omega)).trans
                (by simp [MachineState.getByte, MachineState.getMem, hh2_mem]))),
        fun f => ?_⟩
      rw [hlc, show 2 + 43 + st_ec + 4 + f = 2 + (43 + (st_ec + (4 + f))) by omega,
          eval_record_exec_bind oracle s h2 2 0 2 hhead_run,
          eval_record_exec_bind oracle h2 cp 43 0 43 cp_run,
          ec_run (4 + f),
          eval_record_exec_bind oracle ec t 4 0 4 t_run]
      cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
      | mk pq m =>
        rcases pq with ⟨ex, rs⟩; cases ex
        simp only [Execution.charge, List.singleton_append]
        exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩) rfl) (by omega)
    · by_cases h9 : x29 = 9
      · -- `x29 = 9`: `.narrow` via `low_to_narrow9_run` + `narrow_tail_run`.
        subst h9
        obtain ⟨dn, dn_pc, dn_10, dn_reg, dn_mem, dn_run⟩ :=
          low_to_narrow9_run cp cp_pc
            ((cp_reg .x24 (by decide) (by decide) (by decide)).trans ((hh2_reg .x24 (by decide)).trans hx24))
            ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29))
        obtain ⟨nr, nr_pc, nr_out, nr_reg, nr_fr, nr_run⟩ :=
          narrow_tail_run oracle dn 0 dn_pc
            ((dn_reg .x5 (by decide) (by decide)).trans ((cp_reg .x5 (by decide) (by decide) (by decide)).trans ((hh2_reg .x5 (by decide)).trans hx5)))
            dn_10
            ((dn_reg .x11 (by decide) (by decide)).trans ((cp_reg .x11 (by decide) (by decide) (by decide)).trans ((hh2_reg .x11 (by decide)).trans hx11)))
            ((dn_reg .x13 (by decide) (by decide)).trans ((cp_reg .x13 (by decide) (by decide) (by decide)).trans ((hh2_reg .x13 (by decide)).trans hx13)))
            ((dn_reg .x23 (by decide) (by decide)).trans ((cp_reg .x23 (by decide) (by decide) (by decide)).trans ((hh2_reg .x23 (by decide)).trans hx23)))
        obtain ⟨t, t_pc, t_6, t_21, t_29, t_reg, t_mem, t_run⟩ :=
          level_tail_step nr 9 node sibSrc (by decide) (by decide) (by omega)
            (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF; omega) nr_pc
            ((nr_reg .x6 (by decide) (by decide) (by decide)).trans ((dn_reg .x6 (by decide) (by decide)).trans ((cp_reg .x6 (by decide) (by decide) (by decide)).trans ((hh2_reg .x6 (by decide)).trans hx6))))
            ((nr_reg .x21 (by decide) (by decide) (by decide)).trans ((dn_reg .x21 (by decide) (by decide)).trans ((cp_reg .x21 (by decide) (by decide) (by decide)).trans ((hh2_reg .x21 (by decide)).trans hx21))))
            ((nr_reg .x29 (by decide) (by decide) (by decide)).trans ((dn_reg .x29 (by decide) (by decide)).trans ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29))))
            ((nr_reg .x30 (by decide) (by decide) (by decide)).trans ((dn_reg .x30 (by decide) (by decide)).trans cp_30))
        let key := readBuf64 dn PAIR_BUF
        let ans := oracle.compression key
        have hkey_dn : key = pathPair node (readBuf32 s OUT_BUF) (wideStore (readBuf32 s sibSrc)) :=
          (readBuffer_congr dn cp PAIR_BUF 64 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, dn_mem])).trans hkey_s
        have htout : readBuf32 t OUT_BUF = narrowStore ans :=
          (readBuffer_congr t nr OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, t_mem])).trans nr_out
        have hu : U (pathPair node (readBuf32 s OUT_BUF) (wideStore (readBuf32 s sibSrc))) :=
          u_of_zero_hi16 node _ _ (fun _ => h9_hi16 rfl) (fun _ => wideStore_hi16_zero _)
        have hstep : C7Step [PublicRow.compression key ans] node (14 - 9)
            (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) := by
          unfold C7Step; change StepAt _ .narrow node _ _
          exact ⟨wideStore (readBuf32 s sibSrc), ans, by rw [← hkey_dn]; exact List.Mem.head _, hu, htout⟩
        have hlc : levelCalls 9 = 1 := by unfold levelCalls; rw [dif_neg (by decide)]
        refine ⟨t, [PublicRow.compression key ans], 62, 69, t_pc, t_6,
          by rw [t_21], t_29, hstep, by
            intro sibling hs
            have hw := wide_of_width 9 (by decide) (readBuf32 s sibSrc) hs
            dsimp only [ans] at htout
            rw [htout, hkey_dn, hw]
            rfl,
          fun h => by omega, fun _ => by rw [htout]; exact narrowStore_canonical ans,
          by decide, by decide,
          fun r h6 h7 h10r h12 h21 h28 h29 h30 h31 =>
            (t_reg r h6 h21 h29).trans ((nr_reg r h12 h28 h31).trans ((dn_reg r h7 h10r).trans ((cp_reg r h7 h30 h31).trans (hh2_reg r h30)))),
          fun b hb hbd =>
            (by simp [MachineState.getByte, MachineState.getMem, t_mem] : t.getByte _ = nr.getByte _).trans
              ((nr_fr _ (out_pair_dword_disj b OUT_BUF hb hbd (Or.inl rfl))
                  (out_pair_dword_disj b (OUT_BUF + 8) hb hbd (Or.inr (Or.inl rfl)))
                  (out_pair_dword_disj b (OUT_BUF + 16) hb hbd (Or.inr (Or.inr (Or.inl rfl))))
                  (out_pair_dword_disj b (OUT_BUF + 24) hb hbd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans
                ((by simp [MachineState.getByte, MachineState.getMem, dn_mem] : dn.getByte _ = cp.getByte _).trans
                  ((cp_fr b hb (by dsimp only [OUT_BUF, CheckHard.OUT_BUF, PAIR_BUF, CheckRec2.PAIR_BUF, CheckHard.PAIR_BUF] at hbd ⊢; omega)).trans
                    (by simp [MachineState.getByte, MachineState.getMem, hh2_mem])))),
          fun f => ?_⟩
        rw [hlc, show 62 + f = 2 + (43 + (6 + (7 + (4 + f)))) by omega,
            eval_record_exec_bind oracle s h2 2 0 2 hhead_run,
            eval_record_exec_bind oracle h2 cp 43 0 43 cp_run,
            eval_record_exec_bind oracle cp dn 6 0 6 dn_run,
            nr_run (4 + f),
            eval_record_exec_bind oracle nr t 4 0 4 t_run]
        cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
        | mk pq m =>
          rcases pq with ⟨ex, rs⟩; cases ex
          simp only [Execution.charge, List.singleton_append]
          exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩) rfl) (by omega)
      · -- `1 ≤ x29 ≤ 8`: enter `hard_dispatch` at `wordPC 1585`.
        obtain ⟨hd, st_hd, hd_pc, hd_10, hd_28, hst_hd, hd_reg, hd_mem, hd_run⟩ :=
          low_to_hard_run cp x29 node hlo (by omega) (by omega) cp_pc
            ((cp_reg .x6 (by decide) (by decide) (by decide)).trans ((hh2_reg .x6 (by decide)).trans hx6))
            ((cp_reg .x24 (by decide) (by decide) (by decide)).trans ((hh2_reg .x24 (by decide)).trans hx24))
            ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29))
        have hch_hd : readBuf32 hd (PAIR_BUF + (if node % 2 = 1 then 32 else 0)) = readBuf32 s OUT_BUF :=
          (readBuffer_congr hd cp _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hd_mem])).trans hch_s
        have hsb_hd : readBuf32 hd (PAIR_BUF + (if node % 2 = 1 then 0 else 32)) = wideStore (readBuf32 s sibSrc) :=
          (readBuffer_congr hd cp _ 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, hd_mem])).trans hsb_s
        by_cases h8 : x29 = 8
        · -- `x29 = 8` (`d = 15`): `.narrow` via `hard_dispatch_d15_framed` + `narrow_tail_run`.
          subst h8
          obtain ⟨d15, d15_pc, d15_sb, d15_ch, d15_out, d15_reg, d15_mem, d15_run⟩ :=
            hard_dispatch_d15_framed oracle hd node hd_pc
              ((hd_reg .x29 (by decide) (by decide) (by decide)).trans ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29)))
              hd_28
          obtain ⟨nr, nr_pc, nr_out, nr_reg, nr_fr, nr_run⟩ :=
            narrow_tail_run oracle d15 0 d15_pc
              ((d15_reg .x5 (by decide) (by decide)).trans ((hd_reg .x5 (by decide) (by decide) (by decide)).trans ((cp_reg .x5 (by decide) (by decide) (by decide)).trans ((hh2_reg .x5 (by decide)).trans hx5))))
              ((d15_reg .x10 (by decide) (by decide)).trans hd_10)
              ((d15_reg .x11 (by decide) (by decide)).trans ((hd_reg .x11 (by decide) (by decide) (by decide)).trans ((cp_reg .x11 (by decide) (by decide) (by decide)).trans ((hh2_reg .x11 (by decide)).trans hx11))))
              ((d15_reg .x13 (by decide) (by decide)).trans ((hd_reg .x13 (by decide) (by decide) (by decide)).trans ((cp_reg .x13 (by decide) (by decide) (by decide)).trans ((hh2_reg .x13 (by decide)).trans hx13))))
              ((d15_reg .x23 (by decide) (by decide)).trans ((hd_reg .x23 (by decide) (by decide) (by decide)).trans ((cp_reg .x23 (by decide) (by decide) (by decide)).trans ((hh2_reg .x23 (by decide)).trans hx23))))
          obtain ⟨t, t_pc, t_6, t_21, t_29, t_reg, t_mem, t_run⟩ :=
            level_tail_step nr 8 node sibSrc (by decide) (by decide) (by omega)
              (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF; omega) nr_pc
              ((nr_reg .x6 (by decide) (by decide) (by decide)).trans ((d15_reg .x6 (by decide) (by decide)).trans ((hd_reg .x6 (by decide) (by decide) (by decide)).trans ((cp_reg .x6 (by decide) (by decide) (by decide)).trans ((hh2_reg .x6 (by decide)).trans hx6)))))
              ((nr_reg .x21 (by decide) (by decide) (by decide)).trans ((d15_reg .x21 (by decide) (by decide)).trans ((hd_reg .x21 (by decide) (by decide) (by decide)).trans ((cp_reg .x21 (by decide) (by decide) (by decide)).trans ((hh2_reg .x21 (by decide)).trans hx21)))))
              ((nr_reg .x29 (by decide) (by decide) (by decide)).trans ((d15_reg .x29 (by decide) (by decide)).trans ((hd_reg .x29 (by decide) (by decide) (by decide)).trans ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29)))))
              ((nr_reg .x30 (by decide) (by decide) (by decide)).trans ((d15_reg .x30 (by decide) (by decide)).trans ((hd_reg .x30 (by decide) (by decide) (by decide)).trans cp_30)))
          let sib238 := BitVec.ofNat 256 (low 238 (wideStore (readBuf32 s sibSrc)))
          let key := readBuf64 d15 PAIR_BUF
          let ans := oracle.compression key
          have hkey_d15 : key = pathPair node (readBuf32 s OUT_BUF) sib238 :=
            readBuf64_eq_pathPair d15 node _ _ (d15_ch.trans hch_hd) (by rw [d15_sb, hsb_hd])
          have htout : readBuf32 t OUT_BUF = narrowStore ans :=
            (readBuffer_congr t nr OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, t_mem])).trans nr_out
          have hu : U (pathPair node (readBuf32 s OUT_BUF) sib238) :=
            u_of_zero_hi16 node _ _ (fun _ => hi16_zero_of_canonical (hcan (le_refl 8))) (fun _ => low238_hi16_zero _)
          have hstep : C7Step [PublicRow.compression key ans] node (14 - 8)
              (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) := by
            unfold C7Step; change StepAt _ .narrow node _ _
            exact ⟨sib238, ans, by rw [← hkey_d15]; exact List.Mem.head _, hu, htout⟩
          have hlc : levelCalls 8 = 1 := by unfold levelCalls; rw [dif_neg (by decide)]
          refine ⟨t, [PublicRow.compression key ans], 2 + 43 + st_hd + 19 + 7 + 4, 2 + 43 + st_hd + 19 + 14 + 4,
            t_pc, t_6, by rw [t_21], t_29, hstep, by
              intro sibling hs
              have hw := wide_of_width 8 (by decide) (readBuf32 s sibSrc) hs
              dsimp only [ans] at htout
              rw [htout, hkey_d15]
              dsimp only [sib238]
              rw [hw, narrow_of_lt _ hs]
              rfl,
            fun h => by omega, fun _ => by rw [htout]; exact narrowStore_canonical ans,
            by omega, by omega,
            fun r h6 h7 h10r h12 h21 h28 h29 h30 h31 =>
              (t_reg r h6 h21 h29).trans ((nr_reg r h12 h28 h31).trans ((d15_reg r h7 h31).trans ((hd_reg r h7 h10r h28).trans ((cp_reg r h7 h30 h31).trans (hh2_reg r h30))))),
            fun b hb hbd => by
              have hd15_b : d15.getByte (BitVec.ofNat 64 b) = hd.getByte (BitVec.ofNat 64 b) := by
                unfold MachineState.getByte; apply congrArg (fun w => extractByte w _)
                apply d15_mem
                by_cases h1 : node % 2 = 1
                · rw [if_pos h1]; exact out_pair_dword_disj b (PAIR_BUF + 24) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
                · rw [if_neg h1]; exact out_pair_dword_disj b (PAIR_BUF + 56) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))
              exact (by simp [MachineState.getByte, MachineState.getMem, t_mem] : t.getByte _ = nr.getByte _).trans
                ((nr_fr _ (out_pair_dword_disj b OUT_BUF hb hbd (Or.inl rfl))
                    (out_pair_dword_disj b (OUT_BUF + 8) hb hbd (Or.inr (Or.inl rfl)))
                    (out_pair_dword_disj b (OUT_BUF + 16) hb hbd (Or.inr (Or.inr (Or.inl rfl))))
                    (out_pair_dword_disj b (OUT_BUF + 24) hb hbd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans
                  (hd15_b.trans ((by simp [MachineState.getByte, MachineState.getMem, hd_mem] : hd.getByte _ = cp.getByte _).trans
                    ((cp_fr b hb (by dsimp only [OUT_BUF, CheckHard.OUT_BUF, PAIR_BUF, CheckRec2.PAIR_BUF, CheckHard.PAIR_BUF] at hbd ⊢; omega)).trans
                      (by simp [MachineState.getByte, MachineState.getMem, hh2_mem]))))),
            fun f => ?_⟩
          rw [hlc, show 2 + 43 + st_hd + 19 + 7 + 4 + f = 2 + (43 + (st_hd + (19 + (7 + (4 + f))))) by omega,
              eval_record_exec_bind oracle s h2 2 0 2 hhead_run,
              eval_record_exec_bind oracle h2 cp 43 0 43 cp_run,
              eval_record_exec_bind oracle cp hd st_hd 0 st_hd hd_run,
              d15_run (7 + (4 + f)),
              nr_run (4 + f),
              eval_record_exec_bind oracle nr t 4 0 4 t_run]
          cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
          | mk pq m =>
            rcases pq with ⟨ex, rs⟩; cases ex
            simp only [Execution.charge, List.singleton_append]
            exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩) rfl) (by omega)
        · -- `1 ≤ x29 ≤ 7`: `.hard hh` via remote `CheckHard.hard_dispatch_run` (upgraded to `∀ f` via `eval_record_add`).
          let hh : H := ⟨x29 - 1, by omega⟩
          have hx29_hh : hd.getReg .x29 = BitVec.ofNat 64 (hh.val + 1) := by
            rw [(hd_reg .x29 (by decide) (by decide) (by decide)).trans ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29))]
            congr 1; dsimp only [hh]; omega
          have hcanon : Canonical (readBuf32 s OUT_BUF) := hcan (by omega)
          let st_arm := 2 * armOf hh + 11 * k hh + 12
          let cy_arm := 2 * armOf hh + 10 * k hh + 12 + k hh * COMPRESSION_CYCLES
          obtain ⟨ha, rows_h, final, ha_pc, ha_out, ha_step, ha_value, ha_reg, ha_fr, ha_run0⟩ :=
            HonestRecord.hard_dispatch_value oracle hh node (readBuf32 s OUT_BUF) hd 0 hd_pc
              ((hd_reg .x5 (by decide) (by decide) (by decide)).trans ((cp_reg .x5 (by decide) (by decide) (by decide)).trans ((hh2_reg .x5 (by decide)).trans hx5)))
              ((hd_reg .x11 (by decide) (by decide) (by decide)).trans ((cp_reg .x11 (by decide) (by decide) (by decide)).trans ((hh2_reg .x11 (by decide)).trans hx11)))
              ((hd_reg .x13 (by decide) (by decide) (by decide)).trans ((cp_reg .x13 (by decide) (by decide) (by decide)).trans ((hh2_reg .x13 (by decide)).trans hx13)))
              ((hd_reg .x23 (by decide) (by decide) (by decide)).trans ((cp_reg .x23 (by decide) (by decide) (by decide)).trans ((hh2_reg .x23 (by decide)).trans hx23)))
              ((hd_reg .x24 (by decide) (by decide) (by decide)).trans ((cp_reg .x24 (by decide) (by decide) (by decide)).trans ((hh2_reg .x24 (by decide)).trans hx24)))
              hd_28 hx29_hh hcanon hch_hd
          have ha_eval0 : checkEvaluation oracle (recordRows (execute cimg st_arm hd false)) =
              ((⟨.unfinished, ha, cy_arm, k hh⟩, rows_h), k hh) := by
            have h := ha_run0
            rw [show st_arm + 0 = st_arm by omega] at h
            rw [h]; unfold execute
            simp only [record_rows_pure, check_evaluation_pure, Execution.charge, List.append_nil, Nat.add_zero, Nat.zero_add]; rfl
          have ha_run_all : ∀ f : Nat,
              let rest := checkEvaluation oracle (recordRows (execute cimg f ha false))
              checkEvaluation oracle (recordRows (execute cimg (st_arm + f) hd false)) =
                ((rest.1.1.charge cy_arm (k hh), rows_h ++ rest.1.2), k hh + rest.2) :=
            fun f => eval_record_add oracle hd ha st_arm f cy_arm (k hh) rows_h ha_eval0
          obtain ⟨t, t_pc, t_6, t_21, t_29, t_reg, t_mem, t_run⟩ :=
            level_tail_step ha x29 node sibSrc hlo hhi (by omega)
              (by dsimp only [sibSrc]; unfold REC_BUF CheckUnpack.REC_BUF; omega) ha_pc
              ((ha_reg .x6 (by decide) (by decide) (by decide) (by decide)).trans ((hd_reg .x6 (by decide) (by decide) (by decide)).trans ((cp_reg .x6 (by decide) (by decide) (by decide)).trans ((hh2_reg .x6 (by decide)).trans hx6))))
              ((ha_reg .x21 (by decide) (by decide) (by decide) (by decide)).trans ((hd_reg .x21 (by decide) (by decide) (by decide)).trans ((cp_reg .x21 (by decide) (by decide) (by decide)).trans ((hh2_reg .x21 (by decide)).trans hx21))))
              ((ha_reg .x29 (by decide) (by decide) (by decide) (by decide)).trans ((hd_reg .x29 (by decide) (by decide) (by decide)).trans ((cp_reg .x29 (by decide) (by decide) (by decide)).trans ((hh2_reg .x29 (by decide)).trans hx29))))
              ((ha_reg .x30 (by decide) (by decide) (by decide) (by decide)).trans ((hd_reg .x30 (by decide) (by decide) (by decide)).trans cp_30))
          have htout : readBuf32 t OUT_BUF = hardStore hh final :=
            (readBuffer_congr t ha OUT_BUF 32 (fun _ _ => by simp [MachineState.getByte, MachineState.getMem, t_mem])).trans ha_out
          have hgrade : c7Grade (14 - x29 + 1) = .hard hh := by
            rw [show 14 - x29 + 1 = 14 - hh.val by dsimp only [hh]; omega]
            exact c7Grade_hard hh
          have hstep : C7Step rows_h node (14 - x29) (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) := by
            unfold C7Step; rw [hgrade, htout]; exact ha_step
          have hlc : levelCalls x29 = k hh := by unfold levelCalls; rw [dif_pos ⟨hlo, by omega⟩]
          have hbounds : st_arm ≤ 288 ∧ cy_arm ≤ 456 := by
            have aux : ∀ h : H,
                2 * armOf h + 11 * k h + 12 ≤ 288 ∧
                2 * armOf h + 10 * k h + 12 + k h * 8 ≤ 456 := by decide +kernel
            dsimp only [st_arm, cy_arm]; have hcc : COMPRESSION_CYCLES = 8 := rfl
            rw [hcc]; exact aux hh
          refine ⟨t, rows_h, 2 + 43 + st_hd + st_arm + 4, 2 + 43 + st_hd + cy_arm + 4,
            t_pc, t_6, by rw [t_21]; congr 1, t_29, hstep, by
              intro sibling hs
              have hw := wide_of_width x29 (by omega) (readBuf32 s sibSrc) hs
              dsimp only at ha_value
              rw [hsb_hd, hw] at ha_value
              have hwid : siblingWidth x29 = sibBits hh := by
                rw [siblingWidth, dite_eq_left (by omega)]
              rw [hwid] at hs
              rw [htout, ha_value hs, parentValue, dite_eq_left (by omega)],
            fun h => by omega, fun _ => by rw [htout]; exact hardStore_canonical hh final,
            by omega, by omega,
            fun r h6 h7 h10r h12 h21 h28 h29 h30 h31 =>
              (t_reg r h6 h21 h29).trans ((ha_reg r h7 h10r h12 h31).trans ((hd_reg r h7 h10r h28).trans ((cp_reg r h7 h30 h31).trans (hh2_reg r h30)))),
            fun b hb hbd =>
              have htb : t.getByte (BitVec.ofNat 64 b) = ha.getByte (BitVec.ofNat 64 b) := by
                simp [MachineState.getByte, MachineState.getMem, t_mem]
              have hhb : ha.getByte (BitVec.ofNat 64 b) = hd.getByte (BitVec.ofNat 64 b) :=
                ha_fr _
                  (out_pair_dword_disj b OUT_BUF hb hbd (Or.inl rfl))
                  (out_pair_dword_disj b (OUT_BUF + 8) hb hbd (Or.inr (Or.inl rfl)))
                  (out_pair_dword_disj b (OUT_BUF + 16) hb hbd (Or.inr (Or.inr (Or.inl rfl))))
                  (out_pair_dword_disj b (OUT_BUF + 24) hb hbd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                  (out_pair_dword_disj b PAIR_BUF hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
                  (out_pair_dword_disj b (PAIR_BUF + 8) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
                  (out_pair_dword_disj b (PAIR_BUF + 16) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
                  (out_pair_dword_disj b (PAIR_BUF + 24) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
                  (out_pair_dword_disj b (PAIR_BUF + 32) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
                  (out_pair_dword_disj b (PAIR_BUF + 40) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
                  (out_pair_dword_disj b (PAIR_BUF + 48) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
                  (out_pair_dword_disj b (PAIR_BUF + 56) hb hbd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))
              have hdb : hd.getByte (BitVec.ofNat 64 b) = cp.getByte (BitVec.ofNat 64 b) := by
                simp [MachineState.getByte, MachineState.getMem, hd_mem]
              have hcb : cp.getByte (BitVec.ofNat 64 b) = h2.getByte (BitVec.ofNat 64 b) :=
                cp_fr b hb (by dsimp only [OUT_BUF, CheckHard.OUT_BUF, PAIR_BUF, CheckRec2.PAIR_BUF, CheckHard.PAIR_BUF] at hbd ⊢; omega)
              have hh2b : h2.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b) := by
                simp [MachineState.getByte, MachineState.getMem, hh2_mem]
              htb.trans (hhb.trans (hdb.trans (hcb.trans hh2b))),
            fun f => ?_⟩
          rw [hlc, show 2 + 43 + st_hd + st_arm + 4 + f = 2 + (43 + (st_hd + (st_arm + (4 + f)))) by omega,
              eval_record_exec_bind oracle s h2 2 0 2 hhead_run,
              eval_record_exec_bind oracle h2 cp 43 0 43 cp_run,
              eval_record_exec_bind oracle cp hd st_hd 0 st_hd hd_run,
              ha_run_all (4 + f),
              eval_record_exec_bind oracle ha t 4 0 4 t_run]
          cases hres : checkEvaluation oracle (recordRows (execute cimg f t false)) with
          | mk pq m =>
            rcases pq with ⟨ex, rs⟩; cases ex
            simp only [Execution.charge]
            exact Prod.ext (Prod.ext (by simp only [Execution.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩) rfl) (by omega)


end CommitGolfCandidate.W64C7.HonestSteps
