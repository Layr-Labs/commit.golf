import CommitGolfCandidate.W64C7Check

/-! # Unconditional composition of `W64-C7+d14+d8` `check` (`CheckContracts`)

Chains the verified `W64C7Check*` slice theorems into an unconditional
`c7_check_contracts : Check.CheckContracts`:
1. `entry_run`: `Check.entry_head_run` + `Check.entryInstrs` (`ch[1..22]`) -> reject / `empty_check_run` / `wordPC 1306`
2. `level_setup_run`: `ch[60..62]` -> `wordPC 63`
3. `climb14_run`: 14x `CheckRec2.level_step_run` (`x29 = 14..1`) -> `wordPC 240`
4. `record_step_run`, `record_loop_run`, `check_top_run` (next milestones)
-/
namespace CommitGolfCandidate.W64C7.CheckCompose

open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.Grouped (wordPC)
open GradedParent.C2.T
open GradedTwoPermutation.Sampling GradedTwoPermutation.RV64
open CommitGolfCandidate.W64C7
open CommitGolfCandidate.W64C7.Check
open CommitGolfCandidate.W64C7.CheckCode (cimg)
open CommitGolfCandidate.W64C7.CheckBits (STATE_BUF PROOF_BASE skipL2Post se12_ofNat_lt)
open CommitGolfCandidate.W64C7.CheckUnpack (REC_BUF)
open CommitGolfCandidate.W64C7.CheckHard (OUT_BUF PAIR_BUF readBuf32)
open CommitGolfCandidate.W64C7.CheckCap (MARK_BUF NODE_BUF)
open CommitGolfCandidate.W64C7.CheckRec (SCRATCH_A SALT_BUF QUART_BUF QUART_BASE TAG_OFF_BASE
  INDICES_BASE VALUES_BASE path_append levelCalls)
open CommitGolfCandidate.W64C7.CheckBits (exec_step_one ord_addi)
abbrev Canonical := GradedParent.C2.T.Rows.Canonical

set_option Elab.async false
set_option autoImplicit false
attribute [local irreducible] execute

/-! ### Helper: `execInstrBr` register/pc/mem rules for common straight-line steps -/

private theorem path_mono_local {s1 s2 : Nat → Nat → State → State → Prop}
    (h : ∀ n ht a b, s1 n ht a b → s2 n ht a b)
    {n ht len : Nat} {a b : State}
    (p : GradedParent.C2.T.Rows.Path s1 n ht len a b) :
    GradedParent.C2.T.Rows.Path s2 n ht len a b := by
  induction p with
  | done n ht v => exact GradedParent.C2.T.Rows.Path.done n ht v
  | next st _ ih => exact GradedParent.C2.T.Rows.Path.next (h _ _ _ _ st) ih

private theorem pc_addi (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (i : Nat)
    (h : s.pc = wordPC i) : (execInstrBr s (.ADDI rd rs1 imm)).pc = wordPC (i + 1) := by
  dsimp only [execInstrBr]; rw [CheckBits.pc_setPC, h, CheckBits.wordPC_add4]

private theorem reg_addi_eq (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg rd = s.getReg rs1 + signExtend12 imm := by
  dsimp only [execInstrBr]
  rw [CheckBits.getReg_setPC, CheckBits.getReg_setReg_eq s rd _ h]

private theorem reg_addi_ne (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [CheckBits.getReg_setPC, CheckBits.getReg_setReg_ne _ _ _ _ h]

private theorem mem_addi (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).mem = s.mem := by
  dsimp only [execInstrBr]
  simp only [MachineState.setPC, MachineState.setReg]
  split <;> rfl

private theorem check_eval_compose_charge (oracle : Oracle) (s t u : MachineState)
    (n1 c1 n2 c2 fuel : Nat) (r1 r2 : List PublicRow) (k1 k2 : Nat)
    (h1 : ∀ f,
      let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
      checkEvaluation oracle (recordRows (execute cimg (n1 + f) s false)) =
        ((rest.1.1.charge c1 k1, r1 ++ rest.1.2), k1 + rest.2))
    (h2 : ∀ f,
      let rest := checkEvaluation oracle (recordRows (execute cimg f u false))
      checkEvaluation oracle (recordRows (execute cimg (n2 + f) t false)) =
        ((rest.1.1.charge c2 k2, r2 ++ rest.1.2), k2 + rest.2)) :
    let rest := checkEvaluation oracle (recordRows (execute cimg fuel u false))
    checkEvaluation oracle (recordRows (execute cimg ((n1 + n2) + fuel) s false)) =
      ((rest.1.1.charge (c1 + c2) (k1 + k2), (r1 ++ r2) ++ rest.1.2), (k1 + k2) + rest.2) := by
  intro rest
  rw [Nat.add_assoc, h1 (n2 + fuel), h2 fuel]
  rcases hres : checkEvaluation oracle (recordRows (execute cimg fuel u false)) with ⟨⟨ex, rows⟩, calls⟩
  cases ex
  simp only [rest, hres, Execution.charge, List.append_assoc, Nat.add_assoc]

/-! ### Milestone 1: `level_setup_run` (`ch[60..62]` -> `wordPC 63`) -/

theorem level_setup_run (oracle : Oracle) (s : MachineState) (fuel : Nat)
    (hpc : s.pc = wordPC 60) :
    ∃ t : MachineState,
      t.pc = wordPC 63 ∧
      t.getReg .x11 = BitVec.ofNat 64 64 ∧
      t.getReg .x13 = 0 ∧
      t.getReg .x29 = BitVec.ofNat 64 14 ∧
      (∀ r, r ≠ .x11 → r ≠ .x13 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧
      (let rest := checkEvaluation oracle (recordRows (execute cimg fuel t false))
       checkEvaluation oracle (recordRows (execute cimg (3 + fuel) s false)) =
         ((rest.1.1.charge 3 0, rest.1.2), rest.2)) := by
  let s1 := execInstrBr s (.ADDI .x11 .x0 (BitVec.ofNat 12 64))
  let s2 := execInstrBr s1 (.ADDI .x13 .x0 (BitVec.ofNat 12 0))
  let s3 := execInstrBr s2 (.ADDI .x29 .x0 (BitVec.ofNat 12 14))
  have p1 : s1.pc = wordPC 61 := pc_addi s _ _ _ 60 hpc
  have p2 : s2.pc = wordPC 62 := pc_addi s1 _ _ _ 61 p1
  have p3 : s3.pc = wordPC 63 := pc_addi s2 _ _ _ 62 p2
  have h11 : s3.getReg .x11 = BitVec.ofNat 64 64 := by
    rw [reg_addi_ne s2 _ _ _ .x11 (by decide), reg_addi_ne s1 _ _ _ .x11 (by decide),
        reg_addi_eq s _ _ _ (by decide), show s.getReg .x0 = 0 from rfl, se12_ofNat_lt 64 (by omega)]; rfl
  have h13 : s3.getReg .x13 = 0 := by
    rw [reg_addi_ne s2 _ _ _ .x13 (by decide),
        reg_addi_eq s1 _ _ _ (by decide), show s1.getReg .x0 = 0 from rfl, se12_ofNat_lt 0 (by omega)]; rfl
  have h29 : s3.getReg .x29 = BitVec.ofNat 64 14 := by
    rw [reg_addi_eq s2 _ _ _ (by decide), show s2.getReg .x0 = 0 from rfl, se12_ofNat_lt 14 (by omega)]; rfl
  have hreg : ∀ r, r ≠ .x11 → r ≠ .x13 → r ≠ .x29 → s3.getReg r = s.getReg r := by
    intro r h1 h2 h3
    rw [reg_addi_ne s2 _ _ _ r h3, reg_addi_ne s1 _ _ _ r h2, reg_addi_ne s _ _ _ r h1]
  have hmem : s3.mem = s.mem := by
    rw [mem_addi s2, mem_addi s1, mem_addi s]
  refine ⟨s3, p3, h11, h13, h29, hreg, hmem, ?_⟩
  have hf0 := CheckRec.fetch_levelHeadInstrs 0 (by decide) s hpc
  have hf1 := CheckRec.fetch_levelHeadInstrs 1 (by decide) s1 p1
  have hf2 := CheckRec.fetch_levelHeadInstrs 2 (by decide) s2 p2
  have hs0 := ord_addi s .x11 .x0 (BitVec.ofNat 12 64)
  have hs1 := ord_addi s1 .x13 .x0 (BitVec.ofNat 12 0)
  have hs2 := ord_addi s2 .x29 .x0 (BitVec.ofNat 12 14)
  rw [show 3 + fuel = 1 + (1 + (1 + fuel)) by omega,
      CheckHard.eval_record_step_one oracle s s1 _ (1 + (1 + fuel)) hf0 hs0,
      CheckHard.eval_record_step_one oracle s1 s2 _ (1 + fuel) hf1 hs1,
      CheckHard.eval_record_step_one oracle s2 s3 _ fuel hf2 hs2]
  have hc0 : instructionCycles (.base (CheckRec.levelHeadInstrs.getD 0 .EBREAK)) = 1 := rfl
  have hc1 : instructionCycles (.base (CheckRec.levelHeadInstrs.getD 1 .EBREAK)) = 1 := rfl
  have hc2 : instructionCycles (.base (CheckRec.levelHeadInstrs.getD 2 .EBREAK)) = 1 := rfl
  rcases hres : checkEvaluation oracle (recordRows (execute cimg fuel s3 false)) with ⟨⟨ex, rows⟩, calls⟩
  cases ex
  simp only [Execution.charge, hc0, hc1, hc2, Nat.zero_add, Nat.add_zero]
  rw [← Nat.add_assoc, ← Nat.add_assoc]

/-! ### Milestone 2: `climb_loop_run` (`x29 = n..1`, `wordPC 63` -> `wordPC 240`) -/

def levelCallsSum : Nat → Nat
  | 0 => 0
  | n + 1 => levelCalls (n + 1) + levelCallsSum n

theorem levelCallsSum_14 : levelCallsSum 14 = 89 := by
  decide

theorem climb_loop_run (oracle : Oracle) (n : Nat) :
    ∀ (s : MachineState) (node : Nat),
      1 ≤ n → n ≤ 14 →
      (n ≤ 8 → Canonical (readBuf32 s OUT_BUF)) →
      (n = 9 → (readBuf32 s OUT_BUF).extractLsb' 240 16 = 0) →
      s.pc = wordPC 63 →
      s.getReg .x5 = 0 →
      s.getReg .x6 = BitVec.ofNat 64 node →
      s.getReg .x11 = BitVec.ofNat 64 64 →
      s.getReg .x13 = 0 →
      s.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112 + 32 * (14 - n)) →
      s.getReg .x23 = BitVec.ofNat 64 OUT_BUF →
      s.getReg .x24 = BitVec.ofNat 64 PAIR_BUF →
      s.getReg .x29 = BitVec.ofNat 64 n →
      node < 2 ^ 23 →
      ∃ (t : MachineState) (rows_c : List PublicRow) (steps cyc : Nat),
        t.pc = wordPC 240 ∧
        t.getReg .x6 = BitVec.ofNat 64 (node / 2 ^ n) ∧
        t.getReg .x29 = 0 ∧
        GradedParent.C2.T.Rows.Path (CheckRec.C7Step rows_c) node (14 - n) n
          (readBuf32 s OUT_BUF) (readBuf32 t OUT_BUF) ∧
        Canonical (readBuf32 t OUT_BUF) ∧
        steps ≤ 520 * n ∧ cyc ≤ 600 * n ∧
        (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x21 → r ≠ .x28 → r ≠ .x29 →
              r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
        (∀ b < 2 ^ 64, (b < OUT_BUF ∨ PAIR_BUF + 64 ≤ b) →
          t.getByte (BitVec.ofNat 64 b) = s.getByte (BitVec.ofNat 64 b)) ∧
        (∀ f : Nat,
          let rest := checkEvaluation oracle (recordRows (execute cimg f t false))
          checkEvaluation oracle (recordRows (execute cimg (steps + f) s false)) =
            ((rest.1.1.charge cyc (levelCallsSum n), rows_c ++ rest.1.2),
             levelCallsSum n + rest.2)) := by
  induction n with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro s node _ hhi hcan h9 hpc hx5 hx6 hx11 hx13 hx21 hx23 hx24 hx29 hnode
    obtain ⟨t1, rows1, st1, cy1, hp1, h6_1, h21_1, h29_1, hstep1, h10_1, hcan_1,
            hst1, hcy1, hreg1, hmem1, hex1⟩ :=
      CheckRec2.level_step_run oracle s (k + 1) node (by omega) hhi hcan h9
        hpc hx5 hx6 hx11 hx13 hx21 hx23 hx24 hx29 hnode
    cases k with
    | zero =>
      simp only [ite_true, Nat.sub_self] at hp1 h29_1
      refine ⟨t1, rows1, st1, cy1, hp1, by simpa using h6_1, h29_1, ?_, hcan_1 (by omega),
        by simpa using hst1, by simpa using hcy1, hreg1, hmem1, ?_⟩
      · exact GradedParent.C2.T.Rows.Path.next hstep1
          (by simpa using GradedParent.C2.T.Rows.Path.done (node / 2) 14 (readBuf32 t1 OUT_BUF))
      · intro f
        simpa [levelCallsSum] using hex1 f
    | succ k' =>
      have hne1 : k' + 1 + 1 ≠ 1 := by omega
      simp only [hne1, ite_false] at hp1
      have h21_next : t1.getReg .x21 = BitVec.ofNat 64 (REC_BUF + 112 + 32 * (14 - (k' + 1))) := by
        rw [h21_1]; congr 1; exact (by omega : REC_BUF + 112 + 32 * (14 - (k' + 1 + 1) + 1) = REC_BUF + 112 + 32 * (14 - (k' + 1)))
      have h29_next : t1.getReg .x29 = BitVec.ofNat 64 (k' + 1) := by
        rw [h29_1]; congr 1
      have hcan_next : k' + 1 ≤ 8 → Canonical (readBuf32 t1 OUT_BUF) := fun h =>
        hcan_1 (by omega)
      have h9_next : k' + 1 = 9 → (readBuf32 t1 OUT_BUF).extractLsb' 240 16 = 0 := fun h =>
        h10_1 (by omega)
      obtain ⟨t2, rows2, st2, cy2, hp2, h6_2, h29_2, hpath2, hcan2, hst2, hcy2, hreg2, hmem2, hex2⟩ :=
        ih t1 (node / 2) (by omega) (by omega) hcan_next h9_next hp1
          ((hreg1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hx5)
          h6_1
          ((hreg1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hx11)
          ((hreg1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hx13)
          h21_next
          ((hreg1 .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hx23)
          ((hreg1 .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hx24)
          h29_next
          (by omega)
      refine ⟨t2, rows1 ++ rows2, st1 + st2, cy1 + cy2, hp2, ?_, h29_2, ?_, hcan2,
        by omega, by omega,
        fun r h6 h7 h10 h12 h21 h28 h29 h30 h31 =>
          (hreg2 r h6 h7 h10 h12 h21 h28 h29 h30 h31).trans
            (hreg1 r h6 h7 h10 h12 h21 h28 h29 h30 h31),
        fun b hb hdis => (hmem2 b hb hdis).trans (hmem1 b hb hdis),
        fun f => ?_⟩
      · rw [h6_2]; congr 1
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      · have hs1 : CheckRec.C7Step (rows1 ++ rows2) node (14 - (k' + 1 + 1))
            (readBuf32 s OUT_BUF) (readBuf32 t1 OUT_BUF) :=
          CheckRec.c7Step_mono (fun _ h => List.mem_append_left rows2 h) hstep1
        have hp2' : GradedParent.C2.T.Rows.Path (CheckRec.C7Step (rows1 ++ rows2)) (node / 2)
            (14 - (k' + 1 + 1) + 1) (k' + 1) (readBuf32 t1 OUT_BUF) (readBuf32 t2 OUT_BUF) := by
          have heq_h : 14 - (k' + 1 + 1) + 1 = 14 - (k' + 1) := by omega
          rw [heq_h]
          exact path_mono_local
            (fun _ _ _ _ st => CheckRec.c7Step_mono (fun _ h => List.mem_append_right rows1 h) st)
            hpath2
        exact GradedParent.C2.T.Rows.Path.next hs1 hp2'
      · have hcomp := check_eval_compose_charge oracle s t1 t2 st1 cy1 st2 cy2 f rows1 rows2
          (levelCalls (k' + 1 + 1)) (levelCallsSum (k' + 1)) hex1 hex2
        simpa [levelCallsSum, Nat.add_assoc] using hcomp

/-! ### Milestone 3: `entry_run` (`ch[1..22]` -> reject / `empty_check_run` / `wordPC 1306`) -/

private theorem pc_mul (s : MachineState) (rd rs1 rs2 : Reg) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.MUL rd rs1 rs2)).pc = wordPC (i + 1) := by
  dsimp only [execInstrBr]; rw [CheckBits.pc_setPC, h, CheckBits.wordPC_add4]

private theorem pc_add (s : MachineState) (rd rs1 rs2 : Reg) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.ADD rd rs1 rs2)).pc = wordPC (i + 1) := by
  dsimp only [execInstrBr]; rw [CheckBits.pc_setPC, h, CheckBits.wordPC_add4]

private theorem pc_lui (s : MachineState) (rd : Reg) (imm : BitVec 20) (i : Nat) (h : s.pc = wordPC i) :
    (execInstrBr s (.LUI rd imm)).pc = wordPC (i + 1) := by
  dsimp only [execInstrBr]; rw [CheckBits.pc_setPC, h, CheckBits.wordPC_add4]


private theorem entry_cyc (j : Nat) (hj : j < 22) :
    instructionCycles (.base (Check.entryInstrs.getD j .EBREAK)) = (if j = 0 then 4 else 1) := by
  interval_cases j <;> rfl

private theorem entry_cyc_0 : instructionCycles (.base (Check.entryInstrs.getD 0 .EBREAK)) = 4 := rfl
private theorem entry_cyc_pos (j : Nat) (h1 : 1 ≤ j) (h2 : j < 22) :
    instructionCycles (.base (Check.entryInstrs.getD j .EBREAK)) = 1 := by
  interval_cases j <;> rfl

private theorem charge_zero_add (ex : Execution) (a b : Nat) :
    (ex.charge b 0).charge a 0 = ex.charge (a + b) 0 := by
  cases ex; simp only [Execution.charge, Nat.add_assoc, Nat.zero_add]

private theorem eval_step_cyc (oracle : Oracle) (s t : MachineState) (instr : Instr) (cyc fuel : Nat)
    (hf : fetch cimg s = some (.base instr)) (ho : ordinaryStep s (.base instr) = some t)
    (hc : instructionCycles (.base instr) = cyc) :
    let r := checkEvaluation oracle (recordRows (execute cimg fuel t false))
    checkEvaluation oracle (recordRows (execute cimg (1 + fuel) s false)) =
      ((r.1.1.charge cyc 0, r.1.2), r.2) := by
  intro r
  rw [CheckHard.eval_record_step_one oracle s t instr fuel hf ho, hc]

private theorem eval_step_chain (oracle : Oracle) (a b endS : MachineState)
    (cyc n1 n2 fEnd : Nat) (inst : Instr)
    (hf : fetch cimg a = some (.base inst))
    (ho : ordinaryStep a (.base inst) = some b)
    (hc : instructionCycles (.base inst) = cyc)
    (h1 : checkEvaluation oracle (recordRows (execute cimg n1 b false)) =
      let r := checkEvaluation oracle (recordRows (execute cimg fEnd endS false))
      ((r.1.1.charge n2 0, r.1.2), r.2)) :
    checkEvaluation oracle (recordRows (execute cimg (1 + n1) a false)) =
      let r := checkEvaluation oracle (recordRows (execute cimg fEnd endS false))
      ((r.1.1.charge (cyc + n2) 0, r.1.2), r.2) := by
  rw [eval_step_cyc oracle a b inst cyc n1 hf ho hc, h1, charge_zero_add]

private def EvalCharge (oracle : Oracle) (a b : MachineState) (n1 n2 c : Nat) : Prop :=
  let r := checkEvaluation oracle (recordRows (execute cimg n2 b false))
  checkEvaluation oracle (recordRows (execute cimg n1 a false)) =
    ((r.1.1.charge c 0, r.1.2), r.2)

private theorem eval_charge_trans_ec (oracle : Oracle) (a b c : MachineState)
    (n1 n2 n3 c1 c2 : Nat)
    (h1 : EvalCharge oracle a b n1 n2 c1)
    (h2 : EvalCharge oracle b c n2 n3 c2) :
    EvalCharge oracle a c n1 n3 (c1 + c2) := by
  unfold EvalCharge at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  rw [h1, h2, charge_zero_add]

private theorem eval_charge_step_ec (oracle : Oracle) (a b c : MachineState)
    (n1 n2 c2 : Nat)
    (h1 : ∀ f, EvalCharge oracle a b (1 + f) f 1)
    (h2 : EvalCharge oracle b c n1 n2 c2) :
    EvalCharge oracle a c (n1 + 1) n2 (1 + c2) := by
  have h1' := h1 n1
  rw [Nat.add_comm n1 1]
  exact eval_charge_trans_ec oracle a b c (1 + n1) n1 n2 1 c2 h1' h2

attribute [local irreducible] EvalCharge

private theorem eval_charge_trans (oracle : Oracle) (a b c : MachineState)
    (n1 n2 n3 c1 c2 : Nat)
    (h1 : let r := checkEvaluation oracle (recordRows (execute cimg n2 b false))
      checkEvaluation oracle (recordRows (execute cimg n1 a false)) =
        ((r.1.1.charge c1 0, r.1.2), r.2))
    (h2 : let r := checkEvaluation oracle (recordRows (execute cimg n3 c false))
      checkEvaluation oracle (recordRows (execute cimg n2 b false)) =
        ((r.1.1.charge c2 0, r.1.2), r.2)) :
    let r := checkEvaluation oracle (recordRows (execute cimg n3 c false))
    checkEvaluation oracle (recordRows (execute cimg n1 a false)) =
      ((r.1.1.charge (c1 + c2) 0, r.1.2), r.2) := by
  dsimp only at h1 h2 ⊢
  rw [h1, h2, charge_zero_add]

private theorem eval_charge_step (oracle : Oracle) (a b c : MachineState)
    (n1 n2 n3 c1 c2 : Nat) (hn : n1 = 1 + n2)
    (h1 : ∀ f, let r := checkEvaluation oracle (recordRows (execute cimg f b false))
      checkEvaluation oracle (recordRows (execute cimg (1 + f) a false)) =
        ((r.1.1.charge c1 0, r.1.2), r.2))
    (h2 : let r := checkEvaluation oracle (recordRows (execute cimg n3 c false))
      checkEvaluation oracle (recordRows (execute cimg n2 b false)) =
        ((r.1.1.charge c2 0, r.1.2), r.2)) :
    let r := checkEvaluation oracle (recordRows (execute cimg n3 c false))
    checkEvaluation oracle (recordRows (execute cimg n1 a false)) =
      ((r.1.1.charge (c1 + c2) 0, r.1.2), r.2) := by
  subst hn
  have h1' := h1 n2
  dsimp only at h1' h2 ⊢
  rw [h1', h2, charge_zero_add]

private theorem mem_mul (s : MachineState) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.MUL rd rs1 rs2)).mem = s.mem := by
  dsimp only [execInstrBr]; simp only [MachineState.setPC, MachineState.setReg]; split <;> rfl

private theorem mem_add (s : MachineState) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.ADD rd rs1 rs2)).mem = s.mem := by
  dsimp only [execInstrBr]; simp only [MachineState.setPC, MachineState.setReg]; split <;> rfl

private theorem mem_lui (s : MachineState) (rd : Reg) (imm : BitVec 20) :
    (execInstrBr s (.LUI rd imm)).mem = s.mem := by
  dsimp only [execInstrBr]; simp only [MachineState.setPC, MachineState.setReg]; split <;> rfl

private theorem mem_jal (s : MachineState) (rd : Reg) (imm : BitVec 21) :
    (execInstrBr s (.JAL rd imm)).mem = s.mem := by
  dsimp only [execInstrBr]; simp only [MachineState.setPC, MachineState.setReg]; split <;> rfl

private theorem reg_add_eq (s : MachineState) (rd rs1 rs2 : Reg) (h : rd ≠ .x0) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg rd = s.getReg rs1 + s.getReg rs2 := by
  dsimp only [execInstrBr]; rw [CheckBits.getReg_setPC, CheckBits.getReg_setReg_eq s rd _ h]

private theorem reg_add_ne (s : MachineState) (rd rs1 rs2 : Reg) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [CheckBits.getReg_setPC, CheckBits.getReg_setReg_ne _ _ _ _ h]

private theorem reg_lui_eq (s : MachineState) (rd : Reg) (imm : BitVec 20) (h : rd ≠ .x0) :
    (execInstrBr s (.LUI rd imm)).getReg rd = (BitVec.zeroExtend 32 imm <<< 12).signExtend 64 := by
  dsimp only [execInstrBr]; rw [CheckBits.getReg_setPC, CheckBits.getReg_setReg_eq s rd _ h]

private theorem reg_lui_ne (s : MachineState) (rd : Reg) (imm : BitVec 20) (r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.LUI rd imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [CheckBits.getReg_setPC, CheckBits.getReg_setReg_ne _ _ _ _ h]

private theorem reg_jal_x0 (s : MachineState) (imm : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [CheckBits.getReg_setPC]
  cases r <;> rfl

private theorem mem_bltu_nt (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : ¬ ((s.getReg rs1).ult (s.getReg rs2) = true)) :
    (execInstrBr s (.BLTU rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr]; rw [ite_eq_right h]; rfl

private theorem mem_beq_nt (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : ¬ ((s.getReg rs1 == s.getReg rs2) = true)) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr]; rw [ite_eq_right h]; rfl

private theorem br_2_364 : wordPC 2 + signExtend13 (BitVec.ofNat 13 1448) = wordPC 364 := by
  apply BitVec.eq_of_toNat_eq; simp [wordPC, signExtend13]
private theorem br_3_360 : wordPC 3 + signExtend13 (BitVec.ofNat 13 1428) = wordPC 360 := by
  apply BitVec.eq_of_toNat_eq; simp [wordPC, signExtend13]
private theorem jal_22_1306 : wordPC 22 + signExtend21 (BitVec.ofNat 21 5136) = wordPC 1306 := by
  apply BitVec.eq_of_toNat_eq; simp [wordPC, signExtend21]
private theorem val_x3 : (BitVec.zeroExtend 32 (BitVec.ofNat 20 1) <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 4056) = BitVec.ofNat 64 TAG_OFF_BASE := by
  apply BitVec.eq_of_toNat_eq; simp [signExtend12, TAG_OFF_BASE]
private theorem val_x4 : (BitVec.zeroExtend 32 (BitVec.ofNat 20 3) <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 4080) = BitVec.ofNat 64 SALT_BUF := by
  apply BitVec.eq_of_toNat_eq; simp [signExtend12, SALT_BUF]
private theorem val_x20 : (BitVec.zeroExtend 32 (BitVec.ofNat 20 1024) <<< 12).signExtend 64 = BitVec.ofNat 64 QUART_BASE := by
  apply BitVec.eq_of_toNat_eq; simp [QUART_BASE]
private theorem val_x23 : (BitVec.zeroExtend 32 (BitVec.ofNat 20 3) <<< 12).signExtend 64 = BitVec.ofNat 64 OUT_BUF := by
  apply BitVec.eq_of_toNat_eq; simp [OUT_BUF]
private theorem val_x24 : (BitVec.zeroExtend 32 (BitVec.ofNat 20 3) <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 256) = BitVec.ofNat 64 PAIR_BUF := by
  apply BitVec.eq_of_toNat_eq; simp [signExtend12, PAIR_BUF]
private theorem val_x25 : (BitVec.zeroExtend 32 (BitVec.ofNat 20 4) <<< 12).signExtend 64 = BitVec.ofNat 64 NODE_BUF := by
  apply BitVec.eq_of_toNat_eq; simp [NODE_BUF]
private theorem val_x26 : (BitVec.zeroExtend 32 (BitVec.ofNat 20 1) <<< 12).signExtend 64 = BitVec.ofNat 64 MARK_BUF := by
  apply BitVec.eq_of_toNat_eq; simp [MARK_BUF]
private theorem val_x27 : (0 : BitVec 64) + signExtend12 (BitVec.ofNat 12 256) = BitVec.ofNat 64 256 := by
  apply BitVec.eq_of_toNat_eq; simp [signExtend12]
private theorem val_se4056 : signExtend12 (BitVec.ofNat 12 4056) = BitVec.ofNat 64 (2 ^ 64 - 40) := by
  apply BitVec.eq_of_toNat_eq; simp [signExtend12]


private def stepAddiSpec (oracle : Oracle) (a : MachineState) (j : Nat) (rd rs1 : Reg) (imm : BitVec 12) : Prop :=
  ∃ b : MachineState, b.pc = wordPC (1 + j + 1) ∧
    b.getReg rd = a.getReg rs1 + signExtend12 imm ∧
    (∀ r, r ≠ rd → b.getReg r = a.getReg r) ∧
    b.mem = a.mem ∧
    (∀ f, EvalCharge oracle a b (1 + f) f 1)

private theorem run_entry_addi (oracle : Oracle) (a : MachineState) (j : Nat) (rd rs1 : Reg) (imm : BitVec 12)
    (hj : j < 22) (hp : a.pc = wordPC (1 + j))
    (hinst : Check.entryInstrs.getD j .EBREAK = .ADDI rd rs1 imm) (hrd : rd ≠ .x0) :
    stepAddiSpec oracle a j rd rs1 imm := by
  refine ⟨execInstrBr a (.ADDI rd rs1 imm), pc_addi a rd rs1 imm (1 + j) hp,
    reg_addi_eq a rd rs1 imm hrd, fun r hr => reg_addi_ne a rd rs1 imm r hr, mem_addi a rd rs1 imm,
    fun f => ?_⟩
  unfold EvalCharge
  have hf : fetch cimg a = some (.base (.ADDI rd rs1 imm)) := by
    rw [Check.fetch_entryInstrs j hj a hp, hinst]
  exact eval_step_cyc oracle a _ (.ADDI rd rs1 imm) 1 f hf (ord_addi a rd rs1 imm) rfl

private theorem run_entry_lui (oracle : Oracle) (a : MachineState) (j : Nat) (rd : Reg) (imm : BitVec 20)
    (hj : j < 22) (hp : a.pc = wordPC (1 + j))
    (hinst : Check.entryInstrs.getD j .EBREAK = .LUI rd imm) (hrd : rd ≠ .x0) :
    ∃ b : MachineState, b.pc = wordPC (1 + j + 1) ∧
      b.getReg rd = (BitVec.zeroExtend 32 imm <<< 12).signExtend 64 ∧
      (∀ r, r ≠ rd → b.getReg r = a.getReg r) ∧
      b.mem = a.mem ∧
      (∀ f, EvalCharge oracle a b (1 + f) f 1) := by
  refine ⟨execInstrBr a (.LUI rd imm), pc_lui a rd imm (1 + j) hp,
    reg_lui_eq a rd imm hrd, fun r hr => reg_lui_ne a rd imm r hr, mem_lui a rd imm,
    fun f => ?_⟩
  unfold EvalCharge
  have hf : fetch cimg a = some (.base (.LUI rd imm)) := by
    rw [Check.fetch_entryInstrs j hj a hp, hinst]
  exact eval_step_cyc oracle a _ (.LUI rd imm) 1 f hf (CheckBits.ord_lui a rd imm) rfl

private theorem run_entry_add (oracle : Oracle) (a : MachineState) (j : Nat) (rd rs1 rs2 : Reg)
    (hj : j < 22) (hp : a.pc = wordPC (1 + j))
    (hinst : Check.entryInstrs.getD j .EBREAK = .ADD rd rs1 rs2) (hrd : rd ≠ .x0) :
    ∃ b : MachineState, b.pc = wordPC (1 + j + 1) ∧
      b.getReg rd = a.getReg rs1 + a.getReg rs2 ∧
      (∀ r, r ≠ rd → b.getReg r = a.getReg r) ∧
      b.mem = a.mem ∧
      (∀ f, EvalCharge oracle a b (1 + f) f 1) := by
  refine ⟨execInstrBr a (.ADD rd rs1 rs2), pc_add a rd rs1 rs2 (1 + j) hp,
    reg_add_eq a rd rs1 rs2 hrd, fun r hr => reg_add_ne a rd rs1 rs2 r hr, mem_add a rd rs1 rs2,
    fun f => ?_⟩
  unfold EvalCharge
  have hf : fetch cimg a = some (.base (.ADD rd rs1 rs2)) := by
    rw [Check.fetch_entryInstrs j hj a hp, hinst]
  exact eval_step_cyc oracle a _ (.ADD rd rs1 rs2) 1 f hf (CheckBits.ord_add a rd rs1 rs2) rfl

private theorem run_entry_jal (oracle : Oracle) (a : MachineState) (j : Nat) (imm : BitVec 21) (tgt : Nat)
    (hj : j < 22) (hp : a.pc = wordPC (1 + j))
    (hinst : Check.entryInstrs.getD j .EBREAK = .JAL .x0 imm)
    (htgt : wordPC (1 + j) + signExtend21 imm = wordPC tgt) :
    ∃ b : MachineState, b.pc = wordPC tgt ∧
      (∀ r, b.getReg r = a.getReg r) ∧
      b.mem = a.mem ∧
      (∀ f, EvalCharge oracle a b (1 + f) f 1) := by
  refine ⟨execInstrBr a (.JAL .x0 imm), ?_, fun r => reg_jal_x0 a imm r, mem_jal a _ _, fun f => ?_⟩
  · dsimp only [execInstrBr]; rw [CheckBits.pc_setPC, hp]; exact htgt
  · unfold EvalCharge
    have hf : fetch cimg a = some (.base (.JAL .x0 imm)) := by
      rw [Check.fetch_entryInstrs j hj a hp, hinst]
    exact eval_step_cyc oracle a _ (.JAL .x0 imm) 1 f hf (CheckBits.ord_jal a _ _) rfl

private theorem entry_ec_1 (oracle : Oracle) (a b : MachineState) (f : Nat)
    (h : ∀ f', EvalCharge oracle a b (1 + f') f' 1) :
    EvalCharge oracle a b (f + 1) f 1 := by
  rw [Nat.add_comm]; exact h f

private theorem entry_ec_add (oracle : Oracle) (a b c : MachineState) (f k : Nat)
    (h1 : ∀ f', EvalCharge oracle a b (1 + f') f' 1)
    (h2 : EvalCharge oracle b c (f + k) f k) :
    EvalCharge oracle a c (f + (k + 1)) f (k + 1) := by
  have h := eval_charge_step_ec oracle a b c (f + k) f k h1 h2
  rw [Nat.add_assoc f k 1, Nat.add_comm 1 k] at h
  exact h

private theorem entry_4_10 (oracle : Oracle) (e3 : MachineState) (pe3 : e3.pc = wordPC 4) :
    ∃ e9 : MachineState, e9.pc = wordPC 10 ∧
      e9.getReg .x8 = e3.getReg .x13 ∧
      e9.getReg .x9 = e3.getReg .x11 ∧
      e9.getReg .x18 = e3.getReg .x16 ∧
      e9.getReg .x19 = e3.getReg .x14 + BitVec.ofNat 64 (2 ^ 64 - 40) ∧
      e9.getReg .x20 = BitVec.ofNat 64 QUART_BASE ∧
      e9.getReg .x21 = e3.getReg .x15 ∧
      e9.getReg .x15 = e3.getReg .x15 ∧
      e9.getReg .x16 = e3.getReg .x16 ∧
      e9.getReg .x17 = e3.getReg .x17 ∧
      e9.getReg .x1 = e3.getReg .x1 ∧
      e9.mem = e3.mem ∧
      (∀ f, EvalCharge oracle e3 e9 (f + 6) f 6) := by
  obtain ⟨e4, pe4, h4d, h4k, h4m, h4ex⟩ := run_entry_addi oracle e3 3 .x8  .x13 (BitVec.ofNat 12 0)    (by decide) pe3 rfl (by decide)
  obtain ⟨e5, pe5, h5d, h5k, h5m, h5ex⟩ := run_entry_addi oracle e4 4 .x9  .x11 (BitVec.ofNat 12 0)    (by decide) pe4 rfl (by decide)
  obtain ⟨e6, pe6, h6d, h6k, h6m, h6ex⟩ := run_entry_addi oracle e5 5 .x18 .x16 (BitVec.ofNat 12 0)    (by decide) pe5 rfl (by decide)
  obtain ⟨e7, pe7, h7d, h7k, h7m, h7ex⟩ := run_entry_addi oracle e6 6 .x19 .x14 (BitVec.ofNat 12 4056) (by decide) pe6 rfl (by decide)
  obtain ⟨e8, pe8, h8d, h8k, h8m, h8ex⟩ := run_entry_lui  oracle e7 7 .x20 (BitVec.ofNat 20 1024)       (by decide) pe7 rfl (by decide)
  obtain ⟨e9, pe9, h9d, h9k, h9m, h9ex⟩ := run_entry_addi oracle e8 8 .x21 .x15 (BitVec.ofNat 12 0)    (by decide) pe8 rfl (by decide)
  have hkeep : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → e9.getReg r = e3.getReg r :=
    fun r a1 a2 a3 a4 a5 a6 => by
      rw [h9k r a6, h8k r a5, h7k r a4, h6k r a3, h5k r a2, h4k r a1]
  refine ⟨e9, pe9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h9m, h8m, h7m, h6m, h5m, h4m], fun f => ?_⟩
  · rw [h9k _ (by decide), h8k _ (by decide), h7k _ (by decide), h6k _ (by decide), h5k _ (by decide), h4d, se12_ofNat_lt 0 (by omega)]; simp
  · rw [h9k _ (by decide), h8k _ (by decide), h7k _ (by decide), h6k _ (by decide), h5d, h4k _ (by decide), se12_ofNat_lt 0 (by omega)]; simp
  · rw [h9k _ (by decide), h8k _ (by decide), h7k _ (by decide), h6d, h5k _ (by decide), h4k _ (by decide), se12_ofNat_lt 0 (by omega)]; simp
  · rw [h9k _ (by decide), h8k _ (by decide), h7d, h6k _ (by decide), h5k _ (by decide), h4k _ (by decide), val_se4056]
  · rw [h9k _ (by decide), h8d]; exact val_x20
  · rw [h9d, h8k _ (by decide), h7k _ (by decide), h6k _ (by decide), h5k _ (by decide), h4k _ (by decide), se12_ofNat_lt 0 (by omega)]; simp
  · exact hkeep .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hkeep .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hkeep .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hkeep .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have c1 := entry_ec_1   oracle e8 e9 f   h9ex
    have c2 := entry_ec_add oracle e7 e8 e9 f 1 h8ex c1
    have c3 := entry_ec_add oracle e6 e7 e9 f 2 h7ex c2
    have c4 := entry_ec_add oracle e5 e6 e9 f 3 h6ex c3
    have c5 := entry_ec_add oracle e4 e5 e9 f 4 h5ex c4
    exact entry_ec_add oracle e3 e4 e9 f 5 h4ex c5

private theorem entry_10_16 (oracle : Oracle) (e9 : MachineState) (pe9 : e9.pc = wordPC 10) :
    ∃ e15 : MachineState, e15.pc = wordPC 16 ∧
      e15.getReg .x22 = e9.getReg .x15 + e9.getReg .x17 ∧
      e15.getReg .x23 = BitVec.ofNat 64 OUT_BUF ∧
      e15.getReg .x24 = BitVec.ofNat 64 PAIR_BUF ∧
      e15.getReg .x25 = BitVec.ofNat 64 NODE_BUF ∧
      e15.getReg .x26 = BitVec.ofNat 64 MARK_BUF ∧
      (∀ r, r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → r ≠ .x26 → e15.getReg r = e9.getReg r) ∧
      e15.mem = e9.mem ∧
      (∀ f, EvalCharge oracle e9 e15 (f + 6) f 6) := by
  obtain ⟨e10, pe10, h10d, h10k, h10m, h10ex⟩ := run_entry_add  oracle e9  9  .x22 .x15 .x17                  (by decide) pe9  rfl (by decide)
  obtain ⟨e11, pe11, h11d, h11k, h11m, h11ex⟩ := run_entry_lui  oracle e10 10 .x23 (BitVec.ofNat 20 3)         (by decide) pe10 rfl (by decide)
  obtain ⟨e12, pe12, h12d, h12k, h12m, h12ex⟩ := run_entry_lui  oracle e11 11 .x24 (BitVec.ofNat 20 3)         (by decide) pe11 rfl (by decide)
  obtain ⟨e13, pe13, h13d, h13k, h13m, h13ex⟩ := run_entry_addi oracle e12 12 .x24 .x24 (BitVec.ofNat 12 256) (by decide) pe12 rfl (by decide)
  obtain ⟨e14, pe14, h14d, h14k, h14m, h14ex⟩ := run_entry_lui  oracle e13 13 .x25 (BitVec.ofNat 20 4)         (by decide) pe13 rfl (by decide)
  obtain ⟨e15, pe15, h15d, h15k, h15m, h15ex⟩ := run_entry_lui  oracle e14 14 .x26 (BitVec.ofNat 20 1)         (by decide) pe14 rfl (by decide)
  refine ⟨e15, pe15, ?_, ?_, ?_, ?_, ?_,
    fun r a1 a2 a3 a4 a5 => by rw [h15k r a5, h14k r a4, h13k r a3, h12k r a3, h11k r a2, h10k r a1],
    by rw [h15m, h14m, h13m, h12m, h11m, h10m], fun f => ?_⟩
  · rw [h15k _ (by decide), h14k _ (by decide), h13k _ (by decide), h12k _ (by decide), h11k _ (by decide), h10d]
  · rw [h15k _ (by decide), h14k _ (by decide), h13k _ (by decide), h12k _ (by decide), h11d]; exact val_x23
  · rw [h15k _ (by decide), h14k _ (by decide), h13d, h12d]; exact val_x24
  · rw [h15k _ (by decide), h14d]; exact val_x25
  · rw [h15d]; exact val_x26
  · have c1 := entry_ec_1   oracle e14 e15 f   h15ex
    have c2 := entry_ec_add oracle e13 e14 e15 f 1 h14ex c1
    have c3 := entry_ec_add oracle e12 e13 e15 f 2 h13ex c2
    have c4 := entry_ec_add oracle e11 e12 e15 f 3 h12ex c3
    have c5 := entry_ec_add oracle e10 e11 e15 f 4 h11ex c4
    exact entry_ec_add oracle e9 e10 e15 f 5 h10ex c5

private theorem entry_16_22 (oracle : Oracle) (e15 : MachineState) (pe15 : e15.pc = wordPC 16) :
    ∃ e22 : MachineState, e22.pc = wordPC 1306 ∧
      e22.getReg .x27 = BitVec.ofNat 64 256 ∧
      e22.getReg .x4 = BitVec.ofNat 64 SALT_BUF ∧
      e22.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE ∧
      e22.getReg .x5 = 0 ∧
      (∀ r, r ≠ .x27 → r ≠ .x4 → r ≠ .x3 → r ≠ .x5 → e22.getReg r = e15.getReg r) ∧
      e22.mem = e15.mem ∧
      (∀ f, EvalCharge oracle e15 e22 (f + 7) f 7) := by
  obtain ⟨e16, pe16, h16d, h16k, h16m, h16ex⟩ := run_entry_addi oracle e15 15 .x27 .x0 (BitVec.ofNat 12 256)  (by decide) pe15 rfl (by decide)
  obtain ⟨e17, pe17, h17d, h17k, h17m, h17ex⟩ := run_entry_lui  oracle e16 16 .x4  (BitVec.ofNat 20 3)          (by decide) pe16 rfl (by decide)
  obtain ⟨e18, pe18, h18d, h18k, h18m, h18ex⟩ := run_entry_addi oracle e17 17 .x4  .x4 (BitVec.ofNat 12 4080) (by decide) pe17 rfl (by decide)
  obtain ⟨e19, pe19, h19d, h19k, h19m, h19ex⟩ := run_entry_lui  oracle e18 18 .x3  (BitVec.ofNat 20 1)          (by decide) pe18 rfl (by decide)
  obtain ⟨e20, pe20, h20d, h20k, h20m, h20ex⟩ := run_entry_addi oracle e19 19 .x3  .x3 (BitVec.ofNat 12 4056) (by decide) pe19 rfl (by decide)
  obtain ⟨e21, pe21, h21d, h21k, h21m, h21ex⟩ := run_entry_addi oracle e20 20 .x5  .x0 (BitVec.ofNat 12 0)    (by decide) pe20 rfl (by decide)
  obtain ⟨e22, pe22, h22k, h22m, h22ex⟩       := run_entry_jal  oracle e21 21 (BitVec.ofNat 21 5136) 1306 (by decide) pe21 rfl jal_22_1306
  refine ⟨e22, pe22, ?_, ?_, ?_, ?_,
    fun r a1 a2 a3 a4 => by rw [h22k r, h21k r a4, h20k r a3, h19k r a3, h18k r a2, h17k r a2, h16k r a1],
    by rw [h22m, h21m, h20m, h19m, h18m, h17m, h16m], fun f => ?_⟩
  · rw [h22k, h21k _ (by decide), h20k _ (by decide), h19k _ (by decide), h18k _ (by decide), h17k _ (by decide), h16d]; exact val_x27
  · rw [h22k, h21k _ (by decide), h20k _ (by decide), h19k _ (by decide), h18d, h17d]; exact val_x4
  · rw [h22k, h21k _ (by decide), h20d, h19d]; exact val_x3
  · rw [h22k, h21d]; rfl
  · have c1 := entry_ec_1   oracle e21 e22 f   h22ex
    have c2 := entry_ec_add oracle e20 e21 e22 f 1 h21ex c1
    have c3 := entry_ec_add oracle e19 e20 e22 f 2 h20ex c2
    have c4 := entry_ec_add oracle e18 e19 e22 f 3 h19ex c3
    have c5 := entry_ec_add oracle e17 e18 e22 f 4 h18ex c4
    have c6 := entry_ec_add oracle e16 e17 e22 f 5 h17ex c5
    exact entry_ec_add oracle e15 e16 e22 f 6 h16ex c6


private theorem entry_mul_step (s : MachineState) (count : Nat)
    (hpc : s.pc = wordPC 1)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 488)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 count)
    (hcnt_le : count ≤ LENGTH) :
    ∃ e1 : MachineState, e1.pc = wordPC 2 ∧
      e1.getReg .x6 = BitVec.ofNat 64 (488 * count) ∧
      (∀ r, r ≠ .x6 → e1.getReg r = s.getReg r) ∧
      e1.mem = s.mem ∧
      (∀ oracle f, EvalCharge oracle s e1 (1 + f) f 4) := by
  have hcnt_lt : count < 2 ^ 64 := by unfold LENGTH LOG_LENGTH at hcnt_le; omega
  have hprod_lt : count * 488 < 2 ^ 64 := by unfold LENGTH LOG_LENGTH at hcnt_le; omega
  let e1 := execInstrBr s (.MUL .x6 .x16 .x6)
  refine ⟨e1, pc_mul s _ _ _ 1 hpc, ?_, ?_, mem_mul s _ _ _, ?_⟩
  · dsimp only [e1, execInstrBr]
    rw [CheckBits.getReg_setPC, CheckBits.getReg_setReg_eq s .x6 _ (by decide), hx16, hx6]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hcnt_lt, Nat.mod_eq_of_lt (by omega : 488 < 2 ^ 64),
        Nat.mod_eq_of_lt hprod_lt, Nat.mod_eq_of_lt (by omega : 488 * count < 2 ^ 64), Nat.mul_comm]
  · intro r hr
    dsimp only [e1, execInstrBr]; rw [CheckBits.getReg_setPC, CheckBits.getReg_setReg_ne _ _ _ _ hr]
  · intro oracle f
    unfold EvalCharge
    exact eval_step_cyc oracle s e1 _ 4 f (Check.fetch_entryInstrs 0 (by decide) s hpc) (CheckBits.ord_mul s _ _ _) entry_cyc_0

private theorem entry_bltu_nt_step (e1 : MachineState) (count proofLen : Nat)
    (pe1 : e1.pc = wordPC 2)
    (h6 : e1.getReg .x6 = BitVec.ofNat 64 (488 * count))
    (h17 : e1.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hcnt_le : count ≤ LENGTH) (hpl_lt : proofLen < 2 ^ 64)
    (hge : 488 * count ≤ proofLen) :
    ∃ e2 : MachineState, e2.pc = wordPC 3 ∧
      (∀ r, e2.getReg r = e1.getReg r) ∧
      e2.mem = e1.mem ∧
      (∀ oracle f, EvalCharge oracle e1 e2 (1 + f) f 1) := by
  have hprod_lt : 488 * count < 2 ^ 64 := by unfold LENGTH LOG_LENGTH at hcnt_le; omega
  have hntake : ¬ ((e1.getReg .x17).ult (e1.getReg .x6) = true) := by
    rw [h17, h6, BitVec.ult_eq_decide]
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpl_lt, Nat.mod_eq_of_lt hprod_lt]
    exact Nat.not_lt.mpr hge
  let e2 := execInstrBr e1 (.BLTU .x17 .x6 (BitVec.ofNat 13 1448))
  refine ⟨e2, by dsimp only [e2, execInstrBr]; rw [ite_eq_right hntake, CheckBits.pc_setPC, pe1, CheckBits.wordPC_add4],
    fun r => by dsimp only [e2, execInstrBr]; rw [ite_eq_right hntake, CheckBits.getReg_setPC],
    mem_bltu_nt e1 _ _ _ hntake, fun oracle f => ?_⟩
  unfold EvalCharge
  exact eval_step_cyc oracle e1 e2 _ 1 f (Check.fetch_entryInstrs 1 (by decide) e1 pe1)
    (CheckBits.ord_bltu e1 _ _ _) (entry_cyc_pos 1 (by decide) (by decide))

theorem entry_reject_run (oracle : Oracle) (s : MachineState) (count proofLen fuel : Nat)
    (hpc : s.pc = wordPC 1)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 488)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 count)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hcnt_le : count ≤ LENGTH) (hpl_lt : proofLen < 2 ^ 64)
    (hlt : proofLen < 488 * count) :
    ∃ ex : Execution,
      checkEvaluation oracle (recordRows (execute cimg (5 + fuel) s false)) = ((ex, []), 0) ∧
      ex.exit = .failure ∧ ex.cycles ≤ 8 ∧ ex.oracleCalls = 0 := by
  have hprod_lt : 488 * count < 2 ^ 64 := by unfold LENGTH LOG_LENGTH at hcnt_le; omega
  obtain ⟨e1, pe1, h1_6, h1k, _, h1ex⟩ := entry_mul_step s count hpc hx6 hx16 hcnt_le
  have htake : (e1.getReg .x17).ult (e1.getReg .x6) = true := by
    rw [h1k .x17 (by decide), hx17, h1_6, BitVec.ult_eq_decide]
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpl_lt, Nat.mod_eq_of_lt hprod_lt]
    exact hlt
  let e2 := execInstrBr e1 (.BLTU .x17 .x6 (BitVec.ofNat 13 1448))
  have pe2 : e2.pc = wordPC 364 := by
    dsimp only [e2, execInstrBr]; rw [ite_eq_left htake, CheckBits.pc_setPC, pe1]; exact br_2_364
  obtain ⟨t, ht⟩ := CheckFrontier.reject_364_run oracle e2 fuel pe2
  have h2ex : EvalCharge oracle e1 e2 (1 + (3 + fuel)) (3 + fuel) 1 := by
    unfold EvalCharge
    exact eval_step_cyc oracle e1 e2 _ 1 (3 + fuel) (Check.fetch_entryInstrs 1 (by decide) e1 pe1)
      (CheckBits.ord_bltu e1 _ _ _) (entry_cyc_pos 1 (by decide) (by decide))
  have h12 := eval_charge_trans_ec oracle s e1 e2 (5 + fuel) (4 + fuel) (3 + fuel) 4 1
    (by rw [show 5 + fuel = 1 + (4 + fuel) from Nat.add_assoc 1 4 fuel]; exact h1ex oracle (4 + fuel))
    (by rw [show 4 + fuel = 1 + (3 + fuel) from Nat.add_assoc 1 3 fuel]; exact h2ex)
  refine ⟨⟨.failure, t, 8, 0⟩, ?_, rfl, Nat.le_refl 8, rfl⟩
  unfold EvalCharge at h12
  dsimp only at h12
  rw [h12, ht]; rfl

theorem entry_empty_run (oracle : Oracle) (s : MachineState) (count proofLen fuel : Nat)
    (hpc : s.pc = wordPC 1)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 488)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 count)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hcnt_le : count ≤ LENGTH) (hpl_lt : proofLen < 2 ^ 64)
    (hge : 488 * count ≤ proofLen) (hz : count = 0) :
    ∃ ex : Execution,
      checkEvaluation oracle (recordRows (execute cimg (7 + fuel) s false)) = ((ex, []), 0) ∧
      ex.exit = (if proofLen = 0 then .success else .failure) ∧
      ex.cycles ≤ 10 ∧ ex.oracleCalls = 0 := by
  obtain ⟨e1, pe1, h1_6, h1k, _, h1ex⟩ := entry_mul_step s count hpc hx6 hx16 hcnt_le
  obtain ⟨e2, pe2, h2k, _, h2ex⟩ := entry_bltu_nt_step e1 count proofLen pe1 h1_6
    ((h1k .x17 (by decide)).trans hx17) hcnt_le hpl_lt hge
  have h2_16 : e2.getReg .x16 = 0 := by rw [h2k, h1k .x16 (by decide), hx16, hz]; rfl
  have hbeq : (e2.getReg .x16 == e2.getReg .x0) = true := by
    rw [h2_16, show e2.getReg .x0 = 0 by simp [MachineState.getReg]]; rfl
  let e3 := execInstrBr e2 (.BEQ .x16 .x0 (BitVec.ofNat 13 1428))
  have pe3 : e3.pc = wordPC 360 := by
    dsimp only [e3, execInstrBr]; rw [ite_eq_left hbeq, CheckBits.pc_setPC, pe2]; exact br_3_360
  have h3_17 : e3.getReg .x17 = BitVec.ofNat 64 proofLen := by
    dsimp only [e3, execInstrBr]; rw [ite_eq_left hbeq, CheckBits.getReg_setPC, h2k, h1k .x17 (by decide), hx17]
  obtain ⟨ex, hex, hexit, hcyc, hcalls⟩ :=
    CheckFrontier.empty_check_run oracle e3 proofLen fuel pe3 h3_17 hpl_lt
  have h3ex : EvalCharge oracle e2 e3 (1 + (4 + fuel)) (4 + fuel) 1 := by
    unfold EvalCharge
    exact eval_step_cyc oracle e2 e3 _ 1 (4 + fuel) (Check.fetch_entryInstrs 2 (by decide) e2 pe2)
      (CheckBits.ord_beq e2 _ _ _) (entry_cyc_pos 2 (by decide) (by decide))
  have h12 := eval_charge_trans_ec oracle s e1 e2 (7 + fuel) (6 + fuel) (5 + fuel) 4 1
    (by rw [show 7 + fuel = 1 + (6 + fuel) from Nat.add_assoc 1 6 fuel]; exact h1ex oracle (6 + fuel))
    (by rw [show 6 + fuel = 1 + (5 + fuel) from Nat.add_assoc 1 5 fuel]; exact h2ex oracle (5 + fuel))
  have h13 := eval_charge_trans_ec oracle s e2 e3 (7 + fuel) (5 + fuel) (4 + fuel) 5 1 h12
    (by rw [show 5 + fuel = 1 + (4 + fuel) from Nat.add_assoc 1 4 fuel]; exact h3ex)
  refine ⟨ex.charge 6 0, ?_, by simpa [Execution.charge] using hexit,
    by simp only [Execution.charge]; omega, by simp only [Execution.charge]; omega⟩
  unfold EvalCharge at h13
  dsimp only at h13
  rw [h13, hex]

theorem entry_ok_run (oracle : Oracle) (s : MachineState) (count proofLen : Nat)
    (rootPtr idxPtr valPtr proofPtr fuel : Nat)
    (hpc : s.pc = wordPC 1)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 488)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 rootPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 idxPtr)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 valPtr)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 proofPtr)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 count)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 proofLen)
    (hcnt_le : count ≤ LENGTH) (hpl_lt : proofLen < 2 ^ 64)
    (hval_ge : 40 ≤ valPtr) (hval_lt : valPtr < 2 ^ 64) (hend_lt : proofPtr + proofLen < 2 ^ 64)
    (hge : 488 * count ≤ proofLen) (hpos : 1 ≤ count) :
    ∃ t : MachineState,
      t.pc = wordPC 1306 ∧
      t.getReg .x3 = BitVec.ofNat 64 TAG_OFF_BASE ∧
      t.getReg .x4 = BitVec.ofNat 64 SALT_BUF ∧
      t.getReg .x5 = 0 ∧
      t.getReg .x8 = BitVec.ofNat 64 idxPtr ∧
      t.getReg .x9 = BitVec.ofNat 64 rootPtr ∧
      t.getReg .x18 = BitVec.ofNat 64 count ∧
      t.getReg .x19 = BitVec.ofNat 64 (valPtr - 40) ∧
      t.getReg .x20 = BitVec.ofNat 64 QUART_BASE ∧
      t.getReg .x21 = BitVec.ofNat 64 proofPtr ∧
      t.getReg .x22 = BitVec.ofNat 64 (proofPtr + proofLen) ∧
      t.getReg .x23 = BitVec.ofNat 64 OUT_BUF ∧
      t.getReg .x24 = BitVec.ofNat 64 PAIR_BUF ∧
      t.getReg .x25 = BitVec.ofNat 64 NODE_BUF ∧
      t.getReg .x26 = BitVec.ofNat 64 MARK_BUF ∧
      t.getReg .x27 = BitVec.ofNat 64 256 ∧
      t.getReg .x15 = BitVec.ofNat 64 proofPtr ∧
      t.getReg .x16 = BitVec.ofNat 64 count ∧
      t.getReg .x17 = BitVec.ofNat 64 proofLen ∧
      t.getReg .x1 = s.getReg .x1 ∧
      t.mem = s.mem ∧
      EvalCharge oracle s t (22 + fuel) fuel 25 := by
  have hcnt_lt : count < 2 ^ 64 := by unfold LENGTH LOG_LENGTH at hcnt_le; omega
  obtain ⟨e1, pe1, h1_6, h1k, h1m, h1ex⟩ := entry_mul_step s count hpc hx6 hx16 hcnt_le
  obtain ⟨e2, pe2, h2k, h2m, h2ex⟩ := entry_bltu_nt_step e1 count proofLen pe1 h1_6
    ((h1k .x17 (by decide)).trans hx17) hcnt_le hpl_lt hge
  have hnb : ¬ ((e2.getReg .x16 == e2.getReg .x0) = true) := by
    rw [h2k, h1k .x16 (by decide), hx16, show e2.getReg .x0 = 0 by simp [MachineState.getReg]]
    simp only [beq_iff_eq]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt_lt] at ht
    change count = 0 at ht
    omega
  let e3 := execInstrBr e2 (.BEQ .x16 .x0 (BitVec.ofNat 13 1428))
  have pe3 : e3.pc = wordPC 4 := by
    dsimp only [e3, execInstrBr]; rw [ite_eq_right hnb, CheckBits.pc_setPC, pe2, CheckBits.wordPC_add4]
  have h3k : ∀ r, r ≠ .x6 → e3.getReg r = s.getReg r := fun r hr => by
    have h3 : e3.getReg r = e2.getReg r := by dsimp only [e3, execInstrBr]; rw [ite_eq_right hnb, CheckBits.getReg_setPC]
    exact h3.trans ((h2k r).trans (h1k r hr))
  have h3m : e3.mem = s.mem := by rw [mem_beq_nt e2 _ _ _ hnb, h2m, h1m]
  have h3ex : ∀ f, EvalCharge oracle s e3 (f + 3) f 6 := fun f => by
    have hx : EvalCharge oracle e2 e3 (f + 1) f 1 := by
      unfold EvalCharge
      rw [Nat.add_comm f 1]
      exact eval_step_cyc oracle e2 e3 _ 1 f (Check.fetch_entryInstrs 2 (by decide) e2 pe2)
        (CheckBits.ord_beq e2 _ _ _) (entry_cyc_pos 2 (by decide) (by decide))
    have h1' : EvalCharge oracle s e1 (f + 3) (f + 2) 4 := by
      have t := h1ex oracle (f + 2); rwa [Nat.add_comm 1 (f + 2)] at t
    have h2' : EvalCharge oracle e1 e2 (f + 2) (f + 1) 1 := by
      have t := h2ex oracle (f + 1); rwa [Nat.add_comm 1 (f + 1)] at t
    have h12 := eval_charge_trans_ec oracle s e1 e2 (f + 3) (f + 2) (f + 1) 4 1 h1' h2'
    exact eval_charge_trans_ec oracle s e2 e3 (f + 3) (f + 1) f 5 1 h12 hx
  obtain ⟨e9, pe9, h9_8, h9_9, h9_18, h9_19, h9_20, h9_21, h9_15, h9_16, h9_17, h9_1, h9m, h9ex⟩ := entry_4_10 oracle e3 pe3
  obtain ⟨e15, pe15, h15_22, h15_23, h15_24, h15_25, h15_26, h15k, h15m, h15ex⟩ := entry_10_16 oracle e9 pe9
  obtain ⟨e22, pe22, h22_27, h22_4, h22_3, h22_5, h22k, h22m, h22ex⟩ := entry_16_22 oracle e15 pe15
  have hall : ∀ r, r ≠ .x27 → r ≠ .x4 → r ≠ .x3 → r ≠ .x5 →
      r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → r ≠ .x26 → e22.getReg r = e9.getReg r :=
    fun r a1 a2 a3 a4 b1 b2 b3 b4 b5 => (h22k r a1 a2 a3 a4).trans (h15k r b1 b2 b3 b4 b5)
  refine ⟨e22, pe22, h22_3, h22_4, h22_5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h22_27, ?_, ?_, ?_,
    by rw [hall .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h9_1, h3k _ (by decide)],
    by rw [h22m, h15m, h9m, h3m], ?_⟩
  · rw [hall .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h9_8, h3k _ (by decide), hx13]
  · rw [hall .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h9_9, h3k _ (by decide), hx11]
  · rw [hall .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h9_18, h3k _ (by decide), hx16]
  · rw [hall .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h9_19, h3k _ (by decide), hx14]
    apply BitVec.eq_of_toNat_eq
    have hsum : valPtr + (2 ^ 64 - 40) = 2 ^ 64 + (valPtr - 40) := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hval_lt,
        Nat.mod_eq_of_lt (show 2 ^ 64 - 40 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show valPtr - 40 < 2 ^ 64 by omega),
        hsum, Nat.add_mod_left,
        Nat.mod_eq_of_lt (show valPtr - 40 < 2 ^ 64 by omega)]
  · rw [hall .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h9_20]
  · rw [hall .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h9_21, h3k _ (by decide), hx15]
  · rw [h22k _ (by decide) (by decide) (by decide) (by decide), h15_22, h9_15, h9_17, h3k _ (by decide), h3k _ (by decide), hx15, hx17]
    exact (BitVec.ofNat_add proofPtr proofLen).symm
  · rw [h22k _ (by decide) (by decide) (by decide) (by decide), h15_23]
  · rw [h22k _ (by decide) (by decide) (by decide) (by decide), h15_24]
  · rw [h22k _ (by decide) (by decide) (by decide) (by decide), h15_25]
  · rw [h22k _ (by decide) (by decide) (by decide) (by decide), h15_26]
  · rw [hall .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h9_15, h3k _ (by decide), hx15]
  · rw [hall .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h9_16, h3k _ (by decide), hx16]
  · rw [hall .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h9_17, h3k _ (by decide), hx17]
  · have c1 := eval_charge_trans_ec oracle e9 e15 e22 (fuel + 13) (fuel + 7) fuel 6 7 (by rw [← Nat.add_assoc fuel 7 6]; exact h15ex (fuel + 7)) (h22ex fuel)
    have c2 := eval_charge_trans_ec oracle e3 e9 e22 (fuel + 19) (fuel + 13) fuel 6 13 (by rw [← Nat.add_assoc fuel 13 6]; exact h9ex (fuel + 13)) c1
    have c3 := eval_charge_trans_ec oracle s e3 e22 (fuel + 22) (fuel + 19) fuel 6 19 (by rw [← Nat.add_assoc fuel 19 3]; exact h3ex (fuel + 19)) c2
    rw [Nat.add_comm 22 fuel]
    exact c3

end CommitGolfCandidate.W64C7.CheckCompose
