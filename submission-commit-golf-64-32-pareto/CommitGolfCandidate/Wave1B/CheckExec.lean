import CommitGolfCandidate.Wave1B.CheckCode
import CommitGolfCandidate.Wave1B.Step
import CommitGolfCandidate.Wave1B.BinarySpec
import CommitGolfCandidate.C18.Machines
import CommitGolfCandidate.C18.Conflict
import CommitGolfCandidate.C20A.Store

/-! # Wave 1B checker execution, query bound, replay soundness, and honest completeness

Symbolically executes `Artifact.submission.image .check` (`checkImg`) once over `traceExec`,
establishing all four checker contract obligations:
- `check_terminates : CheckTerminates Artifact.submission`
- `check_calls : (checkObservation Artifact.submission o x).2 ≤ 100 * x.positions.card`
- `accepted_trace : AcceptedTrace Artifact.submission`
- `honest_accepted : HonestAccepted Artifact.submission`

Pair-merged salt (RANDOM(32) per leaf pair): the leaf block dispatches on the index parity at
`pc = 17 → 1401`.  Even leaves run the unchanged ef59 window (`C18.inputEven`, salt in the last 16
window bytes); odd leaves run the appended code `1405..1462`, which builds `C18.inputOdd` (salt in
the first 16 bytes, `q = C(values[192:256])`, `r = C(values[128:192])`) in the same scratch
`[256, 456)` and rejoins the shared permutation tail at `pc = 80` with the fold word in `x28`.
Both parities make `2` compressions and `1` permutation; the per-position bound is `489` steps. -/

namespace Wave1B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedParent GradedParent.C8 GradedParent.C18Machine GradedParent.C2.T.Rows
open GradedTwoPermutation.Checker GradedTwoPermutation.Sampling
open GradedTwoPermutation.Sampling.C18 GradedTwoPermutation.Sampling.Wave1B
open C19B C20A

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

private theorem getReg_x0 (s : MachineState) : s.getReg .x0 = 0 := rfl

private theorem rd_congr {m₁ m₂ : Mem} (a w : Nat)
    (h : ∀ k, 8 * a ≤ k → k < 8 * a + w → m₁ k = m₂ k) :
    rd m₁ a w = rd m₂ a w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_rd m₁ a hj, bit_rd m₂ a hj]
  exact h _ (by omega) (by omega)

/-! ### Fuel-monotone `TraceProp` combinators -/

private def TraceProp (o : Oracle) (needed : Nat) (s : MachineState)
    (P : Exit → List PublicRow → Nat → Prop) : Prop :=
  ∀ f, needed ≤ f → let r := traceExec o checkImg f s; P r.1.1.exit r.1.2 r.2

private theorem trace_mono {o : Oracle} {n1 n2 : Nat} {s : MachineState}
    {P : Exit → List PublicRow → Nat → Prop}
    (hle : n1 ≤ n2) (h : TraceProp o n1 s P) : TraceProp o n2 s P :=
  fun f hf => h f (le_trans hle hf)

private theorem trace_weaken {o : Oracle} {needed : Nat} {s : MachineState}
    {P Q : Exit → List PublicRow → Nat → Prop}
    (h : TraceProp o needed s P) (hw : ∀ ex rs cs, P ex rs cs → Q ex rs cs) :
    TraceProp o needed s Q :=
  fun f hf => let r := h f hf; hw _ _ _ r

private theorem trace_halt {o : Oracle} {pc : Nat} {s : MachineState}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .ECALL) (ht0 : s.getReg .x5 = 1)
    (hp : P (if s.getReg .x10 = 0 then .success else .failure) [] 0) :
    TraceProp o 1 s P := by
  intro f hf
  obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' hf
  have hfe := fetch_check hpc hlt; rw [hi] at hfe
  dsimp only
  rw [traceExec_halt o checkImg f' hfe ht0]
  exact hp

private theorem trace_ord {o : Oracle} {needed pc : Nat} {s t : MachineState} {ins : Instr}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = ins) (hne : ins ≠ .ECALL)
    (hexc : ordinaryStep s (.base ins) = some t)
    (next : TraceProp o needed t P) :
    TraceProp o (needed + 1) s P := by
  intro f hf
  obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' hf
  have hfe := fetch_check hpc hlt; rw [hi] at hfe
  dsimp only
  rw [show f' + (needed + 1) = (f' + needed) + 1 by omega, traceExec_ord o checkImg (f' + needed) hfe hne hexc]
  exact next (f' + needed) (by omega)

private theorem trace_plain {o : Oracle} {needed pc : Nat} {s : MachineState} {ins : Instr}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = ins) (hp : isPlain ins = true) (hm : memAccess s ins = none)
    (next : TraceProp o needed (execInstrBr s ins) P) :
    TraceProp o (needed + 1) s P :=
  trace_ord hpc hlt hi (by cases ins <;> simp_all [isPlain]) (step_nonMem s ins hp hm) next

private theorem trace_plain_next {o : Oracle} {needed pc : Nat} {s : MachineState} {ins : Instr}
    {dst : Reg} {v : Word} {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = ins) (hp : isPlain ins = true) (hm : memAccess s ins = none)
    (hdst : dst ≠ .x0)
    (hexc : execInstrBr s ins = (s.setReg dst v).setPC (s.pc + 4))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = v → (∀ r, r ≠ dst → t.getReg r = s.getReg r) →
      view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P :=
  trace_plain hpc hlt hi hp hm (by
    rw [hexc]
    refine next _ (by change s.pc + 4 = _; rw [hpc, pc_add4]) ?_ ?_ (by cases dst <;> rfl)
    · simp [MachineState.setPC, MachineState.getReg, MachineState.setReg, hdst]
    · intro r hr; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm)

private theorem trace_ADDI {o : Oracle} {needed pc : Nat} {s : MachineState} {dst rs : Reg} {imm : BitVec 12}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .ADDI dst rs imm) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs + signExtend12 imm →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P :=
  trace_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem trace_ADD {o : Oracle} {needed pc : Nat} {s : MachineState} {dst r1 r2 : Reg}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .ADD dst r1 r2) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg r1 + s.getReg r2 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P :=
  trace_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem trace_XOR {o : Oracle} {needed pc : Nat} {s : MachineState} {dst r1 r2 : Reg}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .XOR dst r1 r2) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg r1 ^^^ s.getReg r2 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P :=
  trace_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem trace_ANDI {o : Oracle} {needed pc : Nat} {s : MachineState} {dst rs : Reg} {imm : BitVec 12}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .ANDI dst rs imm) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs &&& signExtend12 imm →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P :=
  trace_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem trace_XORI {o : Oracle} {needed pc : Nat} {s : MachineState} {dst rs : Reg} {imm : BitVec 12}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .XORI dst rs imm) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs ^^^ signExtend12 imm →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P :=
  trace_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem trace_SLLI {o : Oracle} {needed pc : Nat} {s : MachineState} {dst rs : Reg} {sh : BitVec 6}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .SLLI dst rs sh) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs <<< sh.toNat →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P :=
  trace_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem trace_SRLI {o : Oracle} {needed pc : Nat} {s : MachineState} {dst rs : Reg} {sh : BitVec 6}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .SRLI dst rs sh) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg rs >>> sh.toNat →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P :=
  trace_plain_next hpc hlt hi rfl rfl hdst rfl next

private theorem trace_LUI {o : Oracle} {needed pc : Nat} {s : MachineState} {dst : Reg} {imm : BitVec 20}
    {v : Word} {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .LUI dst imm) (hdst : dst ≠ .x0)
    (hv : (imm.zeroExtend 32 <<< 12).signExtend 64 = v)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = v → (∀ r, r ≠ dst → t.getReg r = s.getReg r) →
      view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P :=
  trace_plain_next hpc hlt hi rfl rfl hdst (by subst hv; rfl) next

private theorem trace_LD {o : Oracle} {needed pc : Nat} {s : MachineState} {dst rs : Reg} {u : BitVec 12}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .LD dst rs u) (hdst : dst ≠ .x0)
    (hal : (s.getReg rs + signExtend12 u).toNat % 8 = 0)
    (hhi : (s.getReg rs + signExtend12 u).toNat + 8 ≤ 68719476736)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = rd (view s) (s.getReg rs + signExtend12 u).toNat 64 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P :=
  trace_ord hpc hlt hi (by simp) (step_LD s dst rs u hal hhi)
    (next _ (by rw [exec_LD_pc, hpc, pc_add4])
      (exec_LD_getReg_self s dst rs u hdst hal hhi)
      (fun r hr => exec_LD_getReg_ne s dst rs r u hr)
      (exec_LD_view s dst rs u))

private theorem trace_SD {o : Oracle} {needed pc : Nat} {s : MachineState} {base val : Reg} {u : BitVec 12}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .SD base val u)
    (hal : (s.getReg base + signExtend12 u).toNat % 8 = 0)
    (hhi : (s.getReg base + signExtend12 u).toNat + 8 ≤ 68719476736)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) →
      view t = put (view s) (s.getReg base + signExtend12 u).toNat (s.getReg val) →
      TraceProp o needed t P) :
    TraceProp o (needed + 1) s P :=
  trace_ord hpc hlt hi (by simp) (step_SD s base val u hal hhi)
    (next _ (by rw [exec_SD_pc, hpc, pc_add4])
      (fun r => exec_SD_getReg s base val u r)
      (exec_SD_view s base val u hal hhi))

private theorem trace_SH {o : Oracle} {needed pc : Nat} {s : MachineState} {base val : Reg} {u : BitVec 12}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .SH base val u)
    (hal : (s.getReg base + signExtend12 u).toNat % 2 = 0)
    (hhi : (s.getReg base + signExtend12 u).toNat + 2 ≤ 68719476736)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) →
      view t = put (view s) (s.getReg base + signExtend12 u).toNat ((s.getReg val).truncate 16) →
      TraceProp o needed t P) :
    TraceProp o (needed + 1) s P :=
  trace_ord hpc hlt hi (by simp) (step_SH s base val u hal hhi)
    (next _ (by rw [exec_SH_pc, hpc, pc_add4])
      (fun r => exec_SH_getReg s base val u r)
      (exec_SH_view s base val u hal hhi))

private theorem trace_BEQ_true {o : Oracle} {needed pc target : Nat} {s : MachineState} {r1 r2 : Reg}
    {imm : BitVec 13} {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .BEQ r1 r2 imm) (heq : s.getReg r1 = s.getReg r2)
    (ht : BitVec.ofNat 64 (4096 + 4 * pc) + imm.signExtend 64 = BitVec.ofNat 64 (4096 + 4 * target))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * target) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P := by
  have hexc : execInstrBr s (.BEQ r1 r2 imm) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target)) := by
    simp only [execInstrBr, heq, beq_self_eq_true, ite_true, hpc]
    change s.setPC (BitVec.ofNat 64 (4096 + 4 * pc) + imm.signExtend 64) = _
    rw [ht]
  exact trace_plain hpc hlt hi rfl rfl (by rw [hexc]; exact next _ rfl (fun _ => rfl) rfl)

private theorem trace_BEQ_false {o : Oracle} {needed pc : Nat} {s : MachineState} {r1 r2 : Reg}
    {imm : BitVec 13} {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .BEQ r1 r2 imm) (hne : s.getReg r1 ≠ s.getReg r2)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P := by
  have hb : (s.getReg r1 == s.getReg r2) = false := beq_false_of_ne hne
  have hexc : execInstrBr s (.BEQ r1 r2 imm) = s.setPC (s.pc + 4) := by
    simp only [execInstrBr, hb, Bool.false_eq_true, ite_false]
  exact trace_plain hpc hlt hi rfl rfl (by
    rw [hexc]; exact next _ (by change s.pc + 4 = _; rw [hpc, pc_add4]) (fun _ => rfl) rfl)

private theorem trace_BNE_true {o : Oracle} {needed pc target : Nat} {s : MachineState} {r1 r2 : Reg}
    {imm : BitVec 13} {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .BNE r1 r2 imm) (hne : s.getReg r1 ≠ s.getReg r2)
    (ht : BitVec.ofNat 64 (4096 + 4 * pc) + imm.signExtend 64 = BitVec.ofNat 64 (4096 + 4 * target))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * target) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P := by
  have hb : (s.getReg r1 != s.getReg r2) = true := bne_iff_ne.mpr hne
  have hexc : execInstrBr s (.BNE r1 r2 imm) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target)) := by
    simp only [execInstrBr, hb, ite_true, hpc]
    change s.setPC (BitVec.ofNat 64 (4096 + 4 * pc) + imm.signExtend 64) = _
    rw [ht]
  exact trace_plain hpc hlt hi rfl rfl (by rw [hexc]; exact next _ rfl (fun _ => rfl) rfl)

private theorem trace_BNE_false {o : Oracle} {needed pc : Nat} {s : MachineState} {r1 r2 : Reg}
    {imm : BitVec 13} {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .BNE r1 r2 imm) (heq : s.getReg r1 = s.getReg r2)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P := by
  have hb : (s.getReg r1 != s.getReg r2) = false := by simp [heq]
  have hexc : execInstrBr s (.BNE r1 r2 imm) = s.setPC (s.pc + 4) := by
    simp only [execInstrBr, hb, Bool.false_eq_true, ite_false]
  exact trace_plain hpc hlt hi rfl rfl (by
    rw [hexc]; exact next _ (by change s.pc + 4 = _; rw [hpc, pc_add4]) (fun _ => rfl) rfl)

private theorem trace_BLTU_true {o : Oracle} {needed pc target : Nat} {s : MachineState} {r1 r2 : Reg}
    {imm : BitVec 13} {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .BLTU r1 r2 imm) (hltu : (s.getReg r1).toNat < (s.getReg r2).toNat)
    (ht : BitVec.ofNat 64 (4096 + 4 * pc) + imm.signExtend 64 = BitVec.ofNat 64 (4096 + 4 * target))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * target) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P := by
  have hltbv : (s.getReg r1).ult (s.getReg r2) = true := by simp [BitVec.ult, hltu]
  have hexc : execInstrBr s (.BLTU r1 r2 imm) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target)) := by
    simp only [execInstrBr, hltbv, ite_true, hpc]
    unfold signExtend13
    erw [ht]
  exact trace_plain hpc hlt hi rfl rfl (by rw [hexc]; exact next _ rfl (fun _ => rfl) rfl)

private theorem trace_JAL0 {o : Oracle} {needed pc target : Nat} {s : MachineState}
    {imm : BitVec 21} {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .JAL .x0 imm)
    (ht : BitVec.ofNat 64 (4096 + 4 * pc) + imm.signExtend 64 = BitVec.ofNat 64 (4096 + 4 * target))
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * target) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P := by
  have hexc : execInstrBr s (.JAL .x0 imm) = (s.setReg .x0 (s.pc + 4)).setPC (BitVec.ofNat 64 (4096 + 4 * target)) := by
    simp only [execInstrBr, hpc]
    change (s.setReg .x0 _).setPC (BitVec.ofNat 64 (4096 + 4 * pc) + imm.signExtend 64) = _
    rw [ht]
  exact trace_plain hpc hlt hi rfl rfl (by
    rw [hexc]
    refine next _ rfl (fun r => ?_) rfl
    by_cases hr : r = .x0
    · subst r; rfl
    · exact MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr h.symm))

private theorem traceExec_comp_step (o : Oracle) (im : Image) (f : Nat) {s : MachineState}
    (hf : fetch im s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0)
    {inp : BitVec 512} (hq : oracleInput s = some (.inl inp)) :
    traceExec o im (f + 1) s =
      (((traceExec o im f (writeOracleAnswer s (s.getReg .x12) (.inl inp) (o.compression inp))).1.1.charge
          (oracleCycles (.inl inp)) 1,
        .compression inp (o.compression inp) ::
          (traceExec o im f (writeOracleAnswer s (s.getReg .x12) (.inl inp) (o.compression inp))).1.2),
       1 + (traceExec o im f (writeOracleAnswer s (s.getReg .x12) (.inl inp) (o.compression inp))).2) := by
  rw [traceExec_oracle o im f hf ht0 hq]
  rfl

private theorem traceExec_perm_step (o : Oracle) (im : Image) (f : Nat) {s : MachineState}
    (hf : fetch im s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0)
    {inp : BitVec 1600} (hq : oracleInput s = some (.inr (.inl inp))) :
    traceExec o im (f + 1) s =
      (((traceExec o im f (writeOracleAnswer s (s.getReg .x12) (.inr (.inl inp)) (o.permutation inp))).1.1.charge
          (oracleCycles (.inr (.inl inp))) 1,
        .permutation inp (o.permutation inp) ::
          (traceExec o im f (writeOracleAnswer s (s.getReg .x12) (.inr (.inl inp)) (o.permutation inp))).1.2),
       1 + (traceExec o im f (writeOracleAnswer s (s.getReg .x12) (.inr (.inl inp)) (o.permutation inp))).2) := by
  rw [traceExec_oracle o im f hf ht0 hq]
  rfl

private theorem trace_comp {o : Oracle} {needed pc : Nat} {s : MachineState}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .ECALL) (ht0 : s.getReg .x5 = 0)
    (hk : s.getReg .x13 = 0) (hlen : s.getReg .x11 = 64)
    (ha0 : (s.getReg .x10).toNat % 8 = 0) (ha2 : (s.getReg .x12).toNat % 8 = 0)
    (hb0 : (s.getReg .x10).toNat + 64 ≤ 68719476736)
    (hb2 : (s.getReg .x12).toNat + 32 ≤ 68719476736)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) →
      view t = put (view s) (s.getReg .x12).toNat
        (o.compression (rd (view s) (s.getReg .x10).toNat 512)) →
      let inp := rd (view s) (s.getReg .x10).toNat 512
      TraceProp o needed t (fun ex rs cs =>
        P ex (.compression inp (o.compression inp) :: rs) (1 + cs))) :
    TraceProp o (needed + 1) s P := by
  intro f hf
  obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' hf
  have hfe := fetch_check hpc hlt; rw [hi] at hfe
  have hq := oracleInput_comp s hk hlen ha0 ha2 hb0 hb2
  have hvw : view (writeOracleAnswer s (s.getReg .x12) (.inl (rd (view s) (s.getReg .x10).toNat 512))
      (o.compression (rd (view s) (s.getReg .x10).toNat 512))) =
      put (view s) (s.getReg .x12).toNat (o.compression (rd (view s) (s.getReg .x10).toNat 512)) :=
    view_writeOracleAnswer_comp s (s.getReg .x12) _ _ hb2
  have hpc' : (writeOracleAnswer s (s.getReg .x12) (.inl (rd (view s) (s.getReg .x10).toNat 512))
      (o.compression (rd (view s) (s.getReg .x10).toNat 512))).pc =
      BitVec.ofNat 64 (4096 + 4 * (pc + 1)) := by
    unfold writeOracleAnswer writeBits
    rw [show ∀ (m : MachineState) (p : Word), (m.setPC p).pc = p from fun _ _ => rfl, hpc, pc_add4]
  have hnext := next _ hpc' (fun r => writeBits_register s (s.getReg .x12) _ r) hvw (f' + needed) (by omega)
  change P (traceExec o checkImg (f' + (needed + 1)) s).1.1.exit
    (traceExec o checkImg (f' + (needed + 1)) s).1.2
    (traceExec o checkImg (f' + (needed + 1)) s).2
  rw [show f' + (needed + 1) = (f' + needed) + 1 by omega,
    traceExec_comp_step o checkImg (f' + needed) hfe ht0 hq]
  exact hnext

private theorem trace_fwdPerm {o : Oracle} {needed pc : Nat} {s : MachineState}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .ECALL) (ht0 : s.getReg .x5 = 0)
    (hk : s.getReg .x13 = 1) (hlen : s.getReg .x11 = 200)
    (ha0 : (s.getReg .x10).toNat % 8 = 0) (ha2 : (s.getReg .x12).toNat % 8 = 0)
    (hb0 : (s.getReg .x10).toNat + 200 ≤ 68719476736)
    (hb2 : (s.getReg .x12).toNat + 200 ≤ 68719476736)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) →
      view t = put (view s) (s.getReg .x12).toNat
        (o.permutation (rd (view s) (s.getReg .x10).toNat 1600)) →
      let inp := rd (view s) (s.getReg .x10).toNat 1600
      TraceProp o needed t (fun ex rs cs =>
        P ex (.permutation inp (o.permutation inp) :: rs) (1 + cs))) :
    TraceProp o (needed + 1) s P := by
  intro f hf
  obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' hf
  have hfe := fetch_check hpc hlt; rw [hi] at hfe
  have hq := oracleInput_perm s hk hlen ha0 ha2 hb0 hb2
  have hvw : view (writeOracleAnswer s (s.getReg .x12) (.inr (.inl (rd (view s) (s.getReg .x10).toNat 1600)))
      (o.permutation (rd (view s) (s.getReg .x10).toNat 1600))) =
      put (view s) (s.getReg .x12).toNat (o.permutation (rd (view s) (s.getReg .x10).toNat 1600)) :=
    view_writeOracleAnswer_perm s (s.getReg .x12) _ _ hb2
  have hpc' : (writeOracleAnswer s (s.getReg .x12) (.inr (.inl (rd (view s) (s.getReg .x10).toNat 1600)))
      (o.permutation (rd (view s) (s.getReg .x10).toNat 1600))).pc =
      BitVec.ofNat 64 (4096 + 4 * (pc + 1)) := by
    unfold writeOracleAnswer writeBits
    rw [show ∀ (m : MachineState) (p : Word), (m.setPC p).pc = p from fun _ _ => rfl, hpc, pc_add4]
  have hnext := next _ hpc' (fun r => writeBits_register s (s.getReg .x12) _ r) hvw (f' + needed) (by omega)
  change P (traceExec o checkImg (f' + (needed + 1)) s).1.1.exit
    (traceExec o checkImg (f' + (needed + 1)) s).1.2
    (traceExec o checkImg (f' + (needed + 1)) s).2
  rw [show f' + (needed + 1) = (f' + needed) + 1 by omega,
    traceExec_perm_step o checkImg (f' + needed) hfe ht0 hq]
  exact hnext

/-! ### Generic word-copy combinators (`copyWords`, `copy4`) -/

private theorem trace_copyPair {o : Oracle} {needed pc : Nat} {s : MachineState} {srcReg dstBase : Reg}
    {srcOff dstOff : Nat} {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 1 < 1463)
    (hi0 : checkExpected pc = .LD .x1 srcReg (BitVec.ofNat 12 srcOff))
    (hi1 : checkExpected (pc + 1) = .SD dstBase .x1 (BitVec.ofNat 12 dstOff))
    (hs12 : srcOff < 2048) (hd12 : dstOff < 2048)
    (hsal : ((s.getReg srcReg).toNat + srcOff) % 8 = 0)
    (hshi : (s.getReg srcReg).toNat + srcOff + 8 ≤ 68719476736)
    (hdal : ((s.getReg dstBase).toNat + dstOff) % 8 = 0)
    (hdhi : (s.getReg dstBase).toNat + dstOff + 8 ≤ 68719476736)
    (hneSrc : srcReg ≠ .x1) (hneDst : dstBase ≠ .x1)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 2)) →
      (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) →
      view t = put (view s) ((s.getReg dstBase).toNat + dstOff)
        (rd (view s) ((s.getReg srcReg).toNat + srcOff) 64) →
      TraceProp o needed t P) :
    TraceProp o (needed + 2) s P := by
  have hsa : (s.getReg srcReg + signExtend12 (BitVec.ofNat 12 srcOff)).toNat =
      (s.getReg srcReg).toNat + srcOff := by
    rw [add_ofNat_small_w _ srcOff hs12, word_toNat_of_lt _ (by omega)]
  rw [show needed + 2 = (needed + 1) + 1 by omega]
  refine trace_LD hpc (by omega) hi0 (by decide) (by rw [hsa]; exact hsal) (by rw [hsa]; exact hshi) ?_
  intro s1 hpc1 hx1 hreg1 hv1
  have hda : (s1.getReg dstBase + signExtend12 (BitVec.ofNat 12 dstOff)).toNat =
      (s.getReg dstBase).toNat + dstOff := by
    rw [hreg1 dstBase hneDst, add_ofNat_small_w _ dstOff hd12, word_toNat_of_lt _ (by omega)]
  refine trace_SD hpc1 (by omega) hi1 (by rw [hda]; exact hdal) (by rw [hda]; exact hdhi) ?_
  intro s2 hpc2 hreg2 hv2
  refine next s2 (by rw [hpc2]; try (exact congrArg (BitVec.ofNat 64) (by omega)))
    (fun r hr => (hreg2 r).trans (hreg1 r hr)) ?_
  rw [hv2, hda, hx1, hsa, hv1]

private theorem trace_copyWords {o : Oracle} (n : Nat) {needed pc : Nat} {s : MachineState}
    {srcReg dstBase : Reg} {srcOff dstOff : Nat} {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 2 * n ≤ 1463)
    (hcode : ∀ q < n,
      checkExpected (pc + 2 * q) = .LD .x1 srcReg (BitVec.ofNat 12 (srcOff + 8 * q)) ∧
      checkExpected (pc + 2 * q + 1) = .SD dstBase .x1 (BitVec.ofNat 12 (dstOff + 8 * q)))
    (hs12 : srcOff + 8 * n ≤ 2048) (hd12 : dstOff + 8 * n ≤ 2048)
    (hsal : ((s.getReg srcReg).toNat + srcOff) % 8 = 0)
    (hshi : (s.getReg srcReg).toNat + srcOff + 8 * n ≤ 68719476736)
    (hdal : ((s.getReg dstBase).toNat + dstOff) % 8 = 0)
    (hdhi : (s.getReg dstBase).toNat + dstOff + 8 * n ≤ 68719476736)
    (hdis : (s.getReg dstBase).toNat + dstOff + 8 * n ≤ (s.getReg srcReg).toNat + srcOff ∨
      (s.getReg srcReg).toNat + srcOff + 8 * n ≤ (s.getReg dstBase).toNat + dstOff)
    (hneSrc : srcReg ≠ .x1) (hneDst : dstBase ≠ .x1)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 2 * n)) →
      (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * ((s.getReg dstBase).toNat + dstOff) ∨
          8 * ((s.getReg dstBase).toNat + dstOff + 8 * n) ≤ k → view t k = view s k) →
      rd (view t) ((s.getReg dstBase).toNat + dstOff) (64 * n) =
        rd (view s) ((s.getReg srcReg).toNat + srcOff) (64 * n) →
      TraceProp o needed t P) :
    TraceProp o (needed + 2 * n) s P := by
  induction n generalizing pc srcOff dstOff s with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at hpc next ⊢
    exact next s hpc (fun _ _ => rfl) (fun _ _ => rfl) (by apply BitVec.eq_of_getLsbD_eq; intro j hj; omega)
  | succ k ih =>
    rw [show needed + 2 * (k + 1) = (needed + 2 * k) + 2 by omega]
    have hc0 := hcode 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at hc0
    refine trace_copyPair hpc (by omega) hc0.1 hc0.2 (by omega) (by omega) hsal (by omega) hdal (by omega)
      hneSrc hneDst ?_
    intro s1 hpc1 hreg1 hv1
    have hsrc1 : (s1.getReg srcReg).toNat = (s.getReg srcReg).toNat := congrArg BitVec.toNat (hreg1 srcReg hneSrc)
    have hdst1 : (s1.getReg dstBase).toNat = (s.getReg dstBase).toNat := congrArg BitVec.toNat (hreg1 dstBase hneDst)
    have hdis' : (s1.getReg dstBase).toNat + (dstOff + 8) + 8 * k ≤ (s1.getReg srcReg).toNat + (srcOff + 8) ∨
        (s1.getReg srcReg).toNat + (srcOff + 8) + 8 * k ≤ (s1.getReg dstBase).toNat + (dstOff + 8) := by
      rw [hsrc1, hdst1]; omega
    refine ih hpc1 (by omega) (fun q hq => by
        have hcq := hcode (q + 1) (by omega)
        rw [show pc + 2 + 2 * q = pc + 2 * (q + 1) by omega,
          show srcOff + 8 + 8 * q = srcOff + 8 * (q + 1) by omega,
          show dstOff + 8 + 8 * q = dstOff + 8 * (q + 1) by omega]
        exact hcq)
      (by omega) (by omega) (by rw [hsrc1]; omega) (by rw [hsrc1]; omega)
      (by rw [hdst1]; omega) (by rw [hdst1]; omega) hdis' ?_
    intro t hpt hreg_t hvt_dis hvt_rd
    rw [hdst1] at hvt_dis
    rw [hsrc1, hdst1] at hvt_rd
    refine next t (by rw [hpt]; exact congrArg (BitVec.ofNat 64) (by omega))
      (fun r hr => (hreg_t r hr).trans (hreg1 r hr)) ?_ ?_
    · intro b hb
      rw [hvt_dis b (by omega), hv1, put, ite_eq_right (by omega)]
    · rw [show 64 * (k + 1) = 64 * k + 8 * 8 by omega,
        concatRead (view t) ((s.getReg dstBase).toNat + dstOff) 8 (64 * k),
        concatRead (view s) ((s.getReg srcReg).toNat + srcOff) 8 (64 * k),
        show (s.getReg dstBase).toNat + dstOff + 8 = (s.getReg dstBase).toNat + (dstOff + 8) by omega,
        show (s.getReg srcReg).toNat + srcOff + 8 = (s.getReg srcReg).toNat + (srcOff + 8) by omega,
        hvt_rd]
      have hd0 : rd (view t) ((s.getReg dstBase).toNat + dstOff) 64 =
          rd (view s) ((s.getReg srcReg).toNat + srcOff) 64 := by
        have hc : rd (view t) ((s.getReg dstBase).toNat + dstOff) 64 =
            rd (view s1) ((s.getReg dstBase).toNat + dstOff) 64 :=
          rd_congr _ _ (fun b hb1 hb2 => hvt_dis b (Or.inl (by omega)))
        rw [hc, hv1, selfRead]
      have htail : rd (view s1) ((s.getReg srcReg).toNat + (srcOff + 8)) (64 * k) =
          rd (view s) ((s.getReg srcReg).toNat + (srcOff + 8)) (64 * k) :=
        rd_congr _ _ (fun b hb1 hb2 => by
          rw [hv1, put, ite_eq_right (fun h => by rcases hdis with hd | hd <;> omega)])
      rw [hd0, htail]

private theorem trace_copy4 {o : Oracle} {needed pc : Nat} {s : MachineState} {dstBase srcReg : Reg}
    {srcOff dstOff : Nat} {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc + 8 ≤ 1463)
    (hcode : ∀ j < 8, checkExpected (pc + j) = copy4Expected dstBase srcReg srcOff dstOff j)
    (hs12 : srcOff + 32 ≤ 2048) (hd12 : dstOff + 32 ≤ 2048)
    (hsal : ((s.getReg srcReg).toNat + srcOff) % 8 = 0)
    (hshi : (s.getReg srcReg).toNat + srcOff + 32 ≤ 68719476736)
    (hdal : ((s.getReg dstBase).toNat + dstOff) % 8 = 0)
    (hdhi : (s.getReg dstBase).toNat + dstOff + 32 ≤ 68719476736)
    (hdis : (s.getReg dstBase).toNat + dstOff + 32 ≤ (s.getReg srcReg).toNat + srcOff ∨
      (s.getReg srcReg).toNat + srcOff + 32 ≤ (s.getReg dstBase).toNat + dstOff)
    (hneSrc : srcReg ≠ .x1) (hneDst : dstBase ≠ .x1)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 8)) →
      (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) →
      (∀ k, k < 8 * ((s.getReg dstBase).toNat + dstOff) ∨
          8 * ((s.getReg dstBase).toNat + dstOff + 32) ≤ k → view t k = view s k) →
      rd (view t) ((s.getReg dstBase).toNat + dstOff) 256 =
        rd (view s) ((s.getReg srcReg).toNat + srcOff) 256 →
      TraceProp o needed t P) :
    TraceProp o (needed + 8) s P := by
  refine trace_copyWords 4 hpc hlt (fun q hq => ?_) hs12 hd12 hsal hshi hdal hdhi hdis hneSrc hneDst next
  constructor
  · have hq0 := hcode (2 * q) (by omega)
    unfold copy4Expected at hq0
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;> exact hq0
  · have hq1 := hcode (2 * q + 1) (by omega)
    unfold copy4Expected at hq1
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;> exact hq1

/-! ### Bitvector / leaf / Merkle-path bridges -/

private def InputsUntouched (init s : MachineState) : Prop :=
  ∀ k, 8 * 712 ≤ k → view s k = view init k

private theorem inputsUntouched_put {init s t : MachineState} (hm : InputsUntouched init s)
    {lo hi : Nat} (hvt : ∀ k, k < 8 * lo ∨ 8 * hi ≤ k → view t k = view s k)
    (hhi : hi ≤ 712) : InputsUntouched init t := by
  intro k hk
  rw [hvt k (Or.inr (by omega)), hm k hk]

private theorem extractLsb'_append_offset {W : Nat} (e : BitVec W) (lo w1 w2 : Nat) :
    e.extractLsb' (lo + w1) w2 ++ e.extractLsb' lo w1 = e.extractLsb' lo (w2 + w1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]
  by_cases hjw : j < w1
  · simp [hjw]
  · simp only [hjw, ↓reduceIte, decide_eq_true (by omega : j - w1 < w2), Bool.true_and]
    congr 1; omega

private theorem packDigestWords_extract (e : Entry) (base : Nat) :
    packDigestWords (fun k : Fin 4 => e.extractLsb' (64 * (base + k.val)) 64) =
      e.extractLsb' (64 * base) 256 := by
  unfold packDigestWords
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]
  by_cases h64 : j < 64
  · simp [h64]
  · by_cases h128 : j < 128
    · simp [h64, h128, show j - 64 < 64 by omega, show 64 * (base + 1) + (j - 64) = 64 * base + j by omega]
    · by_cases h192 : j < 192
      · simp [h64, h128, h192, show ¬ (j - 64 < 64) by omega, show j - 64 - 64 < 64 by omega,
          show 64 * (base + 2) + (j - 64 - 64) = 64 * base + j by omega]
      · simp [h64, h128, h192, show ¬ (j - 64 < 64) by omega, show ¬ (j - 64 - 64 < 64) by omega,
          show j - 64 - 64 - 64 < 64 by omega, show 64 * (base + 3) + (j - 64 - 64 - 64) = 64 * base + j by omega]

private theorem packWords8_extract (e : Entry) (base : Nat) (hb : base + 8 ≤ 32) :
    packWords8 (fun k => entryWords e ⟨base + k.val, by omega⟩) = e.extractLsb' (64 * base) 512 := by
  have hlo : packDigestWords (fun k : Fin 4 => entryWords e ⟨base + k.val, by omega⟩) =
      e.extractLsb' (64 * base) 256 := packDigestWords_extract e base
  have hhi : packDigestWords (fun k : Fin 4 => entryWords e ⟨base + (k.val + 4), by omega⟩) =
      e.extractLsb' (64 * base + 256) 256 := by
    have hfun : (fun k : Fin 4 => entryWords e ⟨base + (k.val + 4), by omega⟩) =
        (fun k : Fin 4 => entryWords e ⟨(base + 4) + k.val, by omega⟩) := by
      funext k; exact congrArg (entryWords e) (Fin.ext (by dsimp; omega))
    have hhi' : (packDigestWords fun k : Fin 4 => entryWords e ⟨(base + 4) + k.val, by omega⟩) =
        e.extractLsb' (64 * (base + 4)) 256 := packDigestWords_extract e (base + 4)
    rw [hfun, hhi', show 64 * (base + 4) = 64 * base + 256 by omega]
  unfold packWords8
  rw [hhi, hlo]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]
  by_cases hj256 : j < 256
  · simp [hj256]
  · simp [hj256, show j - 256 < 256 by omega, show 64 * base + 256 + (j - 256) = 64 * base + j by omega]

private theorem entry_c3pQInput (e : Entry) :
    c3pQInput (entryWords e) = e.extractLsb' 0 512 := by
  unfold c3pQInput c3pQWords
  simpa using packWords8_extract e 0 (by omega)

private theorem entry_c3pRInput (e : Entry) :
    c3pRInput (entryWords e) = e.extractLsb' 1536 512 := by
  unfold c3pRInput c3pRWords
  exact packWords8_extract e 24 (by omega)

private theorem entry_middle (e : Entry) :
    C18.middle (entryWords e) = e.extractLsb' 512 1024 := by
  unfold C18.middle midB midA
  rw [packWords8_extract e 16 (by omega), packWords8_extract e 8 (by omega),
    show 64 * 16 = 64 * 8 + 512 by omega, extractLsb'_append_offset]

private theorem retained_eq_extract (u : BitVec 256) : retained u = u.extractLsb' 64 176 := by
  unfold retained low240 hi
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.getLsbD_extractLsb', show j < 240 by omega, show 64 + j < 256 by omega, Nat.add_comm]

private theorem feed_eq_extract (u : BitVec 256) : feed u = u.extractLsb' 0 64 := by
  unfold feed low240 lo
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.getLsbD_extractLsb', show j < 240 by omega, show j < 256 by omega]

private theorem low240_eq_extract (u : BitVec 256) : low240 u = u.extractLsb' 0 240 := rfl

private theorem offset_mod_4096 (i : Index) :
    (BitVec.ofNat 64 (416 * ((i.val % 4096) / 2) + 216 * (i.val % 2))).truncate 16 =
      C18.offset i := by
  unfold C18.offset BitVec.truncate
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and, BitVec.getLsbD_ofNat,
    decide_eq_true (by omega : j < 64)]
  have hq : i.val / 2 = 2048 * (i.val / 4096) + (i.val % 4096) / 2 := by omega
  have heq : 416 * (i.val / 2) + 216 * (i.val % 2) =
      (416 * ((i.val % 4096) / 2) + 216 * (i.val % 2)) +
        2 ^ 16 * (13 * (i.val / 4096)) := by
    rw [hq]; omega
  change Nat.testBit _ j = Nat.testBit (416 * (i.val / 2) + 216 * (i.val % 2)) j
  rw [heq]
  have hm16 : ∀ x : Nat, Nat.testBit (x % 2 ^ 16) j = Nat.testBit x j := fun x => by
    change (x % 2 ^ 16).testBit j = x.testBit j
    rw [Nat.testBit_mod_two_pow]
    simp [hj]
  have hmod := Nat.add_mul_mod_self_left
    (416 * ((i.val % 4096) / 2) + 216 * (i.val % 2))
    (2 ^ 16) (13 * (i.val / 4096))
  rw [← hm16 (416 * ((i.val % 4096) / 2) + 216 * (i.val % 2) + 2 ^ 16 * (13 * (i.val / 4096))),
      hmod, hm16]

private theorem xor_low64_words (y : BitVec 256) (f : BitVec 64) :
    (y.extractLsb' 192 64 ++ (y.extractLsb' 128 64 ++ (y.extractLsb' 64 64 ++
      (y.extractLsb' 0 64 ^^^ f)))) = y ^^^ ((0 : BitVec 192) ++ f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [show (0 : BitVec 192) = 0#192 from rfl]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  by_cases h192 : j < 192
  · by_cases h128 : j < 128
    · by_cases h64 : j < 64
      · simp [h192, h128, h64, show j < 256 by omega]
      · simp [h192, h128, h64, show j - 64 < 64 by omega, show j < 256 by omega,
          show 64 + (j - 64) = j by omega]
    · simp [h192, h128, show ¬ (j < 64) by omega, show j - 128 < 64 by omega, show j < 256 by omega,
        show 128 + (j - 128) = j by omega]
  · simp [h192, show ¬ (j < 64) by omega, show j - 192 < 64 by omega, show j < 256 by omega,
      show 192 + (j - 192) = j by omega]

private theorem eq_of_four_words (a b : Digest)
    (h0 : a.extractLsb' 0 64 = b.extractLsb' 0 64)
    (h1 : a.extractLsb' 64 64 = b.extractLsb' 64 64)
    (h2 : a.extractLsb' 128 64 = b.extractLsb' 128 64)
    (h3 : a.extractLsb' 192 64 = b.extractLsb' 192 64) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases hj64 : j < 64
  · have h := congrArg (fun x => x.getLsbD j) h0
    simpa [BitVec.getLsbD_extractLsb', hj64] using h
  · by_cases hj128 : j < 128
    · have h := congrArg (fun x => x.getLsbD (j - 64)) h1
      simpa [BitVec.getLsbD_extractLsb', show j - 64 < 64 by omega, show 64 + (j - 64) = j by omega] using h
    · by_cases hj192 : j < 192
      · have h := congrArg (fun x => x.getLsbD (j - 128)) h2
        simpa [BitVec.getLsbD_extractLsb', show j - 128 < 64 by omega, show 128 + (j - 128) = j by omega] using h
      · have h := congrArg (fun x => x.getLsbD (j - 192)) h3
        simpa [BitVec.getLsbD_extractLsb', show j - 192 < 64 by omega, show 192 + (j - 192) = j by omega] using h

private theorem entry_midB (e : Entry) :
    packWords8 (C18.midB (entryWords e)) = e.extractLsb' 1024 512 := by
  unfold C18.midB
  exact packWords8_extract e 16 (by omega)

private theorem entry_middleOdd (e : Entry) :
    C18.middleOdd (entryWords e) = e.extractLsb' 0 1024 := by
  unfold C18.middleOdd C18.midA
  rw [packWords8_extract e 8 (by omega), entry_c3pQInput]
  exact extractLsb'_append_offset e 0 512 512

/-- The odd-leaf copy loop (`pc = 1413..1444`): `values[0:128] → scratch 272..400`. -/
private theorem checkExpected_oddCopy {k : Nat} (hk : k < 16) :
    checkExpected (1413 + 2 * k) = .LD .x1 .x21 (BitVec.ofNat 12 (0 + 8 * k)) ∧
    checkExpected (1413 + 2 * k + 1) = .SD .x0 .x1 (BitVec.ofNat 12 (272 + 8 * k)) := by
  interval_cases k <;> exact ⟨rfl, rfl⟩

/-! ### Terminal states (`check_fail_eval`, `check_succ_eval`) -/

private theorem check_fail_eval {o : Oracle} {s : MachineState}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1398)) :
    TraceProp o 3 s (fun ex rs cs => ex = .failure ∧ rs = [] ∧ cs = 0) := by
  refine trace_ADDI hpc (by omega) rfl (by decide) ?_
  intro s1 hpc1 hx5_1 hreg1 _
  refine trace_ADDI hpc1 (by omega) rfl (by decide) ?_
  intro s2 hpc2 hx10_2 hreg2 _
  have hx5_2 : s2.getReg .x5 = 1 := by rw [hreg2 .x5 (by decide), hx5_1, getReg_x0]; decide
  have hx10_2' : s2.getReg .x10 = 1 := by rw [hx10_2, getReg_x0]; decide
  refine trace_halt hpc2 (by omega) rfl hx5_2 ?_
  simp [hx10_2']

private theorem check_succ_eval {o : Oracle} {s : MachineState}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1395)) :
    TraceProp o 3 s (fun ex rs cs => ex = .success ∧ rs = [] ∧ cs = 0) := by
  refine trace_ADDI hpc (by omega) rfl (by decide) ?_
  intro s1 hpc1 hx5_1 hreg1 _
  refine trace_ADDI hpc1 (by omega) rfl (by decide) ?_
  intro s2 hpc2 hx10_2 hreg2 _
  have hx5_2 : s2.getReg .x5 = 1 := by rw [hreg2 .x5 (by decide), hx5_1, getReg_x0]; decide
  have hx10_2' : s2.getReg .x10 = 0 := by rw [hx10_2, getReg_x0]; decide
  refine trace_halt hpc2 (by omega) rfl hx5_2 ?_
  simp [hx10_2']

private theorem rd_extractLsb'_8 (m : Mem) (a b len w : Nat) (h : 8 * b + len ≤ w) :
    (rd m a w).extractLsb' (8 * b) len = rd m (a + b) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and,
    bit_rd m a (by omega), bit_rd m (a + b) hj]
  congr 1; omega

private theorem inputsUntouched_rd {init s : MachineState} (hm : InputsUntouched init s)
    {a w : Nat} (ha : 712 ≤ a) : rd (view s) a w = rd (view init) a w :=
  rd_congr _ _ (fun k hk1 hk2 => hm k (by omega))

private theorem slli52_srli53 (n : Nat) :
    ((BitVec.ofNat 64 n <<< 52) >>> 53) = BitVec.ofNat 64 ((n % 4096) / 2) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    decide_eq_true hj, Bool.true_and, Nat.testBit_div_two]
  by_cases h11 : j < 11
  · have hj53 : 53 + j < 64 := by omega
    have hn : Nat.testBit (n % 4096) (j + 1) = n.testBit (j + 1) := by
      rw [show 4096 = 2 ^ 12 by decide, Nat.testBit_mod_two_pow]
      simp [show j + 1 < 12 by omega]
    simp [hj53, show ¬ (53 + j < 52) by omega, hn, show 53 + j - 52 = j + 1 by omega,
      show j + 1 < 64 by omega]
  · have hn : Nat.testBit (n % 4096) (j + 1) = false := by
      rw [show 4096 = 2 ^ 12 by decide, Nat.testBit_mod_two_pow]
      simp [show ¬ (j + 1 < 12) by omega]
    simp [show ¬ (53 + j < 64) by omega, hn]

/-! ### Leaf verification (`pc = 17..106` via the parity dispatch at `1401`; at most `93` steps, `3` oracle calls) -/

private theorem trace_SUB {o : Oracle} {needed pc : Nat} {s : MachineState} {dst r1 r2 : Reg}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .SUB dst r1 r2) (hdst : dst ≠ .x0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      t.getReg dst = s.getReg r1 - s.getReg r2 →
      (∀ r, r ≠ dst → t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P :=
  trace_plain_next hpc hlt hi rfl rfl hdst rfl next

/-- `ADDI x0, x0, 0` changes nothing but the program counter. -/
private theorem trace_NOP {o : Oracle} {needed pc : Nat} {s : MachineState}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1463)
    (hi : checkExpected pc = .ADDI .x0 .x0 0)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc + 1)) →
      (∀ r, t.getReg r = s.getReg r) → view t = view s → TraceProp o needed t P) :
    TraceProp o (needed + 1) s P :=
  trace_plain hpc hlt hi rfl rfl (by
    have hexc : execInstrBr s (.ADDI .x0 .x0 0) =
        (s.setReg .x0 (s.getReg .x0 + signExtend12 0)).setPC (s.pc + 4) := rfl
    rw [hexc]
    refine next _ (by change s.pc + 4 = _; rw [hpc, pc_add4]) ?_ rfl
    intro r
    by_cases hr : r = .x0
    · subst hr; exact (getReg_x0 _).trans (getReg_x0 _).symm
    · exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr))

private theorem sub_word (a b : Nat) (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

/-- `ADDI x1, x1, -1; ANDI x2, x1, m` turns a parity bit `p` into `m * (p ^^^ 1)`. -/
private theorem selmask176 (p : Nat) (hp : p < 2) :
    (BitVec.ofNat 64 p + signExtend12 (4095 : BitVec 12)) &&& signExtend12 (176 : BitVec 12) =
      BitVec.ofNat 64 (176 * (p ^^^ 1)) := by
  interval_cases p <;> decide

private theorem selmask144 (p : Nat) (hp : p < 2) :
    (BitVec.ofNat 64 p + signExtend12 (4095 : BitVec 12)) &&& signExtend12 (144 : BitVec 12) =
      BitVec.ofNat 64 (144 * (p ^^^ 1)) := by
  interval_cases p <;> decide

private theorem selmask24 (p : Nat) (hp : p < 2) :
    (BitVec.ofNat 64 p + signExtend12 (4095 : BitVec 12)) &&& signExtend12 (24 : BitVec 12) =
      BitVec.ofNat 64 (24 * (p ^^^ 1)) := by
  interval_cases p <;> decide

private theorem rd_four_even (M : Mem) (a b c d : Word) {p0 p1 p2 p3 : Nat}
    (h0 : p0 = 64) (h1 : p1 = 72) (h2 : p2 = 80) (h3 : p3 = 88) :
    rd (put (put (put (put M p0 a) p1 b) p2 c) p3 d) 64 256 = d ++ (c ++ (b ++ a)) := by
  subst h0 h1 h2 h3
  have e3 : rd (put (put (put (put M 64 a) 72 b) 80 c) 88 d) (64 + 24) 64 = d := selfRead _ _ _
  have e2 : rd (put (put (put (put M 64 a) 72 b) 80 c) 88 d) (64 + 16) 64 = c := by
    rw [far _ _ (by omega)]; exact selfRead _ _ _
  have e1 : rd (put (put (put (put M 64 a) 72 b) 80 c) 88 d) (64 + 8) 64 = b := by
    rw [far _ _ (by omega), far _ _ (by omega)]; exact selfRead _ _ _
  have e0 : rd (put (put (put (put M 64 a) 72 b) 80 c) 88 d) 64 (8 * 8) = a := by
    rw [far _ _ (by omega), far _ _ (by omega), far _ _ (by omega)]; exact selfRead _ _ _
  rw [concatRead _ 64 24 64, concatRead _ 64 16 64, concatRead _ 64 8 64, e3, e2, e1, e0]

private theorem rd_four_odd (M : Mem) (a b c d : Word) {p0 p1 p2 p3 : Nat}
    (h0 : p0 = 72) (h1 : p1 = 80) (h2 : p2 = 88) (h3 : p3 = 64) :
    rd (put (put (put (put M p0 a) p1 b) p2 c) p3 d) 64 256 = c ++ (b ++ (a ++ d)) := by
  subst h0 h1 h2 h3
  have e3 : rd (put (put (put (put M 72 a) 80 b) 88 c) 64 d) (64 + 24) 64 = c := by
    rw [far _ _ (by omega)]; exact selfRead _ _ _
  have e2 : rd (put (put (put (put M 72 a) 80 b) 88 c) 64 d) (64 + 16) 64 = b := by
    rw [far _ _ (by omega), far _ _ (by omega)]; exact selfRead _ _ _
  have e1 : rd (put (put (put (put M 72 a) 80 b) 88 c) 64 d) (64 + 8) 64 = a := by
    rw [far _ _ (by omega), far _ _ (by omega), far _ _ (by omega)]; exact selfRead _ _ _
  have e0 : rd (put (put (put (put M 72 a) 80 b) 88 c) 64 d) 64 (8 * 8) = d := selfRead _ _ _
  rw [concatRead _ 64 24 64, concatRead _ 64 16 64, concatRead _ 64 8 64, e3, e2, e1, e0]

private theorem even_bits (y : BitVec 1600) (f : BitVec 64) :
    f ++ (y.extractLsb' (8 * 192) 64 ++ (y.extractLsb' (8 * 184) 64 ++ y.extractLsb' (8 * 176) 64)) =
      f ++ y.extractLsb' 1408 192 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases a : j < 192
  · by_cases b : j < 128
    · by_cases c : j < 64
      · simp [a, b, c]
      · simp [a, b, c, show j - 64 < 64 by omega]; congr 1; omega
    · simp [a, b, show ¬ j < 64 by omega, show j - 128 < 64 by omega]; congr 1; omega
  · simp [a, show ¬ j < 128 by omega, show ¬ j < 64 by omega]

private theorem odd_bits (y : BitVec 1600) (f : BitVec 64) :
    y.extractLsb' (8 * 16) 64 ++ (y.extractLsb' (8 * 8) 64 ++ (y.extractLsb' (8 * 0) 64 ++ f)) =
      y.extractLsb' 0 192 ++ f := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases a : j < 64
  · simp [a, show j < 128 by omega, show j < 192 by omega]
  · by_cases b : j < 128
    · simp [a, b, show j < 192 by omega, show j - 64 < 64 by omega, show j - 64 < 192 by omega]
    · by_cases c : j < 192
      · simp [a, b, c, show j - 128 < 64 by omega, show j - 64 < 192 by omega]; congr 1; omega
      · simp [a, b, c, show j - 64 < 192 by omega, show j - 192 < 64 by omega]; congr 1; omega

/-- Common leaf tail (`pc = 80..105`, `26` steps, `1` oracle call), shared by both parities: permute
the window `[256, 456)` into `[512, 712)` and place the digest (three kept reply words and the reply
word folded with `x28`) at `[64, 96)`. -/
private theorem check_leaf_tail_eval {o : Oracle} {needed : Nat} {init s : MachineState}
    {idx : Index} {X : BitVec 1600} {fd : BitVec 64}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc80 : s.pc = BitVec.ofNat 64 (4096 + 4 * 80))
    (hm : InputsUntouched init s)
    (hx5 : s.getReg .x5 = 0)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx.val)
    (hx28 : s.getReg .x28 = fd)
    (hX : rd (view s) 256 1600 = X)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 106) →
      InputsUntouched init t →
      t.getReg .x10 = 0 → t.getReg .x11 = 64 → t.getReg .x12 = 64 → t.getReg .x13 = 0 →
      (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        t.getReg r = s.getReg r) →
      rd (view t) 64 256 = C18.place idx (o.permutation X)
        ((o.permutation X).extractLsb' (8 * C18.foldOff idx) 64 ^^^ fd) →
      TraceProp o needed t (fun ex rs cs =>
        P ex (.permutation X (o.permutation X) :: rs) (1 + cs))) :
    TraceProp o (needed + 26) s P := by
  have hidx : idx.val < 16777216 := idx.isLt
  -- 80..83: x10=256, x11=200, x12=512, x13=1 ; 84: ECALL fwdPerm
  rw [show needed + 26 = (needed + 21) + 5 by omega]
  refine trace_ADDI hpc80 (by omega) rfl (by decide) ?_
  intro s81 hpc81 hx10_81 hreg81 hv81
  refine trace_ADDI hpc81 (by omega) rfl (by decide) ?_
  intro s82 hpc82 hx11_82 hreg82 hv82
  refine trace_ADDI hpc82 (by omega) rfl (by decide) ?_
  intro s83 hpc83 hx12_83 hreg83 hv83
  refine trace_ADDI hpc83 (by omega) rfl (by decide) ?_
  intro s84 hpc84 hx13_84 hreg84 hv84
  have hv84' : view s84 = view s := by rw [hv84, hv83, hv82, hv81]
  have hx5_84 : s84.getReg .x5 = 0 :=
    (hreg84 .x5 (by decide)).trans ((hreg83 .x5 (by decide)).trans ((hreg82 .x5 (by decide)).trans
      ((hreg81 .x5 (by decide)).trans hx5)))
  have hx10_84 : s84.getReg .x10 = BitVec.ofNat 64 256 := by
    rw [(hreg84 .x10 (by decide)).trans ((hreg83 .x10 (by decide)).trans ((hreg82 .x10 (by decide)).trans hx10_81)), getReg_x0]; decide
  have hx11_84 : s84.getReg .x11 = 200 := by
    rw [(hreg84 .x11 (by decide)).trans ((hreg83 .x11 (by decide)).trans hx11_82), getReg_x0]; decide
  have hx12_84 : s84.getReg .x12 = BitVec.ofNat 64 512 := by
    rw [(hreg84 .x12 (by decide)).trans hx12_83, getReg_x0]; decide
  have hx13_84' : s84.getReg .x13 = 1 := by rw [hx13_84, getReg_x0]; decide
  have h10nat84 : (s84.getReg .x10).toNat = 256 := by rw [hx10_84]; decide
  have h12nat84 : (s84.getReg .x12).toNat = 512 := by rw [hx12_84]; decide
  have hInp84 : rd (view s84) (s84.getReg .x10).toNat 1600 = X := by
    rw [h10nat84, hv84']; exact hX
  refine trace_fwdPerm hpc84 (by omega) rfl hx5_84 hx13_84' hx11_84
    (by rw [h10nat84]) (by rw [h12nat84])
    (by rw [h10nat84]; omega) (by rw [h12nat84]; omega) ?_
  intro s85 hpc85 hreg85 hv85
  rw [hInp84] at hv85 ⊢
  have hpw : PERMUTATION_WIDTH = 1600 := rfl
  have hm85 : InputsUntouched init s85 := by
    intro k hk
    rw [hv85, h12nat84, put, ite_eq_right (fun h => by rw [hpw] at h; omega), hv84']
    exact hm k hk
  let permOut := o.permutation X
  have hkeep85 : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s85.getReg r = s.getReg r :=
    fun r h10 h11 h12 h13 =>
      (hreg85 r).trans ((hreg84 r h13).trans ((hreg83 r h12).trans ((hreg82 r h11).trans (hreg81 r h10))))
  have hx19_85 : s85.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hkeep85 .x19 (by decide) (by decide) (by decide) (by decide)).trans hx19
  have hx28_85 : s85.getReg .x28 = fd :=
    (hkeep85 .x28 (by decide) (by decide) (by decide) (by decide)).trans hx28
  -- 85..88: x1 = idx%2, x3 = 8 * (idx%2), x1 = idx%2 - 1, x2 = 176 * sel
  rw [show needed + 21 = (needed + 17) + 4 by omega]
  let par := idx.val % 2
  let sel := par ^^^ 1
  have hpar : par < 2 := Nat.mod_lt _ (by decide)
  have hsel : sel < 2 := by
    change ((idx.val % 2) ^^^ 1) < 2; rcases Nat.mod_two_eq_zero_or_one idx.val with h | h <;> simp [h]
  refine trace_ANDI hpc85 (by omega) rfl (by decide) ?_
  intro s86 hpc86 hx1_86 hreg86 hv86
  have hx1_86' : s86.getReg .x1 = BitVec.ofNat 64 par := by
    rw [hx1_86, hx19_85, word_andi1_lit _ (by omega), Nat.and_one_is_mod]
  refine trace_SLLI hpc86 (by omega) rfl (by decide) ?_
  intro s87 hpc87 hx3_87 hreg87 hv87
  have hx3_87' : s87.getReg .x3 = BitVec.ofNat 64 (8 * par) := by
    rw [hx3_87, hx1_86', word_slli_k _ 3 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx1_87 : s87.getReg .x1 = BitVec.ofNat 64 par := (hreg87 .x1 (by decide)).trans hx1_86'
  refine trace_ADDI hpc87 (by omega) rfl (by decide) ?_
  intro s88 hpc88 hx1_88 hreg88 hv88
  have hx1_88' : s88.getReg .x1 = BitVec.ofNat 64 par + signExtend12 4095 := by
    rw [hx1_88, hx1_87]
  refine trace_ANDI hpc88 (by omega) rfl (by decide) ?_
  intro s89 hpc89 hx2_89 hreg89 hv89
  have hx2_89' : s89.getReg .x2 = BitVec.ofNat 64 (176 * sel) := by
    rw [hx2_89, hx1_88']; exact selmask176 par hpar
  have hx1_89 : s89.getReg .x1 = BitVec.ofNat 64 par + signExtend12 4095 :=
    (hreg89 .x1 (by decide)).trans hx1_88'
  have hx3_89 : s89.getReg .x3 = BitVec.ofNat 64 (8 * par) :=
    (hreg89 .x3 (by decide)).trans ((hreg88 .x3 (by decide)).trans hx3_87')
  have hv89' : view s89 = view s85 := by rw [hv89, hv88, hv87, hv86]
  have hx28_89 : s89.getReg .x28 = fd :=
    (hreg89 .x28 (by decide)).trans ((hreg88 .x28 (by decide)).trans ((hreg87 .x28 (by decide)).trans
      ((hreg86 .x28 (by decide)).trans hx28_85)))
  have hkeep89 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → s89.getReg r = s85.getReg r :=
    fun r h1 h2 h3 => (hreg89 r h2).trans ((hreg88 r h1).trans ((hreg87 r h3).trans (hreg86 r h1)))
  -- 89..94: three words [512 + 176 sel + 8 j] -> [64 + 8 par + 8 j]
  rw [show needed + 17 = (needed + 11) + 6 by omega]
  let M := view s85
  let w0 : Word := rd M (512 + 176 * sel) 64
  let w1 : Word := rd M (512 + 176 * sel + 8) 64
  let w2 : Word := rd M (512 + 176 * sel + 16) 64
  let w3 : Word := rd M (536 + 144 * sel) 64 ^^^ fd
  -- 89: LD x4, 512(x2)
  have a89 : (s89.getReg .x2 + signExtend12 512).toNat = 512 + 176 * sel := by
    rw [hx2_89', add_ofNat_lit _ 512 (by decide), word_toNat_of_lt _ (by omega)]; omega
  refine trace_LD hpc89 (by omega) rfl (by decide) (by rw [a89]; omega) (by rw [a89]; omega) ?_
  intro s90 hpc90 hx4_90 hreg90 hv90
  have e90 : s90.getReg .x4 = w0 := by rw [hx4_90, a89, hv89'] <;> rfl
  have hx3_90 : s90.getReg .x3 = BitVec.ofNat 64 (8 * par) := (hreg90 .x3 (by decide)).trans hx3_89
  -- 90: SD x4, 64(x3)
  have a90 : (s90.getReg .x3 + signExtend12 64).toNat = 64 + 8 * par := by
    rw [hx3_90, add_ofNat_lit _ 64 (by decide), word_toNat_of_lt _ (by omega)]; omega
  refine trace_SD hpc90 (by omega) rfl (by rw [a90]; omega) (by rw [a90]; omega) ?_
  intro s91 hpc91 hreg91 hv91
  have v91 : view s91 = put M (64 + 8 * par) w0 := by rw [hv91, a90, e90, hv90, hv89']
  have hx2_91 : s91.getReg .x2 = BitVec.ofNat 64 (176 * sel) :=
    (hreg91 .x2).trans ((hreg90 .x2 (by decide)).trans hx2_89')
  have hx3_91 : s91.getReg .x3 = BitVec.ofNat 64 (8 * par) := (hreg91 .x3).trans hx3_90
  -- 91: LD x4, 520(x2)
  have a91 : (s91.getReg .x2 + signExtend12 520).toNat = 512 + 176 * sel + 8 := by
    rw [hx2_91, add_ofNat_lit _ 520 (by decide), word_toNat_of_lt _ (by omega)]; omega
  refine trace_LD hpc91 (by omega) rfl (by decide) (by rw [a91]; omega) (by rw [a91]; omega) ?_
  intro s92 hpc92 hx4_92 hreg92 hv92
  have e92 : s92.getReg .x4 = w1 := by
    rw [hx4_92, a91, v91, far _ _ (Or.inr (by omega))] <;> rfl
  have hx3_92 : s92.getReg .x3 = BitVec.ofNat 64 (8 * par) := (hreg92 .x3 (by decide)).trans hx3_91
  -- 92: SD x4, 72(x3)
  have a92 : (s92.getReg .x3 + signExtend12 72).toNat = 64 + 8 * par + 8 := by
    rw [hx3_92, add_ofNat_lit _ 72 (by decide), word_toNat_of_lt _ (by omega)]; omega
  refine trace_SD hpc92 (by omega) rfl (by rw [a92]; omega) (by rw [a92]; omega) ?_
  intro s93 hpc93 hreg93 hv93
  have v93 : view s93 = put (put M (64 + 8 * par) w0) (64 + 8 * par + 8) w1 := by
    rw [hv93, a92, e92, hv92, v91]
  have hx2_93 : s93.getReg .x2 = BitVec.ofNat 64 (176 * sel) :=
    (hreg93 .x2).trans ((hreg92 .x2 (by decide)).trans hx2_91)
  have hx3_93 : s93.getReg .x3 = BitVec.ofNat 64 (8 * par) := (hreg93 .x3).trans hx3_92
  -- 93: LD x4, 528(x2)
  have a93 : (s93.getReg .x2 + signExtend12 528).toNat = 512 + 176 * sel + 16 := by
    rw [hx2_93, add_ofNat_lit _ 528 (by decide), word_toNat_of_lt _ (by omega)]; omega
  refine trace_LD hpc93 (by omega) rfl (by decide) (by rw [a93]; omega) (by rw [a93]; omega) ?_
  intro s94 hpc94 hx4_94 hreg94 hv94
  have e94 : s94.getReg .x4 = w2 := by
    rw [hx4_94, a93, v93, far _ _ (Or.inr (by omega)), far _ _ (Or.inr (by omega))] <;> rfl
  have hx3_94 : s94.getReg .x3 = BitVec.ofNat 64 (8 * par) := (hreg94 .x3 (by decide)).trans hx3_93
  -- 94: SD x4, 80(x3)
  have a94 : (s94.getReg .x3 + signExtend12 80).toNat = 64 + 8 * par + 16 := by
    rw [hx3_94, add_ofNat_lit _ 80 (by decide), word_toNat_of_lt _ (by omega)]; omega
  refine trace_SD hpc94 (by omega) rfl (by rw [a94]; omega) (by rw [a94]; omega) ?_
  intro s95 hpc95 hreg95 hv95
  have v95 : view s95 = put (put (put M (64 + 8 * par) w0) (64 + 8 * par + 8) w1)
      (64 + 8 * par + 16) w2 := by
    rw [hv95, a94, e94, hv94, v93]
  -- 95..99: folded word [536 + 144 sel] ^^^ feed -> [64 + 24 sel]
  rw [show needed + 11 = (needed + 6) + 5 by omega]
  have hx1_95 : s95.getReg .x1 = BitVec.ofNat 64 par + signExtend12 4095 :=
    (hreg95 .x1).trans ((hreg94 .x1 (by decide)).trans ((hreg93 .x1).trans ((hreg92 .x1 (by decide)).trans
      ((hreg91 .x1).trans ((hreg90 .x1 (by decide)).trans hx1_89)))))
  have hx28_95 : s95.getReg .x28 = fd :=
    (hreg95 .x28).trans ((hreg94 .x28 (by decide)).trans ((hreg93 .x28).trans ((hreg92 .x28 (by decide)).trans
      ((hreg91 .x28).trans ((hreg90 .x28 (by decide)).trans hx28_89)))))
  -- 95: ANDI x2, x1, 144
  refine trace_ANDI hpc95 (by omega) rfl (by decide) ?_
  intro s96 hpc96 hx2_96 hreg96 hv96
  have hx2_96' : s96.getReg .x2 = BitVec.ofNat 64 (144 * sel) := by
    rw [hx2_96, hx1_95]; exact selmask144 par hpar
  have a96 : (s96.getReg .x2 + signExtend12 536).toNat = 536 + 144 * sel := by
    rw [hx2_96', add_ofNat_lit _ 536 (by decide), word_toNat_of_lt _ (by omega)]; omega
  -- 96: LD x4, 536(x2)
  refine trace_LD hpc96 (by omega) rfl (by decide) (by rw [a96]; omega) (by rw [a96]; omega) ?_
  intro s97 hpc97 hx4_97 hreg97 hv97
  -- 97: XOR x4, x4, x28
  refine trace_XOR hpc97 (by omega) rfl (by decide) ?_
  intro s98 hpc98 hx4_98 hreg98 hv98
  have e98 : s98.getReg .x4 = w3 := by
    rw [hx4_98, hx4_97, a96, (hreg97 .x28 (by decide)).trans ((hreg96 .x28 (by decide)).trans hx28_95), hv96, v95,
      far _ _ (Or.inr (by omega)), far _ _ (Or.inr (by omega)), far _ _ (Or.inr (by omega))]
  have hx1_98 : s98.getReg .x1 = BitVec.ofNat 64 par + signExtend12 4095 :=
    (hreg98 .x1 (by decide)).trans ((hreg97 .x1 (by decide)).trans ((hreg96 .x1 (by decide)).trans hx1_95))
  -- 98: ANDI x2, x1, 24
  refine trace_ANDI hpc98 (by omega) rfl (by decide) ?_
  intro s99 hpc99 hx2_99 hreg99 hv99
  have hx2_99' : s99.getReg .x2 = BitVec.ofNat 64 (24 * sel) := by
    rw [hx2_99, hx1_98]; exact selmask24 par hpar
  have a99 : (s99.getReg .x2 + signExtend12 64).toNat = 64 + 24 * sel := by
    rw [hx2_99', add_ofNat_lit _ 64 (by decide), word_toNat_of_lt _ (by omega)]; omega
  -- 99: SD x4, 64(x2)
  refine trace_SD hpc99 (by omega) rfl (by rw [a99]; omega) (by rw [a99]; omega) ?_
  intro s100 hpc100 hreg100 hv100
  -- 100, 101: NOP
  refine trace_NOP hpc100 (by omega) rfl ?_
  intro s101 hpc101 hreg101 hv101
  refine trace_NOP hpc101 (by omega) rfl ?_
  intro s102 hpc102 hreg102 hv102
  have v102 : view s102 = put (put (put (put M (64 + 8 * par) w0) (64 + 8 * par + 8) w1)
      (64 + 8 * par + 16) w2) (64 + 24 * sel) w3 := by
    rw [hv102, hv101, hv100, a99, (hreg99 .x4 (by decide)).trans e98, hv99, hv98, hv97, hv96, v95]
  have hkeep101 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → s102.getReg r = s85.getReg r := by
    intro r h1 h2 h3 h4
    exact (hreg102 r).trans ((hreg101 r).trans ((hreg100 r).trans ((hreg99 r h2).trans ((hreg98 r h4).trans
      ((hreg97 r h4).trans ((hreg96 r h2).trans ((hreg95 r).trans ((hreg94 r h4).trans ((hreg93 r).trans
      ((hreg92 r h4).trans ((hreg91 r).trans ((hreg90 r h4).trans (hkeep89 r h1 h2 h3)))))))))))))
  have hv102_dis : ∀ k, k < 8 * 64 ∨ 8 * 96 ≤ k → view s102 k = view s85 k := by
    intro k hk
    rw [v102]
    simp only [put]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hm102 : InputsUntouched init s102 := inputsUntouched_put hm85 hv102_dis (by omega)
  have hdig102 : rd (view s102) 64 256 =
      C18.place idx permOut (permOut.extractLsb' (8 * C18.foldOff idx) 64 ^^^ fd) := by
    have hM : ∀ b, 8 * b + 64 ≤ 1600 → rd M (512 + b) 64 = permOut.extractLsb' (8 * b) 64 := by
      intro b hb
      change rd (view s85) (512 + b) 64 = _
      rw [hv85, h12nat84, inside _ _ (by omega) (by rw [hpw]; omega), show 512 + b - 512 = b by omega]
    rw [v102]
    unfold C18.place C18.foldOff
    rcases Nat.mod_two_eq_zero_or_one idx.val with hp | hp
    · -- even: sel = 1; words reply[176..200] at 64..88, folded word at 88
      have hev : c3pEven idx := by unfold c3pEven; simpa using hp
      have hpar0 : par = 0 := hp
      have hsel1 : sel = 1 := by simp [sel, hpar0]
      rw [if_pos hev, if_pos hev]
      have r0 : w0 = permOut.extractLsb' (8 * 176) 64 := by
        change rd M (512 + 176 * sel) 64 = _
        rw [show 512 + 176 * sel = 512 + 176 by omega]; exact hM 176 (by omega)
      have r1 : w1 = permOut.extractLsb' (8 * 184) 64 := by
        change rd M (512 + 176 * sel + 8) 64 = _
        rw [show 512 + 176 * sel + 8 = 512 + 184 by omega]; exact hM 184 (by omega)
      have r2 : w2 = permOut.extractLsb' (8 * 192) 64 := by
        change rd M (512 + 176 * sel + 16) 64 = _
        rw [show 512 + 176 * sel + 16 = 512 + 192 by omega]; exact hM 192 (by omega)
      have r3 : w3 = permOut.extractLsb' (8 * 168) 64 ^^^ fd := by
        change rd M (536 + 144 * sel) 64 ^^^ fd = _
        rw [show 536 + 144 * sel = 512 + 168 by omega, hM 168 (by omega)]
      rw [r0, r1, r2, r3, rd_four_even _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
      exact even_bits _ _
    · -- odd: sel = 0; folded word at 64, words reply[0..24] at 72..96
      have hev : ¬ c3pEven idx := by unfold c3pEven; simp [hp]
      have hpar1 : par = 1 := hp
      have hsel0 : sel = 0 := by simp [sel, hpar1]
      rw [if_neg hev, if_neg hev]
      have r0 : w0 = permOut.extractLsb' (8 * 0) 64 := by
        change rd M (512 + 176 * sel) 64 = _
        rw [show 512 + 176 * sel = 512 + 0 by omega]; exact hM 0 (by omega)
      have r1 : w1 = permOut.extractLsb' (8 * 8) 64 := by
        change rd M (512 + 176 * sel + 8) 64 = _
        rw [show 512 + 176 * sel + 8 = 512 + 8 by omega]; exact hM 8 (by omega)
      have r2 : w2 = permOut.extractLsb' (8 * 16) 64 := by
        change rd M (512 + 176 * sel + 16) 64 = _
        rw [show 512 + 176 * sel + 16 = 512 + 16 by omega]; exact hM 16 (by omega)
      have r3 : w3 = permOut.extractLsb' (8 * 24) 64 ^^^ fd := by
        change rd M (536 + 144 * sel) 64 ^^^ fd = _
        rw [show 536 + 144 * sel = 512 + 24 by omega, hM 24 (by omega)]
      rw [r0, r1, r2, r3, rd_four_odd _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
      exact odd_bits _ _
  -- 102..105: x10=0, x11=64, x12=64, x13=0
  refine trace_ADDI hpc102 (by omega) rfl (by decide) ?_
  intro s103 hpc103 hx10_103 hreg103 hv103
  refine trace_ADDI hpc103 (by omega) rfl (by decide) ?_
  intro s104 hpc104 hx11_104 hreg104 hv104
  refine trace_ADDI hpc104 (by omega) rfl (by decide) ?_
  intro s105 hpc105 hx12_105 hreg105 hv105
  refine trace_ADDI hpc105 (by omega) rfl (by decide) ?_
  intro s106 hpc106 hx13_106 hreg106 hv106
  have hv106' : view s106 = view s102 := by rw [hv106, hv105, hv104, hv103]
  have hm106 : InputsUntouched init s106 := fun k hk => by rw [hv106', hm102 k hk]
  have hkeep106 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x4 →
      s106.getReg r = s85.getReg r := by
    intro r h1 h2 h3 h10 h11 h12 h13 h4
    refine (hreg106 r h13).trans ((hreg105 r h12).trans ((hreg104 r h11).trans ((hreg103 r h10).trans ?_)))
    exact hkeep101 r h1 h2 h3 h4
  exact next s106 hpc106 hm106
    (by rw [(hreg106 .x10 (by decide)).trans ((hreg105 .x10 (by decide)).trans ((hreg104 .x10 (by decide)).trans hx10_103)), getReg_x0]; decide)
    (by rw [(hreg106 .x11 (by decide)).trans ((hreg105 .x11 (by decide)).trans hx11_104), getReg_x0]; decide)
    (by rw [(hreg106 .x12 (by decide)).trans hx12_105, getReg_x0]; decide)
    (by rw [hx13_106, getReg_x0]; decide)
    (fun r h1 h2 h3 h4 h10 h11 h12 h13 =>
      (hkeep106 r h1 h2 h3 h10 h11 h12 h13 h4).trans (hkeep85 r h10 h11 h12 h13))
    (by rw [hv106', hdig102])


/-- Even leaf front (`pc = 17 → 1401..1404 → 18..79`, `67` steps, `2` oracle calls): the unchanged
ef59 window builder (`q → 248`, middle `→ 280`, `r → 408`, tile `278`, offset `438`, salt `→ 440`),
entered through the parity dispatch. Leaves the window in `[256, 456)` and `feed q` in `x28`. -/
private theorem check_leaf_even_front {o : Oracle} {needed : Nat} {init s0 : MachineState}
    {idx : Index} {val : Entry} {valAddr saltAddr : Nat}
    {P : Exit → List PublicRow → Nat → Prop}
    (hev : c3pEven idx)
    (hpc0 : s0.pc = BitVec.ofNat 64 (4096 + 4 * 17))
    (hm0 : InputsUntouched init s0)
    (hx5_0 : s0.getReg .x5 = 0)
    (hx19_0 : s0.getReg .x19 = BitVec.ofNat 64 idx.val)
    (hx21_0 : s0.getReg .x21 = BitVec.ofNat 64 valAddr)
    (hx22_0 : s0.getReg .x22 = BitVec.ofNat 64 saltAddr)
    (hva8 : valAddr % 8 = 0) (hvaLo : 712 ≤ valAddr) (hvaHi : valAddr + 256 ≤ 68719476736)
    (hsa8 : saltAddr % 8 = 0) (hsaLo : 712 ≤ saltAddr) (hsaHi : saltAddr + 16 ≤ 68719476736)
    (hval : rd (view init) valAddr 2048 = val)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 80) →
      InputsUntouched init t →
      t.getReg .x5 = 0 →
      t.getReg .x19 = BitVec.ofNat 64 idx.val →
      t.getReg .x22 = BitVec.ofNat 64 (saltAddr + 16) →
      t.getReg .x28 = C18.feedB (!decide (c3pEven idx)) (C18.qDig o.compression idx (entryWords val)) →
      (∀ r, r = .x16 ∨ r = .x20 ∨ r = .x21 ∨ r = .x23 ∨ r = .x29 ∨ r = .x24 ∨ r = .x15 → t.getReg r = s0.getReg r) →
      rd (view t) 256 1600 = C18.input o.compression idx (entryWords val) (rd (view init) saltAddr 128) →
      TraceProp o needed t (fun ex rs cs =>
        P ex (.compression (C18.qInput idx (entryWords val)) (C18.qDig o.compression idx (entryWords val)) ::
          .compression (C18.rInput idx (entryWords val)) (C18.rDig o.compression idx (entryWords val)) :: rs)
          (2 + cs))) :
    TraceProp o (needed + 67) s0 P := by
  have hidx : idx.val < 16777216 := idx.isLt
  have hpar0 : idx.val % 2 = 0 := hev
  let salt : BitVec 128 := rd (view init) saltAddr 128
  let v := entryWords val
  let q := c3pQ o.compression v
  let r := c3pR o.compression v
  -- 17: JAL -> 1401 ; 1401: ANDI x1, x19, 1 ; 1402: BNE x1, x0 (not taken)
  rw [show needed + 67 = (needed + 62) + 5 by omega]
  refine trace_JAL0 (target := 1401) hpc0 (by omega) rfl (by decide) ?_
  intro s1401 hpc1401 hreg1401 hv1401
  refine trace_ANDI hpc1401 (by omega) rfl (by decide) ?_
  intro s1402 hpc1402 hx1_1402 hreg1402 hv1402
  have hx1z : s1402.getReg .x1 = BitVec.ofNat 64 0 := by
    rw [hx1_1402, hreg1401 .x19, hx19_0, word_andi1_lit _ (by omega), Nat.and_one_is_mod, hpar0]
  have heq1402 : s1402.getReg .x1 = s1402.getReg .x0 := hx1z
  refine trace_BNE_false hpc1402 (by omega) rfl heq1402 ?_
  intro s hpc hreg1403 hv1403
  have hreg_s : ∀ r, r ≠ .x1 → s.getReg r = s0.getReg r := fun r h1 =>
    (hreg1403 r).trans ((hreg1402 r h1).trans (hreg1401 r))
  have hv_s : view s = view s0 := by rw [hv1403, hv1402, hv1401]
  have hm : InputsUntouched init s := fun k hk => by rw [hv_s]; exact hm0 k hk
  have hx5 : s.getReg .x5 = 0 := (hreg_s .x5 (by decide)).trans hx5_0
  have hx19 : s.getReg .x19 = BitVec.ofNat 64 idx.val := (hreg_s .x19 (by decide)).trans hx19_0
  have hx21 : s.getReg .x21 = BitVec.ofNat 64 valAddr := (hreg_s .x21 (by decide)).trans hx21_0
  have hx22 : s.getReg .x22 = BitVec.ofNat 64 saltAddr := (hreg_s .x22 (by decide)).trans hx22_0
  -- 1403: ADDI x10, x21, 0 (the instruction replaced at 17) ; 1404: JAL -> 18
  refine trace_ADDI hpc (by omega) rfl (by decide) ?_
  intro s1404 hpc1404 hx10_1404 hreg1404 hv1404
  refine trace_JAL0 (target := 18) hpc1404 (by omega) rfl (by decide) ?_
  intro s18 hpc18 hreg18j hv18j
  have hx10_18 : s18.getReg .x10 = s.getReg .x21 + signExtend12 0 := (hreg18j .x10).trans hx10_1404
  have hreg18 : ∀ r, r ≠ .x10 → s18.getReg r = s.getReg r := fun r h => (hreg18j r).trans (hreg1404 r h)
  have hv18 : view s18 = view s := by rw [hv18j, hv1404]
  -- 18..20: x11=64, x12=248, x13=0
  rw [show needed + 62 = (needed + 59) + 3 by omega]
  refine trace_ADDI hpc18 (by omega) rfl (by decide) ?_
  intro s19 hpc19 hx11_19 hreg19 hv19
  refine trace_ADDI hpc19 (by omega) rfl (by decide) ?_
  intro s20 hpc20 hx12_20 hreg20 hv20
  refine trace_ADDI hpc20 (by omega) rfl (by decide) ?_
  intro s21 hpc21 hx13_21 hreg21 hv21
  have hkeep21 : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s21.getReg r = s.getReg r :=
    fun r h0 h1 h2 h3 => (hreg21 r h3).trans ((hreg20 r h2).trans ((hreg19 r h1).trans (hreg18 r h0)))
  have hv21' : view s21 = view s := by rw [hv21, hv20, hv19, hv18]
  have hx10_21 : s21.getReg .x10 = BitVec.ofNat 64 valAddr := by
    rw [(hreg21 .x10 (by decide)).trans ((hreg20 .x10 (by decide)).trans ((hreg19 .x10 (by decide)).trans hx10_18)),
      hx21, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
  have hx11_21 : s21.getReg .x11 = 64 := by
    rw [(hreg21 .x11 (by decide)).trans ((hreg20 .x11 (by decide)).trans hx11_19), getReg_x0]; decide
  have hx12_21 : s21.getReg .x12 = BitVec.ofNat 64 248 := by
    rw [(hreg21 .x12 (by decide)).trans hx12_20, getReg_x0]; decide
  have hx13_21' : s21.getReg .x13 = 0 := by rw [hx13_21, getReg_x0]; decide
  have hx5_21 : s21.getReg .x5 = 0 := (hkeep21 .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5
  have hx10nat : (s21.getReg .x10).toNat = valAddr := by rw [hx10_21, word_toNat_of_lt _ (by omega)]
  have hx12nat : (s21.getReg .x12).toNat = 248 := by rw [hx12_21]; decide
  -- 21: ECALL comp -> q at [248..280)
  rw [show needed + 59 = (needed + 58) + 1 by omega]
  refine trace_comp hpc21 (by omega) rfl hx5_21 hx13_21' hx11_21
    (by rw [hx10nat]; exact hva8) (by rw [hx12nat])
    (by rw [hx10nat]; omega) (by rw [hx12nat]; omega) ?_
  intro s22 hpc22 hreg22 hv22
  have hQeq : rd (view s21) (s21.getReg .x10).toNat 512 = c3pQInput v := by
    rw [hx10nat, hv21', inputsUntouched_rd hm hvaLo, ← Nat.add_zero valAddr,
      ← rd_extractLsb'_8 _ valAddr 0 512 2048 (by omega), Nat.mul_zero, hval, entry_c3pQInput]; rfl
  rw [hQeq] at hv22 ⊢
  have hv22_q : rd (view s22) 248 256 = q := by
    have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
    rw [hv22, hx12nat]; erw [selfRead]; rfl
  have hm22 : InputsUntouched init s22 := by
    intro k hk
    have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
    rw [hv22, hx12nat, put, ite_eq_right (fun h => by rw [hdim] at h; omega), hv21']
    exact hm k hk
  have hkeep22 : ∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s22.getReg r = s.getReg r :=
    fun r h0 h1 h2 h3 => (hreg22 r).trans (hkeep21 r h0 h1 h2 h3)
  have hx21_22 : s22.getReg .x21 = BitVec.ofNat 64 valAddr :=
    (hkeep22 .x21 (by decide) (by decide) (by decide) (by decide)).trans hx21
  have hx0_22 : s22.getReg .x0 = 0 := rfl
  -- 22..53: copy 16 middle words [valAddr + 64 .. valAddr + 192) -> [280 .. 408)
  rw [show needed + 58 = (needed + 26) + 2 * 16 by omega]
  refine trace_copyWords 16 hpc22 (by omega) (fun k hk => by
      have hc0 : checkExpected (22 + 2 * k) = .LD .x1 .x21 (BitVec.ofNat 12 (64 + 8 * k)) := by
        unfold checkExpected
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        dsimp only
        rw [ite_eq_left (by omega), show (22 + 2 * k - 22) / 2 = k by omega]
      have hc1 : checkExpected (22 + 2 * k + 1) = .SD .x0 .x1 (BitVec.ofNat 12 (280 + 8 * k)) := by
        unfold checkExpected
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        dsimp only
        rw [ite_eq_right (by omega), show (22 + 2 * k + 1 - 22) / 2 = k by omega]
      exact ⟨hc0, hc1⟩)
    (by decide) (by decide)
    (by rw [hx21_22, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx21_22, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx0_22]; decide) (by rw [hx0_22]; decide)
    (Or.inl (by rw [hx0_22, hx21_22, word_toNat_of_lt _ (by omega), show (0 : Word).toNat = 0 from rfl]; omega))
    (by decide) (by decide) ?_
  intro s54 hpc54 hreg54 hv54_dis hv54_rd
  have h21nat54 : (s22.getReg .x21).toNat = valAddr := by rw [hx21_22, word_toNat_of_lt _ (by omega)]
  have h0nat54 : (s22.getReg .x0).toNat = 0 := rfl
  rw [h0nat54, Nat.zero_add] at hv54_dis hv54_rd
  rw [h21nat54] at hv54_rd
  have hm54 : InputsUntouched init s54 := inputsUntouched_put hm22 hv54_dis (by omega)
  have hkeep54 : ∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s54.getReg r = s.getReg r :=
    fun r h1 h0 h11 h12 h13 => (hreg54 r h1).trans (hkeep22 r h0 h11 h12 h13)
  have hv54_q : rd (view s54) 248 256 = q := by
    rw [rd_congr _ _ (fun k hk1 hk2 => hv54_dis k (Or.inl (by omega))), hv22_q]
  have hv54_mid : rd (view s54) 280 1024 = C18.middle v := by
    rw [hv54_rd, rd_congr _ _ (fun k hk1 hk2 => hm22 k (by omega)),
      ← rd_extractLsb'_8 _ valAddr 64 1024 2048 (by omega), hval, entry_middle]; rfl
  have hx21_54 : s54.getReg .x21 = BitVec.ofNat 64 valAddr :=
    (hkeep54 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21
  have hx5_54 : s54.getReg .x5 = 0 :=
    (hkeep54 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5
  have hx11_54 : s54.getReg .x11 = 64 := (hreg54 .x11 (by decide)).trans ((hreg22 .x11).trans hx11_21)
  have hx13_54 : s54.getReg .x13 = 0 := (hreg54 .x13 (by decide)).trans ((hreg22 .x13).trans hx13_21')
  -- 54..56: x10=x21+192, x12=408, ECALL comp -> r at [408..440)
  rw [show needed + 26 = (needed + 23) + 3 by omega]
  refine trace_ADDI hpc54 (by omega) rfl (by decide) ?_
  intro s55 hpc55 hx10_55 hreg55 hv55
  refine trace_ADDI hpc55 (by omega) rfl (by decide) ?_
  intro s56 hpc56 hx12_56 hreg56 hv56
  have hx10_56 : s56.getReg .x10 = BitVec.ofNat 64 (valAddr + 192) := by
    rw [(hreg56 .x10 (by decide)).trans hx10_55, hx21_54, add_ofNat_lit _ 192 (by decide)]
  have hx12_56' : s56.getReg .x12 = BitVec.ofNat 64 408 := by rw [hx12_56, getReg_x0]; decide
  have hx5_56 : s56.getReg .x5 = 0 := (hreg56 .x5 (by decide)).trans ((hreg55 .x5 (by decide)).trans hx5_54)
  have hx11_56 : s56.getReg .x11 = 64 := (hreg56 .x11 (by decide)).trans ((hreg55 .x11 (by decide)).trans hx11_54)
  have hx13_56 : s56.getReg .x13 = 0 := (hreg56 .x13 (by decide)).trans ((hreg55 .x13 (by decide)).trans hx13_54)
  have h10nat56 : (s56.getReg .x10).toNat = valAddr + 192 := by rw [hx10_56, word_toNat_of_lt _ (by omega)]
  have h12nat56 : (s56.getReg .x12).toNat = 408 := by rw [hx12_56']; decide
  have hv56' : view s56 = view s54 := by rw [hv56, hv55]
  refine trace_comp hpc56 (by omega) rfl hx5_56 hx13_56 hx11_56
    (by rw [h10nat56]; omega) (by rw [h12nat56])
    (by rw [h10nat56]; omega) (by rw [h12nat56]; omega) ?_
  intro s57 hpc57 hreg57 hv57
  have hReq : rd (view s56) (s56.getReg .x10).toNat 512 = c3pRInput v := by
    rw [h10nat56, hv56', inputsUntouched_rd hm54 (by omega),
      ← rd_extractLsb'_8 _ valAddr 192 512 2048 (by omega), hval, entry_c3pRInput]; rfl
  rw [hReq] at hv57 ⊢
  have hv57_dis : ∀ k, k < 8 * 408 ∨ 8 * 440 ≤ k → view s57 k = view s54 k := by
    intro k hk; have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
    rw [hv57, h12nat56, put, ite_eq_right (fun h => by rw [hdim] at h; omega), hv56']
  have hm57 : InputsUntouched init s57 := inputsUntouched_put hm54 hv57_dis (by omega)
  have h57_q : rd (view s57) 248 256 = q := by
    rw [rd_congr _ _ (fun k hk1 hk2 => hv57_dis k (Or.inl (by omega))), hv54_q]
  have h57_mid : rd (view s57) 280 1024 = C18.middle v := by
    rw [rd_congr _ _ (fun k hk1 hk2 => hv57_dis k (Or.inl (by omega))), hv54_mid]
  have h57_r : rd (view s57) 408 256 = r := by
    have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
    rw [hv57, h12nat56]; erw [selfRead]; rfl
  have hkeep57 : ∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s57.getReg r = s.getReg r :=
    fun r h1 h10 h11 h12 h13 => (hreg57 r).trans ((hreg56 r h12).trans ((hreg55 r h10).trans (hkeep54 r h1 h10 h11 h12 h13)))
  have hx19_57 : s57.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hkeep57 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19
  -- 57..58: SRLI x1, x19, 12 ; SH x0, x1, 278 (tile)
  rw [show needed + 23 = (needed + 21) + 2 by omega]
  refine trace_SRLI hpc57 (by omega) rfl (by decide) ?_
  intro s58 hpc58 hx1_58 hreg58 hv58
  have hx1_58' : s58.getReg .x1 = BitVec.ofNat 64 (idx.val / 4096) := by
    rw [hx1_58, hx19_57, word_srli_k _ 12 (by omega) (by decide)]; rfl
  refine trace_SH hpc58 (by omega) rfl (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide) ?_
  intro s59 hpc59 hreg59 hv59
  have hv59' : view s59 = put (view s57) 278 (C18.tile idx) := by
    rw [hv59, hv58, show (s58.getReg .x0 + signExtend12 278).toNat = 278 by rw [getReg_x0]; decide, hx1_58']
    congr 1
    unfold C18.tile
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : idx.val / 4096 < 2 ^ 16)]
  -- 59..73: offset into x2 ; SH x0, x2, 438
  rw [show needed + 21 = (needed + 6) + 15 by omega]
  have hx19_59 : s59.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hreg59 .x19).trans ((hreg58 .x19 (by decide)).trans hx19_57)
  refine trace_SLLI hpc59 (by omega) rfl (by decide) ?_
  intro s60 hpc60 hx1_60 hreg60 hv60
  have hx1_60' : s60.getReg .x1 = BitVec.ofNat 64 idx.val <<< 52 := by
    rw [hx1_60, hx19_59]; rfl
  refine trace_SRLI hpc60 (by omega) rfl (by decide) ?_
  intro s61 hpc61 hx2_61 hreg61 hv61
  have hx2_61' : s61.getReg .x2 = BitVec.ofNat 64 ((idx.val % 4096) / 2) := by
    rw [hx2_61, hx1_60']; exact slli52_srli53 idx.val
  have hm2 : (idx.val % 4096) / 2 < 2048 := by omega
  refine trace_SLLI hpc61 (by omega) rfl (by decide) ?_
  intro s62 hpc62 hx3_62 hreg62 hv62
  have hx3_62' : s62.getReg .x3 = BitVec.ofNat 64 (256 * ((idx.val % 4096) / 2)) := by
    rw [hx3_62, hx2_61', word_slli_k _ 8 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx2_62 : s62.getReg .x2 = BitVec.ofNat 64 ((idx.val % 4096) / 2) := (hreg62 .x2 (by decide)).trans hx2_61'
  refine trace_SLLI hpc62 (by omega) rfl (by decide) ?_
  intro s63 hpc63 hx4_63 hreg63 hv63
  have hx4_63' : s63.getReg .x4 = BitVec.ofNat 64 (128 * ((idx.val % 4096) / 2)) := by
    rw [hx4_63, hx2_62, word_slli_k _ 7 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx3_63 : s63.getReg .x3 = BitVec.ofNat 64 (256 * ((idx.val % 4096) / 2)) := (hreg63 .x3 (by decide)).trans hx3_62'
  have hx2_63 : s63.getReg .x2 = BitVec.ofNat 64 ((idx.val % 4096) / 2) := (hreg63 .x2 (by decide)).trans hx2_62
  refine trace_ADD hpc63 (by omega) rfl (by decide) ?_
  intro s64 hpc64 hx3_64 hreg64 hv64
  have hx3_64' : s64.getReg .x3 = BitVec.ofNat 64 (384 * ((idx.val % 4096) / 2)) := by
    rw [hx3_64, hx3_63, hx4_63', ← BitVec.ofNat_add]; congr 1; omega
  have hx2_64 : s64.getReg .x2 = BitVec.ofNat 64 ((idx.val % 4096) / 2) := (hreg64 .x2 (by decide)).trans hx2_63
  refine trace_SLLI hpc64 (by omega) rfl (by decide) ?_
  intro s65 hpc65 hx4_65 hreg65 hv65
  have hx4_65' : s65.getReg .x4 = BitVec.ofNat 64 (32 * ((idx.val % 4096) / 2)) := by
    rw [hx4_65, hx2_64, word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx3_65 : s65.getReg .x3 = BitVec.ofNat 64 (384 * ((idx.val % 4096) / 2)) := (hreg65 .x3 (by decide)).trans hx3_64'
  refine trace_ADD hpc65 (by omega) rfl (by decide) ?_
  intro s66 hpc66 hx2_66 hreg66 hv66
  have hx2_66' : s66.getReg .x2 = BitVec.ofNat 64 (416 * ((idx.val % 4096) / 2)) := by
    rw [hx2_66, hx3_65, hx4_65', ← BitVec.ofNat_add]; congr 1; omega
  have hkeep66 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → s66.getReg r = s59.getReg r :=
    fun r h1 h2 h3 h4 => (hreg66 r h2).trans ((hreg65 r h4).trans ((hreg64 r h3).trans
      ((hreg63 r h4).trans ((hreg62 r h3).trans ((hreg61 r h2).trans (hreg60 r h1))))))
  have hx19_66 : s66.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hkeep66 .x19 (by decide) (by decide) (by decide) (by decide)).trans hx19_59
  refine trace_ANDI hpc66 (by omega) rfl (by decide) ?_
  intro s67 hpc67 hx1_67 hreg67 hv67
  have hx1_67' : s67.getReg .x1 = BitVec.ofNat 64 (idx.val % 2) := by
    rw [hx1_67, hx19_66, word_andi1_lit _ (by omega), Nat.and_one_is_mod]
  have hp2 : idx.val % 2 < 2 := Nat.mod_lt _ (by decide)
  refine trace_SLLI hpc67 (by omega) rfl (by decide) ?_
  intro s68 hpc68 hx3_68 hreg68 hv68
  have hx3_68' : s68.getReg .x3 = BitVec.ofNat 64 (256 * (idx.val % 2)) := by
    rw [hx3_68, hx1_67', word_slli_k _ 8 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx1_68 : s68.getReg .x1 = BitVec.ofNat 64 (idx.val % 2) := (hreg68 .x1 (by decide)).trans hx1_67'
  refine trace_SLLI hpc68 (by omega) rfl (by decide) ?_
  intro s69 hpc69 hx4_69 hreg69 hv69
  have hx4_69' : s69.getReg .x4 = BitVec.ofNat 64 (32 * (idx.val % 2)) := by
    rw [hx4_69, hx1_68, word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx3_69 : s69.getReg .x3 = BitVec.ofNat 64 (256 * (idx.val % 2)) := (hreg69 .x3 (by decide)).trans hx3_68'
  have hx1_69 : s69.getReg .x1 = BitVec.ofNat 64 (idx.val % 2) := (hreg69 .x1 (by decide)).trans hx1_68
  refine trace_SUB hpc69 (by omega) rfl (by decide) ?_
  intro s70 hpc70 hx3_70 hreg70 hv70
  have hx3_70' : s70.getReg .x3 = BitVec.ofNat 64 (224 * (idx.val % 2)) := by
    rw [hx3_70, hx3_69, hx4_69', sub_word _ _ (by omega) (by omega)]; congr 1; omega
  have hx1_70 : s70.getReg .x1 = BitVec.ofNat 64 (idx.val % 2) := (hreg70 .x1 (by decide)).trans hx1_69
  refine trace_SLLI hpc70 (by omega) rfl (by decide) ?_
  intro s71 hpc71 hx4_71 hreg71 hv71
  have hx4_71' : s71.getReg .x4 = BitVec.ofNat 64 (8 * (idx.val % 2)) := by
    rw [hx4_71, hx1_70, word_slli_k _ 3 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx3_71 : s71.getReg .x3 = BitVec.ofNat 64 (224 * (idx.val % 2)) :=
    (hreg71 .x3 (by decide)).trans hx3_70'
  refine trace_SUB hpc71 (by omega) rfl (by decide) ?_
  intro s72 hpc72 hx3_72 hreg72 hv72
  have hx3_72' : s72.getReg .x3 = BitVec.ofNat 64 (216 * (idx.val % 2)) := by
    rw [hx3_72, hx3_71, hx4_71', sub_word _ _ (by omega) (by omega)]; congr 1; omega
  have hx2_72 : s72.getReg .x2 = BitVec.ofNat 64 (416 * ((idx.val % 4096) / 2)) :=
    (hreg72 .x2 (by decide)).trans ((hreg71 .x2 (by decide)).trans ((hreg70 .x2 (by decide)).trans
      ((hreg69 .x2 (by decide)).trans ((hreg68 .x2 (by decide)).trans ((hreg67 .x2 (by decide)).trans hx2_66')))))
  refine trace_ADD hpc72 (by omega) rfl (by decide) ?_
  intro s73 hpc73 hx2_73 hreg73 hv73
  have hx2_73' : s73.getReg .x2 = BitVec.ofNat 64 (416 * ((idx.val % 4096) / 2) +
      216 * (idx.val % 2)) := by
    rw [hx2_73, hx2_72, hx3_72', ← BitVec.ofNat_add]
  refine trace_SH hpc73 (by omega) rfl (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide) ?_
  intro s74 hpc74 hreg74 hv74
  have hv74_dis : ∀ k, (k < 8 * 278 ∨ 8 * 280 ≤ k) → (k < 8 * 438 ∨ 8 * 440 ≤ k) → view s74 k = view s57 k := by
    intro k hk1 hk2
    rw [hv74, show (s73.getReg .x0 + signExtend12 438).toNat = 438 by rw [getReg_x0]; decide, put,
      ite_eq_right (by omega), hv73, hv72, hv71, hv70, hv69, hv68, hv67, hv66, hv65,
      hv64, hv63, hv62, hv61, hv60, hv59', put, ite_eq_right (by omega)]
  have hv74_tile : rd (view s74) 278 16 = C18.tile idx := by
    have ht0 : rd (view s74) 278 16 = rd (view s59) 278 16 :=
      rd_congr _ _ (fun k ha hb => by
        rw [hv74, show (s73.getReg .x0 + signExtend12 438).toNat = 438 by rw [getReg_x0]; decide, put,
          ite_eq_right (by omega), hv73, hv72, hv71, hv70, hv69, hv68, hv67, hv66, hv65, hv64, hv63, hv62, hv61, hv60])
    rw [ht0, hv59', selfRead]
  have hv74_off : rd (view s74) 438 16 = C18.offset idx := by
    rw [hv74, show (s73.getReg .x0 + signExtend12 438).toNat = 438 by rw [getReg_x0]; decide, selfRead, hx2_73', offset_mod_4096]
  have hkeep74 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 →
      r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s74.getReg r = s.getReg r := by
    intro r h1 h2 h3 h4 h10 h11 h12 h13
    refine (hreg74 r).trans ((hreg73 r h2).trans ((hreg72 r h3).trans ((hreg71 r h4).trans
      ((hreg70 r h3).trans ((hreg69 r h4).trans ((hreg68 r h3).trans ((hreg67 r h1).trans ?_)))))))
    exact (hkeep66 r h1 h2 h3 h4).trans ((hreg59 r).trans ((hreg58 r h1).trans (hkeep57 r h1 h10 h11 h12 h13)))
  have hx22_74 : s74.getReg .x22 = BitVec.ofNat 64 saltAddr :=
    (hkeep74 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx22
  have hm74 : InputsUntouched init s74 := fun k hk => by rw [hv74_dis k (Or.inr (by omega)) (Or.inr (by omega)), hm57 k hk]
  -- 74..78: copy salt [saltAddr .. saltAddr + 16) -> [440 .. 456) and x22 += 16
  rw [show needed + 6 = (needed + 1) + 5 by omega]
  have ha74_0 : (s74.getReg .x22 + signExtend12 0).toNat = saltAddr := by
    rw [hx22_74, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero, word_toNat_of_lt _ (by omega)]
  refine trace_LD hpc74 (by omega) rfl (by decide) (by rw [ha74_0]; exact hsa8) (by rw [ha74_0]; omega) ?_
  intro s75 hpc75 hx1_75 hreg75 hv75
  refine trace_SD hpc75 (by omega) rfl (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide) ?_
  intro s76 hpc76 hreg76 hv76
  have ha76_8 : (s76.getReg .x22 + signExtend12 8).toNat = saltAddr + 8 := by
    rw [hreg76 .x22, hreg75 .x22 (by decide), hx22_74, add_ofNat_lit _ 8 (by decide), word_toNat_of_lt _ (by omega)]
  refine trace_LD hpc76 (by omega) rfl (by decide) (by rw [ha76_8]; omega) (by rw [ha76_8]; omega) ?_
  intro s77 hpc77 hx1_77 hreg77 hv77
  refine trace_SD hpc77 (by omega) rfl (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide) ?_
  intro s78 hpc78 hreg78 hv78
  refine trace_ADDI hpc78 (by omega) rfl (by decide) ?_
  intro s79 hpc79 hx22_79 hreg79 hv79
  have hx22_79' : s79.getReg .x22 = BitVec.ofNat 64 (saltAddr + 16) := by
    rw [hx22_79, hreg78 .x22, hreg77 .x22 (by decide), hreg76 .x22, hreg75 .x22 (by decide),
      hx22_74, add_ofNat_lit _ 16 (by decide)]
  have hv79_dis : ∀ k, k < 8 * 440 ∨ 8 * 456 ≤ k → view s79 k = view s74 k := by
    intro k hk
    rw [hv79, hv78, show (s77.getReg .x0 + signExtend12 448).toNat = 448 by rw [getReg_x0]; decide, put, ite_eq_right (by omega),
      hv77, hv76, show (s75.getReg .x0 + signExtend12 440).toNat = 440 by rw [getReg_x0]; decide, put, ite_eq_right (by omega), hv75]
  have hm79 : InputsUntouched init s79 := inputsUntouched_put hm74 hv79_dis (by omega)
  have hv79_salt : rd (view s79) 440 128 = salt := by
    rw [concatRead (view s79) 440 8 64]
    have hs0 : rd (view s79) 440 64 = rd (view init) saltAddr 64 := by
      have hc : rd (view s79) 440 64 = rd (view s76) 440 64 :=
        rd_congr _ _ (fun k hk1 hk2 => by rw [hv79, hv78, show (s77.getReg .x0 + signExtend12 448).toNat = 448 by rw [getReg_x0]; decide,
          put, ite_eq_right (by omega), hv77])
      rw [hc, hv76, show (s75.getReg .x0 + signExtend12 440).toNat = 440 by rw [getReg_x0]; decide, selfRead, hx1_75, ha74_0,
        inputsUntouched_rd hm74 hsaLo]
    have hs1 : rd (view s79) 448 64 = rd (view init) (saltAddr + 8) 64 := by
      rw [hv79, hv78, show (s77.getReg .x0 + signExtend12 448).toNat = 448 by rw [getReg_x0]; decide, selfRead, hx1_77, ha76_8]
      rw [rd_congr _ _ (fun k hk1 hk2 => by rw [hv76, show (s75.getReg .x0 + signExtend12 440).toNat = 440 by rw [getReg_x0]; decide,
        put, ite_eq_right (by omega), hv75]), inputsUntouched_rd hm74 (by omega)]
    rw [hs0, hs1, ← concatRead (view init) saltAddr 8 64]
  have hkeep79 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 →
      r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x22 → s79.getReg r = s.getReg r :=
    fun r h1 h2 h3 h4 h10 h11 h12 h13 h22 =>
      (hreg79 r h22).trans ((hreg78 r).trans ((hreg77 r h1).trans ((hreg76 r).trans
        ((hreg75 r h1).trans (hkeep74 r h1 h2 h3 h4 h10 h11 h12 h13)))))
  -- 79: LD x28, 248(x0)
  refine trace_LD hpc79 (by omega) rfl (by decide) (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide) ?_
  intro s80 hpc80 hx28_80 hreg80 hv80
  have hx28_80' : s80.getReg .x28 = C18.feed q := by
    have hr248 : rd (view s79) 248 64 = rd (view s57) 248 64 :=
      rd_congr _ _ (fun k hk1 hk2 => by rw [hv79_dis k (Or.inl (by omega)), hv74_dis k (Or.inl (by omega)) (Or.inl (by omega))])
    rw [hx28_80, show (s79.getReg .x0 + signExtend12 248).toNat = 248 by rw [getReg_x0]; decide, hr248,
      ← Nat.add_zero 248, ← rd_extractLsb'_8 _ 248 0 64 256 (by omega), Nat.mul_zero, h57_q, feed_eq_extract]
  -- the even window `[256, 456)` is `C18.inputEven`
  have hX : rd (view s80) 256 1600 = C18.input o.compression idx v salt := by
    rw [hv80, C18.input_even_of hev]
    have hb1 : rd (view s79) 256 (8 * 184) = rd (view s79) 280 1280 ++ rd (view s79) 256 (8 * 24) :=
      concatRead (view s79) 256 24 1280
    have hb2 : rd (view s79) 280 1280 = rd (view s79) 408 256 ++ rd (view s79) 280 1024 :=
      concatRead (view s79) 280 128 256
    have hb3 : rd (view s79) 408 256 = rd (view s79) 438 16 ++ rd (view s79) 408 240 :=
      concatRead (view s79) 408 30 16
    have hb4 : rd (view s79) 256 (8 * 24) = rd (view s79) 278 16 ++ rd (view s79) 256 176 :=
      concatRead (view s79) 256 22 16
    rw [concatRead _ 256 184 128, show 256 + 184 = 440 by omega, hv79_salt, hb1, hb2, hb3, hb4]
    have ht' : rd (view s79) 278 16 = C18.tile idx := by
      rw [rd_congr _ _ (fun k hk1 hk2 => hv79_dis k (Or.inl (by omega))), hv74_tile]
    have ho' : rd (view s79) 438 16 = C18.offset idx := by
      rw [rd_congr _ _ (fun k hk1 hk2 => hv79_dis k (Or.inl (by omega))), hv74_off]
    have hret : rd (view s79) 256 176 = C18.retained q := by
      rw [rd_congr _ _ (fun k hk1 hk2 => by rw [hv79_dis k (Or.inl (by omega)), hv74_dis k (Or.inl (by omega)) (Or.inl (by omega))]),
        ← rd_extractLsb'_8 _ 248 8 176 256 (by omega), h57_q, retained_eq_extract]
    have hm' : rd (view s79) 280 1024 = C18.middle v := by
      rw [rd_congr _ _ (fun k hk1 hk2 => by rw [hv79_dis k (Or.inl (by omega)), hv74_dis k (Or.inr (by omega)) (Or.inl (by omega))]),
        h57_mid]
    have hr' : rd (view s79) 408 240 = low240 r := by
      rw [rd_congr _ _ (fun k hk1 hk2 => by rw [hv79_dis k (Or.inl (by omega)), hv74_dis k (Or.inr (by omega)) (Or.inl (by omega))]),
        ← Nat.add_zero 408, ← rd_extractLsb'_8 _ 408 0 240 256 (by omega), Nat.mul_zero, h57_r, low240_eq_extract]
    rw [ht', ho', hret, hm', hr']
    rfl
  have hkeep80 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
      r ≠ .x22 → r ≠ .x28 → s80.getReg r = s0.getReg r :=
    fun r h1 h2 h3 h4 h10 h11 h12 h13 h22 h28 =>
      (hreg80 r h28).trans ((hkeep79 r h1 h2 h3 h4 h10 h11 h12 h13 h22).trans (hreg_s r h1))
  have hx28_80'' : s80.getReg .x28 =
      C18.feedB (!decide (c3pEven idx)) (C18.qDig o.compression idx (entryWords val)) := by
    rw [C18.feedB_even hev, C18.qDig_even o.compression hev]; exact hx28_80'
  refine trace_weaken (next s80 hpc80 (fun k hk => by rw [hv80]; exact hm79 k hk)
    ((hkeep80 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5_0)
    ((hkeep80 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19_0)
    ((hreg80 .x22 (by decide)).trans hx22_79') hx28_80''
    (fun r hr => hkeep80 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
    hX) (fun ex rs cs hP => by
      rw [C18.qDig_even o.compression hev, C18.qInput_even hev, C18.rDig_even o.compression hev,
        C18.rInput_even hev] at hP
      rwa [show 1 + (1 + cs) = 2 + cs by omega])

/-- Odd leaf front (`pc = 17 → 1401, 1402 → 1405..1462`, `61` steps, `2` oracle calls): the pair-merged
salt window `salt | values[0:128] | r[0:30] | tile | q[0:6] | offset | q[8:24]` with
`q = C(values[192:256])` at `432` and `r = C(values[128:192])` at `400`, built in the same scratch
`[256, 456)`; the fold word `q[24:32]` (`[456, 464)`) is left in `x28`. -/
private theorem check_leaf_odd_front {o : Oracle} {needed : Nat} {init s : MachineState}
    {idx : Index} {val : Entry} {valAddr saltAddr : Nat}
    {P : Exit → List PublicRow → Nat → Prop}
    (hnev : ¬ c3pEven idx)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 17))
    (hm : InputsUntouched init s)
    (hx5 : s.getReg .x5 = 0)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx.val)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 valAddr)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 saltAddr)
    (hva8 : valAddr % 8 = 0) (hvaLo : 712 ≤ valAddr) (hvaHi : valAddr + 256 ≤ 68719476736)
    (hsa8 : saltAddr % 8 = 0) (hsaLo : 712 ≤ saltAddr) (hsaHi : saltAddr + 16 ≤ 68719476736)
    (hval : rd (view init) valAddr 2048 = val)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 80) →
      InputsUntouched init t →
      t.getReg .x5 = 0 →
      t.getReg .x19 = BitVec.ofNat 64 idx.val →
      t.getReg .x22 = BitVec.ofNat 64 (saltAddr + 16) →
      t.getReg .x28 = C18.feedB (!decide (c3pEven idx)) (C18.qDig o.compression idx (entryWords val)) →
      (∀ r, r = .x16 ∨ r = .x20 ∨ r = .x21 ∨ r = .x23 ∨ r = .x29 ∨ r = .x24 ∨ r = .x15 → t.getReg r = s.getReg r) →
      rd (view t) 256 1600 = C18.input o.compression idx (entryWords val) (rd (view init) saltAddr 128) →
      TraceProp o needed t (fun ex rs cs =>
        P ex (.compression (C18.qInput idx (entryWords val)) (C18.qDig o.compression idx (entryWords val)) ::
          .compression (C18.rInput idx (entryWords val)) (C18.rDig o.compression idx (entryWords val)) :: rs)
          (2 + cs))) :
    TraceProp o (needed + 61) s P := by
  have hidx : idx.val < 16777216 := idx.isLt
  have hodd : idx.val % 2 = 1 := by
    have h : ¬ idx.val % 2 = 0 := hnev
    omega
  let salt : BitVec 128 := rd (view init) saltAddr 128
  let v := entryWords val
  let q := C18.qDig o.compression idx v
  let r := C18.rDig o.compression idx v
  have hdimC : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
  -- 17: JAL -> 1401 ; 1401: ANDI x1, x19, 1 ; 1402: BNE x1, x0 -> 1405
  rw [show needed + 61 = (needed + 58) + 3 by omega]
  refine trace_JAL0 (target := 1401) hpc (by omega) rfl (by decide) ?_
  intro s1401 hpc1401 hreg1401 hv1401
  refine trace_ANDI hpc1401 (by omega) rfl (by decide) ?_
  intro s1402 hpc1402 hx1_1402 hreg1402 hv1402
  have hx1o : s1402.getReg .x1 = BitVec.ofNat 64 1 := by
    rw [hx1_1402, hreg1401 .x19, hx19, word_andi1_lit _ (by omega), Nat.and_one_is_mod, hodd]
  have hne1402 : s1402.getReg .x1 ≠ s1402.getReg .x0 := by
    rw [hx1o, getReg_x0]; decide
  refine trace_BNE_true (target := 1405) hpc1402 (by omega) rfl hne1402 (by decide) ?_
  intro s1405 hpc1405 hreg1405 hv1405
  have hkeep1405 : ∀ r, r ≠ .x1 → s1405.getReg r = s.getReg r := fun r h1 =>
    (hreg1405 r).trans ((hreg1402 r h1).trans (hreg1401 r))
  have hv1405' : view s1405 = view s := by rw [hv1405, hv1402, hv1401]
  -- 1405..1408: x10 = x21 + 192, x11 = 64, x12 = 432, x13 = 0
  rw [show needed + 58 = (needed + 54) + 4 by omega]
  refine trace_ADDI hpc1405 (by omega) rfl (by decide) ?_
  intro s1406 hpc1406 hx10_1406 hreg1406 hv1406
  refine trace_ADDI hpc1406 (by omega) rfl (by decide) ?_
  intro s1407 hpc1407 hx11_1407 hreg1407 hv1407
  refine trace_ADDI hpc1407 (by omega) rfl (by decide) ?_
  intro s1408 hpc1408 hx12_1408 hreg1408 hv1408
  refine trace_ADDI hpc1408 (by omega) rfl (by decide) ?_
  intro s1409 hpc1409 hx13_1409 hreg1409 hv1409
  have hkeep1409 : ∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s1409.getReg r = s.getReg r :=
    fun r h1 h10 h11 h12 h13 => (hreg1409 r h13).trans ((hreg1408 r h12).trans ((hreg1407 r h11).trans
      ((hreg1406 r h10).trans (hkeep1405 r h1))))
  have hv1409' : view s1409 = view s := by rw [hv1409, hv1408, hv1407, hv1406, hv1405']
  have hx10_1409 : s1409.getReg .x10 = BitVec.ofNat 64 (valAddr + 192) := by
    rw [(hreg1409 .x10 (by decide)).trans ((hreg1408 .x10 (by decide)).trans ((hreg1407 .x10 (by decide)).trans hx10_1406)),
      hkeep1405 .x21 (by decide), hx21, add_ofNat_lit _ 192 (by decide)]
  have hx11_1409 : s1409.getReg .x11 = 64 := by
    rw [(hreg1409 .x11 (by decide)).trans ((hreg1408 .x11 (by decide)).trans hx11_1407), getReg_x0]; decide
  have hx12_1409 : s1409.getReg .x12 = BitVec.ofNat 64 432 := by
    rw [(hreg1409 .x12 (by decide)).trans hx12_1408, getReg_x0]; decide
  have hx13_1409' : s1409.getReg .x13 = 0 := by rw [hx13_1409, getReg_x0]; decide
  have hx5_1409 : s1409.getReg .x5 = 0 :=
    (hkeep1409 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5
  have h10nat1409 : (s1409.getReg .x10).toNat = valAddr + 192 := by rw [hx10_1409, word_toNat_of_lt _ (by omega)]
  have h12nat1409 : (s1409.getReg .x12).toNat = 432 := by rw [hx12_1409]; decide
  -- 1409: ECALL comp -> q at [432..464)
  rw [show needed + 54 = (needed + 53) + 1 by omega]
  refine trace_comp hpc1409 (by omega) rfl hx5_1409 hx13_1409' hx11_1409
    (by rw [h10nat1409]; omega) (by rw [h12nat1409])
    (by rw [h10nat1409]; omega) (by rw [h12nat1409]; omega) ?_
  intro s1410 hpc1410 hreg1410 hv1410
  have hQeq : rd (view s1409) (s1409.getReg .x10).toNat 512 = C18.qInput idx v := by
    rw [h10nat1409, hv1409', inputsUntouched_rd hm (by omega),
      ← rd_extractLsb'_8 _ valAddr 192 512 2048 (by omega), hval, C18.qInput_odd hnev, entry_c3pRInput]; rfl
  rw [hQeq] at hv1410 ⊢
  have hv1410_q : rd (view s1410) 432 256 = q := by
    rw [hv1410, h12nat1409]; erw [selfRead]; rfl
  have hv1410_dis : ∀ k, k < 8 * 432 ∨ 8 * 464 ≤ k → view s1410 k = view s k := by
    intro k hk
    rw [hv1410, h12nat1409, put, ite_eq_right (fun h => by rw [hdimC] at h; omega), hv1409']
  have hm1410 : InputsUntouched init s1410 := inputsUntouched_put hm hv1410_dis (by omega)
  -- 1410..1412: x10 = x21 + 128, x12 = 400 ; ECALL comp -> r at [400..432)
  rw [show needed + 53 = (needed + 50) + 3 by omega]
  refine trace_ADDI hpc1410 (by omega) rfl (by decide) ?_
  intro s1411 hpc1411 hx10_1411 hreg1411 hv1411
  refine trace_ADDI hpc1411 (by omega) rfl (by decide) ?_
  intro s1412 hpc1412 hx12_1412 hreg1412 hv1412
  have hkeep1412 : ∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s1412.getReg r = s.getReg r :=
    fun r h1 h10 h11 h12 h13 => (hreg1412 r h12).trans ((hreg1411 r h10).trans ((hreg1410 r).trans
      (hkeep1409 r h1 h10 h11 h12 h13)))
  have hx10_1412 : s1412.getReg .x10 = BitVec.ofNat 64 (valAddr + 128) := by
    rw [(hreg1412 .x10 (by decide)).trans hx10_1411, hreg1410 .x21,
      hkeep1409 .x21 (by decide) (by decide) (by decide) (by decide) (by decide), hx21,
      add_ofNat_lit _ 128 (by decide)]
  have hx12_1412' : s1412.getReg .x12 = BitVec.ofNat 64 400 := by rw [hx12_1412, getReg_x0]; decide
  have hx5_1412 : s1412.getReg .x5 = 0 :=
    (hkeep1412 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5
  have hx11_1412 : s1412.getReg .x11 = 64 :=
    (hreg1412 .x11 (by decide)).trans ((hreg1411 .x11 (by decide)).trans ((hreg1410 .x11).trans hx11_1409))
  have hx13_1412 : s1412.getReg .x13 = 0 :=
    (hreg1412 .x13 (by decide)).trans ((hreg1411 .x13 (by decide)).trans ((hreg1410 .x13).trans hx13_1409'))
  have h10nat1412 : (s1412.getReg .x10).toNat = valAddr + 128 := by rw [hx10_1412, word_toNat_of_lt _ (by omega)]
  have h12nat1412 : (s1412.getReg .x12).toNat = 400 := by rw [hx12_1412']; decide
  have hv1412' : view s1412 = view s1410 := by rw [hv1412, hv1411]
  refine trace_comp hpc1412 (by omega) rfl hx5_1412 hx13_1412 hx11_1412
    (by rw [h10nat1412]; omega) (by rw [h12nat1412])
    (by rw [h10nat1412]; omega) (by rw [h12nat1412]; omega) ?_
  intro s1413 hpc1413 hreg1413 hv1413
  have hReq : rd (view s1412) (s1412.getReg .x10).toNat 512 = C18.rInput idx v := by
    rw [h10nat1412, hv1412', inputsUntouched_rd hm1410 (by omega),
      ← rd_extractLsb'_8 _ valAddr 128 512 2048 (by omega), hval, C18.rInput_odd hnev, entry_midB]; rfl
  rw [hReq] at hv1413 ⊢
  have hv1413_dis : ∀ k, k < 8 * 400 ∨ 8 * 432 ≤ k → view s1413 k = view s1410 k := by
    intro k hk
    rw [hv1413, h12nat1412, put, ite_eq_right (fun h => by rw [hdimC] at h; omega), hv1412']
  have hm1413 : InputsUntouched init s1413 := inputsUntouched_put hm1410 hv1413_dis (by omega)
  have h1413_q : rd (view s1413) 432 256 = q := by
    rw [rd_congr _ _ (fun k hk1 hk2 => hv1413_dis k (Or.inr (by omega))), hv1410_q]
  have h1413_r : rd (view s1413) 400 256 = r := by
    rw [hv1413, h12nat1412]; erw [selfRead]; rfl
  have hkeep1413 : ∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s1413.getReg r = s.getReg r :=
    fun r h1 h10 h11 h12 h13 => (hreg1413 r).trans (hkeep1412 r h1 h10 h11 h12 h13)
  have hx21_1413 : s1413.getReg .x21 = BitVec.ofNat 64 valAddr :=
    (hkeep1413 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21
  have hx0_1413 : s1413.getReg .x0 = 0 := rfl
  -- 1413..1444: copy 16 words [valAddr .. valAddr + 128) -> [272 .. 400)
  rw [show needed + 50 = (needed + 18) + 2 * 16 by omega]
  refine trace_copyWords 16 hpc1413 (by omega) (fun k hk => checkExpected_oddCopy hk)
    (by decide) (by decide)
    (by rw [hx21_1413, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx21_1413, word_toNat_of_lt _ (by omega)]; omega)
    (by rw [hx0_1413]; decide) (by rw [hx0_1413]; decide)
    (Or.inl (by rw [hx0_1413, hx21_1413, word_toNat_of_lt _ (by omega), show (0 : Word).toNat = 0 from rfl]; omega))
    (by decide) (by decide) ?_
  intro s1445 hpc1445 hreg1445 hv1445_dis hv1445_rd
  have h21nat1413 : (s1413.getReg .x21).toNat = valAddr := by rw [hx21_1413, word_toNat_of_lt _ (by omega)]
  have h0nat1413 : (s1413.getReg .x0).toNat = 0 := rfl
  rw [h0nat1413, Nat.zero_add] at hv1445_dis hv1445_rd
  rw [h21nat1413] at hv1445_rd
  have hm1445 : InputsUntouched init s1445 := inputsUntouched_put hm1413 hv1445_dis (by omega)
  have hkeep1445 : ∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s1445.getReg r = s.getReg r :=
    fun r h1 h10 h11 h12 h13 => (hreg1445 r h1).trans (hkeep1413 r h1 h10 h11 h12 h13)
  have h1445_q : rd (view s1445) 432 256 = q := by
    rw [rd_congr _ _ (fun k hk1 hk2 => hv1445_dis k (Or.inr (by omega))), h1413_q]
  have h1445_r : rd (view s1445) 400 256 = r := by
    rw [rd_congr _ _ (fun k hk1 hk2 => hv1445_dis k (Or.inr (by omega))), h1413_r]
  have h1445_mid : rd (view s1445) 272 1024 = C18.middleOdd v := by
    rw [hv1445_rd, rd_congr _ _ (fun k hk1 hk2 => hm1413 k (by omega)),
      ← rd_extractLsb'_8 _ valAddr 0 1024 2048 (by omega), hval, entry_middleOdd]; rfl
  have hx19_1445 : s1445.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hkeep1445 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19
  -- 1445..1446: SRLI x1, x19, 12 ; SH x0, x1, 430 (tile)
  rw [show needed + 18 = (needed + 16) + 2 by omega]
  refine trace_SRLI hpc1445 (by omega) rfl (by decide) ?_
  intro s1446 hpc1446 hx1_1446 hreg1446 hv1446
  have hx1_1446' : s1446.getReg .x1 = BitVec.ofNat 64 (idx.val / 4096) := by
    rw [hx1_1446, hx19_1445, word_srli_k _ 12 (by omega) (by decide)]; rfl
  refine trace_SH hpc1446 (by omega) rfl (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide) ?_
  intro s1447 hpc1447 hreg1447 hv1447
  have hv1447' : view s1447 = put (view s1445) 430 (C18.tile idx) := by
    rw [hv1447, hv1446, show (s1446.getReg .x0 + signExtend12 430).toNat = 430 by rw [getReg_x0]; decide, hx1_1446']
    congr 1
    unfold C18.tile
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : idx.val / 4096 < 2 ^ 16)]
  -- 1447..1455: offset = 416 * ((idx % 4096) / 2) + 216 into x2 ; SH x0, x2, 438
  rw [show needed + 16 = (needed + 7) + 9 by omega]
  have hx19_1447 : s1447.getReg .x19 = BitVec.ofNat 64 idx.val :=
    (hreg1447 .x19).trans ((hreg1446 .x19 (by decide)).trans hx19_1445)
  refine trace_SLLI hpc1447 (by omega) rfl (by decide) ?_
  intro s1448 hpc1448 hx1_1448 hreg1448 hv1448
  have hx1_1448' : s1448.getReg .x1 = BitVec.ofNat 64 idx.val <<< 52 := by
    rw [hx1_1448, hx19_1447]; rfl
  refine trace_SRLI hpc1448 (by omega) rfl (by decide) ?_
  intro s1449 hpc1449 hx2_1449 hreg1449 hv1449
  have hx2_1449' : s1449.getReg .x2 = BitVec.ofNat 64 ((idx.val % 4096) / 2) := by
    rw [hx2_1449, hx1_1448']; exact slli52_srli53 idx.val
  have hm2 : (idx.val % 4096) / 2 < 2048 := by omega
  refine trace_SLLI hpc1449 (by omega) rfl (by decide) ?_
  intro s1450 hpc1450 hx3_1450 hreg1450 hv1450
  have hx3_1450' : s1450.getReg .x3 = BitVec.ofNat 64 (256 * ((idx.val % 4096) / 2)) := by
    rw [hx3_1450, hx2_1449', word_slli_k _ 8 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx2_1450 : s1450.getReg .x2 = BitVec.ofNat 64 ((idx.val % 4096) / 2) := (hreg1450 .x2 (by decide)).trans hx2_1449'
  refine trace_SLLI hpc1450 (by omega) rfl (by decide) ?_
  intro s1451 hpc1451 hx4_1451 hreg1451 hv1451
  have hx4_1451' : s1451.getReg .x4 = BitVec.ofNat 64 (128 * ((idx.val % 4096) / 2)) := by
    rw [hx4_1451, hx2_1450, word_slli_k _ 7 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx3_1451 : s1451.getReg .x3 = BitVec.ofNat 64 (256 * ((idx.val % 4096) / 2)) := (hreg1451 .x3 (by decide)).trans hx3_1450'
  have hx2_1451 : s1451.getReg .x2 = BitVec.ofNat 64 ((idx.val % 4096) / 2) := (hreg1451 .x2 (by decide)).trans hx2_1450
  refine trace_ADD hpc1451 (by omega) rfl (by decide) ?_
  intro s1452 hpc1452 hx3_1452 hreg1452 hv1452
  have hx3_1452' : s1452.getReg .x3 = BitVec.ofNat 64 (384 * ((idx.val % 4096) / 2)) := by
    rw [hx3_1452, hx3_1451, hx4_1451', ← BitVec.ofNat_add]; congr 1; omega
  have hx2_1452 : s1452.getReg .x2 = BitVec.ofNat 64 ((idx.val % 4096) / 2) := (hreg1452 .x2 (by decide)).trans hx2_1451
  refine trace_SLLI hpc1452 (by omega) rfl (by decide) ?_
  intro s1453 hpc1453 hx4_1453 hreg1453 hv1453
  have hx4_1453' : s1453.getReg .x4 = BitVec.ofNat 64 (32 * ((idx.val % 4096) / 2)) := by
    rw [hx4_1453, hx2_1452, word_slli_k _ 5 (by omega) (by decide), Nat.mul_comm]; rfl
  have hx3_1453 : s1453.getReg .x3 = BitVec.ofNat 64 (384 * ((idx.val % 4096) / 2)) := (hreg1453 .x3 (by decide)).trans hx3_1452'
  refine trace_ADD hpc1453 (by omega) rfl (by decide) ?_
  intro s1454 hpc1454 hx2_1454 hreg1454 hv1454
  have hx2_1454' : s1454.getReg .x2 = BitVec.ofNat 64 (416 * ((idx.val % 4096) / 2)) := by
    rw [hx2_1454, hx3_1453, hx4_1453', ← BitVec.ofNat_add]; congr 1; omega
  refine trace_ADDI hpc1454 (by omega) rfl (by decide) ?_
  intro s1455 hpc1455 hx2_1455 hreg1455 hv1455
  have hx2_1455' : s1455.getReg .x2 = BitVec.ofNat 64 (416 * ((idx.val % 4096) / 2) +
      216 * (idx.val % 2)) := by
    rw [hx2_1455, hx2_1454', add_ofNat_lit _ 216 (by decide)]; congr 1; omega
  refine trace_SH hpc1455 (by omega) rfl (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide) ?_
  intro s1456 hpc1456 hreg1456 hv1456
  have hv1456_dis : ∀ k, (k < 8 * 430 ∨ 8 * 432 ≤ k) → (k < 8 * 438 ∨ 8 * 440 ≤ k) → view s1456 k = view s1445 k := by
    intro k hk1 hk2
    rw [hv1456, show (s1455.getReg .x0 + signExtend12 438).toNat = 438 by rw [getReg_x0]; decide, put,
      ite_eq_right (by omega), hv1455, hv1454, hv1453, hv1452, hv1451, hv1450, hv1449, hv1448, hv1447',
      put, ite_eq_right (by omega)]
  have hv1456_tile : rd (view s1456) 430 16 = C18.tile idx := by
    have ht0 : rd (view s1456) 430 16 = rd (view s1447) 430 16 :=
      rd_congr _ _ (fun k ha hb => by
        rw [hv1456, show (s1455.getReg .x0 + signExtend12 438).toNat = 438 by rw [getReg_x0]; decide, put,
          ite_eq_right (by omega), hv1455, hv1454, hv1453, hv1452, hv1451, hv1450, hv1449, hv1448])
    rw [ht0, hv1447', selfRead]
  have hv1456_off : rd (view s1456) 438 16 = C18.offset idx := by
    rw [hv1456, show (s1455.getReg .x0 + signExtend12 438).toNat = 438 by rw [getReg_x0]; decide, selfRead,
      hx2_1455', offset_mod_4096]
  have hkeep1456 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 →
      r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s1456.getReg r = s.getReg r := by
    intro r h1 h2 h3 h4 h10 h11 h12 h13
    exact (hreg1456 r).trans ((hreg1455 r h2).trans ((hreg1454 r h2).trans ((hreg1453 r h4).trans
      ((hreg1452 r h3).trans ((hreg1451 r h4).trans ((hreg1450 r h3).trans ((hreg1449 r h2).trans
      ((hreg1448 r h1).trans ((hreg1447 r).trans ((hreg1446 r h1).trans
        (hkeep1445 r h1 h10 h11 h12 h13)))))))))))
  have hx22_1456 : s1456.getReg .x22 = BitVec.ofNat 64 saltAddr :=
    (hkeep1456 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx22
  have hm1456 : InputsUntouched init s1456 := fun k hk => by
    rw [hv1456_dis k (Or.inr (by omega)) (Or.inr (by omega)), hm1445 k hk]
  -- 1456..1460: copy salt [saltAddr .. saltAddr + 16) -> [256 .. 272) and x22 += 16
  rw [show needed + 7 = (needed + 2) + 5 by omega]
  have ha1456_0 : (s1456.getReg .x22 + signExtend12 0).toNat = saltAddr := by
    rw [hx22_1456, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero, word_toNat_of_lt _ (by omega)]
  refine trace_LD hpc1456 (by omega) rfl (by decide) (by rw [ha1456_0]; exact hsa8) (by rw [ha1456_0]; omega) ?_
  intro s1457 hpc1457 hx1_1457 hreg1457 hv1457
  refine trace_SD hpc1457 (by omega) rfl (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide) ?_
  intro s1458 hpc1458 hreg1458 hv1458
  have ha1458_8 : (s1458.getReg .x22 + signExtend12 8).toNat = saltAddr + 8 := by
    rw [hreg1458 .x22, hreg1457 .x22 (by decide), hx22_1456, add_ofNat_lit _ 8 (by decide), word_toNat_of_lt _ (by omega)]
  refine trace_LD hpc1458 (by omega) rfl (by decide) (by rw [ha1458_8]; omega) (by rw [ha1458_8]; omega) ?_
  intro s1459 hpc1459 hx1_1459 hreg1459 hv1459
  refine trace_SD hpc1459 (by omega) rfl (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide) ?_
  intro s1460 hpc1460 hreg1460 hv1460
  refine trace_ADDI hpc1460 (by omega) rfl (by decide) ?_
  intro s1461 hpc1461 hx22_1461 hreg1461 hv1461
  have hx22_1461' : s1461.getReg .x22 = BitVec.ofNat 64 (saltAddr + 16) := by
    rw [hx22_1461, hreg1460 .x22, hreg1459 .x22 (by decide), hreg1458 .x22, hreg1457 .x22 (by decide),
      hx22_1456, add_ofNat_lit _ 16 (by decide)]
  have hv1461_dis : ∀ k, k < 8 * 256 ∨ 8 * 272 ≤ k → view s1461 k = view s1456 k := by
    intro k hk
    rw [hv1461, hv1460, show (s1459.getReg .x0 + signExtend12 264).toNat = 264 by rw [getReg_x0]; decide, put, ite_eq_right (by omega),
      hv1459, hv1458, show (s1457.getReg .x0 + signExtend12 256).toNat = 256 by rw [getReg_x0]; decide, put, ite_eq_right (by omega), hv1457]
  have hm1461 : InputsUntouched init s1461 := inputsUntouched_put hm1456 hv1461_dis (by omega)
  have hv1461_salt : rd (view s1461) 256 128 = salt := by
    rw [concatRead (view s1461) 256 8 64]
    have hs0 : rd (view s1461) 256 64 = rd (view init) saltAddr 64 := by
      have hc : rd (view s1461) 256 64 = rd (view s1458) 256 64 :=
        rd_congr _ _ (fun k hk1 hk2 => by rw [hv1461, hv1460, show (s1459.getReg .x0 + signExtend12 264).toNat = 264 by rw [getReg_x0]; decide,
          put, ite_eq_right (by omega), hv1459])
      rw [hc, hv1458, show (s1457.getReg .x0 + signExtend12 256).toNat = 256 by rw [getReg_x0]; decide, selfRead, hx1_1457, ha1456_0,
        inputsUntouched_rd hm1456 hsaLo]
    have hs1 : rd (view s1461) 264 64 = rd (view init) (saltAddr + 8) 64 := by
      rw [hv1461, hv1460, show (s1459.getReg .x0 + signExtend12 264).toNat = 264 by rw [getReg_x0]; decide, selfRead, hx1_1459, ha1458_8]
      rw [rd_congr _ _ (fun k hk1 hk2 => by rw [hv1458, show (s1457.getReg .x0 + signExtend12 256).toNat = 256 by rw [getReg_x0]; decide,
        put, ite_eq_right (by omega), hv1457]), inputsUntouched_rd hm1456 (by omega)]
    rw [hs0, hs1, ← concatRead (view init) saltAddr 8 64]
  have hkeep1461 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 →
      r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x22 → s1461.getReg r = s.getReg r :=
    fun r h1 h2 h3 h4 h10 h11 h12 h13 h22 =>
      (hreg1461 r h22).trans ((hreg1460 r).trans ((hreg1459 r h1).trans ((hreg1458 r).trans
        ((hreg1457 r h1).trans (hkeep1456 r h1 h2 h3 h4 h10 h11 h12 h13)))))
  -- 1461: LD x28, 456(x0) (fold word q[24:32]) ; 1462: JAL -> 80
  rw [show needed + 2 = (needed + 1) + 1 by omega]
  refine trace_LD hpc1461 (by omega) rfl (by decide) (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide) ?_
  intro s1462 hpc1462 hx28_1462 hreg1462 hv1462
  have hx28_1462' : s1462.getReg .x28 = q.extractLsb' 192 64 := by
    have hr456 : rd (view s1461) (432 + 24) 64 = rd (view s1413) (432 + 24) 64 :=
      rd_congr _ _ (fun k hk1 hk2 => by
        rw [hv1461_dis k (Or.inr (by omega)), hv1456_dis k (Or.inr (by omega)) (Or.inr (by omega)),
          hv1445_dis k (Or.inr (by omega))])
    rw [hx28_1462, show (s1461.getReg .x0 + signExtend12 456).toNat = 432 + 24 by rw [getReg_x0]; decide, hr456,
      ← rd_extractLsb'_8 _ 432 24 64 256 (by omega), h1413_q]
  refine trace_JAL0 (target := 80) hpc1462 (by omega) rfl (by decide) ?_
  intro s80 hpc80 hreg80 hv80
  have hv80' : view s80 = view s1461 := by rw [hv80, hv1462]
  -- the odd window `[256, 456)` is `C18.inputOdd`
  have hX : rd (view s80) 256 1600 = C18.input o.compression idx v salt := by
    rw [hv80', C18.input_odd_of hnev]
    have hb0 : rd (view s1461) 256 1600 = rd (view s1461) 272 1472 ++ rd (view s1461) 256 128 :=
      concatRead (view s1461) 256 16 1472
    have hb1 : rd (view s1461) 272 1472 = rd (view s1461) 432 192 ++ rd (view s1461) 272 1280 :=
      concatRead (view s1461) 272 160 192
    have hb2 : rd (view s1461) 432 192 = rd (view s1461) 438 144 ++ rd (view s1461) 432 48 :=
      concatRead (view s1461) 432 6 144
    have hb3 : rd (view s1461) 438 144 = rd (view s1461) 440 128 ++ rd (view s1461) 438 16 :=
      concatRead (view s1461) 438 2 128
    have hb4 : rd (view s1461) 272 1280 = rd (view s1461) 400 256 ++ rd (view s1461) 272 1024 :=
      concatRead (view s1461) 272 128 256
    have hb5 : rd (view s1461) 400 256 = rd (view s1461) 430 16 ++ rd (view s1461) 400 240 :=
      concatRead (view s1461) 400 30 16
    rw [hb0, hv1461_salt, hb1, hb2, hb3, hb4, hb5]
    have hq2 : rd (view s1461) 440 128 = q.extractLsb' 64 128 := by
      have hc : rd (view s1461) (432 + 8) 128 = rd (view s1413) (432 + 8) 128 :=
        rd_congr _ _ (fun k hk1 hk2 => by
          rw [hv1461_dis k (Or.inr (by omega)), hv1456_dis k (Or.inr (by omega)) (Or.inr (by omega)),
            hv1445_dis k (Or.inr (by omega))])
      have he : rd (view s1413) (432 + 8) 128 = q.extractLsb' (8 * 8) 128 := by
        rw [← rd_extractLsb'_8 _ 432 8 128 256 (by omega), h1413_q]
      exact hc.trans he
    have ho' : rd (view s1461) 438 16 = C18.offset idx := by
      rw [rd_congr _ _ (fun k hk1 hk2 => hv1461_dis k (Or.inr (by omega))), hv1456_off]
    have hq0 : rd (view s1461) 432 48 = q.extractLsb' 0 48 := by
      have hc : rd (view s1461) (432 + 0) 48 = rd (view s1413) (432 + 0) 48 :=
        rd_congr _ _ (fun k hk1 hk2 => by
          rw [hv1461_dis k (Or.inr (by omega)), hv1456_dis k (Or.inr (by omega)) (Or.inl (by omega)),
            hv1445_dis k (Or.inr (by omega))])
      have he : rd (view s1413) (432 + 0) 48 = q.extractLsb' (8 * 0) 48 := by
        rw [← rd_extractLsb'_8 _ 432 0 48 256 (by omega), h1413_q]
      exact hc.trans he
    have ht' : rd (view s1461) 430 16 = C18.tile idx := by
      rw [rd_congr _ _ (fun k hk1 hk2 => hv1461_dis k (Or.inr (by omega))), hv1456_tile]
    have hr' : rd (view s1461) 400 240 = low240 r := by
      have hc : rd (view s1461) (400 + 0) 240 = rd (view s1413) (400 + 0) 240 :=
        rd_congr _ _ (fun k hk1 hk2 => by
          rw [hv1461_dis k (Or.inr (by omega)), hv1456_dis k (Or.inl (by omega)) (Or.inl (by omega)),
            hv1445_dis k (Or.inr (by omega))])
      have he : rd (view s1413) (400 + 0) 240 = r.extractLsb' (8 * 0) 240 := by
        rw [← rd_extractLsb'_8 _ 400 0 240 256 (by omega), h1413_r]
      exact hc.trans he
    have hm' : rd (view s1461) 272 1024 = C18.middleOdd v := by
      rw [rd_congr _ _ (fun k hk1 hk2 => by
        rw [hv1461_dis k (Or.inr (by omega)), hv1456_dis k (Or.inl (by omega)) (Or.inl (by omega))]), h1445_mid]
    rw [hq2, ho', hq0, ht', hr', hm']
    rfl
  have hkeep80 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
      r ≠ .x22 → r ≠ .x28 → s80.getReg r = s.getReg r :=
    fun r h1 h2 h3 h4 h10 h11 h12 h13 h22 h28 =>
      (hreg80 r).trans ((hreg1462 r h28).trans (hkeep1461 r h1 h2 h3 h4 h10 h11 h12 h13 h22))
  have hx28_80 : s80.getReg .x28 =
      C18.feedB (!decide (c3pEven idx)) (C18.qDig o.compression idx (entryWords val)) := by
    rw [C18.feedB_odd hnev]; exact (hreg80 .x28).trans hx28_1462'
  refine trace_weaken (next s80 hpc80 (fun k hk => by rw [hv80']; exact hm1461 k hk)
    ((hkeep80 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hx5)
    ((hkeep80 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hx19)
    ((hreg80 .x22).trans ((hreg1462 .x22 (by decide)).trans hx22_1461')) hx28_80
    (fun r hr => hkeep80 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
    hX) (fun ex rs cs hP => by rwa [show 1 + (1 + cs) = 2 + cs by omega])

/-- Leaf verification for both parities (`pc = 17 → 106`, at most `93` steps, `3` oracle calls). -/
private theorem check_leaf_eval {o : Oracle} {needed : Nat} {init s : MachineState}
    {idx : Index} {val : Entry} {valAddr saltAddr : Nat}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 17))
    (hm : InputsUntouched init s)
    (hx5 : s.getReg .x5 = 0)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx.val)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 valAddr)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 saltAddr)
    (hva8 : valAddr % 8 = 0) (hvaLo : 712 ≤ valAddr) (hvaHi : valAddr + 256 ≤ 68719476736)
    (hsa8 : saltAddr % 8 = 0) (hsaLo : 712 ≤ saltAddr) (hsaHi : saltAddr + 16 ≤ 68719476736)
    (hval : rd (view init) valAddr 2048 = val)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 106) →
      InputsUntouched init t →
      t.getReg .x5 = 0 → t.getReg .x10 = 0 → t.getReg .x11 = 64 →
      t.getReg .x12 = 64 → t.getReg .x13 = 0 →
      t.getReg .x19 = BitVec.ofNat 64 idx.val →
      t.getReg .x22 = BitVec.ofNat 64 (saltAddr + 16) →
      (∀ r, r = .x16 ∨ r = .x20 ∨ r = .x21 ∨ r = .x23 ∨ r = .x29 ∨ r = .x24 ∨ r = .x15 → t.getReg r = s.getReg r) →
      rd (view t) 64 256 =
        C18.digest o.compression o.permutation idx (entryWords val) (rd (view init) saltAddr 128) →
      let salt := rd (view init) saltAddr 128
      let v := entryWords val
      let rQ : PublicRow := .compression (C18.qInput idx v) (C18.qDig o.compression idx v)
      let rR : PublicRow := .compression (C18.rInput idx v) (C18.rDig o.compression idx v)
      let rP : PublicRow := .permutation (C18.input o.compression idx v salt)
        (o.permutation (C18.input o.compression idx v salt))
      TraceProp o needed t (fun ex rs cs => P ex (rQ :: rR :: rP :: rs) (3 + cs))) :
    TraceProp o (needed + 93) s P := by
  -- the common continuation from the permutation call (`pc = 80`)
  have K : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * 80) →
      InputsUntouched init t →
      t.getReg .x5 = 0 →
      t.getReg .x19 = BitVec.ofNat 64 idx.val →
      t.getReg .x22 = BitVec.ofNat 64 (saltAddr + 16) →
      t.getReg .x28 = C18.feedB (!decide (c3pEven idx)) (C18.qDig o.compression idx (entryWords val)) →
      (∀ r, r = .x16 ∨ r = .x20 ∨ r = .x21 ∨ r = .x23 ∨ r = .x29 ∨ r = .x24 ∨ r = .x15 → t.getReg r = s.getReg r) →
      rd (view t) 256 1600 = C18.input o.compression idx (entryWords val) (rd (view init) saltAddr 128) →
      TraceProp o (needed + 26) t (fun ex rs cs =>
        P ex (.compression (C18.qInput idx (entryWords val)) (C18.qDig o.compression idx (entryWords val)) ::
          .compression (C18.rInput idx (entryWords val)) (C18.rDig o.compression idx (entryWords val)) :: rs)
          (2 + cs)) := by
    intro t hpct hmt hx5t hx19t hx22t hx28t hkeept hXt
    refine check_leaf_tail_eval (idx := idx) hpct hmt hx5t hx19t hx28t hXt ?_
    intro u hpcu hmu hx10u hx11u hx12u hx13u hkeepu hdigu
    refine trace_weaken (next u hpcu hmu
      ((hkeepu .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hx5t)
      hx10u hx11u hx12u hx13u
      ((hkeepu .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hx19t)
      ((hkeepu .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hx22t)
      (fun r hr => (hkeepu r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hkeept r hr))
      (hdigu.trans (C18.digest_place _ _ _ _ _).symm))
      (fun ex rs cs hP => by rwa [show 2 + (1 + cs) = 3 + cs by omega])
  by_cases hev : c3pEven idx
  · rw [show needed + 93 = (needed + 26) + 67 by omega]
    exact check_leaf_even_front hev hpc hm hx5 hx19 hx21 hx22 hva8 hvaLo hvaHi hsa8 hsaLo hsaHi hval K
  · refine trace_mono (n1 := (needed + 26) + 61) (by omega) ?_
    exact check_leaf_odd_front hev hpc hm hx5 hx19 hx21 hx22 hva8 hvaLo hvaHi hsa8 hsaLo hsaHi hval K

/-! ### Merkle path verification (`pc = 106..751`, `17` levels, `17` oracle calls) -/

private theorem check_path_tail_eval {o : Oracle} {needed basePc sibAddr : Nat}
    {init s : MachineState} {node : Nat} {cur sib : Digest}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * basePc)) (hlim : basePc + 36 ≤ 1463)
    (hcode : ∀ j < 36, checkExpected (basePc + j) = checkPathTailExpected j)
    (hm : InputsUntouched init s)
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (node % 2))
    (hx5 : s.getReg .x5 = 0) (hx10 : s.getReg .x10 = 0) (hx11 : s.getReg .x11 = 64)
    (hx12 : s.getReg .x12 = 64) (hx13 : s.getReg .x13 = 0)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 sibAddr)
    (hsibAl : sibAddr % 8 = 0) (hsibLo : 712 ≤ sibAddr) (hsibHi : sibAddr + 32 ≤ 68719476736)
    (hcur : rd (view s) 64 256 = cur) (hsib : rd (view init) sibAddr 256 = sib)
    (next : ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (basePc + 36)) →
      InputsUntouched init t →
      t.getReg .x5 = 0 → t.getReg .x10 = 0 → t.getReg .x11 = 64 →
      t.getReg .x12 = 64 → t.getReg .x13 = 0 →
      t.getReg .x22 = BitVec.ofNat 64 (sibAddr + 32) →
      (∀ r, r = .x16 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x23 ∨ r = .x29 ∨ r = .x24 ∨ r = .x15 → t.getReg r = s.getReg r) →
      rd (view t) 64 256 = o.compression (pathPair node cur sib) →
      TraceProp o needed t (fun ex rs cs =>
        P ex (.compression (pathPair node cur sib) (o.compression (pathPair node cur sib)) :: rs) (1 + cs))) :
    TraceProp o (needed + 20) s P := by
  have hcode' : ∀ j < 36, checkExpected (basePc + j) = checkPathTailExpected j := hcode
  rcases Nat.mod_two_eq_zero_or_one node with hpar | hpar
  · -- Even: node % 2 = 0 (20 steps)
    have h1eq0 : s.getReg .x1 = s.getReg .x0 := by rw [hx1, hpar]; rfl
    rw [show needed + 20 = (needed + 19) + 1 by omega]
    refine trace_BNE_false hpc (by omega) (by rw [show basePc = basePc + 0 by omega, hcode' 0 (by omega)]; rfl) h1eq0 ?_
    intro s1 hpc1 hreg1 hv1
    -- 1..8: copy4 x0 x0 64 0
    rw [show needed + 19 = (needed + 11) + 8 by omega]
    refine trace_copy4 hpc1 (by omega) (fun j hj => by
        rw [show basePc + 1 + j = basePc + (1 + j) by omega, hcode' (1 + j) (by omega)]
        unfold checkPathTailExpected
        rw [ite_eq_right (by omega), ite_eq_left (by omega), show 1 + j - 1 = j by omega])
      (by decide) (by decide)
      (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide)
      (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide)
      (Or.inl (by rw [getReg_x0]; decide))
      (by decide) (by decide) ?_
    intro s9 hpc9 hreg9 hv9_dis hv9_rd
    rw [show (s1.getReg .x0).toNat = 0 from rfl, Nat.zero_add] at hv9_dis hv9_rd
    have hm9 : InputsUntouched init s9 := inputsUntouched_put (fun k hk => by rw [hv1]; exact hm k hk) hv9_dis (by omega)
    have hx22_9 : s9.getReg .x22 = BitVec.ofNat 64 sibAddr :=
      (hreg9 .x22 (by decide)).trans ((hreg1 .x22).trans hx22)
    have hcur9 : rd (view s9) 0 256 = cur := by rw [hv9_rd, rd_congr _ _ (fun k _ _ => by rw [hv1]), hcur]
    -- 9..16: copy4 x0 x22 0 32
    rw [show needed + 11 = (needed + 3) + 8 by omega]
    refine trace_copy4 hpc9 (by omega) (fun j hj => by
        rw [show basePc + 1 + 8 + j = basePc + (9 + j) by omega, hcode' (9 + j) (by omega)]
        unfold checkPathTailExpected
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 9 + j - 9 = j by omega])
      (by decide) (by decide)
      (by rw [hx22_9, word_toNat_of_lt _ (by omega)]; omega)
      (by rw [hx22_9, word_toNat_of_lt _ (by omega)]; omega)
      (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide)
      (Or.inl (by rw [getReg_x0, hx22_9, word_toNat_of_lt _ (by omega), show (0 : Word).toNat = 0 from rfl]; omega))
      (by decide) (by decide) ?_
    intro s17 hpc17 hreg17 hv17_dis hv17_rd
    have h22nat17 : (s9.getReg .x22).toNat = sibAddr := by rw [hx22_9, word_toNat_of_lt _ (by omega)]
    rw [show (s9.getReg .x0).toNat = 0 from rfl, Nat.zero_add] at hv17_dis hv17_rd
    rw [h22nat17, Nat.add_zero] at hv17_rd
    have hm17 : InputsUntouched init s17 := inputsUntouched_put hm9 hv17_dis (by omega)
    have hinp17 : rd (view s17) 0 512 = pathPair node cur sib := by
      have hcur17 : rd (view s17) 0 (8 * 32) = cur := by
        change rd (view s17) 0 256 = cur
        rw [rd_congr _ _ (fun k hk1 hk2 => hv17_dis k (Or.inl (by omega))), hcur9]
      rw [concatRead (view s17) 0 32 256, Nat.zero_add,
        hv17_rd, inputsUntouched_rd hm9 hsibLo, hsib, hcur17]
      unfold pathPair; rw [ite_eq_left hpar]
    -- 17: JAL x0 +68 -> 34
    refine trace_JAL0 (target := basePc + 34) hpc17 (by omega)
      (by rw [show basePc + 1 + 8 + 8 = basePc + 17 by omega, hcode' 17 (by omega)]; rfl)
      (by apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, word_toNat_of_lt _ (by omega),
            show (BitVec.signExtend 64 (68 : BitVec 21)).toNat = 68 by decide,
            word_toNat_of_lt _ (by omega), Nat.mod_eq_of_lt (by omega)]
          omega) ?_
    intro s34 hpc34 hreg34 hv34
    have hkeep34 : ∀ r, r ≠ .x0 → r ≠ .x1 → s34.getReg r = s.getReg r := fun r _ hr1 =>
      (hreg34 r).trans ((hreg17 r hr1).trans ((hreg9 r hr1).trans (hreg1 r)))
    have hx5_34 : s34.getReg .x5 = 0 := (hkeep34 .x5 (by decide) (by decide)).trans hx5
    have hx10_34 : s34.getReg .x10 = 0 := (hkeep34 .x10 (by decide) (by decide)).trans hx10
    have hx11_34 : s34.getReg .x11 = 64 := (hkeep34 .x11 (by decide) (by decide)).trans hx11
    have hx12_34 : s34.getReg .x12 = 64 := (hkeep34 .x12 (by decide) (by decide)).trans hx12
    have hx13_34 : s34.getReg .x13 = 0 := (hkeep34 .x13 (by decide) (by decide)).trans hx13
    have hinp34 : rd (view s34) (s34.getReg .x10).toNat 512 = pathPair node cur sib := by
      rw [hx10_34, show (0 : Word).toNat = 0 from rfl, rd_congr _ _ (fun k _ _ => by rw [hv34]), hinp17]
    -- 34: ECALL comp
    refine trace_comp hpc34 (by omega)
      (by rw [show basePc + 34 = basePc + 34 by omega, hcode' 34 (by omega)]; rfl)
      hx5_34 hx13_34 hx11_34
      (by rw [hx10_34]; decide) (by rw [hx12_34]; decide)
      (by rw [hx10_34]; decide) (by rw [hx12_34]; decide) ?_
    intro s35 hpc35 hreg35 hv35
    rw [hinp34] at hv35 ⊢
    -- 35: ADDI x22, x22, 32
    refine trace_ADDI hpc35 (by omega)
      (by rw [show basePc + 34 + 1 = basePc + 35 by omega, hcode' 35 (by omega)]; rfl) (by decide) ?_
    intro s36 hpc36 hx22_36 hreg36 hv36
    have hv36_dis : ∀ k, k < 8 * 64 ∨ 8 * 96 ≤ k → view s36 k = view s17 k := by
      intro k hk; have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
      rw [hv36, hv35, hx12_34, show (64 : Word).toNat = 64 by decide, put,
        ite_eq_right (fun h => by rw [hdim] at h; omega), hv34]
    refine next s36 hpc36
      (inputsUntouched_put hm17 hv36_dis (by omega))
      ((hreg36 .x5 (by decide)).trans ((hreg35 .x5).trans hx5_34))
      ((hreg36 .x10 (by decide)).trans ((hreg35 .x10).trans hx10_34))
      ((hreg36 .x11 (by decide)).trans ((hreg35 .x11).trans hx11_34))
      ((hreg36 .x12 (by decide)).trans ((hreg35 .x12).trans hx12_34))
      ((hreg36 .x13 (by decide)).trans ((hreg35 .x13).trans hx13_34))
      (by rw [hx22_36, hreg35 .x22, hreg34 .x22, hreg17 .x22 (by decide), hx22_9, add_ofNat_lit _ 32 (by decide)])
      (fun r hr => (hreg36 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((hreg35 r).trans (hkeep34 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))))
      (by rw [hv36, hv35, hx12_34, show (64 : Word).toNat = 64 by decide]; erw [selfRead])
  · -- Odd: node % 2 = 1 (19 steps, monotone to 20)
    have h1ne0 : s.getReg .x1 ≠ s.getReg .x0 := by
      rw [hx1, hpar, getReg_x0]; decide
    refine trace_mono (n1 := needed + 19) (by omega) ?_
    rw [show needed + 19 = (needed + 18) + 1 by omega]
    refine trace_BNE_true (target := basePc + 18) hpc (by omega)
      (by rw [show basePc = basePc + 0 by omega, hcode' 0 (by omega)]; rfl) h1ne0
      (by apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, word_toNat_of_lt _ (by omega),
            show (BitVec.signExtend 64 (72 : BitVec 13)).toNat = 72 by decide,
            word_toNat_of_lt _ (by omega), Nat.mod_eq_of_lt (by omega)]
          omega) ?_
    intro s18 hpc18 hreg18 hv18
    -- 18..25: copy4 x0 x22 0 0
    rw [show needed + 18 = (needed + 10) + 8 by omega]
    have hx22_18 : s18.getReg .x22 = BitVec.ofNat 64 sibAddr := (hreg18 .x22).trans hx22
    refine trace_copy4 hpc18 (by omega) (fun j hj => by
        rw [show basePc + 18 + j = basePc + (18 + j) by omega, hcode' (18 + j) (by omega)]
        unfold checkPathTailExpected
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega), show 18 + j - 18 = j by omega])
      (by decide) (by decide)
      (by rw [hx22_18, word_toNat_of_lt _ (by omega)]; omega)
      (by rw [hx22_18, word_toNat_of_lt _ (by omega)]; omega)
      (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide)
      (Or.inl (by rw [getReg_x0, hx22_18, word_toNat_of_lt _ (by omega), show (0 : Word).toNat = 0 from rfl]; omega))
      (by decide) (by decide) ?_
    intro s26 hpc26 hreg26 hv26_dis hv26_rd
    have h22nat26 : (s18.getReg .x22).toNat = sibAddr := by rw [hx22_18, word_toNat_of_lt _ (by omega)]
    rw [show (s18.getReg .x0).toNat = 0 from rfl, Nat.zero_add] at hv26_dis hv26_rd
    rw [h22nat26, Nat.add_zero] at hv26_rd
    have hm26 : InputsUntouched init s26 := inputsUntouched_put (fun k hk => by rw [hv18]; exact hm k hk) hv26_dis (by omega)
    have hsib26 : rd (view s26) 0 256 = sib := by
      rw [hv26_rd, rd_congr _ _ (fun k _ _ => by rw [hv18]), inputsUntouched_rd hm hsibLo, hsib]
    have hcur26 : rd (view s26) 64 256 = cur := by
      rw [rd_congr _ _ (fun k hk1 hk2 => hv26_dis k (Or.inr (by omega))), rd_congr _ _ (fun k _ _ => by rw [hv18]), hcur]
    -- 26..33: copy4 x0 x0 64 32
    rw [show needed + 10 = (needed + 2) + 8 by omega]
    refine trace_copy4 hpc26 (by omega) (fun j hj => by
        rw [show basePc + 18 + 8 + j = basePc + (26 + j) by omega, hcode' (26 + j) (by omega)]
        unfold checkPathTailExpected
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega), show 26 + j - 26 = j by omega])
      (by decide) (by decide)
      (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide)
      (by rw [getReg_x0]; decide) (by rw [getReg_x0]; decide)
      (Or.inl (by rw [getReg_x0]))
      (by decide) (by decide) ?_
    intro s34 hpc34 hreg34 hv34_dis hv34_rd
    rw [show (s26.getReg .x0).toNat = 0 from rfl, Nat.zero_add] at hv34_dis hv34_rd
    have hm34 : InputsUntouched init s34 := inputsUntouched_put hm26 hv34_dis (by omega)
    have hinp34 : rd (view s34) 0 512 = pathPair node cur sib := by
      have hsib34 : rd (view s34) 0 (8 * 32) = sib := by
        change rd (view s34) 0 256 = sib
        rw [rd_congr _ _ (fun k hk1 hk2 => hv34_dis k (Or.inl (by omega))), hsib26]
      rw [concatRead (view s34) 0 32 256, Nat.zero_add, hv34_rd, hcur26, hsib34]
      unfold pathPair; rw [ite_eq_right (by omega)]
    have hkeep34 : ∀ r, r ≠ .x1 → s34.getReg r = s.getReg r := fun r hr1 =>
      (hreg34 r hr1).trans ((hreg26 r hr1).trans (hreg18 r))
    have hx5_34 : s34.getReg .x5 = 0 := (hkeep34 .x5 (by decide)).trans hx5
    have hx10_34 : s34.getReg .x10 = 0 := (hkeep34 .x10 (by decide)).trans hx10
    have hx11_34 : s34.getReg .x11 = 64 := (hkeep34 .x11 (by decide)).trans hx11
    have hx12_34 : s34.getReg .x12 = 64 := (hkeep34 .x12 (by decide)).trans hx12
    have hx13_34 : s34.getReg .x13 = 0 := (hkeep34 .x13 (by decide)).trans hx13
    have hinp34' : rd (view s34) (s34.getReg .x10).toNat 512 = pathPair node cur sib := by
      rw [hx10_34, show (0 : Word).toNat = 0 from rfl]; exact hinp34
    -- 34: ECALL comp
    refine trace_comp hpc34 (by omega)
      (by rw [show basePc + 18 + 8 + 8 = basePc + 34 by omega, hcode' 34 (by omega)]; rfl)
      hx5_34 hx13_34 hx11_34
      (by rw [hx10_34]; decide) (by rw [hx12_34]; decide)
      (by rw [hx10_34]; decide) (by rw [hx12_34]; decide) ?_
    intro s35 hpc35 hreg35 hv35
    rw [hinp34'] at hv35 ⊢
    -- 35: ADDI x22, x22, 32
    refine trace_ADDI hpc35 (by omega)
      (by rw [show basePc + 18 + 8 + 8 + 1 = basePc + 35 by omega, hcode' 35 (by omega)]; rfl) (by decide) ?_
    intro s36 hpc36 hx22_36 hreg36 hv36
    have hv36_dis : ∀ k, k < 8 * 64 ∨ 8 * 96 ≤ k → view s36 k = view s34 k := by
      intro k hk; have hdim : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
      rw [hv36, hv35, hx12_34, show (64 : Word).toNat = 64 by decide, put,
        ite_eq_right (fun h => by rw [hdim] at h; omega)]
    refine next s36 hpc36
      (inputsUntouched_put hm34 hv36_dis (by omega))
      ((hreg36 .x5 (by decide)).trans ((hreg35 .x5).trans hx5_34))
      ((hreg36 .x10 (by decide)).trans ((hreg35 .x10).trans hx10_34))
      ((hreg36 .x11 (by decide)).trans ((hreg35 .x11).trans hx11_34))
      ((hreg36 .x12 (by decide)).trans ((hreg35 .x12).trans hx12_34))
      ((hreg36 .x13 (by decide)).trans ((hreg35 .x13).trans hx13_34))
      (by rw [hx22_36, hreg35 .x22, hkeep34 .x22 (by decide), hx22, add_ofNat_lit _ 32 (by decide)])
      (fun r hr => (hreg36 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((hreg35 r).trans (hkeep34 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))))
      (by rw [hv36, hv35, hx12_34, show (64 : Word).toNat = 64 by decide]; erw [selfRead])

private theorem length_add_div_mod2 (i h : Nat) (hh : h < 24) :
    ((LENGTH + i) / 2 ^ h) % 2 = (i / 2 ^ h) % 2 := by
  have hL : LENGTH = 2 ^ 24 := rfl
  have h24 : 2 ^ 24 = 2 ^ h * 2 ^ (24 - h) := by rw [← pow_add, show h + (24 - h) = 24 by omega]
  rw [hL, h24, Nat.mul_add_div (Nat.two_pow_pos h)]
  obtain ⟨k, hk⟩ : ∃ k, 24 - h = k + 1 := ⟨24 - h - 1, by omega⟩
  rw [hk, pow_succ', Nat.mul_add_mod_self_left]

private theorem check_path_step_eval {o : Oracle} {needed sibAddr : Nat}
    {init s : MachineState} {idx : Index} {h : Nat} {cur sib : Digest}
    {P : Exit → List PublicRow → Nat → Prop}
    (hh : h < 17)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (if h = 0 then 106 else 143 + 38 * (h - 1))))
    (hm : InputsUntouched init s)
    (hx5 : s.getReg .x5 = 0) (hx10 : s.getReg .x10 = 0) (hx11 : s.getReg .x11 = 64)
    (hx12 : s.getReg .x12 = 64) (hx13 : s.getReg .x13 = 0)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx.val)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 sibAddr)
    (hsibAl : sibAddr % 8 = 0) (hsibLo : 712 ≤ sibAddr) (hsibHi : sibAddr + 32 ≤ 68719476736)
    (hcur : rd (view s) 64 256 = cur) (hsib : rd (view init) sibAddr 256 = sib)
    (next : ∀ t : MachineState,
      t.pc = BitVec.ofNat 64 (4096 + 4 * (143 + 38 * h)) →
      InputsUntouched init t →
      t.getReg .x5 = 0 → t.getReg .x10 = 0 → t.getReg .x11 = 64 →
      t.getReg .x12 = 64 → t.getReg .x13 = 0 →
      t.getReg .x19 = BitVec.ofNat 64 idx.val →
      t.getReg .x22 = BitVec.ofNat 64 (sibAddr + 32) →
      (∀ r, r = .x16 ∨ r = .x20 ∨ r = .x21 ∨ r = .x23 ∨ r = .x29 ∨ r = .x24 ∨ r = .x15 → t.getReg r = s.getReg r) →
      rd (view t) 64 256 = o.compression (pathPair ((LENGTH + idx.val) / 2 ^ h) cur sib) →
      TraceProp o needed t (fun ex rs cs =>
        P ex (.compression (pathPair ((LENGTH + idx.val) / 2 ^ h) cur sib)
          (o.compression (pathPair ((LENGTH + idx.val) / 2 ^ h) cur sib)) :: rs) (1 + cs))) :
    TraceProp o (needed + 22) s P := by
  have hidx : idx.val < 16777216 := idx.isLt
  have hpar := length_add_div_mod2 idx.val h (by omega)
  by_cases hz : h = 0
  · subst hz
    simp only [ite_true] at hpc
    refine trace_mono (n1 := needed + 21) (by omega) ?_
    rw [show needed + 21 = (needed + 20) + 1 by omega]
    refine trace_ANDI hpc (by omega) rfl (by decide) ?_
    intro s1 hpc1 hx1_1 hreg1 hv1
    have hx1_1' : s1.getReg .x1 = BitVec.ofNat 64 (((LENGTH + idx.val) / 2 ^ 0) % 2) := by
      rw [hx1_1, hx19, word_andi1_lit _ (by omega), Nat.and_one_is_mod]
      exact congrArg (BitVec.ofNat 64) (by rw [hpar, Nat.pow_zero, Nat.div_one])
    refine check_path_tail_eval (needed := needed) (basePc := 107) hpc1 (by omega)
      (fun j hj => by
        rw [show 107 + j = 106 + (1 + j) by omega]
        unfold checkExpected checkPathExpected
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega), ite_eq_left rfl, ite_eq_right (by omega),
          show 106 + (1 + j) - 106 - 1 = j by omega])
      (fun k hk => by rw [hv1]; exact hm k hk) hx1_1'
      ((hreg1 .x5 (by decide)).trans hx5) ((hreg1 .x10 (by decide)).trans hx10)
      ((hreg1 .x11 (by decide)).trans hx11) ((hreg1 .x12 (by decide)).trans hx12)
      ((hreg1 .x13 (by decide)).trans hx13) ((hreg1 .x22 (by decide)).trans hx22)
      hsibAl hsibLo hsibHi (by rw [rd_congr _ _ (fun k _ _ => by rw [hv1]), hcur]) hsib ?_
    intro t hpt hm' hx5' hx10' hx11' hx12' hx13' hx22' hkeep' hrd'
    exact next t (by rw [hpt])
      hm' hx5' hx10' hx11' hx12' hx13'
      ((hkeep' .x19 (by simp)).trans ((hreg1 .x19 (by decide)).trans hx19))
      hx22' (fun r hr => (hkeep' r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)).trans
        (hreg1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hrd'
  · simp only [hz, ite_false] at hpc
    rw [show needed + 22 = (needed + 20) + 2 by omega]
    have hge1 : ∀ r < 38, checkExpected (143 + 38 * (h - 1) + r) = checkPathExpected h r := fun r hr => by
      have hc := checkExpected_path_ge1 (p := 143 + 38 * (h - 1) + r) (by omega) (by omega)
      have hdiv : (143 + 38 * (h - 1) + r - 143) / 38 = h - 1 := by
        rw [show 143 + 38 * (h - 1) + r - 143 = r + 38 * (h - 1) by omega, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt hr]; omega
      have hmod : (143 + 38 * (h - 1) + r - 143) % 38 = r := by
        rw [show 143 + 38 * (h - 1) + r - 143 = r + 38 * (h - 1) by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hr]
      rw [hdiv, hmod, show 1 + (h - 1) = h by omega] at hc
      exact hc
    have hcode_srli : checkExpected (143 + 38 * (h - 1)) = .SRLI .x1 .x19 (BitVec.ofNat 6 h) := by
      have hc := hge1 0 (by omega)
      rw [Nat.add_zero] at hc; rw [hc]
      unfold checkPathExpected; rw [ite_eq_right hz]; rfl
    refine trace_SRLI hpc (by omega) hcode_srli (by decide) ?_
    intro s1 hpc1 hx1_1 hreg1 hv1
    have hx1_1' : s1.getReg .x1 = BitVec.ofNat 64 (idx.val / 2 ^ h) := by
      rw [hx1_1, hx19]
      have hs : (BitVec.ofNat 6 h).toNat = h := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hs]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, word_toNat_of_lt _ (by omega),
        word_toNat_of_lt _ (by have := Nat.div_le_self idx.val (2 ^ h); omega), Nat.shiftRight_eq_div_pow]
    have hcode_andi : checkExpected (143 + 38 * (h - 1) + 1) = .ANDI .x1 .x1 1 := by
      rw [hge1 1 (by omega)]; unfold checkPathExpected; rw [ite_eq_right hz]; rfl
    refine trace_ANDI hpc1 (by omega) hcode_andi (by decide) ?_
    intro s2 hpc2 hx1_2 hreg2 hv2
    have hx1_2' : s2.getReg .x1 = BitVec.ofNat 64 (((LENGTH + idx.val) / 2 ^ h) % 2) := by
      have hdiv_lt : idx.val / 2 ^ h < 16777216 := by have := Nat.div_le_self idx.val (2 ^ h); omega
      rw [hx1_2, hx1_1', word_andi1_lit _ (by omega), Nat.and_one_is_mod, hpar]
    have hv2' : view s2 = view s := by rw [hv2, hv1]
    refine check_path_tail_eval (needed := needed) (basePc := 143 + 38 * (h - 1) + 2)
      (by rw [hpc2]; try (exact congrArg (BitVec.ofNat 64) (by omega))) (by omega)
      (fun j hj => by
        rw [show 143 + 38 * (h - 1) + 2 + j = 143 + 38 * (h - 1) + (2 + j) by omega, hge1 (2 + j) (by omega)]
        unfold checkPathExpected
        rw [ite_eq_right hz, show 2 + j = j + 2 by omega]
        change checkPathTailExpected (j + 2 - 2) = checkPathTailExpected j
        rw [show j + 2 - 2 = j by omega])
      (fun k hk => by rw [hv2']; exact hm k hk) hx1_2'
      ((hreg2 .x5 (by decide)).trans ((hreg1 .x5 (by decide)).trans hx5))
      ((hreg2 .x10 (by decide)).trans ((hreg1 .x10 (by decide)).trans hx10))
      ((hreg2 .x11 (by decide)).trans ((hreg1 .x11 (by decide)).trans hx11))
      ((hreg2 .x12 (by decide)).trans ((hreg1 .x12 (by decide)).trans hx12))
      ((hreg2 .x13 (by decide)).trans ((hreg1 .x13 (by decide)).trans hx13))
      ((hreg2 .x22 (by decide)).trans ((hreg1 .x22 (by decide)).trans hx22))
      hsibAl hsibLo hsibHi (by rw [hv2', hcur]) hsib ?_
    intro t hpt hm' hx5' hx10' hx11' hx12' hx13' hx22' hkeep' hrd'
    exact next t (by rw [hpt]; exact congrArg (BitVec.ofNat 64) (by omega))
      hm' hx5' hx10' hx11' hx12' hx13'
      ((hkeep' .x19 (by simp)).trans ((hreg2 .x19 (by decide)).trans ((hreg1 .x19 (by decide)).trans hx19)))
      hx22' (fun r hr => (hkeep' r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)).trans
        ((hreg2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          (hreg1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))) hrd'

private def checkFoldFrom (o : Oracle) (idx : Index) (cur : Digest) (sibs : Nat → Digest) :
    Nat → Nat → Digest
  | _, 0 => cur
  | h, rem + 1 =>
    checkFoldFrom o idx (o.compression (pathPair ((LENGTH + idx.val) / 2 ^ h) cur (sibs h))) sibs (h + 1) rem

private def checkRoot (o : Oracle) (idx : Index) (val : Entry) (salt : BitVec 128)
    (sibs : Nat → Digest) : Digest :=
  checkFoldFrom o idx (C18.digest o.compression o.permutation idx (entryWords val) salt) sibs 0 17

private theorem check_path_all_eval {o : Oracle} (rem h : Nat) {needed proofBase : Nat}
    {init s : MachineState} {idx : Index} {cur0 : Digest}
    {P : Exit → List PublicRow → Nat → Prop}
    (hsum : h + rem = 17)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (if h = 0 then 106 else 143 + 38 * (h - 1))))
    (hm : InputsUntouched init s)
    (hx5 : s.getReg .x5 = 0) (hx10 : s.getReg .x10 = 0) (hx11 : s.getReg .x11 = 64)
    (hx12 : s.getReg .x12 = 64) (hx13 : s.getReg .x13 = 0)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx.val)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (proofBase + 32 * h))
    (hp8 : proofBase % 8 = 0) (hpLo : 712 ≤ proofBase) (hpHi : proofBase + 32 * 17 ≤ 68719476736)
    (hcur : rd (view s) 64 256 = cur0)
    (next : ∀ (pref : List PublicRow) (t : MachineState),
      t.pc = BitVec.ofNat 64 (4096 + 4 * 751) →
      InputsUntouched init t →
      t.getReg .x5 = 0 →
      t.getReg .x22 = BitVec.ofNat 64 (proofBase + 32 * 17) →
      t.getReg .x19 = BitVec.ofNat 64 idx.val →
      (∀ r, r = .x16 ∨ r = .x20 ∨ r = .x21 ∨ r = .x23 ∨ r = .x29 ∨ r = .x24 ∨ r = .x15 → t.getReg r = s.getReg r) →
      GradedParent.C2.T.Rows.Path (BinStep pref) ((LENGTH + idx.val) / 2 ^ h) h rem cur0
        (checkFoldFrom o idx cur0 (fun l => rd (view init) (proofBase + 32 * l) 256) h rem) →
      rd (view t) 64 256 = checkFoldFrom o idx cur0 (fun l => rd (view init) (proofBase + 32 * l) 256) h rem →
      TraceProp o needed t (fun ex rs cs => P ex (pref ++ rs) (rem + cs))) :
    TraceProp o (needed + 22 * rem) s P := by
  induction rem generalizing h cur0 s P with
  | zero =>
    simp only [Nat.add_zero, Nat.mul_zero] at hsum hpc ⊢
    subst hsum
    have hpc' : s.pc = BitVec.ofNat 64 (4096 + 4 * 751) := by rw [hpc]; rfl
    refine trace_weaken (next [] s hpc' hm hx5 hx22 hx19 (fun _ _ => rfl)
      (GradedParent.C2.T.Rows.Path.done ((LENGTH + idx.val) / 2 ^ 17) 17 cur0) hcur) ?_
    intro ex rs cs hP
    simpa only [List.nil_append, Nat.zero_add] using hP
  | succ k ih =>
    rw [show needed + 22 * (k + 1) = (needed + 22 * k) + 22 by omega]
    let sib := rd (view init) (proofBase + 32 * h) 256
    let cur1 := o.compression (pathPair ((LENGTH + idx.val) / 2 ^ h) cur0 sib)
    let row0 : PublicRow := .compression (pathPair ((LENGTH + idx.val) / 2 ^ h) cur0 sib) cur1
    refine check_path_step_eval (h := h) (sibAddr := proofBase + 32 * h) (sib := sib) (by omega) hpc hm
      hx5 hx10 hx11 hx12 hx13 hx19 hx22 (by omega) (by omega) (by omega) hcur rfl ?_
    intro s1 hpc1 hm1 hx5_1 hx10_1 hx11_1 hx12_1 hx13_1 hx19_1 hx22_1 hkeep1 hrd1
    have hpc1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * (if h + 1 = 0 then 106 else 143 + 38 * (h + 1 - 1))) := by
      rw [hpc1]; simp
    have hx22_1' : s1.getReg .x22 = BitVec.ofNat 64 (proofBase + 32 * (h + 1)) := by
      rw [hx22_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    refine ih (h + 1) (P := fun ex rs cs => P ex (row0 :: rs) (1 + cs)) (by omega) hpc1' hm1
      hx5_1 hx10_1 hx11_1 hx12_1 hx13_1 hx19_1 hx22_1' hrd1 ?_
    intro pref' t hpt hmt hx5t hx22t hx19t hkeept hpath hrt
    have hdiv : ((LENGTH + idx.val) / 2 ^ h) / 2 = (LENGTH + idx.val) / 2 ^ (h + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have hpath0 : GradedParent.C2.T.Rows.Path (BinStep (row0 :: pref')) ((LENGTH + idx.val) / 2 ^ h) h (k + 1) cur0
        (checkFoldFrom o idx cur0 (fun l => rd (view init) (proofBase + 32 * l) 256) h (k + 1)) := by
      have step0 : BinStep (row0 :: pref') ((LENGTH + idx.val) / 2 ^ h) h cur0 cur1 :=
        ⟨sib, List.mem_cons_self⟩
      have hpath' := hpath.mono_step (step' := BinStep (row0 :: pref'))
        (fun _ _ _ _ hs => binStep_mono (fun _ hx => List.mem_cons_of_mem _ hx) hs)
      rw [← hdiv] at hpath'
      exact GradedParent.C2.T.Rows.Path.next step0 hpath'
    refine trace_weaken (next (row0 :: pref') t hpt hmt hx5t hx22t hx19t
      (fun r hr => (hkeept r hr).trans (hkeep1 r hr)) hpath0 hrt) ?_
    intro ex rs cs hP
    rw [← List.cons_append, show 1 + (k + cs) = k + 1 + cs by omega]
    exact hP

/-! ### Generic four-word comparison against the fail exit (`pc0..pc0+11`) -/

private theorem check_cmpG_eval {o : Oracle} (rem q : Nat) {needed pc0 curAddr comAddr : Nat}
    {comReg : Reg} {bimm : Nat → BitVec 13} {cur com : Digest}
    {P : Exit → List PublicRow → Nat → Prop}
    (hneed : 3 ≤ needed) (hpc0 : pc0 + 12 ≤ 1398)
    (hc0 : ∀ q < 4, checkExpected (pc0 + 3 * q) = .LD .x1 .x0 (BitVec.ofNat 12 (curAddr + 8 * q)))
    (hc1 : ∀ q < 4, checkExpected (pc0 + 3 * q + 1) = .LD .x2 comReg (BitVec.ofNat 12 (8 * q)))
    (hc2 : ∀ q < 4, checkExpected (pc0 + 3 * q + 2) = .BNE .x1 .x2 (bimm q))
    (htg : ∀ q < 4, BitVec.ofNat 64 (4096 + 4 * (pc0 + 3 * q + 2)) + (bimm q).signExtend 64 =
      BitVec.ofNat 64 (4096 + 4 * 1398))
    (hcurA : curAddr % 8 = 0) (hcurB : curAddr + 32 ≤ 2048)
    (hcr1 : comReg ≠ .x1) (hcr2 : comReg ≠ .x2)
    (hcomA : comAddr % 8 = 0) (hcomB : comAddr + 32 ≤ 68719476736)
    (hfail : cur ≠ com → P .failure [] 0)
    {s : MachineState}
    (hsum : q + rem = 4)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * (pc0 + 3 * q)))
    (hreg : s.getReg comReg = BitVec.ofNat 64 comAddr)
    (hcur : rd (view s) curAddr 256 = cur) (hcom : rd (view s) comAddr 256 = com)
    (hprev : ∀ j < q, cur.extractLsb' (64 * j) 64 = com.extractLsb' (64 * j) 64)
    (next : cur = com → ∀ t : MachineState, t.pc = BitVec.ofNat 64 (4096 + 4 * (pc0 + 12)) →
      (∀ r, r ≠ .x1 → r ≠ .x2 → t.getReg r = s.getReg r) → view t = view s →
      TraceProp o needed t P) :
    TraceProp o (needed + 3 * rem) s P := by
  induction rem generalizing q s with
  | zero =>
    simp only [Nat.add_zero, Nat.mul_zero] at hsum ⊢
    subst hsum
    exact next (eq_of_four_words cur com (hprev 0 (by omega)) (hprev 1 (by omega))
      (hprev 2 (by omega)) (hprev 3 (by omega))) s (hpc.trans (congrArg (BitVec.ofNat 64) (by omega)))
      (fun _ _ _ => rfl) rfl
  | succ k ih =>
    have hq4 : q < 4 := by omega
    have ha1 : (s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (curAddr + 8 * q))).toNat = curAddr + 8 * q := by
      rw [getReg_x0, add_ofNat_small_w 0 (curAddr + 8 * q) (by omega), show (0 : Word).toNat = 0 from rfl,
        Nat.zero_add, word_toNat_of_lt _ (by omega)]
    rw [show needed + 3 * (k + 1) = (needed + 3 * k + 2) + 1 by omega]
    refine trace_LD hpc (by omega) (hc0 q hq4) (by decide) (by rw [ha1]; omega) (by rw [ha1]; omega) ?_
    intro s1 hpc1 hx1_1 hreg1 hv1
    have hx1_cur : s1.getReg .x1 = cur.extractLsb' (64 * q) 64 := by
      rw [hx1_1, ha1, ← hcur]
      simpa [show 8 * (8 * q) = 64 * q by omega] using (rd_extractLsb'_8 (view s) curAddr (8 * q) 64 256 (by omega)).symm
    have ha2 : (s1.getReg comReg + signExtend12 (BitVec.ofNat 12 (8 * q))).toNat = comAddr + 8 * q := by
      rw [hreg1 comReg hcr1, hreg, add_ofNat_small_w _ (8 * q) (by omega), word_toNat_of_lt comAddr (by omega),
        word_toNat_of_lt _ (by omega)]
    rw [show needed + 3 * k + 2 = (needed + 3 * k + 1) + 1 by omega]
    refine trace_LD hpc1 (by omega) (hc1 q hq4) (by decide) (by rw [ha2]; omega) (by rw [ha2]; omega) ?_
    intro s2 hpc2 hx2_2 hreg2 hv2
    have hx2_com : s2.getReg .x2 = com.extractLsb' (64 * q) 64 := by
      rw [hx2_2, ha2, hv1, ← hcom]
      simpa [show 8 * (8 * q) = 64 * q by omega] using (rd_extractLsb'_8 (view s) comAddr (8 * q) 64 256 (by omega)).symm
    have hx1_2 : s2.getReg .x1 = cur.extractLsb' (64 * q) 64 := (hreg2 .x1 (by decide)).trans hx1_cur
    by_cases hw : s2.getReg .x1 = s2.getReg .x2
    · refine trace_BNE_false hpc2 (by omega) (hc2 q hq4) hw ?_
      intro s3 hpc3 hreg3 hv3
      have hpc3' : s3.pc = BitVec.ofNat 64 (4096 + 4 * (pc0 + 3 * (q + 1))) := by
        rw [hpc3]; exact congrArg (BitVec.ofNat 64) (by omega)
      have hv3' : view s3 = view s := by rw [hv3, hv2, hv1]
      have hkeep3 : ∀ r, r ≠ .x1 → r ≠ .x2 → s3.getReg r = s.getReg r := fun r h1 h2 =>
        (hreg3 r).trans ((hreg2 r h2).trans (hreg1 r h1))
      have hprev' : ∀ j < q + 1, cur.extractLsb' (64 * j) 64 = com.extractLsb' (64 * j) 64 := by
        intro j hj
        by_cases hjq : j < q
        · exact hprev j hjq
        · have hj_eq : j = q := by omega
          subst hj_eq
          rw [← hx1_2, ← hx2_com, hw]
      exact ih (q + 1) (by omega) hpc3' ((hkeep3 comReg hcr1 hcr2).trans hreg) (by rw [hv3', hcur])
        (by rw [hv3', hcom]) hprev'
        (fun hne t hpt hkt hvt => next hne t hpt (fun r h1 h2 => (hkt r h1 h2).trans (hkeep3 r h1 h2)) (hvt.trans hv3'))
    · refine trace_mono (n1 := 4) (by omega) ?_
      rw [show (4 : Nat) = 3 + 1 by omega]
      refine trace_BNE_true hpc2 (by omega) (hc2 q hq4) hw (htg q hq4) ?_
      intro s3 hpc3 _ _
      have hne_cur : cur ≠ com := fun h => hw (by rw [hx1_2, hx2_com, h])
      exact trace_weaken (check_fail_eval hpc3) (by rintro ex rs cs ⟨rfl, rfl, rfl⟩; exact hfail hne_cur)

/-! ### Shared layers: abstract levels, rows and paths -/

/-- Level `t` of the layer tree built from layer digests `L` (level 0 = the layer itself). -/
private def lvl (o : Oracle) (L : Nat → Digest) : Nat → Nat → Digest
  | 0, j => L j
  | t + 1, j => o.compression (lvl o L t (2 * j + 1) ++ lvl o L t (2 * j))

private def layerRow (o : Oracle) (L : Nat → Digest) (t m : Nat) : PublicRow :=
  .compression (lvl o L t (2 * m + 1) ++ lvl o L t (2 * m)) (lvl o L (t + 1) m)

/-- All rows of a depth-`D` layer tree (`2 ^ D` leaves). -/
private def LayerRows (o : Oracle) (L : Nat → Digest) (D : Nat) (rs : List PublicRow) : Prop :=
  ∀ t m, t < D → m < 2 ^ (D - 1 - t) → layerRow o L t m ∈ rs

private theorem path_append {rs : List PublicRow} :
    ∀ {node h n m : Nat} {a b c : Digest},
    GradedParent.C2.T.Rows.Path (BinStep rs) node h n a b →
    GradedParent.C2.T.Rows.Path (BinStep rs) (node / 2 ^ n) (h + n) m b c →
    GradedParent.C2.T.Rows.Path (BinStep rs) node h (n + m) a c := by
  intro node h n m a b c p1
  induction p1 with
  | done node h v =>
    intro p2
    simpa using p2
  | @next node h len child parent root first tail ih =>
    intro p2
    have p2' : GradedParent.C2.T.Rows.Path (BinStep rs) (node / 2 / 2 ^ len) (h + 1 + len) m root c := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show h + 1 + len = h + (len + 1) by omega]
      exact p2
    rw [show len + 1 + m = (len + m) + 1 by omega]
    exact .next first (ih p2')

/-- A layer of `2 ^ D` digests at height `24 - D` yields paths from each layer node to the root. -/
private theorem layer_path {o : Oracle} {L : Nat → Digest} {rs : List PublicRow} {D : Nat}
    (hD : D ≤ 24) (hrows : LayerRows o L D rs) :
    ∀ n t j, t + n = D → j < 2 ^ (D - t) →
      GradedParent.C2.T.Rows.Path (BinStep rs) (2 ^ (D - t) + j) (24 - D + t) n (lvl o L t j) (lvl o L D 0) := by
  intro n
  induction n with
  | zero =>
    intro t j ht hj
    have htD : t = D := by omega
    subst htD
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    exact .done _ _ _
  | succ n ih =>
    intro t j ht hj
    have hp : 2 ^ (D - t) = 2 * 2 ^ (D - 1 - t) := by
      rw [show D - t = (D - 1 - t) + 1 by omega, pow_succ]; ring
    have hp' : 2 ^ (D - (t + 1)) = 2 ^ (D - 1 - t) := by rw [show D - (t + 1) = D - 1 - t by omega]
    have hnode : (2 ^ (D - t) + j) / 2 = 2 ^ (D - (t + 1)) + j / 2 := by
      rw [hp, hp']; omega
    have hj2 : j / 2 < 2 ^ (D - (t + 1)) := by rw [hp']; rw [hp] at hj; omega
    have tail := ih (t + 1) (j / 2) (by omega) hj2
    rw [← hnode, show 24 - D + (t + 1) = 24 - D + t + 1 by omega] at tail
    refine GradedParent.C2.T.Rows.Path.next ?_ tail
    have hrow := hrows t (j / 2) (by omega) (by rw [hp] at hj; omega)
    unfold layerRow at hrow
    by_cases hev : j % 2 = 0
    · refine ⟨lvl o L t (j + 1), ?_⟩
      have hpar : (2 ^ (D - t) + j) % 2 = 0 := by rw [hp]; omega
      unfold pathPair
      rw [if_pos hpar]
      rw [show 2 * (j / 2) + 1 = j + 1 by omega, show 2 * (j / 2) = j by omega] at hrow
      exact hrow
    · refine ⟨lvl o L t (j - 1), ?_⟩
      have hpar : ¬ (2 ^ (D - t) + j) % 2 = 0 := by rw [hp]; omega
      unfold pathPair
      rw [if_neg hpar]
      rw [show 2 * (j / 2) + 1 = j by omega, show 2 * (j / 2) = j - 1 by omega] at hrow
      exact hrow

/-! ### Layer execution stages -/

private def HighUntouched (init s : MachineState) : Prop :=
  ∀ k, 8 * 4096 ≤ k → view s k = view init k

/-- One stage of pair compressions: `cnt` compressions reading `src + 64 a` and writing scratch slot
`1024 + 32 (b + a)` (through `dstReg + dstOff + 32 a`). -/
private theorem layer_stage {o : Oracle} (rem : Nat)
    {needed pcB cnt b srcOff srcVal dstOff dstVal t : Nat}
    {srcReg dstReg : Reg} {init : MachineState} {L : Nat → Digest}
    (hcnt : cnt ≤ 32) (hpcB : pcB + 3 * cnt ≤ 1398)
    (hc0 : ∀ a < cnt, checkExpected (pcB + 3 * a) = .ADDI .x10 srcReg (BitVec.ofNat 12 (srcOff + 64 * a)))
    (hc1 : ∀ a < cnt, checkExpected (pcB + 3 * a + 1) = .ADDI .x12 dstReg (BitVec.ofNat 12 (dstOff + 32 * a)))
    (hc2 : ∀ a < cnt, checkExpected (pcB + 3 * a + 2) = .ECALL)
    (hsr10 : srcReg ≠ .x10) (hsr12 : srcReg ≠ .x12) (hdr10 : dstReg ≠ .x10) (hdr12 : dstReg ≠ .x12)
    (hsoff : srcOff + 64 * cnt ≤ 2048) (hdoff : dstOff + 32 * cnt ≤ 2048)
    (hdst : dstVal + dstOff = 1024 + 32 * b) (hbc : b + cnt ≤ 64)
    (hsb8 : (srcVal + srcOff) % 8 = 0) (hsbHi : srcVal + srcOff + 64 * cnt ≤ 68719476736)
    (hsbSep : 1024 + 32 * (b + cnt) ≤ srcVal + srcOff ∨ (srcVal + srcOff = 1024 ∧ b = 0)) :
    ∀ (m : Nat) (s : MachineState) (P : Exit → List PublicRow → Nat → Prop),
    m + rem = cnt →
    s.pc = BitVec.ofNat 64 (4096 + 4 * (pcB + 3 * m)) →
    HighUntouched init s →
    s.getReg .x5 = 0 → s.getReg .x11 = 64 → s.getReg .x13 = 0 →
    s.getReg srcReg = BitVec.ofNat 64 srcVal →
    s.getReg dstReg = BitVec.ofNat 64 dstVal →
    (∀ a, m ≤ a → a < cnt →
      rd (view s) (srcVal + srcOff + 64 * a) 512 = lvl o L t (2 * (b + a) + 1) ++ lvl o L t (2 * (b + a))) →
    (∀ a < m, rd (view s) (1024 + 32 * (b + a)) 256 = lvl o L (t + 1) (b + a)) →
    (∀ (pref : List PublicRow) (u : MachineState),
      u.pc = BitVec.ofNat 64 (4096 + 4 * (pcB + 3 * cnt)) → HighUntouched init u →
      (∀ r, r ≠ .x10 → r ≠ .x12 → u.getReg r = s.getReg r) →
      (∀ a < cnt, rd (view u) (1024 + 32 * (b + a)) 256 = lvl o L (t + 1) (b + a)) →
      (∀ a, m ≤ a → a < cnt → layerRow o L t (b + a) ∈ pref) →
      (∀ k, k < 8 * (1024 + 32 * (b + m)) ∨ 8 * (1024 + 32 * (b + cnt)) ≤ k → view u k = view s k) →
      TraceProp o needed u (fun ex rs cs => P ex (pref ++ rs) (rem + cs))) →
    TraceProp o (needed + 3 * rem) s P := by
  induction rem with
  | zero =>
    intro m s P hsum hpc hhu _ _ _ _ _ _ hdst' next
    simp only [Nat.add_zero, Nat.mul_zero] at hsum ⊢
    subst hsum
    refine trace_weaken (next [] s hpc hhu (fun _ _ _ => rfl) hdst' (fun a h1 h2 => absurd h2 (by omega))
      (fun _ _ => rfl)) ?_
    intro ex rs cs hP
    simpa using hP
  | succ k ih =>
    intro m s P hsum hpc hhu hx5 hx11 hx13 hsr hdr hsrc hdst' next
    have hm : m < cnt := by omega
    rw [show needed + 3 * (k + 1) = (needed + 3 * k + 2) + 1 by omega]
    refine trace_ADDI hpc (by omega) (hc0 m hm) (by decide) ?_
    intro s1 hpc1 hx10_1 hreg1 hv1
    rw [show needed + 3 * k + 2 = (needed + 3 * k + 1) + 1 by omega]
    refine trace_ADDI hpc1 (by omega) (hc1 m hm) (by decide) ?_
    intro s2 hpc2 hx12_2 hreg2 hv2
    have hk2 : ∀ r, r ≠ .x10 → r ≠ .x12 → s2.getReg r = s.getReg r := fun r h10 h12 =>
      (hreg2 r h12).trans (hreg1 r h10)
    have hx10v : (s2.getReg .x10).toNat = srcVal + srcOff + 64 * m := by
      rw [hreg2 .x10 (by decide), hx10_1, hsr, add_ofNat_small_w _ _ (by omega),
        word_toNat_of_lt srcVal (by omega), word_toNat_of_lt _ (by omega)]
      omega
    have hx12v : (s2.getReg .x12).toNat = 1024 + 32 * (b + m) := by
      rw [hx12_2, hreg1 dstReg hdr10, hdr, add_ofNat_small_w _ _ (by omega),
        word_toNat_of_lt dstVal (by omega), word_toNat_of_lt _ (by omega)]
      omega
    have hv21 : view s2 = view s := by rw [hv2, hv1]
    refine trace_comp hpc2 (by omega) (hc2 m hm) ((hk2 .x5 (by decide) (by decide)).trans hx5)
      ((hk2 .x13 (by decide) (by decide)).trans hx13) ((hk2 .x11 (by decide) (by decide)).trans hx11)
      (by rw [hx10v]; omega) (by rw [hx12v]; omega) (by rw [hx10v]; omega) (by rw [hx12v]; omega) ?_
    intro s3 hpc3 hreg3 hv3
    have hinp : rd (view s2) (s2.getReg .x10).toNat 512 =
        lvl o L t (2 * (b + m) + 1) ++ lvl o L t (2 * (b + m)) := by
      rw [hx10v, hv21]; exact hsrc m le_rfl hm
    simp only [hinp]
    rw [hinp, hx12v] at hv3
    change view s3 = put (view s2) (1024 + 32 * (b + m)) (lvl o L (t + 1) (b + m)) at hv3
    change TraceProp o (needed + 3 * k) s3 (fun ex rs cs => P ex (layerRow o L t (b + m) :: rs) (1 + cs))
    have hk3 : ∀ r, r ≠ .x10 → r ≠ .x12 → s3.getReg r = s.getReg r := fun r h10 h12 =>
      (hreg3 r).trans (hk2 r h10 h12)
    refine ih (m + 1) s3 (fun ex rs cs => P ex (layerRow o L t (b + m) :: rs) (1 + cs)) (by omega)
      (hpc3.trans (congrArg (BitVec.ofNat 64) (by omega)))
      (fun k hk => by
        rw [hv3, put, if_neg (by omega), hv21]; exact hhu k hk)
      ((hk3 .x5 (by decide) (by decide)).trans hx5) ((hk3 .x11 (by decide) (by decide)).trans hx11)
      ((hk3 .x13 (by decide) (by decide)).trans hx13) ((hk3 srcReg hsr10 hsr12).trans hsr)
      ((hk3 dstReg hdr10 hdr12).trans hdr)
      (fun a h1 h2 => by
        rw [hv3, far _ _ (by omega), hv21]; exact hsrc a (by omega) h2)
      (fun a ha => by
        rw [hv3]
        by_cases hem : a = m
        · subst hem; exact selfRead _ _ _
        · rw [far _ _ (by omega), hv21]; exact hdst' a (by omega))
      ?_
    intro pref u hpcu hhuu hku hdstu hrowsu hframe
    refine trace_weaken (next (layerRow o L t (b + m) :: pref) u hpcu hhuu
      (fun r h10 h12 => (hku r h10 h12).trans (hk3 r h10 h12)) hdstu
      (fun a h1 h2 => by
        by_cases hem : a = m
        · subst hem; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hrowsu a (by omega) h2))
      (fun kk hkk => by
        rw [hframe kk (by omega), hv3, put, if_neg (by omega), hv21])) ?_
    intro ex rs cs hP
    rw [← List.cons_append, show 1 + (k + cs) = k + 1 + cs by omega]
    exact hP

/-- Stage sources read straight from a layer stored at `base` in the (untouched) proof. -/
private theorem stage_src_init {o : Oracle} {init u : MachineState} {L : Nat → Digest}
    {base srcVal b cnt : Nat}
    (hhu : HighUntouched init u) (hb : 4096 ≤ base) (hsv : srcVal = base + 64 * b)
    (hL : ∀ j, rd (view init) (base + 32 * j) 256 = L j) :
    ∀ a, 0 ≤ a → a < cnt →
      rd (view u) (srcVal + 0 + 64 * a) 512 = lvl o L 0 (2 * (b + a) + 1) ++ lvl o L 0 (2 * (b + a)) := by
  intro a _ _
  have e1 : rd (view u) (srcVal + 0 + 64 * a + 32) 256 = L (2 * (b + a) + 1) := by
    rw [rd_congr (m₁ := view u) (m₂ := view init) (srcVal + 0 + 64 * a + 32) 256
      (fun k hk1 _ => hhu k (by omega)), show srcVal + 0 + 64 * a + 32 = base + 32 * (2 * (b + a) + 1) by omega]
    exact hL _
  have e2 : rd (view u) (srcVal + 0 + 64 * a) (8 * 32) = L (2 * (b + a)) := by
    rw [rd_congr (m₁ := view u) (m₂ := view init) (srcVal + 0 + 64 * a) (8 * 32)
      (fun k hk1 _ => hhu k (by omega)), show srcVal + 0 + 64 * a = base + 32 * (2 * (b + a)) by omega]
    exact hL _
  rw [concatRead (view u) (srcVal + 0 + 64 * a) 32 256, e1, e2]
  rfl

/-- Stage sources read from the scratch outputs of the previous stage (`1024 + 32 a`). -/
private theorem stage_src_scratch {o : Oracle} {u : MachineState} {L : Nat → Digest} {t cnt srcVal srcOff : Nat}
    (hs : srcVal + srcOff = 1024)
    (hd : ∀ a < 2 * cnt, rd (view u) (1024 + 32 * a) 256 = lvl o L t a) :
    ∀ a, 0 ≤ a → a < cnt →
      rd (view u) (srcVal + srcOff + 64 * a) 512 = lvl o L t (2 * (0 + a) + 1) ++ lvl o L t (2 * (0 + a)) := by
  intro a _ ha
  have e1 : rd (view u) (srcVal + srcOff + 64 * a + 32) 256 = lvl o L t (2 * (0 + a) + 1) := by
    rw [show srcVal + srcOff + 64 * a + 32 = 1024 + 32 * (2 * (0 + a) + 1) by omega]
    exact hd _ (by omega)
  have e2 : rd (view u) (srcVal + srcOff + 64 * a) (8 * 32) = lvl o L t (2 * (0 + a)) := by
    rw [show srcVal + srcOff + 64 * a = 1024 + 32 * (2 * (0 + a)) by omega]
    exact hd _ (by omega)
  rw [concatRead (view u) (srcVal + srcOff + 64 * a) 32 256, e1, e2]

/-! ### Height-17 layer tail (`pc = 776..1172`, `k ≥ 2`) -/

/-- The height-17 layer (128 digests) as read from the proof. -/
private def layer17Of (init : MachineState) (card : Nat) : Nat → Digest :=
  fun j => rd (view init) (34359738368 + 560 * card + 32 * j) 256

/-- The height-18 layer (64 digests, single-position proofs only). -/
private def layer18Of (init : MachineState) (card : Nat) : Nat → Digest :=
  fun j => rd (view init) (34359738368 + 560 * card + 4096 + 32 * j) 256

/-- Final root comparison (`pc = 1160..1172`) followed by the success exit. -/
private theorem check_rootcmp_eval {o : Oracle} {s : MachineState} {init : MachineState} {cur com : Digest}
    {P : Exit → List PublicRow → Nat → Prop}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1160))
    (hhu : HighUntouched init s)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 4294971392)
    (hcur : rd (view s) 1024 256 = cur) (hcom : rd (view init) 4294971392 256 = com)
    (hfail : cur ≠ com → P .failure [] 0) (hsucc : cur = com → P .success [] 0) :
    TraceProp o 16 s P := by
  have hcomu : rd (view s) 4294971392 256 = com := by
    rw [rd_congr (m₁ := view s) (m₂ := view init) 4294971392 256 (fun k hk1 _ => hhu k (by omega))]
    exact hcom
  rw [show (16 : Nat) = 4 + 3 * 4 by norm_num]
  refine check_cmpG_eval (o := o) 4 0 (pc0 := 1160) (curAddr := 1024) (comAddr := 4294971392)
    (comReg := .x23) (bimm := fun q => BitVec.ofNat 13 (944 - 12 * q)) (cur := cur) (com := com)
    (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    (by decide) (by decide) (by omega) (by omega) hfail (by omega)
    (hpc.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hx23 hcur hcomu
    (fun j hj => absurd hj (by omega)) ?_
  intro heq t hpct _ _
  rw [show (4 : Nat) = 3 + 1 by norm_num]
  refine trace_JAL0 (pc := 1172) (target := 1395) (hpct.trans (congrArg (BitVec.ofNat 64) (by norm_num))) (by omega) rfl
    (by decide) ?_
  intro t1 hpc1 _ _
  refine trace_weaken (check_succ_eval hpc1) ?_
  rintro ex rs cs ⟨rfl, rfl, rfl⟩
  exact hsucc heq

private theorem check_big_eval {o : Oracle} {card : Nat} {init s : MachineState} {com : Digest}
    (hcard : card ≤ 16777216)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 776))
    (hhu : HighUntouched init s)
    (hx5 : s.getReg .x5 = 0) (hx11 : s.getReg .x11 = 64) (hx13 : s.getReg .x13 = 0)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (34359738368 + 560 * card))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 4294971392)
    (hcom : rd (view init) 4294971392 256 = com) :
    TraceProp o 400 s (fun ex rs cs =>
      (ex = .success ∨ ex = .failure) ∧ cs ≤ 127 ∧
      (ex = .success → LayerRows o (layer17Of init card) 7 rs ∧ lvl o (layer17Of init card) 7 0 = com) ∧
      (lvl o (layer17Of init card) 7 0 = com → ex = .success)) := by
  let L := layer17Of init card
  have hL : ∀ j, rd (view init) (34359738368 + 560 * card + 32 * j) 256 = L j := fun _ => rfl
  rw [show (400 : Nat) = (((((((((16 + 3 * 1) + 3 * 2) + 3 * 4) + 3 * 8) + 3 * 16) + 3 * 32) + 3 * 32) + 1 + 1)
    + 3 * 32) + 1 by norm_num]
  -- 776: ADDI x7, x0, 1024
  refine trace_ADDI hpc (by omega) rfl (by decide) ?_
  intro s1 hpc1 hx7_1 hreg1 hv1
  have hx7_1' : s1.getReg .x7 = BitVec.ofNat 64 1024 := by rw [hx7_1, getReg_x0]; decide
  have hhu1 : HighUntouched init s1 := fun k hk => by rw [hv1]; exact hhu k hk
  -- stage 0a: pairs 0..31 of the layer into scratch slots 0..31
  refine layer_stage (o := o) 32 (pcB := 777) (cnt := 32) (b := 0) (srcOff := 0)
    (srcVal := 34359738368 + 560 * card) (dstOff := 0) (dstVal := 1024) (t := 0)
    (srcReg := .x24) (dstReg := .x7) (init := init) (L := L)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega))
    0 s1 _ (by omega) (hpc1.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu1
    ((hreg1 .x5 (by decide)).trans hx5) ((hreg1 .x11 (by decide)).trans hx11)
    ((hreg1 .x13 (by decide)).trans hx13) ((hreg1 .x24 (by decide)).trans hx24) hx7_1'
    (stage_src_init hhu1 (by omega) (by omega) hL) (fun a ha => absurd ha (by omega)) ?_
  intro pref0 u0 hpc0 hhu0 hk0 hd0 hr0 _
  have hku0 : ∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x7 → u0.getReg r = s.getReg r :=
    fun r h10 h12 h7 => (hk0 r h10 h12).trans (hreg1 r h7)
  -- 873..874: x4 := x24 + 2048
  refine trace_ADDI (pc := 873) (hpc0.trans (congrArg (BitVec.ofNat 64) (by norm_num))) (by omega) rfl (by decide) ?_
  intro s2 hpc2 hx4_2 hreg2 hv2
  refine trace_ADDI hpc2 (by omega) rfl (by decide) ?_
  intro s3 hpc3 hx4_3 hreg3 hv3
  have hx4_3' : s3.getReg .x4 = BitVec.ofNat 64 (34359738368 + 560 * card + 2048) := by
    rw [hx4_3, hx4_2, hku0 .x24 (by decide) (by decide) (by decide), hx24,
      add_ofNat_lit _ 2047 (by decide), add_ofNat_lit _ 1 (by decide)]
  have hv30 : view s3 = view u0 := by rw [hv3, hv2]
  have hhu3 : HighUntouched init s3 := fun k hk => by rw [hv30]; exact hhu0 k hk
  have hk30 : ∀ r, r ≠ .x4 → s3.getReg r = u0.getReg r := fun r h4 => (hreg3 r h4).trans (hreg2 r h4)
  -- stage 0b: pairs 32..63 into scratch slots 32..63
  refine layer_stage (o := o) 32 (pcB := 875) (cnt := 32) (b := 32) (srcOff := 0)
    (srcVal := 34359738368 + 560 * card + 2048) (dstOff := 1024) (dstVal := 1024) (t := 0)
    (srcReg := .x4) (dstReg := .x7) (init := init) (L := L)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega))
    0 s3 _ (by omega) (hpc3.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu3
    ((hk30 .x5 (by decide)).trans ((hku0 .x5 (by decide) (by decide) (by decide)).trans hx5))
    ((hk30 .x11 (by decide)).trans ((hku0 .x11 (by decide) (by decide) (by decide)).trans hx11))
    ((hk30 .x13 (by decide)).trans ((hku0 .x13 (by decide) (by decide) (by decide)).trans hx13))
    hx4_3' ((hk30 .x7 (by decide)).trans ((hk0 .x7 (by decide) (by decide)).trans hx7_1'))
    (stage_src_init hhu3 (by omega) (by omega) hL) (fun a ha => absurd ha (by omega)) ?_
  intro pref0b u0b hpc0b hhu0b hk0b hd0b hr0b hfr0b
  have hd01 : ∀ a < 2 * 32, rd (view u0b) (1024 + 32 * a) 256 = lvl o L 1 a := by
    intro a ha
    by_cases ha32 : a < 32
    · rw [rd_congr (m₁ := view u0b) (m₂ := view s3) _ 256 (fun k hk1 hk2 => hfr0b k (Or.inl (by omega))), hv30]
      simpa using hd0 a ha32
    · have := hd0b (a - 32) (by omega)
      rw [show 32 + (a - 32) = a by omega] at this
      exact this
  have hx7_0b : u0b.getReg .x7 = BitVec.ofNat 64 1024 :=
    (hk0b .x7 (by decide) (by decide)).trans ((hk30 .x7 (by decide)).trans ((hk0 .x7 (by decide) (by decide)).trans hx7_1'))
  have hkb : ∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x7 → r ≠ .x4 → u0b.getReg r = s.getReg r :=
    fun r h10 h12 h7 h4 => (hk0b r h10 h12).trans ((hk30 r h4).trans (hku0 r h10 h12 h7))
  -- stage 1: 32 compressions in place
  refine layer_stage (o := o) 32 (pcB := 971) (cnt := 32) (b := 0) (srcOff := 0) (srcVal := 1024)
    (dstOff := 0) (dstVal := 1024) (t := 1) (srcReg := .x7) (dstReg := .x7) (init := init) (L := L)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, rfl⟩)
    0 u0b _ (by omega) (hpc0b.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu0b
    ((hkb .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5)
    ((hkb .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11)
    ((hkb .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13) hx7_0b hx7_0b
    (stage_src_scratch (by omega) hd01) (fun a ha => absurd ha (by omega)) ?_
  intro pref1 u1 hpc1' hhu1' hk1 hd1 hr1 _
  -- stage 2
  refine layer_stage (o := o) 16 (pcB := 1067) (cnt := 16) (b := 0) (srcOff := 0) (srcVal := 1024)
    (dstOff := 0) (dstVal := 1024) (t := 2) (srcReg := .x7) (dstReg := .x7) (init := init) (L := L)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, rfl⟩)
    0 u1 _ (by omega) (hpc1'.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu1'
    ((hk1 .x5 (by decide) (by decide)).trans ((hkb .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5))
    ((hk1 .x11 (by decide) (by decide)).trans ((hkb .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11))
    ((hk1 .x13 (by decide) (by decide)).trans ((hkb .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13))
    ((hk1 .x7 (by decide) (by decide)).trans hx7_0b) ((hk1 .x7 (by decide) (by decide)).trans hx7_0b)
    (stage_src_scratch (by omega) (fun a ha => by simpa using hd1 a ha)) (fun a ha => absurd ha (by omega)) ?_
  intro pref2 u2 hpc2' hhu2 hk2 hd2 hr2 _
  have hk21 : ∀ r, r ≠ .x10 → r ≠ .x12 → u2.getReg r = u0b.getReg r := fun r h10 h12 =>
    (hk2 r h10 h12).trans (hk1 r h10 h12)
  -- stage 3
  refine layer_stage (o := o) 8 (pcB := 1115) (cnt := 8) (b := 0) (srcOff := 0) (srcVal := 1024)
    (dstOff := 0) (dstVal := 1024) (t := 3) (srcReg := .x7) (dstReg := .x7) (init := init) (L := L)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, rfl⟩)
    0 u2 _ (by omega) (hpc2'.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu2
    ((hk21 .x5 (by decide) (by decide)).trans ((hkb .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5))
    ((hk21 .x11 (by decide) (by decide)).trans ((hkb .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11))
    ((hk21 .x13 (by decide) (by decide)).trans ((hkb .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13))
    ((hk21 .x7 (by decide) (by decide)).trans hx7_0b) ((hk21 .x7 (by decide) (by decide)).trans hx7_0b)
    (stage_src_scratch (by omega) (fun a ha => by simpa using hd2 a ha)) (fun a ha => absurd ha (by omega)) ?_
  intro pref3 u3 hpc3' hhu3' hk3 hd3 hr3 _
  have hk31 : ∀ r, r ≠ .x10 → r ≠ .x12 → u3.getReg r = u0b.getReg r := fun r h10 h12 =>
    (hk3 r h10 h12).trans (hk21 r h10 h12)
  -- stage 4
  refine layer_stage (o := o) 4 (pcB := 1139) (cnt := 4) (b := 0) (srcOff := 0) (srcVal := 1024)
    (dstOff := 0) (dstVal := 1024) (t := 4) (srcReg := .x7) (dstReg := .x7) (init := init) (L := L)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, rfl⟩)
    0 u3 _ (by omega) (hpc3'.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu3'
    ((hk31 .x5 (by decide) (by decide)).trans ((hkb .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5))
    ((hk31 .x11 (by decide) (by decide)).trans ((hkb .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11))
    ((hk31 .x13 (by decide) (by decide)).trans ((hkb .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13))
    ((hk31 .x7 (by decide) (by decide)).trans hx7_0b) ((hk31 .x7 (by decide) (by decide)).trans hx7_0b)
    (stage_src_scratch (by omega) (fun a ha => by simpa using hd3 a ha)) (fun a ha => absurd ha (by omega)) ?_
  intro pref4 u4 hpc4' hhu4 hk4 hd4 hr4 _
  have hk41 : ∀ r, r ≠ .x10 → r ≠ .x12 → u4.getReg r = u0b.getReg r := fun r h10 h12 =>
    (hk4 r h10 h12).trans (hk31 r h10 h12)
  -- stage 5
  refine layer_stage (o := o) 2 (pcB := 1151) (cnt := 2) (b := 0) (srcOff := 0) (srcVal := 1024)
    (dstOff := 0) (dstVal := 1024) (t := 5) (srcReg := .x7) (dstReg := .x7) (init := init) (L := L)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, rfl⟩)
    0 u4 _ (by omega) (hpc4'.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu4
    ((hk41 .x5 (by decide) (by decide)).trans ((hkb .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5))
    ((hk41 .x11 (by decide) (by decide)).trans ((hkb .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11))
    ((hk41 .x13 (by decide) (by decide)).trans ((hkb .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13))
    ((hk41 .x7 (by decide) (by decide)).trans hx7_0b) ((hk41 .x7 (by decide) (by decide)).trans hx7_0b)
    (stage_src_scratch (by omega) (fun a ha => by simpa using hd4 a ha)) (fun a ha => absurd ha (by omega)) ?_
  intro pref5 u5 hpc5' hhu5 hk5 hd5 hr5 _
  have hk51 : ∀ r, r ≠ .x10 → r ≠ .x12 → u5.getReg r = u0b.getReg r := fun r h10 h12 =>
    (hk5 r h10 h12).trans (hk41 r h10 h12)
  -- stage 6
  refine layer_stage (o := o) 1 (pcB := 1157) (cnt := 1) (b := 0) (srcOff := 0) (srcVal := 1024)
    (dstOff := 0) (dstVal := 1024) (t := 6) (srcReg := .x7) (dstReg := .x7) (init := init) (L := L)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, rfl⟩)
    0 u5 _ (by omega) (hpc5'.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu5
    ((hk51 .x5 (by decide) (by decide)).trans ((hkb .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5))
    ((hk51 .x11 (by decide) (by decide)).trans ((hkb .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11))
    ((hk51 .x13 (by decide) (by decide)).trans ((hkb .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13))
    ((hk51 .x7 (by decide) (by decide)).trans hx7_0b) ((hk51 .x7 (by decide) (by decide)).trans hx7_0b)
    (stage_src_scratch (by omega) (fun a ha => by simpa using hd5 a ha)) (fun a ha => absurd ha (by omega)) ?_
  intro pref6 u6 hpc6' hhu6 hk6 hd6 hr6 _
  have hk60 : ∀ r, r ≠ .x10 → r ≠ .x12 → r ≠ .x7 → r ≠ .x4 → u6.getReg r = s.getReg r :=
    fun r h10 h12 h7 h4 => (hk6 r h10 h12).trans ((hk51 r h10 h12).trans (hkb r h10 h12 h7 h4))
  have hrows : ∀ rs : List PublicRow,
      LayerRows o L 7 (pref0 ++ (pref0b ++ (pref1 ++ (pref2 ++ (pref3 ++ (pref4 ++ (pref5 ++ (pref6 ++ rs)))))))) := by
    intro rs t m ht hm
    interval_cases t
    · by_cases hm32 : m < 32
      · exact List.mem_append_left _ (by simpa using hr0 m (Nat.zero_le _) hm32)
      · refine List.mem_append_right _ (List.mem_append_left _ ?_)
        have := hr0b (m - 32) (Nat.zero_le _) (by simp at hm; omega)
        rwa [show 32 + (m - 32) = m by omega] at this
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (by simpa using hr1 m (Nat.zero_le _) (by simpa using hm))))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (by simpa using hr2 m (Nat.zero_le _) (by simpa using hm)))))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ (by simpa using hr3 m (Nat.zero_le _) (by simpa using hm))))))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ (by simpa using hr4 m (Nat.zero_le _) (by simpa using hm)))))))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ (by simpa using hr5 m (Nat.zero_le _) (by simpa using hm))))))))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _
            (by simpa using hr6 m (Nat.zero_le _) (by simpa using hm)))))))))
  have hcur : rd (view u6) 1024 256 = lvl o L 7 0 := by simpa using hd6 0 (by omega)
  refine check_rootcmp_eval (hpc6'.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu6
    ((hk60 .x23 (by decide) (by decide) (by decide) (by decide)).trans hx23) hcur hcom ?_ ?_
  · intro hneq
    exact ⟨Or.inr rfl, by omega, fun h => absurd h (by decide), fun h => absurd h hneq⟩
  · intro heq
    exact ⟨Or.inl rfl, by omega, fun _ => ⟨hrows [], heq⟩, fun _ => rfl⟩

/-! ### Single-position tail (`pc = 1173..1388`, `k = 1`) -/

private theorem word_slli_nat (n k : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq]

/-- The height-18 row of a single-position proof: the stored layer-17 pair hashed into layer 18. -/
private def oneRow (o : Oracle) (init : MachineState) (b : Nat) (out : Digest) : PublicRow :=
  .compression (layer17Of init 1 (2 * b + 1) ++ layer17Of init 1 (2 * b)) out

private theorem check_one_eval {o : Oracle} {init s : MachineState} {com : Digest} {idx : Nat}
    (hidx : idx < 16777216)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1173))
    (hhu : HighUntouched init s)
    (hx5 : s.getReg .x5 = 0) (hx11 : s.getReg .x11 = 64) (hx13 : s.getReg .x13 = 0)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (34359738368 + 560 * 1))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 4294971392)
    (hcom : rd (view init) 4294971392 256 = com) :
    TraceProp o 232 s (fun ex rs cs =>
      (ex = .success ∨ ex = .failure) ∧ cs ≤ 64 ∧
      (ex = .success →
        oneRow o init (idx / 2 ^ 18) (layer18Of init 1 (idx / 2 ^ 18)) ∈ rs ∧
        LayerRows o (layer18Of init 1) 6 rs ∧ lvl o (layer18Of init 1) 6 0 = com) ∧
      (o.compression (layer17Of init 1 (2 * (idx / 2 ^ 18) + 1) ++ layer17Of init 1 (2 * (idx / 2 ^ 18))) =
          layer18Of init 1 (idx / 2 ^ 18) →
        lvl o (layer18Of init 1) 6 0 = com → ex = .success)) := by
  let b := idx / 2 ^ 18
  have hb : b < 64 := by
    show idx / 2 ^ 18 < 64
    rw [show (2 : Nat) ^ 18 = 262144 by norm_num]; omega
  let L := layer18Of init 1
  have hL : ∀ j, rd (view init) (34359738368 + 560 * 1 + 4096 + 32 * j) 256 = L j := fun _ => rfl
  let inp := layer17Of init 1 (2 * b + 1) ++ layer17Of init 1 (2 * b)
  rw [show (232 : Nat) = (((((((((((16 + 1) + 3 * 1) + 3 * 2) + 3 * 4) + 3 * 8) + 3 * 16) + 3 * 32) + 1 + 1 + 1)
    + 3 * 4) + 1 + 1 + 1 + 1 + 1 + 1) + 1) + 1 + 1 + 1 + 1 by norm_num]
  -- 1173..1175: x10 := x24 + 64 b
  refine trace_SRLI hpc (by omega) rfl (by decide) ?_
  intro s1 hpc1 hx3_1 hreg1 hv1
  refine trace_SLLI hpc1 (by omega) rfl (by decide) ?_
  intro s2 hpc2 hx3_2 hreg2 hv2
  refine trace_ADD hpc2 (by omega) rfl (by decide) ?_
  intro s3 hpc3 hx10_3 hreg3 hv3
  have hb1 : s1.getReg .x3 = BitVec.ofNat 64 b := by
    rw [hx3_1, hx19, word_srli_bv _ _ (by omega)]; rfl
  have hb2 : s2.getReg .x3 = BitVec.ofNat 64 (b * 64) := by
    rw [hx3_2, hb1, show BitVec.toNat (6 : BitVec 6) = 6 from rfl, word_slli_nat _ 6 (by omega)]
    norm_num
  have hx10v : s3.getReg .x10 = BitVec.ofNat 64 (34359738368 + 560 + 64 * b) := by
    rw [hx10_3, hb2, hreg2 .x24 (by decide), hreg1 .x24 (by decide), hx24, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  -- 1176: x12 := 64; 1177: ECALL
  refine trace_ADDI hpc3 (by omega) rfl (by decide) ?_
  intro s4 hpc4 hx12_4 hreg4 hv4
  have hk4 : ∀ r, r ≠ .x3 → r ≠ .x10 → r ≠ .x12 → s4.getReg r = s.getReg r := fun r h3 h10 h12 =>
    (hreg4 r h12).trans ((hreg3 r h10).trans ((hreg2 r h3).trans (hreg1 r h3)))
  have hv4s : view s4 = view s := by rw [hv4, hv3, hv2, hv1]
  have hx10_4 : (s4.getReg .x10).toNat = 34359738368 + 560 + 64 * b := by
    rw [hreg4 .x10 (by decide), hx10v, word_toNat_of_lt _ (by omega)]
  have hx12_4' : (s4.getReg .x12).toNat = 64 := by
    rw [hx12_4, getReg_x0]; rfl
  refine trace_comp hpc4 (by omega) rfl
    ((hk4 .x5 (by decide) (by decide) (by decide)).trans hx5)
    ((hk4 .x13 (by decide) (by decide) (by decide)).trans hx13)
    ((hk4 .x11 (by decide) (by decide) (by decide)).trans hx11)
    (by rw [hx10_4]; omega) (by rw [hx12_4']) (by rw [hx10_4]; omega) (by rw [hx12_4']; omega) ?_
  intro s5 hpc5 hreg5 hv5
  have hinp : rd (view s4) (s4.getReg .x10).toNat 512 = inp := by
    rw [hx10_4, hv4s, rd_congr (m₁ := view s) (m₂ := view init) _ 512 (fun k hk1 _ => hhu k (by omega))]
    rw [concatRead (view init) _ 32 256]
    simp only [inp, layer17Of]
    rw [show 34359738368 + 560 + 64 * b + 32 = 34359738368 + 560 * 1 + 32 * (2 * b + 1) by omega,
      show 34359738368 + 560 + 64 * b = 34359738368 + 560 * 1 + 32 * (2 * b) by omega]
  simp only [hinp]
  rw [hinp, hx12_4'] at hv5
  change view s5 = put (view s4) 64 (o.compression inp) at hv5
  change TraceProp o _ s5 (fun ex rs cs => _ ∧ _ ∧ _ ∧ _)
  have hk5 : ∀ r, r ≠ .x3 → r ≠ .x10 → r ≠ .x12 → s5.getReg r = s.getReg r := fun r h3 h10 h12 =>
    (hreg5 r).trans (hk4 r h3 h10 h12)
  have hcol : COMPRESSION_OUTPUT_LENGTH = 256 := rfl
  have hhu5 : HighUntouched init s5 := fun k hk => by
    rw [hv5, put, if_neg (by omega), hv4s]; exact hhu k hk
  have hcur5 : rd (view s5) 64 256 = o.compression inp := by rw [hv5]; exact selfRead _ _ _
  -- 1178..1183: x3 := x24 + 4096 + 32 b
  refine trace_SRLI hpc5 (by omega) rfl (by decide) ?_
  intro s6 hpc6 hx3_6 hreg6 hv6
  refine trace_SLLI hpc6 (by omega) rfl (by decide) ?_
  intro s7 hpc7 hx3_7 hreg7 hv7
  refine trace_ADD hpc7 (by omega) rfl (by decide) ?_
  intro s8 hpc8 hx3_8 hreg8 hv8
  refine trace_ADDI hpc8 (by omega) rfl (by decide) ?_
  intro s9 hpc9 hx3_9 hreg9 hv9
  refine trace_ADDI hpc9 (by omega) rfl (by decide) ?_
  intro s10 hpc10 hx3_10 hreg10 hv10
  refine trace_ADDI hpc10 (by omega) rfl (by decide) ?_
  intro s11 hpc11 hx3_11 hreg11 hv11
  have hx19_5 : s5.getReg .x19 = BitVec.ofNat 64 idx := (hk5 .x19 (by decide) (by decide) (by decide)).trans hx19
  have hc6 : s6.getReg .x3 = BitVec.ofNat 64 b := by
    rw [hx3_6, hx19_5, word_srli_bv _ _ (by omega)]; rfl
  have hc7 : s7.getReg .x3 = BitVec.ofNat 64 (b * 32) := by
    rw [hx3_7, hc6, show BitVec.toNat (5 : BitVec 6) = 5 from rfl, word_slli_nat _ 5 (by omega)]
    norm_num
  have hc8 : s8.getReg .x3 = BitVec.ofNat 64 (34359738368 + 560 + 32 * b) := by
    rw [hx3_8, hc7, hreg7 .x24 (by decide), hreg6 .x24 (by decide),
      hk5 .x24 (by decide) (by decide) (by decide), hx24, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hc11 : s11.getReg .x3 = BitVec.ofNat 64 (34359738368 + 560 * 1 + 4096 + 32 * b) := by
    rw [hx3_11, hx3_10, hx3_9, hc8, add_ofNat_lit _ 2047 (by decide), add_ofNat_lit _ 2047 (by decide),
      add_ofNat_lit _ 2 (by decide)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hv115 : view s11 = view s5 := by rw [hv11, hv10, hv9, hv8, hv7, hv6]
  have hk115 : ∀ r, r ≠ .x3 → s11.getReg r = s5.getReg r := fun r h3 =>
    (hreg11 r h3).trans ((hreg10 r h3).trans ((hreg9 r h3).trans ((hreg8 r h3).trans
      ((hreg7 r h3).trans (hreg6 r h3)))))
  have hcom11 : rd (view s11) (34359738368 + 560 * 1 + 4096 + 32 * b) 256 = L b := by
    rw [hv115, rd_congr (m₁ := view s5) (m₂ := view init) _ 256 (fun k hk1 _ => hhu5 k (by omega))]
    rfl
  -- 1184..1195: compare the computed height-18 node with the stored layer
  refine check_cmpG_eval (o := o) 4 0 (pc0 := 1184) (curAddr := 64)
    (comAddr := 34359738368 + 560 * 1 + 4096 + 32 * b) (comReg := .x3)
    (bimm := fun q => BitVec.ofNat 13 (848 - 12 * q)) (cur := o.compression inp) (com := L b)
    (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    (by decide) (by decide) (by omega) (by omega) ?_ (by omega)
    (hpc11.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hc11 (by rw [hv115]; exact hcur5) hcom11
    (fun j hj => absurd hj (by omega)) ?_
  · intro hneq
    exact ⟨Or.inr rfl, by omega, fun h => absurd h (by decide), fun h _ => absurd h hneq⟩
  intro hrowEq s12 hpc12 hk12 hv12
  have hv12' : view s12 = view s5 := by rw [hv12, hv115]
  have hhu12 : HighUntouched init s12 := fun k hk => by rw [hv12']; exact hhu5 k hk
  have hk12s : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x10 → r ≠ .x12 → s12.getReg r = s.getReg r :=
    fun r h1 h2 h3 h10 h12 => (hk12 r h1 h2).trans ((hk115 r h3).trans (hk5 r h3 h10 h12))
  -- 1196..1198: x4 := x24 + 4096
  refine trace_ADDI (pc := 1196) (hpc12.trans (congrArg (BitVec.ofNat 64) (by norm_num))) (by omega) rfl
    (by decide) ?_
  intro s13 hpc13 hx4_13 hreg13 hv13
  refine trace_ADDI hpc13 (by omega) rfl (by decide) ?_
  intro s14 hpc14 hx4_14 hreg14 hv14
  refine trace_ADDI hpc14 (by omega) rfl (by decide) ?_
  intro s15 hpc15 hx4_15 hreg15 hv15
  have hx4_15' : s15.getReg .x4 = BitVec.ofNat 64 (34359738368 + 560 * 1 + 4096) := by
    rw [hx4_15, hx4_14, hx4_13, hk12s .x24 (by decide) (by decide) (by decide) (by decide) (by decide), hx24,
      add_ofNat_lit _ 2047 (by decide), add_ofNat_lit _ 2047 (by decide), add_ofNat_lit _ 2 (by decide)]
  have hv15' : view s15 = view s12 := by rw [hv15, hv14, hv13]
  have hhu15 : HighUntouched init s15 := fun k hk => by rw [hv15']; exact hhu12 k hk
  have hk15 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x10 → r ≠ .x12 → s15.getReg r = s.getReg r :=
    fun r h1 h2 h3 h4 h10 h12 => (hreg15 r h4).trans ((hreg14 r h4).trans ((hreg13 r h4).trans
      (hk12s r h1 h2 h3 h10 h12)))
  -- stage 0: the 64-node height-18 layer into 32 scratch slots
  refine layer_stage (o := o) 32 (pcB := 1199) (cnt := 32) (b := 0) (srcOff := 0)
    (srcVal := 34359738368 + 560 * 1 + 4096) (dstOff := 1024) (dstVal := 0) (t := 0)
    (srcReg := .x4) (dstReg := .x0) (init := init) (L := L)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega))
    0 s15 _ (by omega) (hpc15.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu15
    ((hk15 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5)
    ((hk15 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
    ((hk15 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
    hx4_15' (getReg_x0 s15)
    (stage_src_init hhu15 (by omega) (by omega) hL) (fun a ha => absurd ha (by omega)) ?_
  intro pref0 u0 hpc0 hhu0 hk0 hd0 hr0 _
  have hku0 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x10 → r ≠ .x12 → u0.getReg r = s.getReg r :=
    fun r h1 h2 h3 h4 h10 h12 => (hk0 r h10 h12).trans (hk15 r h1 h2 h3 h4 h10 h12)
  have hx5_0 : u0.getReg .x5 = 0 := (hku0 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5
  have hx11_0 : u0.getReg .x11 = 64 := (hku0 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11
  have hx13_0 : u0.getReg .x13 = 0 := (hku0 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13
  -- stages 1..5 (in place at 1024)
  refine layer_stage (o := o) 16 (pcB := 1295) (cnt := 16) (b := 0) (srcOff := 1024) (srcVal := 0)
    (dstOff := 1024) (dstVal := 0) (t := 1) (srcReg := .x0) (dstReg := .x0) (init := init) (L := L)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, rfl⟩)
    0 u0 _ (by omega) (hpc0.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu0 hx5_0 hx11_0 hx13_0
    (getReg_x0 u0) (getReg_x0 u0)
    (stage_src_scratch (by omega) (fun a ha => by simpa using hd0 a ha)) (fun a ha => absurd ha (by omega)) ?_
  intro pref1 u1 hpc1' hhu1 hk1 hd1 hr1 _
  refine layer_stage (o := o) 8 (pcB := 1343) (cnt := 8) (b := 0) (srcOff := 1024) (srcVal := 0)
    (dstOff := 1024) (dstVal := 0) (t := 2) (srcReg := .x0) (dstReg := .x0) (init := init) (L := L)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, rfl⟩)
    0 u1 _ (by omega) (hpc1'.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu1
    ((hk1 .x5 (by decide) (by decide)).trans hx5_0) ((hk1 .x11 (by decide) (by decide)).trans hx11_0)
    ((hk1 .x13 (by decide) (by decide)).trans hx13_0) (getReg_x0 u1) (getReg_x0 u1)
    (stage_src_scratch (by omega) (fun a ha => by simpa using hd1 a ha)) (fun a ha => absurd ha (by omega)) ?_
  intro pref2 u2 hpc2' hhu2 hk2 hd2 hr2 _
  have hk20 : ∀ r, r ≠ .x10 → r ≠ .x12 → u2.getReg r = u0.getReg r := fun r h10 h12 =>
    (hk2 r h10 h12).trans (hk1 r h10 h12)
  refine layer_stage (o := o) 4 (pcB := 1367) (cnt := 4) (b := 0) (srcOff := 1024) (srcVal := 0)
    (dstOff := 1024) (dstVal := 0) (t := 3) (srcReg := .x0) (dstReg := .x0) (init := init) (L := L)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, rfl⟩)
    0 u2 _ (by omega) (hpc2'.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu2
    ((hk20 .x5 (by decide) (by decide)).trans hx5_0) ((hk20 .x11 (by decide) (by decide)).trans hx11_0)
    ((hk20 .x13 (by decide) (by decide)).trans hx13_0) (getReg_x0 u2) (getReg_x0 u2)
    (stage_src_scratch (by omega) (fun a ha => by simpa using hd2 a ha)) (fun a ha => absurd ha (by omega)) ?_
  intro pref3 u3 hpc3' hhu3 hk3 hd3 hr3 _
  have hk30 : ∀ r, r ≠ .x10 → r ≠ .x12 → u3.getReg r = u0.getReg r := fun r h10 h12 =>
    (hk3 r h10 h12).trans (hk20 r h10 h12)
  refine layer_stage (o := o) 2 (pcB := 1379) (cnt := 2) (b := 0) (srcOff := 1024) (srcVal := 0)
    (dstOff := 1024) (dstVal := 0) (t := 4) (srcReg := .x0) (dstReg := .x0) (init := init) (L := L)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, rfl⟩)
    0 u3 _ (by omega) (hpc3'.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu3
    ((hk30 .x5 (by decide) (by decide)).trans hx5_0) ((hk30 .x11 (by decide) (by decide)).trans hx11_0)
    ((hk30 .x13 (by decide) (by decide)).trans hx13_0) (getReg_x0 u3) (getReg_x0 u3)
    (stage_src_scratch (by omega) (fun a ha => by simpa using hd3 a ha)) (fun a ha => absurd ha (by omega)) ?_
  intro pref4 u4 hpc4' hhu4 hk4 hd4 hr4 _
  have hk40 : ∀ r, r ≠ .x10 → r ≠ .x12 → u4.getReg r = u0.getReg r := fun r h10 h12 =>
    (hk4 r h10 h12).trans (hk30 r h10 h12)
  refine layer_stage (o := o) 1 (pcB := 1385) (cnt := 1) (b := 0) (srcOff := 1024) (srcVal := 0)
    (dstOff := 1024) (dstVal := 0) (t := 5) (srcReg := .x0) (dstReg := .x0) (init := init) (L := L)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, rfl⟩)
    0 u4 _ (by omega) (hpc4'.trans (congrArg (BitVec.ofNat 64) (by norm_num))) hhu4
    ((hk40 .x5 (by decide) (by decide)).trans hx5_0) ((hk40 .x11 (by decide) (by decide)).trans hx11_0)
    ((hk40 .x13 (by decide) (by decide)).trans hx13_0) (getReg_x0 u4) (getReg_x0 u4)
    (stage_src_scratch (by omega) (fun a ha => by simpa using hd4 a ha)) (fun a ha => absurd ha (by omega)) ?_
  intro pref5 u5 hpc5' hhu5' hk5' hd5 hr5 _
  have hk50 : ∀ r, r ≠ .x10 → r ≠ .x12 → u5.getReg r = u0.getReg r := fun r h10 h12 =>
    (hk5' r h10 h12).trans (hk40 r h10 h12)
  -- 1388: JAL x0 -> 1160
  refine trace_JAL0 (pc := 1388) (target := 1160) (hpc5'.trans (congrArg (BitVec.ofNat 64) (by norm_num)))
    (by omega) rfl (by decide) ?_
  intro u6 hpc6 hk6 hv6
  have hhu6 : HighUntouched init u6 := fun k hk => by rw [hv6]; exact hhu5' k hk
  have hrows : ∀ rs : List PublicRow,
      LayerRows o L 6 (pref0 ++ (pref1 ++ (pref2 ++ (pref3 ++ (pref4 ++ (pref5 ++ rs)))))) := by
    intro rs t m ht hm
    interval_cases t
    · exact List.mem_append_left _ (by simpa using hr0 m (Nat.zero_le _) (by simpa using hm))
    · exact List.mem_append_right _ (List.mem_append_left _ (by simpa using hr1 m (Nat.zero_le _) (by simpa using hm)))
    · exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (by simpa using hr2 m (Nat.zero_le _) (by simpa using hm))))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (by simpa using hr3 m (Nat.zero_le _) (by simpa using hm)))))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ (by simpa using hr4 m (Nat.zero_le _) (by simpa using hm))))))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ (by simpa using hr5 m (Nat.zero_le _) (by simpa using hm)))))))
  have hcur : rd (view u6) 1024 256 = lvl o L 6 0 := by rw [hv6]; simpa using hd5 0 (by omega)
  refine trace_weaken (check_rootcmp_eval (P := fun ex rs cs =>
      (ex = .success ∨ ex = .failure) ∧ cs ≤ 0 ∧
      (ex = .success → LayerRows o L 6 (pref0 ++ (pref1 ++ (pref2 ++ (pref3 ++ (pref4 ++ (pref5 ++ rs)))))) ∧
        lvl o L 6 0 = com) ∧
      (lvl o L 6 0 = com → ex = .success)) hpc6 hhu6
    ((hk6 .x23).trans ((hk50 .x23 (by decide) (by decide)).trans
      ((hku0 .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx23)))
    hcur hcom ?_ ?_) ?_
  · intro hneq
    exact ⟨Or.inr rfl, by omega, fun h => absurd h (by decide), fun h => absurd h hneq⟩
  · intro heq
    exact ⟨Or.inl rfl, by omega, fun _ => ⟨hrows [], heq⟩, fun _ => rfl⟩
  intro ex rs cs ⟨hex, hcs, hok, hcompl⟩
  refine ⟨hex, by omega, fun hs => ?_, fun _ hl => hcompl hl⟩
  obtain ⟨hrw, hlv⟩ := hok hs
  refine ⟨?_, ?_, hlv⟩
  · show oneRow o init b (L b) ∈ PublicRow.compression inp (o.compression inp) ::
      (pref0 ++ (pref1 ++ (pref2 ++ (pref3 ++ (pref4 ++ (pref5 ++ rs))))))
    unfold oneRow
    rw [← hrowEq]
    exact List.mem_cons_self
  · intro t m ht hm
    exact List.mem_cons_of_mem _ (hrw t m ht hm)

/-! ### Tail dispatch (`pc = 770..776`) -/

private def tailCalls (card : Nat) : Nat := if card = 0 then 0 else if card = 1 then 64 else 127

/-- What an accepting tail certifies about the public rows. -/
private def TailFacts (o : Oracle) (init : MachineState) (card idx0 : Nat) (com : Digest)
    (rs : List PublicRow) : Prop :=
  if card = 1 then
    oneRow o init (idx0 / 2 ^ 18) (layer18Of init 1 (idx0 / 2 ^ 18)) ∈ rs ∧
      LayerRows o (layer18Of init 1) 6 rs ∧ lvl o (layer18Of init 1) 6 0 = com
  else LayerRows o (layer17Of init card) 7 rs ∧ lvl o (layer17Of init card) 7 0 = com

/-- Sufficient condition for the tail to accept. -/
private def TailHonest (o : Oracle) (init : MachineState) (card idx0 : Nat) (com : Digest) : Prop :=
  if card = 1 then
    o.compression (layer17Of init 1 (2 * (idx0 / 2 ^ 18) + 1) ++ layer17Of init 1 (2 * (idx0 / 2 ^ 18))) =
        layer18Of init 1 (idx0 / 2 ^ 18) ∧ lvl o (layer18Of init 1) 6 0 = com
  else lvl o (layer17Of init card) 7 0 = com

private theorem check_tail_eval {o : Oracle} {card idx0 : Nat} {init s : MachineState} {com : Digest}
    (hcard : card ≤ 16777216) (hidx0 : idx0 < 16777216)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 770))
    (hhu : HighUntouched init s)
    (hx5 : s.getReg .x5 = 0)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 34359738368)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (34359738368 + 560 * card))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 4294971392)
    (hx19 : card = 1 → s.getReg .x19 = BitVec.ofNat 64 idx0)
    (hcom : rd (view init) 4294971392 256 = com) :
    TraceProp o 406 s (fun ex rs cs =>
      (ex = .success ∨ ex = .failure) ∧ cs ≤ tailCalls card ∧
      (ex = .success → 0 < card → TailFacts o init card idx0 com rs) ∧
      (TailHonest o init card idx0 com → ex = .success)) := by
  by_cases hc0 : card = 0
  · subst hc0
    have heq : s.getReg .x24 = s.getReg .x15 := by rw [hx24, hx15]
    refine trace_mono (n1 := 4) (by omega) ?_
    refine trace_BEQ_true (target := 1395) hpc (by omega) rfl heq (by decide) ?_
    intro s1 hpc1 _ _
    refine trace_weaken (check_succ_eval hpc1) ?_
    rintro ex rs cs ⟨rfl, rfl, rfl⟩
    exact ⟨Or.inl rfl, by simp [tailCalls], fun _ h => absurd h (by omega), fun _ => rfl⟩
  have hne : s.getReg .x24 ≠ s.getReg .x15 := by
    rw [hx24, hx15]; intro h
    have h' := congrArg BitVec.toNat h
    rw [word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega)] at h'
    omega
  rw [show (406 : Nat) = 400 + 1 + 1 + 1 + 1 + 1 + 1 by norm_num]
  refine trace_BEQ_false hpc (by omega) rfl hne ?_
  intro s1 hpc1 hreg1 hv1
  refine trace_ADDI hpc1 (by omega) rfl (by decide) ?_
  intro s2 hpc2 hx11_2 hreg2 hv2
  refine trace_ADDI hpc2 (by omega) rfl (by decide) ?_
  intro s3 hpc3 hx13_3 hreg3 hv3
  refine trace_SUB hpc3 (by omega) rfl (by decide) ?_
  intro s4 hpc4 hx1_4 hreg4 hv4
  refine trace_ADDI hpc4 (by omega) rfl (by decide) ?_
  intro s5 hpc5 hx2_5 hreg5 hv5
  have hk5 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x11 → r ≠ .x13 → s5.getReg r = s.getReg r :=
    fun r h1 h2 h11 h13 => (hreg5 r h2).trans ((hreg4 r h1).trans ((hreg3 r h13).trans
      ((hreg2 r h11).trans (hreg1 r))))
  have hv5s : view s5 = view s := by rw [hv5, hv4, hv3, hv2, hv1]
  have hhu5 : HighUntouched init s5 := fun k hk => by rw [hv5s]; exact hhu k hk
  have hx1_5 : s5.getReg .x1 = BitVec.ofNat 64 (560 * card) := by
    rw [hreg5 .x1 (by decide), hx1_4, hreg3 .x24 (by decide), hreg2 .x24 (by decide), hreg1 .x24, hx24,
      hreg3 .x15 (by decide), hreg2 .x15 (by decide), hreg1 .x15, hx15]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega),
      word_toNat_of_lt _ (by omega)]
    omega
  have hx2_5' : s5.getReg .x2 = BitVec.ofNat 64 560 := by rw [hx2_5, getReg_x0]; decide
  have hx11_5 : s5.getReg .x11 = 64 := by
    rw [hreg5 .x11 (by decide), hreg4 .x11 (by decide), hreg3 .x11 (by decide), hx11_2, getReg_x0]; decide
  have hx13_5 : s5.getReg .x13 = 0 := by
    rw [hreg5 .x13 (by decide), hreg4 .x13 (by decide), hx13_3, getReg_x0]; decide
  by_cases hc1 : card = 1
  · subst hc1
    have heq : s5.getReg .x1 = s5.getReg .x2 := by rw [hx1_5, hx2_5']
    refine trace_mono (n1 := 233) (by omega) ?_
    rw [show (233 : Nat) = 232 + 1 by norm_num]
    refine trace_BEQ_true (target := 1173) hpc5 (by omega) rfl heq (by decide) ?_
    intro s6 hpc6 hreg6 hv6
    refine trace_weaken (check_one_eval (com := com) (idx := idx0) hidx0 hpc6
      (fun k hk => by rw [hv6]; exact hhu5 k hk)
      ((hreg6 .x5).trans ((hk5 .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5))
      ((hreg6 .x11).trans hx11_5) ((hreg6 .x13).trans hx13_5)
      ((hreg6 .x19).trans ((hk5 .x19 (by decide) (by decide) (by decide) (by decide)).trans (hx19 rfl)))
      ((hreg6 .x24).trans ((hk5 .x24 (by decide) (by decide) (by decide) (by decide)).trans hx24))
      ((hreg6 .x23).trans ((hk5 .x23 (by decide) (by decide) (by decide) (by decide)).trans hx23)) hcom) ?_
    rintro ex rs cs ⟨hex, hcs, hok, hcompl⟩
    refine ⟨hex, by simp [tailCalls]; omega, fun hs _ => ?_, fun hh => ?_⟩
    · simp only [TailFacts, if_true]; exact hok hs
    · simp only [TailHonest, if_true] at hh; exact hcompl hh.1 hh.2
  · have hne2 : s5.getReg .x1 ≠ s5.getReg .x2 := by
      rw [hx1_5, hx2_5']; intro h
      have h' := congrArg BitVec.toNat h
      rw [word_toNat_of_lt _ (by omega), word_toNat_of_lt _ (by omega)] at h'
      omega
    refine trace_BEQ_false hpc5 (by omega) rfl hne2 ?_
    intro s6 hpc6 hreg6 hv6
    refine trace_weaken (check_big_eval (com := com) hcard hpc6
      (fun k hk => by rw [hv6]; exact hhu5 k hk)
      ((hreg6 .x5).trans ((hk5 .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5))
      ((hreg6 .x11).trans hx11_5) ((hreg6 .x13).trans hx13_5)
      ((hreg6 .x24).trans ((hk5 .x24 (by decide) (by decide) (by decide) (by decide)).trans hx24))
      ((hreg6 .x23).trans ((hk5 .x23 (by decide) (by decide) (by decide) (by decide)).trans hx23)) hcom) ?_
    rintro ex rs cs ⟨hex, hcs, hok, hcompl⟩
    refine ⟨hex, by simp [tailCalls, hc0, hc1]; omega, fun hs _ => ?_, fun hh => ?_⟩
    · simp only [TailFacts, hc1, if_false]; exact hok hs
    · simp only [TailHonest, hc1, if_false] at hh; exact hcompl hh

private theorem nodeHelp18 (L v : Nat) (hL : L = 16777216) :
    (L + v) / 2 ^ 17 / 2 = 2 ^ (6 - 0) + v / 2 ^ 18 := by
  subst hL
  rw [Nat.div_div_eq_div_mul, show (2 : Nat) ^ 17 * 2 = 262144 by norm_num,
    show (2 : Nat) ^ (6 - 0) = 64 by norm_num, show (2 : Nat) ^ 18 = 262144 by norm_num]
  omega

private theorem nodeHelpPar (L v : Nat) (hL : L = 16777216) :
    (L + v) / 2 ^ 17 % 2 = v / 2 ^ 17 % 2 := by
  subst hL
  rw [show (2 : Nat) ^ 17 = 131072 by norm_num]
  omega

private theorem nodeHelp17 (L v : Nat) (hL : L = 16777216) (hv : v < L) :
    (L + v) / 2 ^ 17 = 2 ^ (7 - 0) + v / 2 ^ 17 := by
  subst hL
  rw [show (2 : Nat) ^ (7 - 0) = 128 by norm_num, show (2 : Nat) ^ 17 = 131072 by norm_num]
  omega

private theorem tailFacts_mono {o : Oracle} {init : MachineState} {card idx0 : Nat} {com : Digest}
    {a c : List PublicRow} (inc : ∀ x ∈ a, x ∈ c) (h : TailFacts o init card idx0 com a) :
    TailFacts o init card idx0 com c := by
  unfold TailFacts at h ⊢
  split_ifs at h ⊢
  · exact ⟨inc _ h.1, fun t m ht hm => inc _ (h.2.1 t m ht hm), h.2.2⟩
  · exact ⟨fun t m ht hm => inc _ (h.1 t m ht hm), h.2⟩

/-! ### Per-position loop (`pc = 13..769`) -/

private theorem check_loop_eval {o : Oracle} (rem done card : Nat)
    {init s : MachineState} {idxAt : Nat → Index} {valAt : Nat → Entry} {com : Digest}
    (hsum : done + rem = card) (hlim : card ≤ 16777216)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 13))
    (hm : InputsUntouched init s)
    (hx5 : s.getReg .x5 = 0)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 rem)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (17179869184 + 8 * done))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (17314086912 + 256 * done))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (34359738368 + 560 * done))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 4294971392)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 16777216)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 34359738368)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (34359738368 + 560 * card))
    (hx19 : done = 1 → s.getReg .x19 = BitVec.ofNat 64 (idxAt 0).val)
    (hcom : rd (view init) 4294971392 256 = com)
    (hidx : ∀ j, done ≤ j → j < card → rd (view init) (17179869184 + 8 * j) 64 = BitVec.ofNat 64 (idxAt j).val)
    (hval : ∀ j, done ≤ j → j < card → rd (view init) (17314086912 + 256 * j) 2048 = valAt j) :
    TraceProp o (407 + 489 * rem) s (fun ex rs cs =>
      (ex = .success ∨ ex = .failure) ∧
      cs ≤ 20 * rem + tailCalls card ∧
      (ex = .success → ∀ j, done ≤ j → j < card →
        Nonempty (Opening o (idxAt j) (valAt j) com rs)) ∧
      (ex = .success → 0 < card → TailFacts o init card (idxAt 0).val com rs) ∧
      ((∀ j, done ≤ j → j < card →
        checkRoot o (idxAt j) (valAt j) (rd (view init) (34359738368 + 560 * j) 128)
          (fun l => rd (view init) (34359738368 + 560 * j + 16 + 32 * l) 256) =
          layer17Of init card ((idxAt j).val / 2 ^ 17)) →
        TailHonest o init card (idxAt 0).val com → ex = .success)) := by
  induction rem generalizing done s with
  | zero =>
    simp only [Nat.add_zero, Nat.mul_zero] at hsum ⊢
    subst hsum
    have hx0 : s.getReg .x16 = s.getReg .x0 := by rw [hx16]; rfl
    rw [show (407 : Nat) = 406 + 1 by norm_num]
    refine trace_BEQ_true (target := 770) hpc (by omega) rfl hx0 (by decide) ?_
    intro s1 hpc1 hreg1 hv1
    refine trace_weaken (check_tail_eval (o := o) (card := done) (idx0 := (idxAt 0).val) (init := init)
      (com := com) hlim (idxAt 0).isLt hpc1
      (fun k hk => by rw [hv1]; exact hm k (by omega)) ((hreg1 .x5).trans hx5) ((hreg1 .x15).trans hx15)
      ((hreg1 .x24).trans hx24) ((hreg1 .x23).trans hx23) (fun h => (hreg1 .x19).trans (hx19 h)) hcom) ?_
    rintro ex rs cs ⟨hex, hcs, hlay, hcompl⟩
    exact ⟨hex, by simpa using hcs, fun _ j hj1 hj2 => absurd hj2 (by omega), hlay, fun _ => hcompl⟩
  | succ k ih =>
    have hdone : done < card := by omega
    rw [show 407 + 489 * (k + 1) = (((407 + 489 * k) + 4 + 12 + 3 + 374 + 93) + 1 + 1) + 1 by omega]
    have hne16 : s.getReg .x16 ≠ s.getReg .x0 := by
      intro heq
      have htn := congrArg BitVec.toNat heq
      rw [hx16, word_toNat_of_lt _ (by omega)] at htn
      have h0 : (s.getReg .x0).toNat = 0 := rfl
      omega
    refine trace_BEQ_false hpc (by omega) rfl hne16 ?_
    intro s14 hpc14 hreg14 hv14
    have ha20 : (s14.getReg .x20 + signExtend12 0).toNat = 17179869184 + 8 * done := by
      rw [hreg14 .x20, hx20, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
      exact word_toNat_of_lt _ (by omega)
    refine trace_LD hpc14 (by omega) rfl (by decide) (by rw [ha20]; omega) (by rw [ha20]; omega) ?_
    intro s15 hpc15 hx19_15 hreg15 hv15
    have hkeep15 : ∀ r, r ≠ .x19 → s15.getReg r = s.getReg r := fun r hr => (hreg15 r hr).trans (hreg14 r)
    have hv15' : view s15 = view s := by rw [hv15, hv14]
    have hx19_val : s15.getReg .x19 = BitVec.ofNat 64 (idxAt done).val := by
      rw [hx19_15, ha20, hv14, inputsUntouched_rd hm (by omega), hidx done (le_refl done) hdone]
    have hidxLt : (idxAt done).val < 16777216 := (idxAt done).isLt
    have hlt15 : (s15.getReg .x19).toNat < (s15.getReg .x29).toNat := by
      rw [hx19_val, hkeep15 .x29 (by decide), hx29]
      rw [word_toNat_of_lt _ (by omega), word_toNat_of_lt 16777216 (by omega)]
      exact hidxLt
    refine trace_BLTU_true (target := 17) hpc15 (by omega) rfl hlt15 (by decide) ?_
    intro s17 hpc17 hreg17 hv17
    have hkeep17 : ∀ r, r ≠ .x19 → s17.getReg r = s.getReg r := fun r hr => (hreg17 r).trans (hkeep15 r hr)
    have hv17' : view s17 = view s := by rw [hv17, hv15']
    have hm17 : InputsUntouched init s17 := fun r hr => by rw [hv17']; exact hm r hr
    refine check_leaf_eval hpc17 hm17
      ((hkeep17 .x5 (by decide)).trans hx5)
      ((hreg17 .x19).trans hx19_val)
      ((hkeep17 .x21 (by decide)).trans hx21)
      ((hkeep17 .x22 (by decide)).trans hx22)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hval done (le_refl done) hdone) ?_
    intro s106 hpc106 hm106 hx5_106 hx10_106 hx11_106 hx12_106 hx13_106 hx19_106 hx22_106
      hkeep106 hcur106
    let salt := rd (view init) (34359738368 + 560 * done) 128
    let v := entryWords (valAt done)
    let rQ : PublicRow := .compression (C18.qInput (idxAt done) v) (C18.qDig o.compression (idxAt done) v)
    let rR : PublicRow := .compression (C18.rInput (idxAt done) v) (C18.rDig o.compression (idxAt done) v)
    let rP : PublicRow := .permutation (C18.input o.compression (idxAt done) v salt)
      (o.permutation (C18.input o.compression (idxAt done) v salt))
    let leafDig := C18.digest o.compression o.permutation (idxAt done) v salt
    have leafTr : Trace [rQ, rR, rP] o.compression o.permutation (idxAt done) salt v :=
      ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
       List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    have hx22_106' : s106.getReg .x22 = BitVec.ofNat 64 ((34359738368 + 560 * done + 16) + 32 * 0) :=
      hx22_106
    have hpc106' : s106.pc = BitVec.ofNat 64 (4096 + 4 * (if (0 : Nat) = 0 then 106 else 143 + 38 * (0 - 1))) := hpc106
    refine check_path_all_eval 17 0 (proofBase := 34359738368 + 560 * done + 16)
      (idx := idxAt done) (cur0 := leafDig) (by omega) hpc106' hm106
      hx5_106 hx10_106 hx11_106 hx12_106 hx13_106 hx19_106 hx22_106'
      (by omega) (by omega) (by omega) hcur106 ?_
    intro pref s789 hpc789 hm789 hx5_789 hx22_789 hx19_789 hkeep789 hpath hcur789
    have hkeep_reg789 : ∀ r, r = .x16 ∨ r = .x20 ∨ r = .x21 ∨ r = .x23 ∨ r = .x29 ∨ r = .x24 ∨ r = .x15 →
        s789.getReg r = s.getReg r := fun r hr =>
      (hkeep789 r hr).trans ((hkeep106 r hr).trans
        (hkeep17 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))
    let root := checkFoldFrom o (idxAt done) leafDig
      (fun l => rd (view init) (34359738368 + 560 * done + 16 + 32 * l) 256) 0 17
    have hroot_def : root = checkRoot o (idxAt done) (valAt done) salt
        (fun l => rd (view init) (34359738368 + 560 * done + 16 + 32 * l) 256) := rfl
    -- 751..753: x3 = x24 + 32 * (idx >> 17)
    let ib := (idxAt done).val / 2 ^ 17
    have hib : ib < 128 := by
      show (idxAt done).val / 2 ^ 17 < 128
      rw [show (2 : Nat) ^ 17 = 131072 by norm_num]; omega
    rw [show (407 + 489 * k) + 4 + 12 + 3 = (((407 + 489 * k) + 4 + 3 * 4) + 1 + 1) + 1 by omega]
    refine trace_SRLI hpc789 (by omega) rfl (by decide) ?_
    intro s790 hpc790 hx3_790 hreg790 hv790
    refine trace_SLLI hpc790 (by omega) rfl (by decide) ?_
    intro s791 hpc791 hx3_791 hreg791 hv791
    refine trace_ADD hpc791 (by omega) rfl (by decide) ?_
    intro s792 hpc792 hx3_792 hreg792 hv792
    have hk792 : ∀ r, r ≠ .x3 → s792.getReg r = s789.getReg r := fun r hr =>
      (hreg792 r hr).trans ((hreg791 r hr).trans (hreg790 r hr))
    have hv792' : view s792 = view s789 := by rw [hv792, hv791, hv790]
    have hx3v : s792.getReg .x3 = BitVec.ofNat 64 (34359738368 + 560 * card + 32 * ib) := by
      have h1 : s790.getReg .x3 = BitVec.ofNat 64 ib := by
        rw [hx3_790, hx19_789, word_srli_bv _ _ (by omega)]
        rfl
      have h2 : s791.getReg .x3 = BitVec.ofNat 64 (ib * 32) := by
        rw [hx3_791, h1, show BitVec.toNat (5 : BitVec 6) = 5 from rfl, word_slli_nat _ 5 (by omega)]
        norm_num
      rw [hx3_792, h2, hreg791 .x24 (by decide), hreg790 .x24 (by decide),
        hkeep_reg789 .x24 (by simp), hx24, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hcom792 : rd (view s792) (34359738368 + 560 * card + 32 * ib) 256 = layer17Of init card ib := by
      rw [hv792', inputsUntouched_rd hm789 (by omega)]; rfl
    have hcur792 : rd (view s792) 64 256 = root := by rw [hv792']; exact hcur789
    refine check_cmpG_eval (o := o) 4 0 (pc0 := 754) (curAddr := 64)
      (comAddr := 34359738368 + 560 * card + 32 * ib) (comReg := .x3)
      (bimm := fun q => BitVec.ofNat 13 (2568 - 12 * q)) (cur := root) (com := layer17Of init card ib)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by omega) ?_ (by omega) hpc792 hx3v hcur792 hcom792
      (fun j hj => absurd hj (by omega)) ?_
    · intro hneq
      refine ⟨Or.inr rfl, by omega, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun hAll _ => ?_⟩
      exact absurd (hAll done (le_refl done) hdone) (by simpa only [hroot_def] using hneq)
    · intro hroot_eq s804 hpc804 hkeep804 hv804
      have hm804 : InputsUntouched init s804 := fun r hr => by rw [hv804, hv792']; exact hm789 r hr
      have hkeep_outer : ∀ r, r = .x16 ∨ r = .x20 ∨ r = .x21 ∨ r = .x23 ∨ r = .x29 ∨ r = .x24 ∨ r = .x15 →
          s804.getReg r = s.getReg r := fun r hr =>
        (hkeep804 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          ((hk792 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hkeep_reg789 r hr))
      rw [show (407 + 489 * k) + 4 = (407 + 489 * k) + 1 + 1 + 1 + 1 by omega]
      -- 804..807: ADDI x20 8, ADDI x21 256, ADDI x16 4095, JAL x0 -> 13
      refine trace_ADDI (hpc804.trans (congrArg (BitVec.ofNat 64) (show 4096 + 4 * (754 + 12) = 4096 + 4 * 766 by norm_num)))
        (by omega) rfl (by decide) ?_
      intro s805 hpc805 hx20_05 hreg05 hv05
      refine trace_ADDI hpc805 (by omega) rfl (by decide) ?_
      intro s806 hpc806 hx21_06 hreg06 hv06
      refine trace_ADDI hpc806 (by omega) rfl (by decide) ?_
      intro s807 hpc807 hx16_07 hreg07 hv07
      refine trace_JAL0 (target := 13) hpc807 (by omega) rfl (by decide) ?_
      intro s13' hpc13' hreg08 hv08
      have hkeep_loop : ∀ r, r ≠ .x20 → r ≠ .x21 → r ≠ .x16 →
          s13'.getReg r = s804.getReg r := fun r h20 h21 h16 =>
        (hreg08 r).trans ((hreg07 r h16).trans ((hreg06 r h21).trans (hreg05 r h20)))
      have hv13' : view s13' = view s804 := by rw [hv08, hv07, hv06, hv05]
      have hm13' : InputsUntouched init s13' := fun r hr => by rw [hv13']; exact hm804 r hr
      have hx20_13 : s13'.getReg .x20 = BitVec.ofNat 64 (17179869184 + 8 * (done + 1)) := by
        rw [(hreg08 .x20).trans ((hreg07 .x20 (by decide)).trans ((hreg06 .x20 (by decide)).trans hx20_05)),
          hkeep_outer .x20 (by simp), hx20, show signExtend12 8 = 8#64 from rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hx21_13 : s13'.getReg .x21 = BitVec.ofNat 64 (17314086912 + 256 * (done + 1)) := by
        rw [(hreg08 .x21).trans ((hreg07 .x21 (by decide)).trans hx21_06),
          hreg05 .x21 (by decide), hkeep_outer .x21 (by simp), hx21,
          show signExtend12 256 = 256#64 from rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hx16_13 : s13'.getReg .x16 = BitVec.ofNat 64 k := by
        rw [(hreg08 .x16).trans hx16_07, hreg06 .x16 (by decide), hreg05 .x16 (by decide),
          hkeep_outer .x16 (by simp), hx16, show signExtend12 (BitVec.ofNat 12 4095) = -1#64 by decide,
          BitVec.ofNat_add, add_assoc, show (BitVec.ofNat 64 1) + (-1#64) = 0#64 by decide,
          BitVec.add_zero]
      have hx22_13 : s13'.getReg .x22 = BitVec.ofNat 64 (34359738368 + 560 * (done + 1)) := by
        rw [hkeep_loop .x22 (by decide) (by decide) (by decide),
          hkeep804 .x22 (by decide) (by decide), hk792 .x22 (by decide), hx22_789]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hx5_13 : s13'.getReg .x5 = 0 := by
        rw [hkeep_loop .x5 (by decide) (by decide) (by decide),
          hkeep804 .x5 (by decide) (by decide), hk792 .x5 (by decide), hx5_789]
      have hreg_keep : ∀ r, r = .x23 ∨ r = .x29 ∨ r = .x24 ∨ r = .x15 → s13'.getReg r = s.getReg r :=
        fun r hr => (hkeep_loop r (by rcases hr with rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl <;> decide)).trans
          (hkeep_outer r (by rcases hr with rfl|rfl|rfl|rfl <;> simp))
      refine trace_weaken (ih (done + 1) (by omega) hpc13' hm13' hx5_13
        hx16_13 hx20_13 hx21_13 hx22_13
        ((hreg_keep .x23 (by simp)).trans hx23) ((hreg_keep .x29 (by simp)).trans hx29)
        ((hreg_keep .x15 (by simp)).trans hx15) ((hreg_keep .x24 (by simp)).trans hx24)
        (fun h => by
          have hd0 : done = 0 := by omega
          subst hd0
          rw [hkeep_loop .x19 (by decide) (by decide) (by decide), hkeep804 .x19 (by decide) (by decide),
            hk792 .x19 (by decide), hx19_789])
        (fun j hj1 hj2 => hidx j (by omega) hj2) (fun j hj1 hj2 => hval j (by omega) hj2)) ?_
      intro ex rs_tail cs_tail ⟨hex_tail, hcs_tail, hOp_tail, hLay_tail, hAll_tail⟩
      have incR : ∀ x ∈ rs_tail, x ∈ rQ :: rR :: rP :: (pref ++ rs_tail) := fun x hx =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))
      refine ⟨hex_tail, by omega, ?_, ?_, ?_⟩
      · intro hsucc j hj1 hj2
        by_cases hjdone : j = done
        · subst hjdone
          have incL : ∀ x ∈ [rQ, rR, rP], x ∈ rQ :: rR :: rP :: (pref ++ rs_tail) := by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> simp
          have incP : ∀ x ∈ pref, x ∈ rQ :: rR :: rP :: (pref ++ rs_tail) := fun x hx =>
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
          have hp17 : GradedParent.C2.T.Rows.Path (BinStep pref) (LENGTH + (idxAt j).val) 0 17 leafDig root := by
            simpa only [Nat.pow_zero, Nat.div_one] using hpath
          have hTF := hLay_tail hsucc (by omega)
          have hpl' : GradedParent.C2.T.Rows.Path (BinStep rs_tail) ((LENGTH + (idxAt j).val) / 2 ^ 17)
              (0 + 17) 7 root com := by
            by_cases hc1 : card = 1
            · subst hc1
              have hj0 : j = 0 := by omega
              subst hj0
              simp only [TailFacts, if_true] at hTF
              obtain ⟨hrow, hrowsT, hlvl⟩ := hTF
              let b := (idxAt 0).val / 2 ^ 18
              have hb : b < 64 := by
                show (idxAt 0).val / 2 ^ 18 < 64
                rw [show (2 : Nat) ^ 18 = 262144 by norm_num]; omega
              have hibb : ib = 2 * b + ib % 2 := by
                show (idxAt 0).val / 2 ^ 17 = 2 * ((idxAt 0).val / 2 ^ 18) + (idxAt 0).val / 2 ^ 17 % 2
                rw [show (2 : Nat) ^ 18 = 131072 * 2 by norm_num, ← Nat.div_div_eq_div_mul,
                  show (131072 : Nat) = 2 ^ 17 by norm_num]
                omega
              have hpl := layer_path (D := 6) (by norm_num) hrowsT 6 0 b (by norm_num) (by
                rw [show (2 : Nat) ^ (6 - 0) = 64 by norm_num]; exact hb)
              rw [hlvl] at hpl
              have hnode : (LENGTH + (idxAt 0).val) / 2 ^ 17 / 2 = 2 ^ (6 - 0) + b :=
                nodeHelp18 LENGTH _ rfl
              have hpar : (LENGTH + (idxAt 0).val) / 2 ^ 17 % 2 = ib % 2 :=
                nodeHelpPar LENGTH _ rfl
              have step : BinStep rs_tail ((LENGTH + (idxAt 0).val) / 2 ^ 17) 17 root (layer18Of init 1 b) := by
                unfold oneRow at hrow
                rw [hroot_eq]
                by_cases hev : ib % 2 = 0
                · refine ⟨layer17Of init 1 (2 * b + 1), ?_⟩
                  unfold pathPair
                  rw [if_pos (by rw [hpar]; exact hev), show ib = 2 * b by omega]
                  exact hrow
                · refine ⟨layer17Of init 1 (2 * b), ?_⟩
                  unfold pathPair
                  rw [if_neg (by rw [hpar]; exact hev), show ib = 2 * b + 1 by omega]
                  exact hrow
              rw [← hnode, show 24 - 6 + 0 = 17 + 1 by norm_num] at hpl
              exact GradedParent.C2.T.Rows.Path.next step hpl
            · simp only [TailFacts, hc1, if_false] at hTF
              obtain ⟨hrowsT, hlvl⟩ := hTF
              have hpl := layer_path (D := 7) (by norm_num) hrowsT 7 0 ib (by norm_num) (by
                rw [show (2 : Nat) ^ (7 - 0) = 128 by norm_num]; exact hib)
              rw [hlvl] at hpl
              have hnode : (LENGTH + (idxAt j).val) / 2 ^ 17 = 2 ^ (7 - 0) + ib :=
                nodeHelp17 LENGTH _ rfl (idxAt j).isLt
              rw [← hnode, show 24 - 7 + 0 = 0 + 17 by norm_num] at hpl
              rw [hroot_eq]; exact hpl
          have full := path_append (hp17.mono_step (step' := BinStep (rQ :: rR :: rP :: (pref ++ rs_tail)))
              (fun _ _ _ _ hs => binStep_mono incP hs))
            (hpl'.mono_step (step' := BinStep (rQ :: rR :: rP :: (pref ++ rs_tail)))
              (fun _ _ _ _ hs => binStep_mono incR hs))
          exact ⟨⟨salt, leafTr.mono incL, full⟩⟩
        · obtain ⟨op⟩ := hOp_tail hsucc j (by omega) hj2
          exact ⟨⟨op.salt, op.leaf.mono incR,
            op.path.mono_step (step' := BinStep (rQ :: rR :: rP :: (pref ++ rs_tail)))
              (fun _ _ _ _ hs => binStep_mono incR hs)⟩⟩
      · intro hsucc hcard
        exact tailFacts_mono incR (hLay_tail hsucc hcard)
      · intro hAll hth
        exact hAll_tail (fun j hj1 hj2 => hAll j (by omega) hj2) hth
/-! ### Top-level checker execution & four contract obligations -/

private theorem ofNat64_eq_iff (a b : Nat) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a % 2 ^ 64 = b % 2 ^ 64 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa only [BitVec.toNat_ofNat] using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa only [BitVec.toNat_ofNat] using h

private theorem check_spec (o : Oracle) (x : CheckInput)
    (hlen : x.proof.length ≤ Artifact.submission.sizes.proof) :
    let init := Artifact.submission.initialState .check x
    let obs := traceExec o checkImg 1099511627776 init
    let sortedPos := x.positions.sort (· ≤ ·)
    let sortedAtt := x.positions.attach.sort (fun i j => i.val ≤ j.val)
    let card := x.positions.card
    (obs.1.1.exit = .success ∨ obs.1.1.exit = .failure) ∧
    obs.2 ≤ 20 * card + tailCalls card ∧
    (obs.1.1.exit = .success → ∀ k (hk : k < card),
      Nonempty (Opening o (sortedPos[k]'(by simpa [sortedPos, Finset.length_sort] using hk))
        (x.values (sortedAtt[k]'(by simpa [sortedAtt, Finset.length_sort, Finset.card_attach] using hk))) x.commitment obs.1.2)) ∧
    ((x.proof.length = 560 * card + 4096 + (if card = 1 then 2048 else 0) ∧
      (∀ k (hk : k < card),
        checkRoot o (sortedPos[k]'(by simpa [sortedPos, Finset.length_sort] using hk))
          (x.values (sortedAtt[k]'(by simpa [sortedAtt, Finset.length_sort, Finset.card_attach] using hk)))
          (rd (view init) (34359738368 + 560 * k) 128)
          (fun l => rd (view init) (34359738368 + 560 * k + 16 + 32 * l) 256) =
          layer17Of init card ((sortedPos[k]'(by simpa [sortedPos, Finset.length_sort] using hk)).val / 2 ^ 17)) ∧
      (∀ i, i < 16777216 → TailHonest o init card i x.commitment)) →
      obs.1.1.exit = .success) := by
  intro init obs sortedPos sortedAtt card
  have hpc_le := positions_card_le x.positions
  have hsz : Artifact.submission.sizes.proof = 17179869184 := rfl
  have hltc : Artifact.submission.layout.commitment = 4294971392 := rfl
  have hlti : Artifact.submission.layout.indices = 17179869184 := rfl
  have hltv : Artifact.submission.layout.values = 17314086912 := rfl
  have hltp : Artifact.submission.layout.proof = 34359738368 := rfl
  have hpc0 : init.pc = BitVec.ofNat 64 (4096 + 4 * 0) := rfl
  have hx11 : init.getReg .x11 = BitVec.ofNat 64 4294971392 := rfl
  have hx13 : init.getReg .x13 = BitVec.ofNat 64 17179869184 := rfl
  have hx14 : init.getReg .x14 = BitVec.ofNat 64 17314086912 := rfl
  have hx15 : init.getReg .x15 = BitVec.ofNat 64 34359738368 := rfl
  have hx16 : init.getReg .x16 = BitVec.ofNat 64 card := rfl
  have hx17 : init.getReg .x17 = BitVec.ofNat 64 x.proof.length := rfl
  have hplen : x.proof.length ≤ 17179869184 := by rw [hsz] at hlen; exact hlen
  let idxAt : Nat → Index := fun k =>
    if hk : k < card then sortedPos[k]'(by simpa [sortedPos, card] using hk) else ⟨0, by decide⟩
  let valAt : Nat → Entry := fun k =>
    if hk : k < card then x.values (sortedAtt[k]'(by simpa [sortedAtt, card] using hk)) else 0
  have hmain : TraceProp o (426 + 489 * card) init (fun ex rs cs =>
      (ex = .success ∨ ex = .failure) ∧
      cs ≤ 20 * card + tailCalls card ∧
      (ex = .success → ∀ k (hk : k < card),
        Nonempty (Opening o (sortedPos[k]'(by simpa [sortedPos, Finset.length_sort] using hk))
          (x.values (sortedAtt[k]'(by simpa [sortedAtt, Finset.length_sort, Finset.card_attach] using hk))) x.commitment rs)) ∧
      ((x.proof.length = 560 * card + 4096 + (if card = 1 then 2048 else 0) ∧
        (∀ k (hk : k < card),
          checkRoot o (sortedPos[k]'(by simpa [sortedPos, Finset.length_sort] using hk))
            (x.values (sortedAtt[k]'(by simpa [sortedAtt, Finset.length_sort, Finset.card_attach] using hk)))
            (rd (view init) (34359738368 + 560 * k) 128)
            (fun l => rd (view init) (34359738368 + 560 * k + 16 + 32 * l) 256) =
            layer17Of init card ((sortedPos[k]'(by simpa [sortedPos, Finset.length_sort] using hk)).val / 2 ^ 17)) ∧
        (∀ i, i < 16777216 → TailHonest o init card i x.commitment)) →
        ex = .success)) := by
    -- the common continuation from pc 1393 (final length compare) onwards
    have rest : ∀ (s7 : MachineState) (D : Nat), s7.pc = BitVec.ofNat 64 (4096 + 4 * 1393) →
        s7.getReg .x2 = BitVec.ofNat 64 (x.proof.length + D) →
        s7.getReg .x1 = BitVec.ofNat 64 (560 * card) →
        (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → s7.getReg r = init.getReg r) →
        view s7 = view init →
        ((x.proof.length + D) % 2 ^ 64 = 560 * card ↔
          x.proof.length = 560 * card + 4096 + (if card = 1 then 2048 else 0)) →
        TraceProp o (415 + 489 * card) s7 (fun ex rs cs =>
          (ex = .success ∨ ex = .failure) ∧
          cs ≤ 20 * card + tailCalls card ∧
          (ex = .success → ∀ k (hk : k < card),
            Nonempty (Opening o (sortedPos[k]'(by simpa [sortedPos, Finset.length_sort] using hk))
              (x.values (sortedAtt[k]'(by simpa [sortedAtt, Finset.length_sort, Finset.card_attach] using hk))) x.commitment rs)) ∧
          ((x.proof.length = 560 * card + 4096 + (if card = 1 then 2048 else 0) ∧
            (∀ k (hk : k < card),
              checkRoot o (sortedPos[k]'(by simpa [sortedPos, Finset.length_sort] using hk))
                (x.values (sortedAtt[k]'(by simpa [sortedAtt, Finset.length_sort, Finset.card_attach] using hk)))
                (rd (view init) (34359738368 + 560 * k) 128)
                (fun l => rd (view init) (34359738368 + 560 * k + 16 + 32 * l) 256) =
                layer17Of init card ((sortedPos[k]'(by simpa [sortedPos, Finset.length_sort] using hk)).val / 2 ^ 17)) ∧
            (∀ i, i < 16777216 → TailHonest o init card i x.commitment)) →
            ex = .success)) := by
      intro u D hpcu hx2u hx1u hkeepu hvu hiff
      have h560 : 560 * card < 2 ^ 64 := by omega
      by_cases hlenEq : x.proof.length = 560 * card + 4096 + (if card = 1 then 2048 else 0)
      · have hbeq : u.getReg .x2 = u.getReg .x1 := by
          rw [hx2u, hx1u, ofNat64_eq_iff, Nat.mod_eq_of_lt h560]
          exact hiff.mpr hlenEq
        rw [show 415 + 489 * card = (407 + 489 * card + 6 + 1) + 1 by omega]
        refine trace_BNE_false hpcu (by omega) rfl hbeq ?_
        intro s6 hpc6 hreg6 hv6
        refine trace_JAL0 (pc := 1394) (target := 7) hpc6 (by omega) rfl (by decide) ?_
        intro s7 hpc7 hreg7' hv7
        have hreg7 : ∀ r, s7.getReg r = u.getReg r := fun r => (hreg7' r).trans (hreg6 r)
        have hkeep7 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → s7.getReg r = init.getReg r := fun r h1 h2 h3 =>
          (hreg7 r).trans (hkeepu r h1 h2 h3)
        have hv7' : view s7 = view init := by rw [hv7, hv6, hvu]
        have hx1_7 : s7.getReg .x1 = BitVec.ofNat 64 (560 * card) := (hreg7 .x1).trans hx1u
        -- 7..12: x20=x13, x21=x14, x22=x15, x23=x11, x29=16777216, x24=x15+x1
        refine trace_ADDI hpc7 (by omega) rfl (by decide) ?_
        intro s8 hpc8 hx20_8 hreg8 hv8
        refine trace_ADDI hpc8 (by omega) rfl (by decide) ?_
        intro s9 hpc9 hx21_9 hreg9 hv9
        refine trace_ADDI hpc9 (by omega) rfl (by decide) ?_
        intro s10 hpc10 hx22_10 hreg10 hv10
        refine trace_ADDI hpc10 (by omega) rfl (by decide) ?_
        intro s11 hpc11 hx23_11 hreg11 hv11
        refine trace_LUI (v := BitVec.ofNat 64 16777216) hpc11 (by omega) rfl (by decide) (by decide) ?_
        intro s12 hpc12 hx29_12 hreg12 hv12
        refine trace_ADD hpc12 (by omega) rfl (by decide) ?_
        intro s13 hpc13 hx24_13 hreg13 hv13
        have hv13' : view s13 = view init := by rw [hv13, hv12, hv11, hv10, hv9, hv8, hv7']
        have hm13 : InputsUntouched init s13 := fun k _ => by rw [hv13']
        have hk13 : ∀ r, r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → r ≠ .x29 → r ≠ .x24 →
            s13.getReg r = s7.getReg r := fun r h20 h21 h22 h23 h29 h24 =>
          (hreg13 r h24).trans ((hreg12 r h29).trans ((hreg11 r h23).trans ((hreg10 r h22).trans
            ((hreg9 r h21).trans (hreg8 r h20)))))
        have hx5_13' : s13.getReg .x5 = 0 := by
          rw [hk13 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hkeep7 .x5 (by decide) (by decide) (by decide)]; rfl
        have hx16_13 : s13.getReg .x16 = BitVec.ofNat 64 card := by
          rw [hk13 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hkeep7 .x16 (by decide) (by decide) (by decide), hx16]
        have hx15_7 : s7.getReg .x15 = BitVec.ofNat 64 34359738368 :=
          (hkeep7 .x15 (by decide) (by decide) (by decide)).trans hx15
        have hx15_13 : s13.getReg .x15 = BitVec.ofNat 64 34359738368 := by
          rw [hk13 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx15_7]
        have hx20_13 : s13.getReg .x20 = BitVec.ofNat 64 (17179869184 + 8 * 0) := by
          rw [(hreg13 .x20 (by decide)).trans ((hreg12 .x20 (by decide)).trans ((hreg11 .x20 (by decide)).trans
            ((hreg10 .x20 (by decide)).trans ((hreg9 .x20 (by decide)).trans hx20_8)))),
            hkeep7 .x13 (by decide) (by decide) (by decide), hx13, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
        have hx21_13 : s13.getReg .x21 = BitVec.ofNat 64 (17314086912 + 256 * 0) := by
          rw [(hreg13 .x21 (by decide)).trans ((hreg12 .x21 (by decide)).trans ((hreg11 .x21 (by decide)).trans
            ((hreg10 .x21 (by decide)).trans hx21_9))),
            hreg8 .x14 (by decide), hkeep7 .x14 (by decide) (by decide) (by decide), hx14,
            show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
        have hx22_13 : s13.getReg .x22 = BitVec.ofNat 64 (34359738368 + 560 * 0) := by
          rw [(hreg13 .x22 (by decide)).trans ((hreg12 .x22 (by decide)).trans ((hreg11 .x22 (by decide)).trans hx22_10)),
            hreg9 .x15 (by decide), hreg8 .x15 (by decide), hx15_7,
            show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
        have hx23_13 : s13.getReg .x23 = BitVec.ofNat 64 4294971392 := by
          rw [(hreg13 .x23 (by decide)).trans ((hreg12 .x23 (by decide)).trans hx23_11),
            hreg10 .x11 (by decide), hreg9 .x11 (by decide), hreg8 .x11 (by decide),
            hkeep7 .x11 (by decide) (by decide) (by decide), hx11, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
        have hx29_13 : s13.getReg .x29 = BitVec.ofNat 64 16777216 :=
          (hreg13 .x29 (by decide)).trans hx29_12
        have hx24_13' : s13.getReg .x24 = BitVec.ofNat 64 (34359738368 + 560 * card) := by
          rw [hx24_13, hreg12 .x15 (by decide), hreg12 .x1 (by decide),
            hreg11 .x15 (by decide), hreg10 .x15 (by decide), hreg9 .x15 (by decide),
            hreg8 .x15 (by decide), hx15_7, hreg11 .x1 (by decide), hreg10 .x1 (by decide),
            hreg9 .x1 (by decide), hreg8 .x1 (by decide), hx1_7, ← BitVec.ofNat_add]
        have hcom0 : rd (view init) 4294971392 256 = x.commitment := by
          simpa [hltc] using check_init_commitment x
        have hidx0 : ∀ j, 0 ≤ j → j < card →
            rd (view init) (17179869184 + 8 * j) 64 = BitVec.ofNat 64 (idxAt j).val := fun j _ hj => by
          have hi := check_init_index x j hj
          rw [hlti] at hi
          simpa [idxAt, hj, sortedPos, card] using hi
        have hval0 : ∀ j, 0 ≤ j → j < card →
            rd (view init) (17314086912 + 256 * j) 2048 = valAt j := fun j _ hj => by
          have hv := check_init_value x j hj
          rw [hltv] at hv
          simpa [valAt, hj, sortedAtt, card] using hv
        refine trace_weaken (check_loop_eval (o := o) card 0 card (init := init) (idxAt := idxAt) (valAt := valAt)
          (com := x.commitment) (Nat.zero_add card) hpc_le hpc13 hm13 hx5_13' hx16_13
          hx20_13 hx21_13 hx22_13 hx23_13 hx29_13 hx15_13 hx24_13' (fun h => absurd h (by omega))
          hcom0 hidx0 hval0) ?_
        intro ex rs cs ⟨hex, hcs, hOp, _, hAll⟩
        refine ⟨hex, by simpa using hcs, fun hsucc k hk => ?_, fun ⟨_, hAll', hTH⟩ =>
          hAll (fun j _ hj => ?_) (hTH _ (idxAt 0).isLt)⟩
        · simpa [idxAt, valAt, hk, sortedPos, sortedAtt, card] using hOp hsucc k (Nat.zero_le k) hk
        · simpa [idxAt, valAt, hj, sortedPos, sortedAtt, card] using hAll' j hj
      · have hne_beq : u.getReg .x2 ≠ u.getReg .x1 := by
          rw [hx2u, hx1u, Ne, ofNat64_eq_iff, Nat.mod_eq_of_lt h560]
          exact fun h => hlenEq (hiff.mp h)
        refine trace_mono (n1 := 4) (by omega) ?_
        rw [show (4 : Nat) = 3 + 1 by omega]
        refine trace_BNE_true (target := 1398) hpcu (by omega) rfl hne_beq (by decide) ?_
        intro s1398 hpc1398 _ _
        refine trace_weaken (check_fail_eval hpc1398) ?_
        rintro ex rs cs ⟨rfl, rfl, rfl⟩
        exact ⟨Or.inr rfl, Nat.zero_le _, fun h => absurd h (by decide), fun ⟨heq, _⟩ => absurd heq hlenEq⟩
    rw [show 426 + 489 * card = ((415 + 489 * card) + 1 + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    -- 0..4: x1 = 560 * card
    refine trace_SLLI hpc0 (by omega) rfl (by decide) ?_
    intro s1 hpc1 hx1_1 hreg1 hv1
    refine trace_SLLI hpc1 (by omega) rfl (by decide) ?_
    intro s2 hpc2 hx2_2 hreg2 hv2
    refine trace_ADD hpc2 (by omega) rfl (by decide) ?_
    intro s3 hpc3 hx1_3 hreg3 hv3
    refine trace_SLLI hpc3 (by omega) rfl (by decide) ?_
    intro s4 hpc4 hx2_4 hreg4 hv4
    refine trace_ADD hpc4 (by omega) rfl (by decide) ?_
    intro s5 hpc5 hx1_5 hreg5 hv5
    have hkeep5 : ∀ r, r ≠ .x1 → r ≠ .x2 → s5.getReg r = init.getReg r := fun r h1 h2 =>
      (hreg5 r h1).trans ((hreg4 r h2).trans ((hreg3 r h1).trans ((hreg2 r h2).trans (hreg1 r h1))))
    have hv5' : view s5 = view init := by rw [hv5, hv4, hv3, hv2, hv1]
    have hx1_len : s5.getReg .x1 = BitVec.ofNat 64 (560 * card) := by
      have hs1 : s1.getReg .x1 = BitVec.ofNat 64 (card * 512) := by
        rw [hx1_1, hx16, show BitVec.toNat (9 : BitVec 6) = 9 from rfl, word_slli_nat _ 9 (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs2 : s2.getReg .x2 = BitVec.ofNat 64 (card * 32) := by
        rw [hx2_2, hreg1 .x16 (by decide), hx16, show BitVec.toNat (5 : BitVec 6) = 5 from rfl, word_slli_nat _ 5 (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs3 : s3.getReg .x1 = BitVec.ofNat 64 (card * 544) := by
        rw [hx1_3, hreg2 .x1 (by decide), hs1, hs2, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs4 : s4.getReg .x2 = BitVec.ofNat 64 (card * 16) := by
        rw [hx2_4, hreg3 .x16 (by decide), hreg2 .x16 (by decide), hreg1 .x16 (by decide), hx16,
          show BitVec.toNat (4 : BitVec 6) = 4 from rfl, word_slli_nat _ 4 (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      rw [hx1_5, hreg4 .x1 (by decide), hs3, hs4, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hx17_5 : s5.getReg .x17 = BitVec.ofNat 64 x.proof.length :=
      (hkeep5 .x17 (by decide) (by decide)).trans hx17
    have hm2048 : signExtend12 (BitVec.ofNat 12 2048) = BitVec.ofNat 64 (2 ^ 64 - 2048) := by decide
    -- 5: ADDI x2, x17, -2048
    refine trace_ADDI hpc5 (by omega) rfl (by decide) ?_
    intro s6 hpc6 hx2_6 hreg6 hv6
    -- 6: JAL -> 1389
    refine trace_JAL0 (target := 1389) hpc6 (by omega) rfl (by decide) ?_
    intro s7 hpc7 hreg7 hv7
    -- 1389: ADDI x2, x2, -2048 ; 1390: ADDI x3, x0, 1
    refine trace_ADDI hpc7 (by omega) rfl (by decide) ?_
    intro s8 hpc8 hx2_8 hreg8 hv8
    refine trace_ADDI hpc8 (by omega) rfl (by decide) ?_
    intro s9 hpc9 hx3_9 hreg9 hv9
    have hkeep9 : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → s9.getReg r = init.getReg r := fun r h1 h2 h3 =>
      (hreg9 r h3).trans ((hreg8 r h2).trans ((hreg7 r).trans ((hreg6 r h2).trans (hkeep5 r h1 h2))))
    have hv9' : view s9 = view init := by rw [hv9, hv8, hv7, hv6, hv5']
    have hx1_9 : s9.getReg .x1 = BitVec.ofNat 64 (560 * card) := by
      rw [hreg9 .x1 (by decide), hreg8 .x1 (by decide), hreg7 .x1, hreg6 .x1 (by decide), hx1_len]
    have hx2_9 : s9.getReg .x2 = BitVec.ofNat 64 (x.proof.length + (2 ^ 64 - 2048) + (2 ^ 64 - 2048)) := by
      rw [hreg9 .x2 (by decide), hx2_8, hreg7 .x2, hx2_6, hx17_5, hm2048, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have hx3_9' : s9.getReg .x3 = BitVec.ofNat 64 1 := by rw [hx3_9, getReg_x0]; decide
    have hx16_9 : s9.getReg .x16 = BitVec.ofNat 64 card :=
      (hkeep9 .x16 (by decide) (by decide) (by decide)).trans hx16
    -- 1391: BNE x16, x3 -> 1393 unless card = 1
    by_cases hc1 : card = 1
    · have heq : s9.getReg .x16 = s9.getReg .x3 := by rw [hx16_9, hx3_9', hc1]
      refine trace_BNE_false hpc9 (by omega) rfl heq ?_
      intro s10 hpc10 hreg10 hv10
      refine trace_ADDI hpc10 (by omega) rfl (by decide) ?_
      intro s11 hpc11 hx2_11 hreg11 hv11
      refine rest s11 ((2 ^ 64 - 2048) + (2 ^ 64 - 2048) + (2 ^ 64 - 2048)) hpc11 ?_ ?_ ?_ ?_ ?_
      · rw [hx2_11, hreg10 .x2, hx2_9, hm2048, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      · rw [hreg11 .x1 (by decide), hreg10 .x1, hx1_9]
      · intro r h1 h2 h3; rw [hreg11 r h2, hreg10 r, hkeep9 r h1 h2 h3]
      · rw [hv11, hv10, hv9']
      · rw [hc1, if_pos rfl]; omega
    · have hne : s9.getReg .x16 ≠ s9.getReg .x3 := by
        rw [hx16_9, hx3_9', Ne, ofNat64_eq_iff]; omega
      refine trace_mono (n1 := (415 + 489 * card) + 1) (by omega) ?_
      refine trace_BNE_true (target := 1393) hpc9 (by omega) rfl hne (by decide) ?_
      intro s10 hpc10 hreg10 hv10
      refine rest s10 ((2 ^ 64 - 2048) + (2 ^ 64 - 2048)) hpc10 ?_ ?_ ?_ ?_ ?_
      · rw [hreg10 .x2, hx2_9]; exact congrArg (BitVec.ofNat 64) (by omega)
      · rw [hreg10 .x1, hx1_9]
      · intro r h1 h2 h3; rw [hreg10 r, hkeep9 r h1 h2 h3]
      · rw [hv10, hv9']
      · rw [if_neg hc1]; omega
  exact hmain 1099511627776 (by omega)

theorem check_terminates : CheckTerminates Artifact.submission := by
  intro o x
  by_cases hlen : x.proof.length ≤ Artifact.submission.sizes.proof
  · rw [checkObservation_eq_traceExec Artifact.submission o x hlen]
    change (traceExec o checkImg 1099511627776 (Artifact.submission.initialState .check x)).1.1.exit ≠ .unfinished
    rcases (check_spec o x hlen).1 with h | h <;> rw [h] <;> decide
  · rw [checkObservation_oversized Artifact.submission o x hlen]; decide

private theorem tailCalls_le (card : Nat) : 20 * card + tailCalls card ≤ 100 * card := by
  unfold tailCalls; split_ifs <;> omega

theorem check_calls (o : Oracle) (x : CheckInput) :
    (checkObservation Artifact.submission o x).2 ≤ 100 * x.positions.card := by
  by_cases hlen : x.proof.length ≤ Artifact.submission.sizes.proof
  · rw [checkObservation_eq_traceExec Artifact.submission o x hlen]
    change (traceExec o checkImg 1099511627776 (Artifact.submission.initialState .check x)).2 ≤ 100 * x.positions.card
    exact le_trans (check_spec o x hlen).2.1 (tailCalls_le _)
  · rw [checkObservation_oversized Artifact.submission o x hlen]; simp

theorem accepted_trace : AcceptedTrace Artifact.submission := by
  intro o x
  dsimp only
  intro hsucc
  by_cases hlen : x.proof.length ≤ Artifact.submission.sizes.proof
  · rw [checkObservation_eq_traceExec Artifact.submission o x hlen] at hsucc ⊢
    change (traceExec o checkImg 1099511627776 (Artifact.submission.initialState .check x)).1.1.exit = .success at hsucc
    have hsp := check_spec o x hlen
    have hpc_le := positions_card_le x.positions
    refine ⟨le_trans hsp.2.1 (by have := tailCalls_le x.positions.card; have := positions_card_le x.positions; omega), fun ⟨i, hi⟩ => ?_⟩
    let att : {a : Index // a ∈ x.positions} := ⟨i, hi⟩
    have hmem : att ∈ x.positions.attach.sort (fun a b => a.val ≤ b.val) :=
      (Finset.mem_sort (fun a b => a.val ≤ b.val)).mpr (Finset.mem_attach _ att)
    obtain ⟨k, hk_len, hk_eq⟩ := List.mem_iff_getElem.mp hmem
    have hk_card : k < x.positions.card := by simpa using hk_len
    have hval_eq : (x.positions.sort (· ≤ ·))[k]'(by simpa using hk_card) = i := by
      have hmap := congrArg (fun l => l[k]?) (attach_sort_map_val x.positions)
      rw [List.getElem?_map, List.getElem?_eq_getElem hk_len, List.getElem?_eq_getElem (by simpa using hk_card)] at hmap
      have := Option.some.inj hmap
      rw [← this, hk_eq]
    have hOp := hsp.2.2.1 hsucc k hk_card
    have him : Artifact.submission.image .check = checkImg := rfl
    have hst : Artifact.submission.steps .check = 1099511627776 := rfl
    rw [him, hst]
    simpa only [att, hval_eq, hk_eq] using hOp
  · rw [checkObservation_oversized Artifact.submission o x hlen] at hsucc
    cases hsucc

private theorem getElem?_flatMap_fixed {α β : Type} (L : List α) (f : α → List β) (W : Nat)
    (hlen : ∀ a, (f a).length = W) (k r : Nat) (hk : k < L.length) (hr : r < W) :
    (L.flatMap f)[k * W + r]? = some ((f (L[k]))[r]'(by rw [hlen]; exact hr)) := by
  induction L generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons a t ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [hlen]; exact hr), List.getElem?_eq_getElem (by rw [hlen]; exact hr)]
    | succ k' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by
        rw [hlen]
        exact le_trans (Nat.le_mul_of_pos_left W (Nat.succ_pos k')) (Nat.le_add_right _ r))]
      rw [hlen, show (k' + 1) * W + r - W = k' * W + r by rw [Nat.succ_mul]; omega]
      exact ih k' (by simpa using hk)

private theorem saltBytes_inj {a b : BitVec 128}
    (h : GradedTwoPermutation.Sampling.Wave1B.saltBytes a =
         GradedTwoPermutation.Sampling.Wave1B.saltBytes b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hb := congrArg (fun l => l[k / 8]?) h
  have hk8 : k / 8 < 16 := by omega
  simp only [GradedTwoPermutation.Sampling.Wave1B.saltBytes, List.getElem?_ofFn,
    hk8, ↓reduceDIte, Option.some.injEq] at hb
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (k % 8)) hb
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true (by omega : k % 8 < 8), Bool.true_and,
    show 8 * (k / 8) + k % 8 = k by omega] at hbit
  exact hbit

private theorem digestBytes_inj {a b : Digest} (h : digestBytes a = digestBytes b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hb := congrArg (fun l => l[k / 8]?) h
  have hk32 : k / 8 < 32 := by omega
  simp only [digestBytes, List.getElem?_ofFn, hk32, ↓reduceDIte, Option.some.injEq] at hb
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (k % 8)) hb
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true (by omega : k % 8 < 8), Bool.true_and,
    show 8 * (k / 8) + k % 8 = k by omega] at hbit
  exact hbit

private theorem checkFoldFrom_eq_binHeap (o : Oracle) (leaves : DigestTape) (idx : Index) :
    ∀ rem h, h + rem ≤ 24 →
      checkFoldFrom o idx (binHeap o.compression leaves ((LENGTH + idx.val) / 2 ^ h))
        (fun l => binHeap o.compression leaves (((LENGTH + idx.val) / 2 ^ l) ^^^ 1)) h rem =
      binHeap o.compression leaves ((LENGTH + idx.val) / 2 ^ (h + rem)) := by
  intro rem
  induction rem with
  | zero => intro h _; rfl
  | succ k ih =>
    intro h hsum
    dsimp only [checkFoldFrom]
    have hparent : (LENGTH + idx.val) / 2 ^ (h + 1) < LENGTH ∧ 0 < (LENGTH + idx.val) / 2 ^ (h + 1) := by
      have hi : idx.val < 2 ^ 24 := idx.isLt
      constructor
      · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        change 2 ^ 24 + idx.val < 2 ^ 24 * 2 ^ (h + 1)
        calc 2 ^ 24 + idx.val < 2 ^ 24 + 2 ^ 24 := by omega
          _ = 2 ^ 24 * 2 ^ 1 := by ring
          _ ≤ 2 ^ 24 * 2 ^ (h + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      · rw [Nat.lt_div_iff_mul_lt (Nat.two_pow_pos _)]
        have hp : 2 ^ (h + 1) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
        change 0 * 2 ^ (h + 1) < 2 ^ 24 + idx.val - (2 ^ (h + 1) - 1)
        omega
    have hdiv2 : ((LENGTH + idx.val) / 2 ^ h) / 2 = (LENGTH + idx.val) / 2 ^ (h + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have hstep : o.compression (pathPair ((LENGTH + idx.val) / 2 ^ h)
          (binHeap o.compression leaves ((LENGTH + idx.val) / 2 ^ h))
          (binHeap o.compression leaves (((LENGTH + idx.val) / 2 ^ h) ^^^ 1))) =
        binHeap o.compression leaves ((LENGTH + idx.val) / 2 ^ (h + 1)) := by
      rw [binHeap_branch o.compression leaves hparent.2 hparent.1]
      unfold combine pathPair
      generalize hcur : (LENGTH + idx.val) / 2 ^ h = n
      have hhalf : n / 2 = (LENGTH + idx.val) / 2 ^ (h + 1) := by rw [← hcur, hdiv2]
      rw [← hhalf]
      generalize hp : n / 2 = p
      by_cases hev : n % 2 = 0
      · have h0 : n = 2 * p := by omega
        have h1 : n ^^^ 1 = 2 * p + 1 := by rw [h0, Nat.xor_one_of_even (Nat.even_iff.mpr (by omega))]
        rw [ite_eq_left hev, h1, h0]
      · have h1 : n = 2 * p + 1 := by omega
        have h0 : n ^^^ 1 = 2 * p := by rw [h1]; exact Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))
        rw [ite_eq_right hev, h0, h1]
    rw [hstep, show h + (k + 1) = (h + 1) + k by omega]
    exact ih (h + 1) (by omega)

private theorem lvl_heap (o : Oracle) (leaves : DigestTape) (L : Nat → Digest) (D : Nat) (hD : D ≤ 7)
    (hL : ∀ j < 2 ^ D, L j = binHeap o.compression leaves (2 ^ D + j)) :
    ∀ t, t ≤ D → ∀ j, j < 2 ^ (D - t) → lvl o L t j = binHeap o.compression leaves (2 ^ (D - t) + j) := by
  intro t
  induction t with
  | zero =>
    intro _ j hj
    show L j = _
    rw [hL j (by simpa using hj)]
    norm_num
  | succ t ih =>
    intro ht j hj
    have hp : 2 ^ (D - t) = 2 * 2 ^ (D - (t + 1)) := by
      rw [show D - t = (D - (t + 1)) + 1 by omega, pow_succ]; ring
    have hle : 2 ^ (D - (t + 1)) ≤ 64 := by
      calc 2 ^ (D - (t + 1)) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 64 := by norm_num
    have hpos : 0 < 2 ^ (D - (t + 1)) := Nat.two_pow_pos _
    have hL24 : LENGTH = 16777216 := rfl
    show o.compression (lvl o L t (2 * j + 1) ++ lvl o L t (2 * j)) = _
    rw [ih (by omega) (2 * j + 1) (by rw [hp]; omega), ih (by omega) (2 * j) (by rw [hp]; omega),
      binHeap_branch o.compression leaves (node := 2 ^ (D - (t + 1)) + j) (by omega) (by omega)]
    unfold combine
    rw [show 2 ^ (D - t) + (2 * j + 1) = 2 * (2 ^ (D - (t + 1)) + j) + 1 by rw [hp]; ring,
      show 2 ^ (D - t) + 2 * j = 2 * (2 ^ (D - (t + 1)) + j) by rw [hp]; ring]

private theorem proof_digest_at (x : CheckInput) (hlen : x.proof.length ≤ Artifact.submission.sizes.proof)
    (off : Nat) (d : Digest) (hoff : off + 32 ≤ x.proof.length)
    (hb : ∀ b (hb : b < 32), x.proof[off + b]? = some ((digestBytes d)[b]'(by simp [digestBytes]; omega))) :
    rd (view (Artifact.submission.initialState .check x)) (34359738368 + off) 256 = d := by
  have hltp : Artifact.submission.layout.proof = 34359738368 := rfl
  have hsz : Artifact.submission.sizes.proof = 17179869184 := rfl
  have hl2 : x.proof.length ≤ 17179869184 := by rw [hsz] at hlen; exact hlen
  apply digestBytes_inj
  rw [← bytesSlice_32_eq_digestBytes _ (34359738368 + off) (by omega)]
  apply List.ext_getElem
  · simp [bytesSlice_length, digestBytes]
  · intro b hb1 hb2
    have hb32 : b < 32 := by simpa [bytesSlice_length] using hb1
    simp only [bytesSlice, List.getElem_map, List.getElem_range]
    rw [show 34359738368 + off + b = Artifact.submission.layout.proof + (off + b) by rw [hltp]; omega]
    rw [check_init_proof_byte x hlen (off + b) (by omega)]
    have hpb := hb b hb32
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hpb
    rw [hpb]

theorem honest_accepted : HonestAccepted Artifact.submission := by
  intro o m p s
  let x : Input Artifact.submission.sizes .check := honestCheckInput o m p s
  change (checkObservation Artifact.submission o x).1.1.exit = .success
  let perm := BiPermutation.equiv GradedTwoPermutation.Sampling.Block o.permutation
  let leaves : DigestTape := fun i => C18.digest o.compression o.permutation i (entryWords (m i)) (s i)
  let heap := binHeap o.compression leaves
  have hx_view : (C18.honestView binBuilder o.compression perm m p s) =
      (heap 1, binProof heap p (fun i => s i.val)) := by
    rw [C18.view_eq]; rfl
  have hcom : x.commitment = heap 1 := congrArg Prod.fst hx_view
  have hprf : x.proof = binProof heap p (fun i => s i.val) := congrArg Prod.snd hx_view
  have hprf_len : x.proof.length = 560 * p.card + 4096 + (if p.card = 1 then 2048 else 0) := by
    rw [hprf, binProof_length]; omega
  have hpc_le := positions_card_le p
  have hsz : Artifact.submission.sizes.proof = 17179869184 := rfl
  have hlen : x.proof.length ≤ Artifact.submission.sizes.proof := by
    rw [hprf_len, hsz]; split_ifs <;> omega
  rw [checkObservation_eq_traceExec Artifact.submission o x hlen]
  change (traceExec o checkImg 1099511627776 (Artifact.submission.initialState .check x)).1.1.exit = .success
  have hsp := check_spec o x hlen
  let sortedAtt := x.positions.attach.sort (fun a b => a.val ≤ b.val)
  let recs := sortedAtt.flatMap (fun a => binRecord heap a.val (s a.val))
  let tl : Proof := if p.card = 1 then layerBytes heap else []
  have hrecs_len : recs.length = 560 * p.card := by
    have h1 := binProof_length heap p (fun i => s i.val)
    unfold binProof at h1
    rw [List.length_append, List.length_append, layer17Bytes_length] at h1
    change recs.length + 4096 + tl.length = _ at h1
    have htl : tl.length = (if p.card = 1 then 2048 else 0) := by
      show (if p.card = 1 then layerBytes heap else []).length = _
      split_ifs <;> simp [layerBytes_length]
    omega
  have hprf_split : x.proof = recs ++ layer17Bytes heap ++ tl := hprf
  have hltp : Artifact.submission.layout.proof = 34359738368 := rfl
  let init := Artifact.submission.initialState .check x
  have hl17len : (recs ++ layer17Bytes heap).length = 560 * p.card + 4096 := by
    rw [List.length_append, hrecs_len, layer17Bytes_length]
  -- the shared height-17 layer bytes are heap nodes 128..255
  have hL17 : ∀ j < 128, layer17Of init p.card j = heap (128 + j) := by
    intro j hj
    show rd (view init) (34359738368 + 560 * p.card + 32 * j) 256 = _
    rw [show 34359738368 + 560 * p.card + 32 * j = 34359738368 + (560 * p.card + 32 * j) by omega]
    refine proof_digest_at x hlen _ _ (by rw [hprf_len]; omega) (fun b hb => ?_)
    rw [hprf_split, List.getElem?_append_left (by rw [hl17len]; omega),
      List.getElem?_append_right (by rw [hrecs_len]; omega), hrecs_len,
      show 560 * p.card + 32 * j + b - 560 * p.card = j * 32 + b by omega]
    unfold layer17Bytes
    rw [getElem?_flatMap_fixed (List.range 128) (fun j => digestBytes (heap (128 + j))) 32
      (fun _ => by simp [digestBytes]) j b (by simp [hj]) hb]
    simp
  have hL18 : p.card = 1 → ∀ j < 64, layer18Of init p.card j = heap (64 + j) := by
    intro hc1 j hj
    show rd (view init) (34359738368 + 560 * p.card + 4096 + 32 * j) 256 = _
    rw [show 34359738368 + 560 * p.card + 4096 + 32 * j = 34359738368 + (560 * p.card + 4096 + 32 * j) by omega]
    refine proof_digest_at x hlen _ _ (by rw [hprf_len, if_pos hc1]; omega) (fun b hb => ?_)
    rw [hprf_split, List.getElem?_append_right (by rw [hl17len]; omega), hl17len,
      show 560 * p.card + 4096 + 32 * j + b - (560 * p.card + 4096) = j * 32 + b by omega]
    show (if p.card = 1 then layerBytes heap else [])[j * 32 + b]? = _
    rw [if_pos hc1]
    unfold layerBytes
    rw [getElem?_flatMap_fixed (List.range 64) (fun j => digestBytes (heap (64 + j))) 32
      (fun _ => by simp [digestBytes]) j b (by simp [hj]) hb]
    simp
  have hTH : ∀ i, i < 16777216 → TailHonest o init p.card i x.commitment := by
    intro i hi
    unfold TailHonest
    by_cases hc1 : p.card = 1
    · rw [if_pos hc1]
      have hb : i / 2 ^ 18 < 64 := by rw [show (2 : Nat) ^ 18 = 262144 by norm_num]; omega
      have h17 : ∀ j < 128, layer17Of init 1 j = heap (128 + j) := fun j hj => by
        rw [← hc1]; exact hL17 j hj
      have h18 : ∀ j < 64, layer18Of init 1 j = heap (64 + j) := fun j hj => by
        rw [← hc1]; exact hL18 hc1 j hj
      refine ⟨?_, ?_⟩
      · rw [h17 _ (by omega), h17 _ (by omega), h18 _ hb]
        have hbr := binHeap_branch o.compression leaves (node := 64 + i / 2 ^ 18) (by omega)
          (by have hL24 : LENGTH = 16777216 := rfl; omega)
        dsimp only [heap]
        rw [hbr]
        unfold combine
        rw [show 128 + (2 * (i / 2 ^ 18) + 1) = 2 * (64 + i / 2 ^ 18) + 1 by omega,
          show 128 + 2 * (i / 2 ^ 18) = 2 * (64 + i / 2 ^ 18) by omega]
      · rw [lvl_heap o leaves (layer18Of init 1) 6 (by norm_num)
          (fun j hj => by rw [h18 j (by simpa using hj)]; rfl) 6 (le_refl 6) 0 (by norm_num), hcom]
        rfl
    · rw [if_neg hc1]
      rw [lvl_heap o leaves (layer17Of init p.card) 7 (by norm_num)
        (fun j hj => by rw [hL17 j (by simpa using hj)]; rfl) 7 (le_refl 7) 0 (by norm_num), hcom]
      rfl
  refine hsp.2.2.2 ⟨hprf_len, fun k hk => ?_, hTH⟩
  let sortedPos := x.positions.sort (· ≤ ·)
  let iAtt := sortedAtt[k]'(by simpa [sortedAtt] using hk)
  let iPos := sortedPos[k]'(by simpa [sortedPos] using hk)
  have hi_eq : iPos = iAtt.val := by
    have hmap := congrArg (fun l => l[k]?) (attach_sort_map_val x.positions)
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa [sortedAtt] using hk),
      List.getElem?_eq_getElem (by simpa [sortedPos] using hk)] at hmap
    exact (Option.some.inj hmap).symm
  have hval_eq : x.values iAtt = m iAtt.val := by
    change m.restrict p iAtt = m iAtt.val
    rfl
  have hrec_byte : ∀ r (hr : r < 560),
      x.proof[560 * k + r]? = some ((binRecord heap iAtt.val (s iAtt.val))[r]'(by rw [binRecord_length]; exact hr)) := by
    intro r hr
    have hk_p : k < p.card := hk
    rw [hprf_split, List.getElem?_append_left (by rw [hl17len]; nlinarith),
      List.getElem?_append_left (by rw [hrecs_len]; nlinarith), show 560 * k + r = k * 560 + r by omega]
    exact getElem?_flatMap_fixed sortedAtt (fun a => binRecord heap a.val (s a.val)) 560
      (fun a => binRecord_length heap a.val (s a.val)) k r (by simpa [sortedAtt] using hk) hr
  have hsalt_eq : rd (view init) (34359738368 + 560 * k) 128 = s iAtt.val := by
    have hk_p : k < p.card := hk
    apply saltBytes_inj
    rw [← bytesSlice_16_eq_saltBytes init (34359738368 + 560 * k) (by omega)]
    apply List.ext_getElem
    · simp [bytesSlice_length, saltBytes_length]
    · intro j hj1 hj2
      have hj16 : j < 16 := by simpa [bytesSlice_length] using hj1
      simp only [bytesSlice, List.getElem_map, List.getElem_range]
      rw [show 34359738368 + 560 * k + j = Artifact.submission.layout.proof + (560 * k + j) by rw [hltp]; omega]
      rw [check_init_proof_byte x hlen (560 * k + j) (by rw [hprf_len]; omega)]
      have hrb := hrec_byte j (by omega)
      rw [List.getElem?_eq_getElem (by rw [hprf_len]; omega), Option.some.injEq] at hrb
      rw [hrb]
      simp only [binRecord]
      rw [List.getElem_append_left (by rw [saltBytes_length]; exact hj16)]
  have hsib_eq : ∀ l, l < 17 →
      rd (view init) (34359738368 + 560 * k + 16 + 32 * l) 256 =
        heap (((LENGTH + iPos.val) / 2 ^ l) ^^^ 1) := fun l hl => by
    have hk_p : k < p.card := hk
    apply digestBytes_inj
    rw [← bytesSlice_32_eq_digestBytes init (34359738368 + 560 * k + 16 + 32 * l) (by omega)]
    apply List.ext_getElem
    · simp [bytesSlice_length, digestBytes]
    · intro j hj1 hj2
      have hj32 : j < 32 := by simpa [bytesSlice_length] using hj1
      simp only [bytesSlice, List.getElem_map, List.getElem_range]
      rw [show 34359738368 + 560 * k + 16 + 32 * l + j =
          Artifact.submission.layout.proof + (560 * k + (16 + (l * 32 + j))) by rw [hltp]; omega]
      rw [check_init_proof_byte x hlen (560 * k + (16 + (l * 32 + j))) (by rw [hprf_len]; omega)]
      have hrb := hrec_byte (16 + (l * 32 + j)) (by omega)
      rw [List.getElem?_eq_getElem (by rw [hprf_len]; omega), Option.some.injEq] at hrb
      rw [hrb]
      simp only [binRecord]
      rw [List.getElem_append_right (by rw [saltBytes_length]; omega)]
      have hsub : 16 + (l * 32 + j) - (Wave1B.saltBytes (s iAtt.val)).length = l * 32 + j := by
        rw [saltBytes_length]; omega
      simp only [hsub]
      have hfm := getElem?_flatMap_fixed (List.range 17)
        (fun h => digestBytes (heap (((LENGTH + iAtt.val) / 2 ^ h) ^^^ 1))) 32
        (fun h => by simp [digestBytes]) l j (by simp [hl]) hj32
      have hopt : (digestBytes (heap (((LENGTH + iAtt.val.val) / 2 ^ l) ^^^ 1)))[j]? =
          (digestBytes (heap (((LENGTH + iPos.val) / 2 ^ l) ^^^ 1)))[j]? :=
        congrArg (fun (n : Nat) => (digestBytes (heap (((LENGTH + n) / 2 ^ l) ^^^ 1)))[j]?)
          (congrArg Fin.val hi_eq.symm)
      have hlenAtt : (digestBytes (heap (((LENGTH + iAtt.val.val) / 2 ^ l) ^^^ 1))).length = 32 := by
        simp [digestBytes]
      have hfm2 : some ((List.flatMap (fun h => digestBytes (heap (((LENGTH + iAtt.val) / 2 ^ h) ^^^ 1)))
          (List.range 17))[l * 32 + j]'(by
            have hlen18 : ((List.range 17).flatMap fun h => digestBytes (heap (((LENGTH + iAtt.val) / 2 ^ h) ^^^ 1))).length = 544 := by
              simp [List.length_flatMap, digestBytes]
            omega)) =
          some ((digestBytes (heap (((LENGTH + iPos.val) / 2 ^ l) ^^^ 1)))[j]'hj2) := by
        rw [← List.getElem?_eq_getElem, hfm, List.getElem_range]
        rw [← List.getElem?_eq_getElem (by omega), hopt, List.getElem?_eq_getElem hj2]
      exact Option.some.inj hfm2
  have hcongr : checkFoldFrom o iPos (C18.digest o.compression o.permutation iPos (entryWords (m iPos)) (s iAtt.val))
        (fun l => rd (view init) (34359738368 + 560 * k + 16 + 32 * l) 256) 0 17 =
      checkFoldFrom o iPos (heap ((LENGTH + iPos.val) / 2 ^ 0))
        (fun l => heap (((LENGTH + iPos.val) / 2 ^ l) ^^^ 1)) 0 17 := by
    have gen : ∀ rem h (hh : h + rem = 17) (d : Digest),
        checkFoldFrom o iPos d
          (fun l => rd (view init) (34359738368 + 560 * k + 16 + 32 * l) 256) h rem =
        checkFoldFrom o iPos d (fun l => heap (((LENGTH + iPos.val) / 2 ^ l) ^^^ 1)) h rem := by
      intro rem
      induction rem with
      | zero => intro h _ d; rfl
      | succ rem' ih =>
        intro h hh d
        dsimp only [checkFoldFrom]
        rw [hsib_eq h (by omega)]
        exact ih (h + 1) (by omega) _
    rw [gen 17 0 rfl, Nat.pow_zero, Nat.div_one]
    dsimp only [heap]
    rw [binHeap_leaf, hi_eq]
  have hidxLt : iPos.val < 16777216 := iPos.isLt
  dsimp only [checkRoot]
  change checkFoldFrom o iPos (C18.digest o.compression o.permutation iPos (entryWords (x.values iAtt))
      (rd (view init) (34359738368 + 560 * k) 128))
      (fun l => rd (view init) (34359738368 + 560 * k + 16 + 32 * l) 256) 0 17 =
    layer17Of init p.card (iPos.val / 2 ^ 17)
  have hib : iPos.val / 2 ^ 17 < 128 := by
    rw [show (2 : Nat) ^ 17 = 131072 by norm_num]; omega
  rw [hval_eq, ← hi_eq, hsalt_eq, hcongr, checkFoldFrom_eq_binHeap o leaves iPos 17 0 (by omega), Nat.zero_add,
    hL17 _ hib, nodeHelp17 LENGTH _ rfl iPos.isLt, show (2 : Nat) ^ (7 - 0) = 128 by norm_num]

end Wave1B
