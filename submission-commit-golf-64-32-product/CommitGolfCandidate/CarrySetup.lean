import CommitGolfCandidate.F64BPostSetup

namespace CommitGolfCandidate.F64.Carry
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open BPostorder (postSetupOps PostInv groupRep)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
set_option pp.maxSteps 200
attribute [local irreducible] execute

structure Cached (s : MachineState) : Prop where
  x19 : s.getReg .x19 = 2440
  x23 : s.getReg .x23 = s.getReg .x20 + 2728
  x28 : s.getReg .x28 = 12800
  x24 : s.getReg .x24 = 3640
  x25 : s.getReg .x25 = 4440
  x26 : s.getReg .x26 = 5240
  x1 : s.getReg .x1 = 5640
  x2 : s.getReg .x2 = 6840
  x3 : s.getReg .x3 = 7640
  x4 : s.getReg .x4 = 8440
  x14 : s.getReg .x14 = 8840
  x15 : s.getReg .x15 = 10040

def Ready (m : Nat) (s : MachineState) : Prop :=
  if m=0 then s.getReg .x19=0 else Cached s

def cost (m : Nat) : Nat := if m=0 then 28 else 4

theorem after_latch (m : Nat) (u t : MachineState) (last : PostInv u m 128)
    (cursor : u.getReg .x20=wordAddress (D0 (4*(m+1))-25))
    (unchanged : ∀ r : Reg, r≠.x10 → t.getReg r=u.getReg r) : Cached t := by
  have ptr : t.getReg .x23=t.getReg .x20+2728 := by
    rw [unchanged .x23 (by decide),unchanged .x20 (by decide),last.x23,cursor]
    unfold wordAddress D0 replyW groupRep tdBase replyOffset
    rw [show (2728:Word)=W 2728 by rfl,←BitVec.ofNat_add]
    exact congrArg W (by omega)
  exact ⟨(unchanged _ (by decide)).trans last.x19,ptr,
    (unchanged _ (by decide)).trans last.x28,(unchanged _ (by decide)).trans last.x24,
    (unchanged _ (by decide)).trans last.x25,(unchanged _ (by decide)).trans last.x26,
    (unchanged _ (by decide)).trans last.x1,(unchanged _ (by decide)).trans last.x2,
    (unchanged _ (by decide)).trans last.x3,(unchanged _ (by decide)).trans last.x4,
    (unchanged _ (by decide)).trans last.x14,(unchanged _ (by decide)).trans last.x15⟩

theorem preserved (m : Nat) (s t : MachineState) (ready : Ready m s)
    (keep : ∀ r : Reg, r ≠ .x5 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x18 →
      t.getReg r=s.getReg r) : Ready m t := by
  unfold Ready at *
  split at ready
  · rw [ite_eq_left (by assumption),keep .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact ready
  · rw [ite_eq_right (by assumption)]
    constructor <;> rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · exact ready.x19
    · rw [keep .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact ready.x23
    all_goals first | exact ready.x28 | exact ready.x24 | exact ready.x25 | exact ready.x26 |
      exact ready.x1 | exact ready.x2 | exact ready.x3 | exact ready.x4 | exact ready.x14 | exact ready.x15

def shortInit : List Instr :=
  [.LUI .x28 3,.ADDI .x28 .x28 512,.LUI .x23 1,.ADDI .x23 .x23 2728,
   .ADDI .x19 .x23 3808,.ADD .x23 .x20 .x23]
def longInit : List Instr :=
  [.LUI .x28 3,.ADDI .x28 .x28 512,.LUI .x23 1,.ADDI .x23 .x23 2728,
   .ADD .x23 .x20 .x23,.LUI .x19 1,.ADDI .x19 .x19 2440]
def offsets : List Instr :=
  [.LUI .x24 1,.ADDI .x24 .x24 3640,.LUI .x25 1,.ADDI .x25 .x25 344,
   .LUI .x26 1,.ADDI .x26 .x26 1144,.LUI .x1 1,.ADDI .x1 .x1 1544,
   .LUI .x2 2,.ADDI .x2 .x2 2744,.LUI .x3 2,.ADDI .x3 .x3 3544,
   .LUI .x4 2,.ADDI .x4 .x4 248,.LUI .x14 2,.ADDI .x14 .x14 648,
   .LUI .x15 2,.ADDI .x15 .x15 1848]
def cold : List Instr := shortInit ++ offsets
def restore : List Instr := [.ADDI .x20 .x12 0,.ADDI .x11 .x0 64,.ADDI .x13 .x0 0]
def ops : List Instr := .BNE .x19 .x0 100 :: (cold ++ restore)

private theorem ext_state (a b : MachineState) (r : a.regs=b.regs) (p : a.pc=b.pc)
    (m : a.mem=b.mem) (c : a.code=b.code) (d : a.committed=b.committed)
    (v : a.publicValues=b.publicValues) (i : a.privateInput=b.privateInput)
    (t : a.inputBufBase=b.inputBufBase) : a=b := by
  cases a; cases b; simp_all

private theorem short_eq (s : MachineState) (pc : s.pc=cpc 116796) :
    Entry.runOpsC (s.setPC (cpc 116797)) shortInit = Entry.runOpsC s longInit := by
  simp only [Entry.runOpsC,shortInit,longInit,List.foldl,execInstrBr,MachineState.getReg_setPC,
    TwoPermutationPrototype.Opening.getReg_setReg,reduceCtorEq,false_and,ne_eq,
    not_false_eq_true,ite_true,ite_false,and_self]
  simp only [MachineState.setReg,MachineState.setPC,pc]
  congr 1
  funext r
  cases r <;> simp only [reduceCtorEq,beq_iff_eq,ite_true,ite_false]
  decide +kernel

theorem cold_state (s : MachineState) (pc : s.pc=cpc 116796) :
    Entry.runOpsC (s.setPC (cpc 116797)) cold = Entry.runOpsC s (longInit ++ offsets) := by
  rw [cold,Entry.run_ops_c_append,Entry.run_ops_c_append,short_eq s pc]

theorem warm_state (s : MachineState) (pc : s.pc=cpc 116796) (h : Cached s) :
    s.setPC (cpc 116821) = Entry.runOpsC s (longInit ++ offsets) := by
  rw [show longInit ++ offsets = [ .LUI .x28 3,.ADDI .x28 .x28 512,.LUI .x23 1,.ADDI .x23 .x23 2728,
    .ADD .x23 .x20 .x23,.LUI .x19 1,.ADDI .x19 .x19 2440,
    .LUI .x24 1,.ADDI .x24 .x24 3640,.LUI .x25 1,.ADDI .x25 .x25 344,
    .LUI .x26 1,.ADDI .x26 .x26 1144,.LUI .x1 1,.ADDI .x1 .x1 1544,
    .LUI .x2 2,.ADDI .x2 .x2 2744,.LUI .x3 2,.ADDI .x3 .x3 3544,
    .LUI .x4 2,.ADDI .x4 .x4 248,.LUI .x14 2,.ADDI .x14 .x14 648,
    .LUI .x15 2,.ADDI .x15 .x15 1848] from rfl]
  refine ext_state _ _ ?_ ?_ rfl rfl rfl rfl rfl rfl
  · funext r
    cases r
    case x1 => exact h.x1
    case x2 => exact h.x2.trans (by change (6840:Word)=8192+signExtend12 2744; decide +kernel)
    case x3 => exact h.x3.trans (by change (7640:Word)=8192+signExtend12 3544; decide +kernel)
    case x4 => exact h.x4
    case x14 => exact h.x14
    case x15 => exact h.x15
    case x19 => exact h.x19.trans (by change (2440:Word)=4096+signExtend12 2440; decide +kernel)
    case x23 =>
      refine h.x23.trans ?_
      change s.getReg .x20 + 2728 = s.getReg .x20 + (4096 + signExtend12 2728)
      exact congrArg (s.getReg .x20 + ·) (show (2728:Word)=4096+signExtend12 2728 by decide +kernel)
    case x24 => exact h.x24.trans (by change (3640:Word)=4096+signExtend12 3640; decide +kernel)
    case x25 => exact h.x25
    case x26 => exact h.x26
    case x28 => exact h.x28
    all_goals rfl
  · change cpc 116821=s.pc+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4
    rw [pc]; rfl

def Listed (im : Image) : Prop :=
  ∀ j : Fin 28, ∀ t : MachineState, t.pc=cpc (116796+j.val) →
    fetch im t=some (.base (ops[j.val]?.getD .EBREAK))

theorem setup (o : Oracle) (im : Image) (listed : Listed im) (m : Nat)
    (s : MachineState) (pc : s.pc=cpc 116796) (ready : Ready m s) :
    DetRun o im s (cost m) (Entry.runOpsC s postSetupOps) (cost m) 0 := by
  let t:=Entry.runOpsC s (longInit ++ offsets)
  have tp : t.pc=cpc 116821 := by
    change s.pc+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4+4=cpc 116821
    rw [pc]; rfl
  have final : DetRun o im t 3 (Entry.runOpsC s postSetupOps) 3 0 := by
    have same : Entry.runOpsC s postSetupOps=Entry.runOpsC t restore := by
      exact Entry.run_ops_c_append s (longInit ++ offsets) restore
    rw [same]
    apply DetRun.ofSegment o
    intro fuel
    apply Entry.alu_run_c im t 116821 restore fuel tp
    · intro j hj u hu
      change j<3 at hj
      have h := listed ⟨25+j,by omega⟩ u (by change u.pc=cpc (116796+(25+j)); rw [hu]; congr 1; omega)
      interval_cases j <;> exact h
    · intro j hj u; change j+1<3 at hj; have lim : j<2 := by omega
      interval_cases j <;> rfl
    · intro j hj u; change j<3 at hj; interval_cases j <;> rfl
    · intro j hj; change j<3 at hj; interval_cases j <;> rfl
  have branch : fetch im s=some (.base (.BNE .x19 .x0 100)) := listed ⟨0,by decide⟩ s pc
  unfold Ready at ready
  unfold cost
  by_cases first : m=0
  · rw [ite_eq_left first] at ready ⊢
    let b:=s.setPC (cpc 116797)
    have step : ordinaryStep s (.base (.BNE .x19 .x0 100))=some b := by
      have z : s.getReg .x0=0 := rfl
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,z,ready,b,pc]; rfl
    have jump : DetRun o im s 1 b 1 0 := DetRun.step1 branch step rfl
    have init : DetRun o im b 24 t 24 0 := by
      rw [show t=_ from (cold_state s pc).symm]
      apply DetRun.ofSegment o
      intro fuel
      apply Entry.alu_run_c im b 116797 cold fuel rfl
      · intro j hj u hu
        change j<24 at hj
        have h:=listed ⟨1+j,by omega⟩ u (by change u.pc=cpc (116796+(1+j)); rw [hu]; congr 1; omega)
        interval_cases j <;> exact h
      · intro j hj u; change j+1<24 at hj; have lim : j<23 := by omega
        interval_cases j <;> rfl
      · intro j hj u; change j<24 at hj; interval_cases j <;> rfl
      · intro j hj; change j<24 at hj; interval_cases j <;> rfl
    exact (jump.trans init).trans final
  · rw [ite_eq_right first] at ready ⊢
    have step : ordinaryStep s (.base (.BNE .x19 .x0 100))=some t := by
      have z : s.getReg .x0=0 := rfl
      rw [show t=_ from (warm_state s pc ready).symm]
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,z,ready.x19,pc]; rfl
    have jump : DetRun o im s 1 t 1 0 := DetRun.step1 branch step rfl
    exact jump.trans final

end CommitGolfCandidate.F64.Carry
