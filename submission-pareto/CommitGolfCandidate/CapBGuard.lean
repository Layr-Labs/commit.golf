import CommitGolfCandidate.CapBFlow
namespace CommitGolfCandidate.CapB
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.GroupedOpening (openingImage)
set_option maxRecDepth 30000
set_option maxHeartbeats 1100000

/-! One-byte search, opener side (Opus): the length guard at words 12320..12328, reached from the cap stage's return
`jal` at 6671. It computes `a1 = s5 - s4`, drops the final proof byte exactly when the copy destination `x14` is 0
(k % 4 = 0) and the length is 72,160, and HALTs with `a0 = 0`. -/

theorem word12320 : (openingImage.code[12320]?).bind decodeInstruction=some (.base (.SUB .x11 .x21 .x20)) := rfl
theorem word12321 : (openingImage.code[12321]?).bind decodeInstruction=some (.base (.BNE .x14 .x0 20)) := rfl
theorem word12322 : (openingImage.code[12322]?).bind decodeInstruction=some (.base (.LUI .x7 18)) := rfl
theorem word12323 : (openingImage.code[12323]?).bind decodeInstruction=some (.base (.ADDI .x7 .x7 2528)) := rfl
theorem word12324 : (openingImage.code[12324]?).bind decodeInstruction=some (.base (.BNE .x11 .x7 8)) := rfl
theorem word12325 : (openingImage.code[12325]?).bind decodeInstruction=some (.base (.ADDI .x11 .x11 4095)) := rfl
theorem word12326 : (openingImage.code[12326]?).bind decodeInstruction=some (.base (.JAL .x0 0x4f0)) := rfl

theorem leaf12320 (s : MachineState) (here : s.pc=pc 12320) :
    ∃ t,Run openingImage s t 1 1 ∧ t.pc=(pc 12321) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x11=r then ((s.getReg .x21)-(s.getReg .x20)) else s.getReg r) := by
  apply assignNav s 12320 (.SUB .x11 .x21 .x20) .x11 (((s.getReg .x21)-(s.getReg .x20))) here (by decide) word12320 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem leaf12321 (s : MachineState) (here : s.pc=pc 12321) :
    ∃ t,Run openingImage s t 1 1 ∧ t.pc=(if (s.getReg .x14) != 0#64 then pc 12326 else pc 12322) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply branchNav s 12321 12326 (.BNE .x14 .x0 20) ((s.getReg .x14) != 0#64) here (by decide) word12321 rfl rfl
  have yes : s.pc+signExtend13 20=pc 12326 := (congrArg (fun a : Word=>a+signExtend13 20) here).trans (by decide +kernel)
  have no : s.pc+4=pc 12322 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 12321)
  simp only [execInstrBr,yes,no ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem leaf12322 (s : MachineState) (here : s.pc=pc 12322) :
    ∃ t,Run openingImage s t 1 1 ∧ t.pc=(pc 12323) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x7=r then 73728#64 else s.getReg r) := by
  apply assignNav s 12322 (.LUI .x7 18) .x7 (73728#64) here (by decide) word12322 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem leaf12323 (s : MachineState) (here : s.pc=pc 12323) :
    ∃ t,Run openingImage s t 1 1 ∧ t.pc=(pc 12324) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x7=r then ((s.getReg .x7)+(signExtend12 2528)) else s.getReg r) := by
  apply assignNav s 12323 (.ADDI .x7 .x7 2528) .x7 (((s.getReg .x7)+(signExtend12 2528))) here (by decide) word12323 rfl rfl _ (by decide)
  simp only [execInstrBr] <;> rfl

theorem leaf12324 (s : MachineState) (here : s.pc=pc 12324) :
    ∃ t,Run openingImage s t 1 1 ∧ t.pc=(if (s.getReg .x11) != (s.getReg .x7) then pc 12326 else pc 12325) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply branchNav s 12324 12326 (.BNE .x11 .x7 8) ((s.getReg .x11) != (s.getReg .x7)) here (by decide) word12324 rfl rfl
  have yes : s.pc+signExtend13 8=pc 12326 := (congrArg (fun a : Word=>a+signExtend13 8) here).trans (by decide +kernel)
  have no : s.pc+4=pc 12325 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 12324)
  simp only [execInstrBr,yes,no ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem leaf12325 (s : MachineState) (here : s.pc=pc 12325) :
    ∃ t,Run openingImage s t 1 1 ∧ t.pc=(pc 12326) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x11=r then ((s.getReg .x11)+(signExtend12 4095)) else s.getReg r) := by
  apply assignNav s 12325 (.ADDI .x11 .x11 4095) .x11 (((s.getReg .x11)+(signExtend12 4095))) here (by decide) word12325 rfl rfl _ (by decide)
  simp only [execInstrBr] <;> rfl

theorem leaf12326 (s : MachineState) (here : s.pc=pc 12326) :
    ∃ t,Run openingImage s t 1 1 ∧ t.pc=(pc 12642) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply jumpNav s 12326 (.JAL .x0 0x4f0) (pc 12642) here (by decide) word12326 rfl rfl
  have eq : s.pc+signExtend21 0x4f0=pc 12642 := (congrArg (fun v : Word=>v+signExtend21 0x4f0) here).trans (by decide +kernel)
  change s.setPC _=s.setPC _;rw [eq]

/-- Whether the guard drops the final byte. -/
def dropsByte (s : MachineState) : Prop :=
  s.getReg .x14=0#64 ∧ (s.getReg .x21)-(s.getReg .x20)=72160#64

instance (s : MachineState) : Decidable (dropsByte s) := by unfold dropsByte; infer_instance

/-- Cycles of the guard up to its jump to the postpass: 7 with the drop, 6 aligned without it, 3 unaligned. -/
def guardCost (s : MachineState) : Nat :=
  if s.getReg .x14 ≠ 0#64 then 3 else if dropsByte s then 7 else 6

theorem guard_cost_le (s : MachineState) : guardCost s ≤ 7 := by
  unfold guardCost; split_ifs <;> omega

private theorem sign2528 : signExtend12 2528=(18446744073709550048#64 : Word) := by decide
private theorem sign4095 : signExtend12 4095=(18446744073709551615#64 : Word) := by decide
private theorem const72160 : (73728#64 : Word)+18446744073709550048#64=72160#64 := by decide
private theorem minus_one (x : Word) : x+18446744073709551615#64=x-1#64 := by rw [BitVec.sub_eq_add_neg];rfl

/-- The guard from word 12320 to the jump into the postpass (word 12329): `x11` is the length, less one when the byte
is dropped. -/
theorem guard_run (s : MachineState) (here : s.pc=pc 12320) :
    ∃ t,Run openingImage s t (guardCost s) (guardCost s) ∧ t.pc=pc 12642 ∧
      t.getReg .x11=(if dropsByte s then (s.getReg .x21)-(s.getReg .x20)-1#64 else (s.getReg .x21)-(s.getReg .x20)) ∧
      t.mem=s.mem := by
  obtain ⟨a,ra,pa,ma,rA⟩:=leaf12320 s here
  obtain ⟨b,rb,pb,mb,rB⟩:=leaf12321 a pa
  by_cases aligned : s.getReg .x14=0#64
  · have notTaken : (a.getReg .x14 != 0#64)=false := by simp [rA,aligned]
    rw [notTaken] at pb;simp only [Bool.false_eq_true,ite_false] at pb
    obtain ⟨c,rc,pc_,mc,rC⟩:=leaf12322 b pb
    obtain ⟨d,rd,pd,md,rD⟩:=leaf12323 c pc_
    have d7 : d.getReg .x7=72160#64 := by rw [rD, if_pos rfl, rC, if_pos rfl]; decide
    obtain ⟨e,re,pe,me,rE⟩:=leaf12324 d pd
    have d11 : d.getReg .x11=(s.getReg .x21)-(s.getReg .x20) := by simp [rD,rC,rB,rA]
    by_cases long : (s.getReg .x21)-(s.getReg .x20)=72160#64
    · have drop : dropsByte s := ⟨aligned,long⟩
      have equal : (d.getReg .x11 != d.getReg .x7)=false := by simp [d11,d7,long]
      rw [equal] at pe;simp only [Bool.false_eq_true,ite_false] at pe
      obtain ⟨f,rf,pf,mf,rF⟩:=leaf12325 e pe
      obtain ⟨t,rt,pt,mt,rT⟩:=leaf12326 f pf
      have cost : guardCost s=7 := by unfold guardCost;simp [aligned,drop]
      refine ⟨t,?_,pt,?_,?_⟩
      · rw [cost];exact ((((((ra.thenDo rb).thenDo rc).thenDo rd).thenDo re).thenDo rf).thenDo rt)
      · rw [if_pos drop];simp [rT,rF,rE,d11,sign4095,minus_one]
        generalize s.getReg .x21 - s.getReg .x20 = x
        rw [BitVec.sub_eq_add_neg]
        congr 1
        all_goals decide
      · rw [mt,mf,me,md,mc,mb,ma]
    · have drop : ¬dropsByte s := fun h=>long h.2
      have differ : (d.getReg .x11 != d.getReg .x7)=true := by simp [d11,d7,long]
      rw [differ] at pe;simp only [ite_true] at pe
      obtain ⟨t,rt,pt,mt,rT⟩:=leaf12326 e pe
      have cost : guardCost s=6 := by unfold guardCost;simp [aligned,drop]
      refine ⟨t,?_,pt,?_,?_⟩
      · rw [cost];exact (((((ra.thenDo rb).thenDo rc).thenDo rd).thenDo re).thenDo rt)
      · rw [if_neg drop];simp [rT,rE,d11]
      · rw [mt,me,md,mc,mb,ma]
  · have taken : (a.getReg .x14 != 0#64)=true := by simp [rA,aligned]
    rw [taken] at pb;simp only [ite_true] at pb
    obtain ⟨t,rt,pt,mt,rT⟩:=leaf12326 b pb
    have drop : ¬dropsByte s := fun h=>aligned h.1
    have cost : guardCost s=3 := by unfold guardCost;simp [aligned]
    refine ⟨t,?_,pt,?_,?_⟩
    · rw [cost];exact ((ra.thenDo rb).thenDo rt)
    · rw [if_neg drop];simp [rT,rB,rA]
    · rw [mt,mb,ma]

end CommitGolfCandidate.CapB
