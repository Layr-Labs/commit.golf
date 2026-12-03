import CommitGolfCandidate.CapBFlow
namespace CommitGolfCandidate.CapB
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.GroupedOpening (openingImage)
set_option maxRecDepth 30000
set_option maxHeartbeats 1100000

/-! One-byte search, opener side (Opus): the length guard at the cap stage's return, words 6671..6679. It computes `a1 = s5 - s4`, drops the final proof byte exactly when the copy destination `x14` is 0
(k % 4 = 0) and the length is 72,160, and HALTs with `a0 = 0`. -/

theorem word6671 : (openingImage.code[6671]?).bind decodeInstruction=some (.base (.SUB .x11 .x21 .x20)) := rfl
theorem word6672 : (openingImage.code[6672]?).bind decodeInstruction=some (.base (.BNE .x14 .x0 20)) := rfl
theorem word6673 : (openingImage.code[6673]?).bind decodeInstruction=some (.base (.LUI .x7 18)) := rfl
theorem word6674 : (openingImage.code[6674]?).bind decodeInstruction=some (.base (.ADDI .x7 .x7 2528)) := rfl
theorem word6675 : (openingImage.code[6675]?).bind decodeInstruction=some (.base (.BNE .x11 .x7 8)) := rfl
theorem word6676 : (openingImage.code[6676]?).bind decodeInstruction=some (.base (.ADDI .x11 .x11 4095)) := rfl
theorem word6677 : (openingImage.code[6677]?).bind decodeInstruction=some (.base (.JAL .x0 0x005850)) := rfl

theorem leaf6671 (s : MachineState) (here : s.pc=pc 6671) :
    ∃ t,Run openingImage s t 1 1 ∧ t.pc=(pc 6672) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x11=r then ((s.getReg .x21)-(s.getReg .x20)) else s.getReg r) := by
  apply assignNav s 6671 (.SUB .x11 .x21 .x20) .x11 (((s.getReg .x21)-(s.getReg .x20))) here (by decide) word6671 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem leaf6672 (s : MachineState) (here : s.pc=pc 6672) :
    ∃ t,Run openingImage s t 1 1 ∧ t.pc=(if (s.getReg .x14) != 0#64 then pc 6677 else pc 6673) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply branchNav s 6672 6677 (.BNE .x14 .x0 20) ((s.getReg .x14) != 0#64) here (by decide) word6672 rfl rfl
  have yes : s.pc+signExtend13 20=pc 6677 := (congrArg (fun a : Word=>a+signExtend13 20) here).trans (by decide +kernel)
  have no : s.pc+4=pc 6673 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 6672)
  simp only [execInstrBr,yes,no ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem leaf6673 (s : MachineState) (here : s.pc=pc 6673) :
    ∃ t,Run openingImage s t 1 1 ∧ t.pc=(pc 6674) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x7=r then 73728#64 else s.getReg r) := by
  apply assignNav s 6673 (.LUI .x7 18) .x7 (73728#64) here (by decide) word6673 rfl rfl _ (by decide)
  simp only [execInstrBr,show signExtend12 0=0#64 from rfl,BitVec.add_zero] <;> rfl

theorem leaf6674 (s : MachineState) (here : s.pc=pc 6674) :
    ∃ t,Run openingImage s t 1 1 ∧ t.pc=(pc 6675) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x7=r then ((s.getReg .x7)+(signExtend12 2528)) else s.getReg r) := by
  apply assignNav s 6674 (.ADDI .x7 .x7 2528) .x7 (((s.getReg .x7)+(signExtend12 2528))) here (by decide) word6674 rfl rfl _ (by decide)
  simp only [execInstrBr] <;> rfl

theorem leaf6675 (s : MachineState) (here : s.pc=pc 6675) :
    ∃ t,Run openingImage s t 1 1 ∧ t.pc=(if (s.getReg .x11) != (s.getReg .x7) then pc 6677 else pc 6676) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply branchNav s 6675 6677 (.BNE .x11 .x7 8) ((s.getReg .x11) != (s.getReg .x7)) here (by decide) word6675 rfl rfl
  have yes : s.pc+signExtend13 8=pc 6677 := (congrArg (fun a : Word=>a+signExtend13 8) here).trans (by decide +kernel)
  have no : s.pc+4=pc 6676 := (congrArg (fun a : Word=>a+4) here).trans (pc_add 6675)
  simp only [execInstrBr,yes,no ,show s.getReg .x0=0#64 from rfl] <;> split <;> simp_all

theorem leaf6676 (s : MachineState) (here : s.pc=pc 6676) :
    ∃ t,Run openingImage s t 1 1 ∧ t.pc=(pc 6677) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(if .x11=r then ((s.getReg .x11)+(signExtend12 4095)) else s.getReg r) := by
  apply assignNav s 6676 (.ADDI .x11 .x11 4095) .x11 (((s.getReg .x11)+(signExtend12 4095))) here (by decide) word6676 rfl rfl _ (by decide)
  simp only [execInstrBr] <;> rfl

theorem leaf6677 (s : MachineState) (here : s.pc=pc 6677) :
    ∃ t,Run openingImage s t 1 1 ∧ t.pc=(pc 12329) ∧ t.mem=s.mem ∧ ∀ r,t.getReg r=(s.getReg r) := by
  apply jumpNav s 6677 (.JAL .x0 0x005850) (pc 12329) here (by decide) word6677 rfl rfl
  have eq : s.pc+signExtend21 0x005850=pc 12329 := (congrArg (fun v : Word=>v+signExtend21 0x005850) here).trans (by decide +kernel)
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

/-- The guard from word 6671 to the jump into the postpass (word 12329): `x11` is the length, less one when the byte
is dropped. -/
theorem guard_run (s : MachineState) (here : s.pc=pc 6671) :
    ∃ t,Run openingImage s t (guardCost s) (guardCost s) ∧ t.pc=pc 12329 ∧
      t.getReg .x11=(if dropsByte s then (s.getReg .x21)-(s.getReg .x20)-1#64 else (s.getReg .x21)-(s.getReg .x20)) ∧
      t.mem=s.mem := by
  obtain ⟨a,ra,pa,ma,rA⟩:=leaf6671 s here
  obtain ⟨b,rb,pb,mb,rB⟩:=leaf6672 a pa
  by_cases aligned : s.getReg .x14=0#64
  · have notTaken : (a.getReg .x14 != 0#64)=false := by simp [rA,aligned]
    rw [notTaken] at pb;simp only [Bool.false_eq_true,ite_false] at pb
    obtain ⟨c,rc,pc_,mc,rC⟩:=leaf6673 b pb
    obtain ⟨d,rd,pd,md,rD⟩:=leaf6674 c pc_
    have d7 : d.getReg .x7=72160#64 := by rw [rD, if_pos rfl, rC, if_pos rfl]; decide
    obtain ⟨e,re,pe,me,rE⟩:=leaf6675 d pd
    have d11 : d.getReg .x11=(s.getReg .x21)-(s.getReg .x20) := by simp [rD,rC,rB,rA]
    by_cases long : (s.getReg .x21)-(s.getReg .x20)=72160#64
    · have drop : dropsByte s := ⟨aligned,long⟩
      have equal : (d.getReg .x11 != d.getReg .x7)=false := by simp [d11,d7,long]
      rw [equal] at pe;simp only [Bool.false_eq_true,ite_false] at pe
      obtain ⟨f,rf,pf,mf,rF⟩:=leaf6676 e pe
      obtain ⟨t,rt,pt,mt,rT⟩:=leaf6677 f pf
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
      obtain ⟨t,rt,pt,mt,rT⟩:=leaf6677 e pe
      have cost : guardCost s=6 := by unfold guardCost;simp [aligned,drop]
      refine ⟨t,?_,pt,?_,?_⟩
      · rw [cost];exact (((((ra.thenDo rb).thenDo rc).thenDo rd).thenDo re).thenDo rt)
      · rw [if_neg drop];simp [rT,rE,d11]
      · rw [mt,me,md,mc,mb,ma]
  · have taken : (a.getReg .x14 != 0#64)=true := by simp [rA,aligned]
    rw [taken] at pb;simp only [ite_true] at pb
    obtain ⟨t,rt,pt,mt,rT⟩:=leaf6677 b pb
    have drop : ¬dropsByte s := fun h=>aligned h.1
    have cost : guardCost s=3 := by unfold guardCost;simp [aligned]
    refine ⟨t,?_,pt,?_,?_⟩
    · rw [cost];exact ((ra.thenDo rb).thenDo rt)
    · rw [if_neg drop];simp [rT,rB,rA]
    · rw [mt,mb,ma]

end CommitGolfCandidate.CapB
