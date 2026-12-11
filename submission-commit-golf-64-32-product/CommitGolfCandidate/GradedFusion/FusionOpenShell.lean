import CommitGolfCandidate.GradedFusion.FusionOpenSites
import CommitGolfCandidate.F64DetSegment
import CommitGolfCandidate.F64Entry

namespace GradedFusion.Opening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open CommitGolfCandidate.F64.GradedRebuild (trialOpening openFetch trialOpenWord)
open TwoPermutationPrototype.RV64.C3P (cpc)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
attribute [local irreducible] execute ArtifactEncoding.decode

def jump (a b : Nat) : Instr := .JAL .x0 (BitVec.ofInt 21 (4*((b:Int)-a)))
def mov (d s : Reg) : Instr := .ADDI d s 0

def saveOps : List Instr := [
  mov .x8 .x13, mov .x9 .x12, mov .x18 .x10, mov .x19 .x11, mov .x20 .x14, mov .x21 .x17,
  jump 12675 12697]
def restoreOps : List Instr := [
  mov .x13 .x8, mov .x12 .x9, mov .x10 .x18, mov .x11 .x19, mov .x14 .x20, mov .x17 .x21,
  mov .x8 .x12, mov .x9 .x0, mov .x18 .x0, mov .x19 .x0, mov .x20 .x0, mov .x21 .x0,
  mov .x5 .x0, mov .x6 .x0, mov .x7 .x0, mov .x28 .x0, mov .x29 .x0, mov .x30 .x0, mov .x31 .x0,
  jump 12645 1]
def emptyOps : List Instr := [mov .x8 .x12,jump 12681 1]

def fixedCode (start : Nat) (ops : List Instr) :=
  ∀ i : Fin ops.length, decodeInstruction (trialOpenWord (start+i.val)) = some (.base ops[i.val])
instance {start ops} : Decidable (fixedCode start ops) := by unfold fixedCode; infer_instance
private theorem savedCode : fixedCode 12669 saveOps := by decide +kernel
private theorem restoredCode : fixedCode 12626 restoreOps := by decide +kernel
private theorem emptyCode : fixedCode 12680 emptyOps := by decide +kernel
private theorem first : decodeInstruction (trialOpenWord 0) = some (.base (jump 0 12668)) := by decide +kernel
private theorem choosePath : decodeInstruction (trialOpenWord 12668) = some (.base (.BEQ .x16 .x0 48)) := by decide +kernel

theorem block (o : Oracle) (s : MachineState) (start : Nat) (ops : List Instr)
    (pc : s.pc = cpc start) (fit : start+ops.length ≤ 12960) (code : fixedCode start ops)
    (straight : ∀ j (h : j+1 < ops.length) (u : MachineState), (execInstrBr u ops[j]).pc = u.pc+4)
    (ordinary : ∀ j (h : j < ops.length) (u : MachineState), ordinaryStep u (.base ops[j]) = some (execInstrBr u ops[j]))
    (unit : ∀ j (h : j < ops.length), instructionCycles (.base ops[j]) = 1) :
    DetRun o trialOpening s ops.length (Entry.runOpsC s ops) ops.length 0 := by
  apply DetRun.ofSegment o
  intro fuel
  apply Entry.alu_run_c _ _ start ops fuel pc _ straight ordinary unit
  intro j hj t hp
  exact (openFetch (by omega) hp).trans (code ⟨j,hj⟩)

def savedState (s : MachineState) := Entry.runOpsC (s.setPC (cpc 12669)) saveOps
def writerState (s : MachineState) := Entry.runOpsC s restoreOps

private theorem firstJump (o : Oracle) (s : MachineState) (hp : s.pc = cpc 0) :
    DetRun o trialOpening s 1 (s.setPC (cpc 12668)) 1 0 := by
  apply DetRun.step1 (instr := .base (jump 0 12668))
  · exact (openFetch (by decide) hp).trans first
  · change some (s.setPC (s.pc + signExtend21 _)) = _
    rw [hp]; rfl

private theorem branch (o : Oracle) (s : MachineState) (empty : Bool) (shape : (s.getReg .x16 == 0) = empty) :
    DetRun o trialOpening (s.setPC (cpc 12668)) 1 (s.setPC (if empty then cpc 12680 else cpc 12669)) 1 0 := by
  apply DetRun.step1 (instr := .base (.BEQ .x16 .x0 48))
  · exact (openFetch (s:=s.setPC (cpc 12668)) (i:=12668) (by decide) rfl).trans choosePath
  · have test : ((s.setPC (cpc 12668)).getReg .x16 == (s.setPC (cpc 12668)).getReg .x0) = empty := shape
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,ite_true,execInstrBr,test]
    cases empty <;> rfl

theorem nonemptyEntry (o : Oracle) (s : MachineState) (pc : s.pc = cpc 0) (nz : s.getReg .x16 ≠ 0) :
    DetRun o trialOpening s 9 (savedState s) 9 0 := by
  have copy := block o (s.setPC (cpc 12669)) 12669 saveOps rfl (by decide) savedCode
    (by intro j h t; change j+1<7 at h
        have bound : j<6 := by omega
        interval_cases j <;> rfl)
    (by intro j h t; change j<7 at h; interval_cases j <;> rfl)
    (by intro j h; change j<7 at h; interval_cases j <;> rfl)
  exact ((firstJump o s pc).trans (branch o s false (by simpa using nz))).trans copy

theorem restore (o : Oracle) (s : MachineState) (pc : s.pc = cpc 12626) :
    DetRun o trialOpening s 20 (writerState s) 20 0 := by
  exact block o s 12626 restoreOps pc (by decide) restoredCode
    (by intro j h t; change j+1<20 at h
        have bound : j<19 := by omega
        interval_cases j <;> rfl)
    (by intro j h t; change j<20 at h; interval_cases j <;> rfl)
    (by intro j h; change j<20 at h; interval_cases j <;> rfl)

def emptyState (s : MachineState) := (execInstrBr s (mov .x8 .x12)).setPC (cpc 1)

theorem emptyEntry (o : Oracle) (s : MachineState) (pc : s.pc = cpc 0) (zero : s.getReg .x16 = 0) :
    DetRun o trialOpening s 4 (emptyState s) 4 0 := by
  have short := block o (s.setPC (cpc 12680)) 12680 emptyOps rfl (by decide) emptyCode
    (by intro j h t; change j+1<2 at h
        have bound : j=0 := by omega
        subst j; rfl)
    (by intro j h t; change j<2 at h; interval_cases j <;> rfl)
    (by intro j h; change j<2 at h; interval_cases j <;> rfl)
  have endEq : Entry.runOpsC (s.setPC (cpc 12680)) emptyOps = emptyState s := by
    have ep : cpc 12680 + 4 + signExtend21 (BitVec.ofInt 21 (4*(1-12681 : Int))) = cpc 1 := by decide +kernel
    change (s.setReg .x8 (s.getReg .x12 + signExtend12 0)).setPC
        (cpc 12680 + 4 + signExtend21 (BitVec.ofInt 21 (4*(1-12681 : Int)))) =
      (s.setReg .x8 (s.getReg .x12 + signExtend12 0)).setPC (cpc 1)
    rw [ep]
  rw [endEq] at short
  exact ((firstJump o s pc).trans (branch o s true (by simp [zero]))).trans short

theorem savedRegisters (s : MachineState) :
    let t := savedState s
    t.pc = cpc 12697 ∧ t.mem = s.mem ∧
    t.getReg .x8 = s.getReg .x13 ∧ t.getReg .x9 = s.getReg .x12 ∧
    t.getReg .x18 = s.getReg .x10 ∧ t.getReg .x19 = s.getReg .x11 ∧
    t.getReg .x20 = s.getReg .x14 ∧ t.getReg .x21 = s.getReg .x17 ∧ t.getReg .x16 = s.getReg .x16 := by
  dsimp only
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [savedState,Entry.runOpsC,saveOps,mov,jump,execInstrBr,MachineState.getReg_setPC,
      TwoPermutationPrototype.Opening.getReg_setReg,signExtend12]

theorem writerPC (t : MachineState) (p : t.pc = cpc 12626) : (writerState t).pc = cpc 1 := by
  simp [writerState,Entry.runOpsC,restoreOps,mov,jump,execInstrBr,MachineState.setPC,p,cpc,signExtend21]

theorem writerMemory (t : MachineState) : (writerState t).mem = t.mem := rfl

end GradedFusion.Opening
