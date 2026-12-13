import CommitGolfCandidate.GradedFusion.FusionPass
import CommitGolfCandidate.GradedFusion.FusionDonor

namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open Relocate (shift)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
attribute [local irreducible] execute ArtifactEncoding.decode

def atBlock (m : Nat) (s : MachineState) : MachineState :=
  if m = 0 ∨ m = 2048 then s else s.setPC (cpc 159999)

def startExtra (m : Nat) := if m = 0 then 4 else 0

def Restored (m : Nat) (s : MachineState) : Prop :=
  0 < m → s.getReg .x5 = 0 ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0

theorem jumpToWarm (o : Oracle) (m : Nat) (s : MachineState) (more : m+1 ≠ 2048) :
    DetRun o trialCommit (s.setPC (cpc 142046)) 1 (atBlock (m+1) s) 1 0 := by
  have hit : decodeInstruction (trialWord 142046) =
      some (.base (passJump 142046 159999)) := by decide +kernel
  rw [atBlock,ite_eq_right (by omega)]
  apply DetRun.step1 (instr := .base (passJump 142046 159999))
  · exact (trialFetch (by decide) (show (s.setPC (cpc 142046)).pc=cpc 142046 from rfl)).trans hit
  · rfl

private theorem retain (s : MachineState) (r : Reg) (v : Word) (h : s.getReg r = v) :
    s.setReg r v = s := by
  have keep (k : Reg) : (fun j => if j == k then s.regs k else s.regs j) = s.regs := by
    funext j
    by_cases same : j=k
    · subst j; simp
    · simp [same]
  subst v
  cases r <;> simp only [MachineState.setReg,MachineState.getReg,keep]

private theorem move18 (s : MachineState) :
    execInstrBr s (.ADDI .x18 .x10 0) = (s.setReg .x18 (s.getReg .x10)).setPC (s.pc+4) := by
  change (s.setReg .x18 (s.getReg .x10+signExtend12 0)).setPC (s.pc+4) = _
  rw [show signExtend12 0 = 0 from rfl,add_zero]

private theorem skip5 (s : MachineState) (h : s.getReg .x5=0) :
    execInstrBr s (.ADDI .x5 .x0 0) = s.setPC (s.pc+4) := by
  change (s.setReg .x5 0).setPC (s.pc+4) = _
  rw [retain s _ _ h]

private theorem skip11 (s : MachineState) (h : s.getReg .x11=64) :
    execInstrBr s (.ADDI .x11 .x0 64) = s.setPC (s.pc+4) := by
  change (s.setReg .x11 64).setPC (s.pc+4) = _
  rw [retain s _ _ h]

private theorem skip13 (s : MachineState) (h : s.getReg .x13=0) :
    execInstrBr s (.ADDI .x13 .x0 0) = s.setPC (s.pc+4) := by
  change (s.setReg .x13 0).setPC (s.pc+4) = _
  rw [retain s _ _ h]

theorem warmState (s : MachineState) (pc : s.pc = cpc 10291)
    (saved : s.getReg .x5=0 ∧ s.getReg .x11=64 ∧ s.getReg .x13=0) :
    shift passShift (Entry.runOpsC s BFirstPairs.prologueOpsB) =
      (s.setReg .x18 (s.getReg .x10)).setPC (cpc 160000) := by
  obtain ⟨sel,len,flag⟩ := saved
  let t := (s.setReg .x18 (s.getReg .x10)).setPC (s.pc+4)
  let u := t.setPC (t.pc+4)
  let v := u.setPC (u.pc+4)
  simp only [Entry.runOpsC,BFirstPairs.prologueOpsB,List.foldl]
  rw [move18,skip5 t sel,skip11 u len,skip13 v flag]
  change (s.setReg .x18 (s.getReg .x10)).setPC (s.pc+4+4+4+4+passShift) = _
  rw [pc]; rfl

theorem warmMove (o : Oracle) (s : MachineState) (pc : s.pc=cpc 10291)
    (saved : s.getReg .x5=0 ∧ s.getReg .x11=64 ∧ s.getReg .x13=0) :
    DetRun o trialCommit (s.setPC (cpc 159999)) 1
      (shift passShift (Entry.runOpsC s BFirstPairs.prologueOpsB)) 1 0 := by
  have hit : decodeInstruction (trialWord 159999) = some (.base (.ADDI .x18 .x10 0)) := by decide +kernel
  rw [warmState s pc saved]
  apply DetRun.step1 (instr := .base (.ADDI .x18 .x10 0))
  · exact (trialFetch (by decide) (show (s.setPC (cpc 159999)).pc=cpc 159999 from rfl)).trans hit
  · change some ((s.setReg .x18 (s.getReg .x10 + signExtend12 0)).setPC (cpc 159999+4)) = _
    rw [show signExtend12 0 = 0 from rfl,add_zero]
    rfl

theorem warmPass (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState)
    (pc : s.pc = cpc 10291) (hx : s.getReg .x10 = wordAddress (E0 (4*m)))
    (saved : s.getReg .x5=0 ∧ s.getReg .x11=64 ∧ s.getReg .x13=0) :
    let u := Entry.runOpsC s BFirstPairs.prologueOpsB
    DetRun o trialCommit (s.setPC (cpc 159999)) 65538
      (BFirstPairs.pass1Det4 o.compression m u) 237570 24576 := by
  intro u
  let t := BFirstPairs.pass1Det4 o.compression m u
  have pcu : u.pc = cpc 10295 := by change s.pc+4+4+4+4 = _; rw [pc]; rfl
  have ux : u.getReg .x10 = wordAddress (E0 (4*m)) :=
    ((BFirstPairs.meaningOne o m hm s hx).1 _ (by decide) (by decide) (by decide) (by decide)).trans hx
  have old := BFirstPairs.runPass1Full o m hm u pcu ux rfl rfl rfl
  have body : DetRun o donorCommit u passOps.length t 237568 24576 := by rw [passLength]; exact old
  have relocated := relocateDet passOps passShift (by rw [pcu]; exact donorListed)
    (by rw [pcu]; exact trialListed) body
  rw [passLength] at relocated
  exact ((warmMove o s pc saved).trans relocated).trans (returnFromPass o t rfl)

end GradedFusion
