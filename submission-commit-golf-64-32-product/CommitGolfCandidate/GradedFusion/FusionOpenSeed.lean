import CommitGolfCandidate.GradedFusion.FusionVirtual
import CommitGolfCandidate.GradedFusion.FusionWriter

/- The published proof starts one instruction before the actual writer entry.
   Reset just that register and the PC. The real first instruction then gives
   the original state back, including every raw register and memory cell. -/
namespace GradedFusion.Opening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open TwoPermutationPrototype.RV64.C3P (cpc)
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000
attribute [local irreducible] execute ArtifactEncoding.decode

def writerSeed (s : MachineState) := (s.setReg .x8 0).setPC (cpc 0)

private theorem overwrite (s : MachineState) (x : Word) (v : Word) (eq : v=s.regs .x8) :
    ((s.setReg .x8 x).setReg .x8 v).regs = s.regs := by
  funext r
  by_cases same : r = .x8
  · subst r; simpa [MachineState.setReg] using eq
  · simp [MachineState.setReg,same]

theorem firstRestores (s : MachineState) (p : s.pc = cpc 1) (values : s.getReg .x12 = s.getReg .x8) :
    execInstrBr (writerSeed s) (mov .x8 .x12) = s := by
  have val : s.getReg .x12 + signExtend12 0 = s.regs .x8 := by
    change s.getReg .x12 + 0#64 = s.getReg .x8
    rw [BitVec.add_zero,values]
  have regs := overwrite s 0 _ val
  cases s with
  | mk rs mem code pc log pub priv buf =>
    change pc = cpc 1 at p
    change (fun r => if r == .x8 then rs .x12 + signExtend12 0
      else if r == .x8 then 0 else rs r) = rs at regs
    simp only [writerSeed,mov,execInstrBr,MachineState.setReg,MachineState.setPC,MachineState.getReg]
    simp only [show (Reg.x12 == Reg.x8) = false by decide, Bool.false_eq_true,ite_false]
    rw [regs,p]; rfl

private theorem headPair (s : MachineState) : (donorHead s).getReg .x12 = (donorHead s).getReg .x8 := by
  change s.getReg .x12 = s.getReg .x12 + 0#64
  exact (BitVec.add_zero _).symm

theorem writerPair (o : Oracle) (td : TD) (ps : Positions) (t : MachineState)
    (fixed : Rebuilt .B (parent .B o.compression) ps (savedState (init td ps)) t) :
    (writerState t).getReg .x12 = (writerState t).getReg .x8 :=
  (virtualWriterRegs o td ps t fixed .x12).trans
    ((headPair _).trans (virtualWriterRegs o td ps t fixed .x8).symm)
 
theorem seedRegs (o : Oracle) (td : TD) (ps : Positions) (t : MachineState)
    (fixed : Rebuilt .B (parent .B o.compression) ps (savedState (init td ps)) t) (r : Reg) :
    (writerSeed (writerState t)).getReg r = (referenceInit (virtualTD t) ps).getReg r := by
  by_cases same : r = .x8
  · subst r; rfl
  · have hg := virtualWriterRegs o td ps t fixed r
    simp only [writerSeed,MachineState.getReg_setPC,TwoPermutationPrototype.Opening.getReg_setReg,
      Ne.symm same,false_and,ite_false]
    simpa only [donorHead,mov,execInstrBr,MachineState.getReg_setPC,
      TwoPermutationPrototype.Opening.getReg_setReg,Ne.symm same,false_and,ite_false] using hg

private theorem seedKeepsMemory (s : MachineState) : (writerSeed s).mem = s.mem := rfl
private theorem donorKeepsMemory (s : MachineState) : (donorHead s).mem = s.mem := rfl

theorem seedMemory (o : Oracle) (td : TD) (ps : Positions) (t : MachineState)
    (fixed : Rebuilt .B (parent .B o.compression) ps (savedState (init td ps)) t) (w : Nat) (hw : w<2^33) :
    TwoPermutationPrototype.RV64.memoryView (writerSeed (writerState t)) w =
      TwoPermutationPrototype.RV64.memoryView (referenceInit (virtualTD t) ps) w := by
  exact (congrFun (TwoPermutationPrototype.RV64.C3Leaves.memoryView_congr (seedKeepsMemory (writerState t))) w).trans
    ((virtualWriterMemory o td ps t fixed w hw).trans
      (congrFun (TwoPermutationPrototype.RV64.C3Leaves.memoryView_congr (donorKeepsMemory (referenceInit (virtualTD t) ps))) w))

theorem headFetch (s : MachineState) (p : s.pc=cpc 0) : fetch referenceOpening s = some (.base (mov .x8 .x12)) := by
  rw [BSites.fetchedAt GradedReferenceImage.openingCode referenceOpening rfl (by decide : 0<5012) s p (by decide)]
  decide +kernel

theorem referenceFirst (s : MachineState) (p : s.pc = cpc 1) (x : s.getReg .x12 = s.getReg .x8) (fuel : Nat) :
    execute referenceOpening (1+fuel) (writerSeed s) true =
      (do let e ← execute referenceOpening fuel s true; pure (e.charge 1 0)) := by
  rw [Nat.add_comm 1 fuel]
  have h : ordinaryStep (writerSeed s) (.base (mov .x8 .x12)) = some s :=
    congrArg some (firstRestores s p x)
  exact execute_ordinary_step _ _ _ _ _ _ (headFetch (writerSeed s) rfl) h

theorem originalFirst (s : MachineState) (p : s.pc=cpc 0) (fuel : Nat) :
    execute referenceOpening (1+fuel) s true =
      (do let e ← execute referenceOpening fuel (donorHead s) true; pure (e.charge 1 0)) := by
  have pc1 : (execInstrBr s (mov .x8 .x12)).pc = cpc 1 := by change s.pc+4=_; rw [p]; rfl
  have same (u : MachineState) (h : u.pc = cpc 1) : u.setPC (cpc 1) = u := by rw [←h]; cases u; rfl
  have step : ordinaryStep s (.base (mov .x8 .x12)) = some (donorHead s) :=
    congrArg some (same _ pc1).symm
  rw [Nat.add_comm 1 fuel]
  exact execute_ordinary_step _ _ _ _ _ _ (headFetch s p) step

end GradedFusion.Opening
