import CommitGolfCandidate.GradedFusion.FusionOpenShell
import CommitGolfCandidate.GradedFusion.FusionRebuild
import CommitGolfCandidate.C3POpenRun

namespace GradedFusion.Opening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open CommitGolfCandidate.F64.GradedRebuild (trialOpening)
open TwoPermutationPrototype.RV64
open TwoPermutationPrototype.RV64.C3P (cpc)
open TwoPermutationPrototype.PackedOpening (read_one_word)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

abbrev TD := BitVec (8*CommitGolf.Artifact.submission.sizes.trapdoor)
def init (td : TD) (ps : Positions) := CommitGolf.Artifact.submission.initialState .opening (td,ps)
def donorHead (s : MachineState) := (execInstrBr s (mov .x8 .x12)).setPC (cpc 1)

theorem sortedInput (td : TD) (ps : Positions) (j : Nat) (hj : j < (ps.sort (· ≤ ·)).length) :
    readBuffer (init td ps) (8187289632+8*j) 8 = BitVec.ofNat 64 (ps.sort (· ≤ ·))[j].val := by
  have layout : TwoPermutationPrototype.Opening.OpeningLayout CommitGolf.Artifact.submission := ⟨rfl,rfl,rfl,rfl⟩
  have bound : j < ps.card := by simpa only [Finset.length_sort] using hj
  have orig := TwoPermutationPrototype.Opening.input_index _ layout td ps j bound
  let w := 1023411204+j
  have addr : 8187289632+8*j = 8*w := by dsimp [w]; omega
  rw [addr,read_one_word]
  change (init td ps).getMem (BitVec.ofNat 64 (8*w)) = _
  rw [←addr]; exact orig

theorem prepared (td : TD) (ps : Positions) (nonempty : 0 < ps.card) :
    RebuildEntry .B ps (savedState (init td ps)) := by
  let s := init td ps
  obtain ⟨next,mem,x8,x9,_,_,_,_,x16⟩ := savedRegisters s
  refine ⟨next,x16,nonempty,x8,x9,?_⟩
  intro j hj
  exact (read_buffer_memory_congr _ s mem _ _).trans (sortedInput td ps j hj)

def zeroTemps : List Reg := [.x9,.x18,.x19,.x20,.x21,.x5,.x6,.x7,.x28,.x29,.x30,.x31]

private theorem afterRestore (t : MachineState) (r : Reg) :
    (writerState t).getReg r =
      match r with
      | .x8 | .x12 => t.getReg .x9
      | .x13 => t.getReg .x8
      | .x10 => t.getReg .x18
      | .x11 => t.getReg .x19
      | .x14 => t.getReg .x20
      | .x17 => t.getReg .x21
      | .x9 | .x18 | .x19 | .x20 | .x21 | .x5 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => 0
      | r => t.getReg r := by
  cases r <;> simp [writerState,Entry.runOpsC,restoreOps,mov,jump,execInstrBr,
    MachineState.getReg_setPC,TwoPermutationPrototype.Opening.getReg_setReg,signExtend12,
    show t.getReg .x0 = 0 by rfl]

private theorem keptAfterSave (s : MachineState) (r : Reg) :
    (savedState s).getReg r =
      match r with
      | .x8 => s.getReg .x13
      | .x9 => s.getReg .x12
      | .x18 => s.getReg .x10
      | .x19 => s.getReg .x11
      | .x20 => s.getReg .x14
      | .x21 => s.getReg .x17
      | r => s.getReg r := by
  cases r <;> simp [savedState,Entry.runOpsC,saveOps,mov,jump,execInstrBr,
    MachineState.getReg_setPC,TwoPermutationPrototype.Opening.getReg_setReg,signExtend12]

theorem restoredABI (td : TD) (ps : Positions) (o : Oracle) (t : MachineState)
    (fixed : Rebuilt .B (parent .B o.compression) ps (savedState (init td ps)) t) :
    ∀ r, (writerState t).getReg r = (donorHead (init td ps)).getReg r := by
  let s := init td ps
  have zero (r : Reg) (inTemps : r ∈ zeroTemps) : s.getReg r = 0 := by
    cases r <;> first | rfl | simp [zeroTemps] at inTemps
  have keep := fixed.kept
  intro r
  rw [afterRestore]
  change _ = (donorHead s).getReg r
  cases r <;> simp only [donorHead,mov,execInstrBr,MachineState.getReg_setPC,
    TwoPermutationPrototype.Opening.getReg_setReg,reduceCtorEq,ne_eq,not_false_eq_true,
    false_and,true_and,and_true,ite_true,ite_false,signExtend12,BitVec.add_zero] <;>
    first | rfl | (symm; exact zero _ (by decide)) |
      (rw [keep _ (by decide),keptAfterSave])
  change s.getReg .x12 = s.getReg .x12 + 0#64
  exact (BitVec.add_zero (s.getReg .x12)).symm

/-- Every nonempty legal opening reaches word 1 with all ABI registers restored,
    the selected low nodes reconstructed and the rest of memory framed. -/
theorem nonemptyPrefix (o : Oracle) (td : TD) (ps : Positions) (pos : 0 < ps.card) :
    let s := init td ps
    ∃ t, DetRun o trialOpening s (40+249*ps.card) (writerState t) (40+686*ps.card) (62*ps.card) ∧
      Rebuilt .B (parent .B o.compression) ps (savedState s) t ∧
      (writerState t).pc = cpc 1 ∧ (writerState t).mem = t.mem ∧
      ∀ r, (writerState t).getReg r = (donorHead s).getReg r := by
  intro s
  have nz : s.getReg .x16 ≠ 0 := by
    change BitVec.ofNat 64 ps.card ≠ 0
    exact TwoPermutationPrototype.PackedOpening.nonempty_count ps pos
  obtain ⟨t,run,ok⟩ := GradedRebuild.rebuildExists o ps _ (prepared td ps pos)
  have whole := ((nonemptyEntry o s rfl nz).trans run).trans (restore o t ok.next)
  refine ⟨t,?_,ok,writerPC t ok.next,writerMemory t,restoredABI td ps o t ok⟩
  simpa only [Nat.zero_add,Nat.add_zero,show 9+(11+249*ps.card)+20 = 40+249*ps.card by omega,
    show 9+(11+686*ps.card)+20 = 40+686*ps.card by omega] using whole

end GradedFusion.Opening
