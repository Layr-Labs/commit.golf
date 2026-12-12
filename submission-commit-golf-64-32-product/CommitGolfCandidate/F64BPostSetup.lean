import CommitGolfCandidate.F64CompactSetup
import CommitGolfCandidate.F64DetSegment
import CommitGolfCandidate.F64Actions
import CommitGolfCandidate.F64Entry
import CommitGolfCandidate.C3PCommitBlock

namespace CommitGolfCandidate.F64.BPostorder
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits DetRun ArtifactEncoding.decode

abbrev commitImg : Image := F64BImage.submission.image .commit

theorem codeAt (n : Nat) (small : n < 262071) (u : MachineState) (op : Instr)
    (p : u.pc = cpc n) (word : Manifest.decodeBase (BSites.actual n) = some op) :
    fetch commitImg u = some (.base op) := by
  rw [BSites.fetched small p]
  unfold Manifest.decodeBase at word
  cases e : decodeInstruction (BSites.actual n) with
  | none => simp [e] at word
  | some i => cases i <;> simp_all

def postSetupOps : List Instr :=
  [.LUI .x28 3, .ADDI .x28 .x28 512,
   .LUI .x23 1, .ADDI .x23 .x23 2728, .ADD .x23 .x20 .x23,
   .LUI .x19 1, .ADDI .x19 .x19 2440,
   .LUI .x24 1, .ADDI .x24 .x24 3640,
   .LUI .x25 1, .ADDI .x25 .x25 344,
   .LUI .x26 1, .ADDI .x26 .x26 1144,
   .LUI .x1 1, .ADDI .x1 .x1 1544,
   .LUI .x2 2, .ADDI .x2 .x2 2744,
   .LUI .x3 2, .ADDI .x3 .x3 3544,
   .LUI .x4 2, .ADDI .x4 .x4 248,
   .LUI .x14 2, .ADDI .x14 .x14 648,
   .LUI .x15 2, .ADDI .x15 .x15 1848,
   .ADDI .x20 .x12 0, .ADDI .x11 .x0 64, .ADDI .x13 .x0 0]

private theorem fetchPostSetup : ∀ j : Fin 19,
    Manifest.decodeBase (BSites.actual (116796 + j.val)) = some (Compact.fast[j.val]?.getD .EBREAK) := by
  decide +kernel

theorem fetchAdvanceRep : ∀ g : Fin 128,
    Manifest.decodeBase (BSites.actual (BSites.groupStart g.val + 196)) = some (.ADD .x23 .x23 .x28) := by
  decide +kernel

theorem fetchAdvanceArena : ∀ w : Fin 4,
    Manifest.decodeBase (BSites.actual (BSites.groupStart (32 * w.val + 31) + 197)) = some (.ADDI .x22 .x22 1024) := by
  decide +kernel

theorem fetchLatch : ∀ j : Fin 3,
    Manifest.decodeBase (BSites.actual (142044 + j.val)) =
      some (([.ADD .x10 .x18 .x17, .BEQ .x20 .x21 8, .JAL .x0 (BitVec.ofInt 21 (-527020))] : List Instr)[j.val]?.getD .EBREAK) := by
  decide +kernel

/-- Execute the 19 fetched words. Only the first 18 need sequential PCs.
    The final jump lands at the old postcondition, for every continuation. -/
theorem runPostSetup (o : Oracle) (s : MachineState) (hpc : s.pc = cpc 116796) :
    DetRun o commitImg s 19 (Entry.runOpsC s postSetupOps) 19 0 := by
  apply DetRun.ofSegment o
  intro fuel
  have same : Entry.runOpsC s Compact.fast = Entry.runOpsC s postSetupOps := by
    change Compact.fast.foldl execInstrBr s = Compact.original.foldl execInstrBr s
    exact Compact.sameState s hpc
  rw [← same]
  refine Entry.alu_run_c commitImg s 116796 Compact.fast fuel hpc ?_ ?_ ?_ ?_
  · intro j hj u hu
    have h : Manifest.decodeBase (BSites.actual (116796 + j)) =
        some (Compact.fast[j]?.getD .EBREAK) := fetchPostSetup ⟨j, hj⟩
    rw [List.getElem?_eq_getElem hj, Option.getD_some] at h
    exact codeAt (116796 + j) (by change j < 19 at hj; omega) u _ hu h
  · intro j hj t
    change j + 1 < 19 at hj
    have bound : j < 18 := by omega
    interval_cases j <;> rfl
  · intro j hj t; change j < 19 at hj; interval_cases j <;> rfl
  · intro j hj; change j < 19 at hj; interval_cases j <;> rfl

theorem postSetup_facts (s : MachineState) (hpc : s.pc = cpc 116796) :
    let u := Entry.runOpsC s postSetupOps
    u.pc = cpc 116824 ∧ u.mem = s.mem ∧
    u.getReg .x28 = 12800 ∧
    u.getReg .x23 = s.getReg .x20 + 2728 ∧
    u.getReg .x19 = 2440 ∧ u.getReg .x24 = 3640 ∧ u.getReg .x25 = 4440 ∧ u.getReg .x26 = 5240 ∧
    u.getReg .x1 = 5640 ∧ u.getReg .x2 = 6840 ∧ u.getReg .x3 = 7640 ∧ u.getReg .x4 = 8440 ∧
    u.getReg .x14 = 8840 ∧ u.getReg .x15 = 10040 ∧
    u.getReg .x20 = s.getReg .x12 ∧ u.getReg .x11 = 64 ∧ u.getReg .x13 = 0 ∧
    (∀ q : Reg, q ∉ [Reg.x28, .x23, .x19, .x24, .x25, .x26, .x1, .x2, .x3, .x4, .x14, .x15, .x20, .x11, .x13] →
      u.getReg q = s.getReg q) := by
  intro u
  have hp : u.pc = cpc 116824 := by
    change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 +
      4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = cpc 116824
    rw [hpc]; decide
  have h23 : u.getReg .x23 = s.getReg .x20 + 2728 := by
    simp only [u, Entry.runOpsC, postSetupOps, List.foldl, execInstrBr,
      TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC,
      reduceCtorEq, false_and, true_and, ne_eq, not_false_eq_true, ite_true, ite_false, and_self]
    congr 1
  have hkeep : ∀ q : Reg, q ∉ [Reg.x28, .x23, .x19, .x24, .x25, .x26, .x1, .x2, .x3, .x4, .x14, .x15, .x20, .x11, .x13] →
      u.getReg q = s.getReg q := by
    intro q hq
    cases q <;> simp_all [u, Entry.runOpsC, postSetupOps, List.foldl, execInstrBr,
      TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC]
  refine ⟨hp, rfl, ?_, h23, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, hkeep⟩ <;>
    simp only [u, Entry.runOpsC, postSetupOps, List.foldl, execInstrBr,
      TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC,
      reduceCtorEq, false_and, true_and, ne_eq, not_false_eq_true, ite_true, ite_false, and_self, show signExtend12 0 = 0#64 by rfl, BitVec.add_zero] <;>
    first | rfl | decide

/-! ### Running all 128 groups of macroblock `m` -/

abbrev groupArena (m g : Nat) : Nat := tdBase + 32 * (2 ^ 18 + 128 * m + g)
abbrev groupRep (m g : Nat) : Nat := tdBase + replyOffset + 168 + 12800 * (128 * m + g)

structure PostInv (s : MachineState) (m g : Nat) : Prop where
  pc : s.pc = W (4096 + 4 * BSites.groupStart g)
  x22 : s.getReg .x22 = W (tdBase + 32 * (2 ^ 18 + 128 * m + 32 * (g / 32)))
  x23 : s.getReg .x23 = W (groupRep m g + 2360)
  x28 : s.getReg .x28 = 12800
  x19 : s.getReg .x19 = 2440
  x24 : s.getReg .x24 = 3640
  x25 : s.getReg .x25 = 4440
  x26 : s.getReg .x26 = 5240
  x1 : s.getReg .x1 = 5640
  x2 : s.getReg .x2 = 6840
  x3 : s.getReg .x3 = 7640
  x4 : s.getReg .x4 = 8440
  x14 : s.getReg .x14 = 8840
  x15 : s.getReg .x15 = 10040
  x5 : s.getReg .x5 = 0
  x11 : s.getReg .x11 = 64
  x13 : s.getReg .x13 = 0
  x27 : s.getReg .x27 = 16383

end CommitGolfCandidate.F64.BPostorder
