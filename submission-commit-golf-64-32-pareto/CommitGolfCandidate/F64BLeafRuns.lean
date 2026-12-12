import CommitGolfCandidate.F64BWordsOne
import CommitGolfCandidate.F64BWordsTwo
import CommitGolfCandidate.F64Charges
import CommitGolfCandidate.F64LeafCursors
import CommitGolfCandidate.F64BPassOne
import CommitGolfCandidate.F64BPassTwo
import CommitGolfCandidate.F64BPassThree

namespace CommitGolfCandidate.F64.BFirstPairs
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.RV64.C3Leaves (address_up address_down addi_mem addi_pc word_access memoryView_congr)
open Relocate (Plain Listed move)
open PairedLeaf
open BLeaf (pat1 stream1 listedOld1 pass1 pat2 stream2 listedOld2 pass2 pat3 stream3 listedOld3 pass3)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode pass1Det pass2Det pass3Det List.range List.mapM
set_option pp.maxSteps 900

/-! ### Complete macroblock leaf execution and memory/register postconditions -/

theorem runLeafMacroblock (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState) (fuel : Nat)
    (hpc : s.pc = cpc 10291) (hx10 : s.getReg .x10 = wordAddress (E0 (4 * m)))
    (hx20 : s.getReg .x20 = wordAddress (D0 (4 * m) - 25)) :
    o.run (execute commitImg (106505 + fuel) s true) =
      ((List.range 4096).mapM (fun _ => ($ᵗ PairWord : ProbComp PairWord)) >>= fun ws =>
        (fun p : Execution × Nat => (p.1.charge 532489 32768, 32768 + p.2)) <$>
          o.run (execute commitImg fuel (leafBlockDet o m s ws) true)) := by
  let s1 := Entry.runOpsC s prologueOpsB
  have one := meaningOne o m hm s hx10
  have s1Regs : s1.pc = cpc 10295 ∧ s1.getReg .x18 = wordAddress (E0 (4 * m)) ∧
      s1.getReg .x10 = wordAddress (E0 (4 * m)) ∧ s1.getReg .x5 = 0 ∧
      s1.getReg .x11 = 64 ∧ s1.getReg .x13 = 0 ∧ s1.getReg .x20 = wordAddress (D0 (4 * m) - 25) := by
    refine ⟨?_, one.2.1, (one.1 .x10 (by decide) (by decide) (by decide) (by decide)).trans hx10,
      rfl, rfl, rfl, (one.1 .x20 (by decide) (by decide) (by decide) (by decide)).trans hx20⟩
    change s.pc + 4 + 4 + 4 + 4 = _
    rw [hpc]; decide
  let t1 := pass1Det4 o.compression m s1
  have t1Keep : ∀ g, g ≠ .x10 → g ≠ .x12 → t1.getReg g = s1.getReg g :=
    one.2.2.1
  let s2 := Entry.runOpsC t1 p12OpsB
  have s2Regs : s2.pc = cpc 75833 ∧ s2.getReg .x18 = wordAddress (E0 (4 * m)) ∧
      s2.getReg .x20 = wordAddress (D0 (4 * m) - 25) ∧ s2.getReg .x5 = 2 ∧ s2.getReg .x11 = 32 := by
    have hpc1 : t1.pc = cpc 75831 := rfl
    refine ⟨by change t1.pc + 4 + 4 = _; rw [hpc1]; decide, ?_, ?_, rfl, rfl⟩
    · exact (by simp [s2, Entry.runOpsC, p12OpsB, execInstrBr, TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC] : s2.getReg .x18 = t1.getReg .x18).trans
        ((t1Keep .x18 (by decide) (by decide)).trans s1Regs.2.1)
    · exact (by simp [s2, Entry.runOpsC, p12OpsB, execInstrBr, TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC] : s2.getReg .x20 = t1.getReg .x20).trans
        ((t1Keep .x20 (by decide) (by decide)).trans s1Regs.2.2.2.2.2.2)
  rw [show 106505 + fuel = 4 + (65536 + (2 + (8192 + (3 + (32768 + fuel))))) by omega,
      runPrologue s hpc, runCharge,
      runPass1Full o m hm s1 s1Regs.1 s1Regs.2.2.1 s1Regs.2.2.2.1 s1Regs.2.2.2.2.1 s1Regs.2.2.2.2.2.1,
      runP12 t1 rfl, runCharge,
      runPass2Full o m hm s2 _ s2Regs.1 s2Regs.2.1 s2Regs.2.2.2.1 s2Regs.2.2.2.2]
  simp only [Functor.map_map, map_bind]
  apply bind_congr_of_forall_mem_support; intro ws hws
  have hlen : ws.length = 4096 := by
    have := TwoPermutationPrototype.PackedOpening.mapM_support _ _ ws hws; simpa using this.1
  let t2 := pass2Det4 m ws s2
  have t2Keep : ∀ g, g ≠ .x10 → t2.getReg g = s2.getReg g :=
    (meaningTwo m hm t1 ws hlen).2.1
  let s3 := Entry.runOpsC t2 p23OpsB
  have s3Regs : s3.pc = cpc 84028 ∧ s3.getReg .x18 = wordAddress (E0 (4 * m)) ∧
      s3.getReg .x20 = wordAddress (D0 (4 * m) - 25) ∧ s3.getReg .x5 = 0 ∧
      s3.getReg .x11 = 200 ∧ s3.getReg .x13 = 1 := by
    have hpc2 : t2.pc = cpc 84025 := rfl
    refine ⟨by change t2.pc + 4 + 4 + 4 = _; rw [hpc2]; decide, ?_, ?_, rfl, rfl, rfl⟩
    · exact (by simp [s3, Entry.runOpsC, p23OpsB, execInstrBr, TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC] : s3.getReg .x18 = t2.getReg .x18).trans
        ((t2Keep .x18 (by decide)).trans s2Regs.2.1)
    · exact (by simp [s3, Entry.runOpsC, p23OpsB, execInstrBr, TwoPermutationPrototype.Opening.getReg_setReg, MachineState.getReg_setPC] : s3.getReg .x20 = t2.getReg .x20).trans
        ((t2Keep .x20 (by decide)).trans s2Regs.2.2.1)
  rw [runP23 t2 rfl, runCharge,
      runPass3Full o m hm s3 s3Regs.1 s3Regs.2.1 s3Regs.2.2.1 s3Regs.2.2.2.1 s3Regs.2.2.2.2.1 s3Regs.2.2.2.2.2]
  have endState : leafBlockDet o m s ws = pass3Det4 (fun x => o.permutation x) m s3 := rfl
  rw [endState]
  simp only [Functor.map_map]
  congr 1
  funext ⟨⟨ex, st, cycles, calls⟩, n⟩
  simp only [Function.comp_def, Execution.charge, Nat.zero_add, ← Nat.add_assoc] <;> rfl

end CommitGolfCandidate.F64.BFirstPairs
