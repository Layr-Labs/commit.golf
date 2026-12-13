import CommitGolfCandidate.F64BOuterLoop
import CommitGolfCandidate.F64BBlockMemory
import CommitGolfCandidate.F64BLeafRuns

namespace CommitGolfCandidate.F64.BBottom
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.RV64.C3Leaves (memoryView_congr)
open CommitGolfCandidate (read_buffer_memory_congr read_buffer_slice initial_input_byte inputByte aligned_byte)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode List.range List.mapM
set_option pp.maxSteps 900

theorem publishedMacroRun (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState) (inv : LoopRegsB s m) (fuel : Nat) :
    let latchSteps := if m + 1 = 2048 then 2 else 3
    o.run (execute commitImg ((106505 + (25248 + latchSteps)) + fuel) s true) =
      ((List.range 4096).mapM (fun _ => ($ᵗ PairWord : ProbComp PairWord)) >>= fun ws =>
        (fun p : Execution × Nat => (p.1.charge (532489 + (81696 + latchSteps)) 40832, 40832 + p.2)) <$>
          o.run (execute commitImg fuel (macroStep o m s ws) true)) := by
  intro latchSteps
  have hpc : s.pc = cpc 10291 := by simpa [show m ≠ 2048 by omega] using inv.pc
  rw [Nat.add_assoc, BFirstPairs.runLeafMacroblock o m hm s _ hpc inv.x10 inv.x20]
  apply bind_congr_of_forall_mem_support; intro ws hws
  have hlen : ws.length = 4096 := by
    have := TwoPermutationPrototype.PackedOpening.mapM_support _ _ ws hws; simpa using this.1
  let u := BFirstPairs.leafBlockDet o m s ws
  have lf := BFirstPairs.leafBlockDet_facts o m hm s ws hlen inv.x10 inv.x20
  have ps := postStep_spec o m hm (trivialLeaves u m) u lf.1 lf.2.1
    ((lf.2.2.2.2.2.1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x8)
    ((lf.2.2.2.2.2.1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x9)
    lf.2.2.2.2.1
    ((lf.2.2.2.2.2.1 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x17)
    lf.2.2.1 lf.2.2.2.1
    ((lf.2.2.2.2.2.1 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x21)
    ((lf.2.2.2.2.2.1 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x22)
    ((lf.2.2.2.2.2.1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x27)
    (trivialLeaves_ok u m)
  rw [ps.1 fuel, Functor.map_map]
  congr 1
  funext ⟨⟨ex, st, cycles, calls⟩, n⟩
  simp only [Function.comp_def, Execution.charge, Prod.mk.injEq, Execution.mk.injEq, true_and, and_true]
  omega

theorem postFacts (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState) (inv : LoopRegsB s m)
    (ws : List PairWord) (hlen : ws.length = 4096) :
    let latch := if m+1=2048 then 2 else 3
    Carry.Ready (m+1) (macroStep o m s ws) ∧
      (m+1≠2048 → DetRun o commitImg (BFirstPairs.leafBlockDet o m s ws) 25250
        ((macroStep o m s ws).setPC (cpc 142046)) 81698 8064) ∧
      DetRun o commitImg (BFirstPairs.leafBlockDet o m s ws) (25248+latch)
        (macroStep o m s ws) (81696+latch) 8064 := by
  let u := BFirstPairs.leafBlockDet o m s ws
  have lf := BFirstPairs.leafBlockDet_facts o m hm s ws hlen inv.x10 inv.x20
  have ps := postStep_spec o m hm (trivialLeaves u m) u lf.1 lf.2.1
    ((lf.2.2.2.2.2.1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x8)
    ((lf.2.2.2.2.2.1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x9)
    lf.2.2.2.2.1
    ((lf.2.2.2.2.2.1 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x17)
    lf.2.2.1 lf.2.2.2.1
    ((lf.2.2.2.2.2.1 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x21)
    ((lf.2.2.2.2.2.1 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x22)
    ((lf.2.2.2.2.2.1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x27)
    (trivialLeaves_ok u m)
  obtain ⟨t,cached,cut,rest⟩ := BPostorder.runPostorderWithCarry o m hm (trivialLeaves u m) u lf.1 lf.2.1
    ((lf.2.2.2.2.2.1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x8)
    ((lf.2.2.2.2.2.1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x9)
    lf.2.2.2.2.1
    ((lf.2.2.2.2.2.1 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x17)
    lf.2.2.1 lf.2.2.2.1
    ((lf.2.2.2.2.2.1 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x21)
    ((lf.2.2.2.2.2.1 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x22)
    ((lf.2.2.2.2.2.1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.x27)
    (trivialLeaves_ok u m)
  have eq : postStep o m u=t := detRun_unique ps.1 rest.1
  have early : m+1≠2048 → DetRun o commitImg u 25250
      ((postStep o m u).setPC (cpc 142046)) 81698 8064 := by
    intro more
    change DetRun o commitImg u 25250 ((postStep o m u).setPC (cpc 142046)) 81698 8064
    rw [eq]
    exact cut more
  refine ⟨?_,early,ps.1⟩
  change Carry.Ready (m+1) (postStep o m u)
  rw [eq,Carry.Ready,ite_eq_right (Nat.succ_ne_zero m)]
  exact cached

end CommitGolfCandidate.F64.BBottom
