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

private theorem macroStep_run (o : Oracle) (m : Nat) (hm : m < 2048) (s : MachineState) (inv : LoopRegsB s m) (fuel : Nat) :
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

private theorem initialCommitPC (s : Submission) (m : Message) :
    (s.initialState .commit m).pc = cpc 0 := rfl

private theorem addSetupCharge (x : ProbComp (Execution × Nat)) (a b q c k : Nat)
    (h : a+b=c) (calls : q=k) :
    (fun p : Execution × Nat => (p.1.charge a 0, p.2)) <$>
      ((fun p : Execution × Nat => (p.1.charge b q, q+p.2)) <$> x) =
      (do let (e,n) ← x; pure (e.charge c k,n+k)) := by
  rw [Functor.map_map, map_eq_bind_pure_comp]
  apply bind_congr
  intro ⟨⟨ex, st, cycles, count⟩, n⟩
  simp only [Function.comp_apply, Execution.charge, Nat.zero_add, ← Nat.add_assoc, h, calls, Nat.add_comm k n]

/-! ### Assembled `BottomLaw .B` -/

noncomputable def bottomLawB : BottomLaw .B referenceB machineB where
  state := bottomState
  post := fun o msg w gw => by
    have inv := memInv_all o msg w gw 2048 le_rfl
    have htake : w.take 2048 = w := List.take_of_length_le (by rw [gw.1])
    rw [htake] at inv
    have pr := inv.postRegs (by decide)
    refine ⟨?_, inv.regs.x8, inv.regs.x9, pr.1, pr.2.1, pr.2.2, inv.regs.x27,
      fun j hj => inv.roots j (by omega),
      fun i => inv.reps i.val i.isLt (by have := i.isLt; change i.val < 16777216 at this; omega),
      fun a ha hor => inv.zeros a ha (by simpa using hor)⟩
    change (macroStates o 0 (setupState msg) w).pc = cpc 142047
    exact inv.regs.pc
  run := fun o msg fuel => by
    change o.run (execute commitImg (Rung.B.cutSteps + fuel) (machineB.initialState .commit msg) true) = _
    have count : Rung.B.cutSteps = 20 + remSteps 2048 := by norm_num [Rung.cutSteps, Rung.setup, remSteps]
    rw [show Rung.B.cutSteps + fuel = 20 + (remSteps 2048 + fuel) by rw [count, Nat.add_assoc],
        BEntry.executeSetup (machineB.initialState .commit msg) (initialCommitPC machineB msg)]
    change o.run (do let e ← execute commitImg (remSteps 2048 + fuel) (setupState msg) true
                     pure (e.charge 20 0)) = _
    rw [runCharge, macro_loop_run o (macroStep_run o) (fun m hm s inv ws hn => (macroStep_regs o m hm s inv ws hn).1)
      2048 0 rfl (by decide) (setupState msg) (setup_regs msg) fuel, map_bind]
    unfold pairDraws
    apply bind_congr
    intro w
    exact addSetupCharge (o.run (execute commitImg fuel (macroStates o 0 (setupState msg) w) true))
      20 (remCycles 2048) (40832*2048) Rung.B.cutCycles cutCalls
      (by norm_num [remCycles, Rung.cutCycles, Rung.setup]) (by norm_num [cutCalls])

end CommitGolfCandidate.F64.BBottom
