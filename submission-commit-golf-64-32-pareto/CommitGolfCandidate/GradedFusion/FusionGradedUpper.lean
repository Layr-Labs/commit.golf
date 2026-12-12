import CommitGolfCandidate.GradedReference.C9CUpper
import CommitGolfCandidate.GradedFusion.FusionTransfer
import CommitGolfCandidate.GradedFusion.FusionUpperEntry

namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedParent.C9 GradedTwoPermutation.RV64
open CommitGolfCandidate.F64
open TwoPermutationPrototype.Sampling
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
attribute [local irreducible] execute writeBits List.range List.mapM

def upperTrace (s : MachineState) : OracleComp World MachineState :=
  traceC 196606 262143 s >>= fun c => (laneC c 65537 >>= hC) >>= fun d =>
  hPhase d >>= fun e => traceC 254 255 e >>= fun f => laneC f 1 >>= endC

/-- The graded program from node 262,143, through the hardened heights and
    the last narrow lane, to the root epilogue. -/
theorem gradedUpper (s : MachineState) (regs : ReadyX s 262143 65536) :
    Step s 2140647 6077664 562431 (upperTrace s)
      (fun t => ParentRegs t 0 ∧ t.pc = 1052336 ∧ t.getReg .x8 = s.getReg .x8) := by
  refine Step.congr
    (n := segSteps 262143 196606 + ((6+(1+(1+1))) + ((6+(2+959270)) +
      (segSteps 255 254 + (6+(1+(1+(1+1))))))))
    (c := (segSteps 262143 196606 + 7*196606) + ((13+(1+(1+1))) + ((13+(2+3518246)) +
      ((segSteps 255 254 + 7*254) + (13+(1+(1+(1+1))))))))
    (q := 196606 + ((1+(0+(0+0))) + ((1+(0+365568)) + (254+(1+(0+(0+(0+0))))))))
    ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine (seg_run 65536 (by decide) 196606 262143 s (by decide) (by decide) (by decide) (by decide)
    (by decide) regs).bind (fun c hc => ?_)
  obtain ⟨rc,xc⟩ := hc
  refine (node_h c rc).bind (fun d hd => ?_)
  refine (hphase_runs c d hd).bind (fun e he => ?_)
  obtain ⟨re,xe⟩ := he
  refine (seg_run 0 (by decide) 254 255 e (by decide) (by decide) (by decide) (by decide) (by decide) re).bind
    (fun f hf => ?_)
  obtain ⟨rf,xf⟩ := hf
  refine (node_end f rf).mono (fun t ⟨rt,pt,xt⟩ => ⟨rt,pt,?_⟩)
  rw [xt,xf,xe,xc]

theorem gradedReady (o : Oracle) (msg : Message) (w : List (List PairWord)) (good : GoodDraws w) :
    ReadyX (upperState o msg w) 262143 65536 ∧ (upperState o msg w).getReg .x8 = 4294971392 := by
  obtain ⟨pc,x10,x12,x6,x18,x8,x9,x5,x11,x13,_⟩ := upperEntryContents o msg w good
  exact ⟨⟨⟨x10,x12,x5,x11,x13,x9⟩,pc,x18,x6⟩,x8⟩

/-- Exact upper execution on the frozen candidate, including root output and HALT. -/
theorem upperFinish (s : MachineState) (regs : ReadyX s 262143 65536) (output : s.getReg .x8 = 4294971392)
    (fuel : Nat) :
    execute trialCommit (2140658+fuel) s true =
      (do let final ← upperTrace s
          pure (⟨.success,rootPrefix final 10,6077675,562431⟩ : Execution)) := by
  rw [upperProgramEq _ s regs.pc true]
  change execute (GradedReferenceImage.submission.image .commit) _ _ _ = _
  rw [← packed_manifest_image,show 2140658+fuel = 2140647+(11+fuel) by omega,(gradedUpper s regs).1]
  apply bind_congr_of_forall_mem_support; intro t ht
  obtain ⟨r,p,x8⟩ := (gradedUpper s regs).2 t ht
  rw [execute_packed_root t p r.heap (x8.trans output)]
  simp [Execution.charge]

end GradedFusion
