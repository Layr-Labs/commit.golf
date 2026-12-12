import CommitGolfCandidate.Layout2Full

namespace TwoPermutationPrototype.GroupedOpening.Layout2V2
set_option Elab.async false
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening TwoPermutationPrototype.GroupedOpening.Layout2
open CommitGolfCandidate.Layout2Phase2 (bodyLen)
open TwoPermutationPrototype.GroupedOpening.Layout2F (Ready loopTrace loopSteps loopCycles loopCalls header2)
open CommitGolfCandidate.Layout2CapStage (CapStage frontierDigests dropped)
open QuartetOpening (proofLength)
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

theorem writer_calls (capRaw : List (BitVec 256) → List Byte)
    (cap : CapStage capRaw) (td : BitVec (8*actual.sizes.trapdoor)) (p : Positions) (z : Execution)
    (hit : z∈support (actual.run .opening (td,p))) :
    z.oracleCalls≤35*p.card := by
  by_cases empty : p.card=0
  · obtain ⟨out,run,ex,ok,calls,_⟩:=empty_result td p empty
    rw [run,support_pure,Set.mem_singleton_iff] at hit;subst z
    rw [calls];omega
  · have nz : 0<p.card := by omega
    rw [machine_run td p nz] at hit
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
    obtain ⟨s,pass,out,ran,rfl⟩:=hit
    have rd:=Layout2F.loop_post td p _ _ _ p.card 0 (Layout2F.header_valid td p nz).2 (by omega) pass
    obtain ⟨pre,st,cycles,body,cb,phys,_,_⟩:=body_result capRaw cap td p nz s s (by simpa using rd) (fun _ _ _ _ _ => rfl)
    rw [body,support_pure,Set.mem_singleton_iff] at ran;subst out
    exact (by change loopCalls p p.card 0+0 ≤ 35*p.card; have := Layout2F.loop_calls_bound p p.card 0;omega)

end TwoPermutationPrototype.GroupedOpening.Layout2V2
