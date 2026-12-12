import CommitGolfCandidate.GradedFusion.FusionBottom
import CommitGolfCandidate.GradedFusion.TrialFacts
import CommitGolfCandidate.F64Straight
import CommitGolfCandidate.F64Draws

namespace GradedFusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open TwoPermutationPrototype.RV64.C3P (cpc)
open TwoPermutationPrototype.Sampling
open GradedFusionTrial (handoffOps handoffWords handoffRegisters handoffDecodes)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
attribute [local irreducible] execute ArtifactEncoding.decode List.range List.mapM

def handoffSite (j : Nat) := if j<10 then 142047+j else 258576+(j-10)
def atUpper (s : MachineState) := handoffOps.foldl execInstrBr s

private theorem handoffCode : ∀ j : Fin 13,
    trialWord (handoffSite j.val) = BitVec.ofNat 32 handoffWords[j.val]! := by decide +kernel

private theorem handoffPath (s : MachineState) (p : s.pc = cpc 142047) (j : Fin 13) :
    (Straight.states s handoffOps j.val).pc = cpc (handoffSite j.val) := by
  obtain ⟨j,h⟩ := j
  interval_cases j <;> simp [Straight.states,handoffOps,handoffSite,List.take,execInstrBr,
    GradedFusionTrial.jumpOffset,p,cpc,MachineState.setPC] <;> decide

theorem handoffRun (o : Oracle) (s : MachineState) (p : s.pc = cpc 142047) :
    DetRun o trialCommit s 13 (atUpper s) 13 0 := by
  have run := Straight.linear o trialCommit s handoffOps (by
    intro j h
    change j < 13 at h
    let ix : Fin 13 := ⟨j,h⟩
    have bound : handoffSite j < 262071 := by unfold handoffSite; split <;> omega
    rw [trialFetch bound (handoffPath s p ix),handoffCode ix,(handoffDecodes ix).1]
    rw [List.getElem?_eq_getElem h,Option.getD_some])
    (by intro j h; change j < 13 at h; interval_cases j <;> rfl)
  exact run

noncomputable def upperState (o : Oracle) (m : Message) (w : List (List PairWord)) :=
  atUpper (BBottom.bottomState o m w)

/-- Real execution up to word 40,995 of the graded upper loop. Both private
    draws and independent public-call accounting are retained across the handoff. -/
theorem upperEntryRun (o : Oracle) (msg : Message) (fuel : Nat) :
    o.run (execute trialCommit (269840416+fuel) (CommitGolf.Artifact.submission.initialState .commit msg) true) =
      (pairDraws >>= fun w =>
        (fun p : Execution × Nat => (p.1.charge 1257861152 83623936,83623936+p.2)) <$>
          o.run (execute trialCommit fuel (upperState o msg w) true)) := by
  rw [show 269840416+fuel = 269840403+(13+fuel) by omega,bottomRun]
  apply bind_congr_of_forall_mem_support; intro w hw
  have post := bottomContents o msg w (pairDraws_good w hw)
  rw [handoffRun o _ post.next fuel,Functor.map_map]
  change _ <$> o.run (execute trialCommit fuel (upperState o msg w) true) = _
  apply congrArg (· <$> o.run (execute trialCommit fuel (upperState o msg w) true))
  funext ⟨⟨ex,st,cy,q⟩,z⟩
  simp [Execution.charge,← Nat.add_assoc]

/-- Register contract and exact inherited memory, including every hashed root
    and permutation reply, at the entry used by the graded lane. -/
theorem upperEntryContents (o : Oracle) (m : Message) (w : List (List PairWord)) (good : GoodDraws w) :
    let t := upperState o m w
    let salts := pairedSaltTape w.flatten
    t.pc = cpc 40995 ∧ t.getReg .x10 = GradedFusionTrial.heap (2*262143) ∧
    t.getReg .x12 = GradedFusionTrial.heap 262143 ∧ t.getReg .x6 = 16383 ∧
    t.getReg .x18 = GradedFusionTrial.heap 65536 ∧ t.getReg .x8 = rootBase ∧
    t.getReg .x9 = tdBase ∧ t.getReg .x5 = 0 ∧ t.getReg .x11 = 64 ∧ t.getReg .x13 = 0 ∧
    (∀ j < 2^18, readBuffer t (tdBase+32*(2^18+j)) 32 = heap referenceB o m salts (2^18+j)) ∧
    (∀ i : Index, readBuffer t (tdBase+replyOffset+200*i.val) 200 = reply o m salts i) ∧
    (∀ a, a < tdBytes →
      (a < 32*2^18 ∨ (32*(2^19+17) ≤ a ∧ a < replyOffset) ∨ replyOffset+200*LENGTH ≤ a) →
      readBuffer t (tdBase+a) 1 = 0) := by
  intro t salts
  let s := BBottom.bottomState o m w
  have post := bottomContents o m w good
  obtain ⟨ip,x10,x12,x6,x18,mem,x8,x9,x5,x11,x13⟩ := handoffRegisters s post.next post.tdPtr
  have reads (a n : Nat) : readBuffer t a n = readBuffer s a n :=
    read_buffer_memory_congr _ _ mem a n
  refine ⟨ip,x10,x12,x6,x18,x8.trans post.rootPtr,x9.trans post.tdPtr,x5.trans post.selector,
    x11.trans post.size,x13.trans post.kind,?_,?_,?_⟩
  · intro j h; rw [reads]; exact post.complete j h
  · intro i; rw [reads]; exact post.replies i
  · intro a h hz; rw [reads]; exact post.zero a h hz

end GradedFusion
