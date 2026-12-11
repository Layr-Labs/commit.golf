import CommitGolfCandidate.GradedFusion.FusionSeedSim
import CommitGolfCandidate.GradedFusion.FusionSeedResources
import CommitGolfCandidate.GradedFusion.FusionSplice

namespace GradedFusion.Opening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate CommitGolfCandidate.F64
open CommitGolfCandidate.F64.GradedRebuild (trialOpening)
open TwoPermutationPrototype.RV64.C3P (cpc)
open GradedParent.C8 (oCyc oLen)
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000
attribute [local irreducible] execute readBuffer ArtifactEncoding.decode

private theorem costOfCharge (e : Execution) (cy q calls cost : Nat) (len : Word)
    (h : (e.charge 1 0).exit=.success ∧ (e.charge 1 0).oracleCalls=calls ∧
      (e.charge 1 0).cycles=cost ∧ (e.charge 1 0).state.getReg .x11=len) :
    (e.charge cy q).exit=.success ∧ (e.charge cy q).oracleCalls=q+calls ∧
      (e.charge cy q).cycles+1=cy+cost ∧ (e.charge cy q).state.getReg .x11=len := by
  obtain ⟨a,b,c,d⟩ := h
  simp only [Execution.charge,Nat.zero_add] at a b c d ⊢
  exact ⟨a,by omega,by omega,d⟩

private theorem spaceForTail (ns cap budget cost : Nat) (space : ns+cap≤budget) (bound : cost≤cap) :
    budget=ns+(budget-ns) ∧ cost≤1+(budget-ns) := by omega

private theorem fromPrefix (o : Oracle) (v : TD) (P : Positions) (initial restored seed : MachineState)
    (ns cy q budget : Nat) (space : ns+7000000000 ≤ budget)
    (pre : DetRun o trialOpening initial ns restored cy q) (pc : restored.pc=cpc 1)
    (sim : GradedParent.C7.Sim seed (GradedParent.C8.oa0 v P)) (start : seed.pc.toNat=4096)
    (first : ∀ tail, execute referenceOpening (1+tail) seed true =
      (do let e ← execute referenceOpening tail restored true; pure (e.charge 1 0)))
    (p : Execution × Nat) (hit : p ∈ support (o.run (execute trialOpening budget initial true))) :
    p.1.exit=.success ∧ p.1.oracleCalls=q+P.card ∧ p.1.cycles+1=cy+oCyc P ∧
      p.1.state.getReg .x11=BitVec.ofNat 64 (oLen P) := by
  obtain ⟨splitFuel,enough⟩ := spaceForTail ns 7000000000 budget (oCyc P) space (GradedParent.C8.oCyc_le P)
  let tail := budget-ns
  have atSplit : p ∈ support (o.run (execute trialOpening (ns+tail) initial true)) :=
    (congrArg (fun n => p ∈ support (o.run (execute trialOpening n initial true))) splitFuel).mp hit
  obtain ⟨e,old,eq⟩ := spliceSupport o initial restored seed ns cy q tail pre pc (first tail) p atSplit
  have report := GradedParent.C8.fusion_opening_exec v P seed sim start (1+tail) enough (e.charge 1 0) old
  rw [eq]; exact costOfCharge e cy q P.card (oCyc P) _ report

private theorem openingRun (s : Submission) (td : BitVec (8*s.sizes.trapdoor)) (P : Positions) :
    s.run .opening (td,P)=execute (s.image .opening) (s.steps .opening) (s.initialState .opening (td,P)) true := rfl

private theorem physicalHit (o : Oracle) (td : TD) (P : Positions) (p : Execution × Nat)
    (hit : p ∈ support (o.run (CommitGolf.Artifact.submission.run .opening (td,P)))) :
    p ∈ support (o.run (execute trialOpening 17179934720 (init td P) true)) :=
  (congrArg (fun op => p ∈ support (o.run op)) (openingRun CommitGolf.Artifact.submission td P)).mp hit

private theorem batchSpace (k : Nat) (hk : k≤16777216) : 39+252*k+7000000000 ≤ 17179934720 := by omega

def extraOpeningCycles (P : Positions) := if P.card=0 then 3 else 38+689*P.card

theorem openingMeasured (o : Oracle) (td : TD) (P : Positions) (p : Execution × Nat)
    (hit : p ∈ support (o.run (CommitGolf.Artifact.submission.run .opening (td,P)))) :
    p.1.exit=.success ∧ p.1.oracleCalls=63*P.card ∧ p.1.cycles=oCyc P+extraOpeningCycles P ∧
      p.1.state.getReg .x11=BitVec.ofNat 64 (oLen P) := by
  have bound : P.card ≤ 16777216 := GradedParent.C8.cardO_le P
  have real := physicalHit o td P p hit
  by_cases zero : P.card=0
  · have no : (init td P).getReg .x16=0 := by change BitVec.ofNat 64 P.card=_; rw [zero]; rfl
    have same : emptyState (init td P) = donorHead (referenceInit td P) :=
      congrArg donorHead (sameInitial td P)
    have run := emptyEntry o (init td P) rfl no
    rw [same] at run
    obtain ⟨a,b,c,d⟩ := fromPrefix o td P (init td P) _ (referenceInit td P) 4 4 0 17179934720 (by decide)
      run rfl (GradedParent.C8.osim0 td P) rfl (originalFirst _ rfl) p real
    refine ⟨a,by omega,?_,d⟩
    simp only [extraOpeningCycles,ite_eq_left zero]; omega
  · obtain ⟨t,run,ok,pc,_,_⟩ := nonemptyPrefix o td P (by omega)
    obtain ⟨a,b,c,d⟩ := fromPrefix o (virtualTD t) P (init td P) (writerState t) (writerSeed (writerState t))
      (39+252*P.card) (39+689*P.card) (62*P.card) 17179934720 (batchSpace _ bound) run pc (seedSim o td P t ok) rfl
      (referenceFirst _ pc (writerPair o td P t ok)) p real
    refine ⟨a,by omega,?_,d⟩
    simp only [extraOpeningCycles,ite_eq_right zero]; omega

theorem openingResources (o : Oracle) (td : TD) (P : Positions) (p : Execution × Nat)
    (hit : p ∈ support (o.run (CommitGolf.Artifact.submission.run .opening (td,P)))) :
    p.1.exit=.success ∧ CommitGolf.Artifact.submission.openingSucceeded p.1=true ∧ p.1.oracleCalls ≤ OPEN_BUDGET P.card ∧
      (P.card=BATCH → p.1.cycles ≤ 140678 ∧ (CommitGolf.Artifact.submission.readProof p.1).length ≤ 66760) := by
  obtain ⟨exit,calls,cycles,len⟩ := openingMeasured o td P p hit
  have bytes := GradedParent.C8.oLen_le P
  have readLen : (p.1.state.getReg .x11).toNat = oLen P := by
    rw [len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have success : CommitGolf.Artifact.submission.openingSucceeded p.1=true := by
    simp only [Submission.openingSucceeded,exit,readLen]
    exact decide_eq_true bytes
  refine ⟨exit,success,?_,?_⟩
  · rw [calls]; change 63*P.card ≤ 100*P.card; omega
  · intro batch
    have time := GradedParent.C8.oCyc_batch P batch
    have size := GradedParent.C8.oLen_batch P batch
    have k : P.card=128 := batch
    constructor
    · rw [cycles,extraOpeningCycles,k,ite_eq_right (by decide : ¬ (128:Nat)=0)]; omega
    · simpa only [Submission.readProof,ite_eq_left success,List.length_map,List.length_range,readLen] using size

end GradedFusion.Opening
