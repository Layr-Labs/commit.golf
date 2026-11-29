import CommitGolfCandidate.RungARotExec
import CommitGolfCandidate.RungARotSites
import CommitGolfCandidate.RungAGroupMath
import CommitGolfCandidate.RungAGround
namespace CommitGolfCandidate.RungA.Rot
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late Kernel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
attribute [local irreducible] execute DetRun readBuffer
def Blank (s : MachineState) := ∀ j,j<32 → j∉writes → readBuffer s (32*j) 32=0
def Stored (o : Oracle) (m : Message) (r : Tape) (g : Nat) (s : MachineState) := ∀ i,i<g →
  readBuffer s (nodeAddress 4 i) 32=model o m r 4 i

structure State (o : Oracle) (m : Message) (r : Tape) (g : Nat) (s : MachineState) : Prop where
  env : Env s
  ground : Ground o m r s
  blank : Blank s
  roots : Stored o m r g s

def stateData (o : Oracle) (m : Message) (r : Tape) (g : Nat) (s : MachineState) : Data o :=
  ⟨rowValue o m r g,fun j=>readBuffer s (32*j) 32⟩

theorem prepare {o m r s} (c : Kernel.Layout) (start : State o m r c.group s) 
    (limit : c.limit=min 24 (16777216-24*c.group)) :
    Obs o (stateData o m r c.group s) c (initial writes) s := by
  refine ⟨start.env,?_,?_,fun _ bad=>by contradiction,fun _ bad=>by contradiction⟩
  · intro j fit
    have ok : 24*c.group+j<LENGTH:=by change 24*c.group+j<16777216;have:=c.gfit;omega
    have addr : address c (.leaf j)=finalRowAddress (24*c.group+j) := by
      dsimp [address,rowPtr,displacement,finalRowAddress];omega
    rw [addr];change readBuffer s _ 96=rowValue o m r c.group j
    rw [rowValue,dif_pos ok];exact start.ground.rows ⟨_,ok⟩
  · intro j bound
    by_cases h : j∈writes
    · simp only [initial,if_pos h,Data.eval,value,stateData]
    · exact (start.blank j bound h).trans (by simp only [initial,if_neg h,Data.eval,value])

theorem endBlanks (many : Bool) : ∀ j : Fin 32,j.val∉writes →
    ((if many then full else tailGroup).foldl update (initial writes)).cells j.val=.zero := by
  cases many <;> decide +kernel

theorem endGroup {o m r s t} (c : Kernel.Layout) (beg : State o m r c.group s)
    (valid : c.limit=min 24 (16777216-24*c.group)) (many : Bool)
    (fullOrTail : c.limit=if many then 24 else 16)
    (out : Obs o (stateData o m r c.group s) c ((if many then full else tailGroup).foldl update (initial writes)) t)
    (fr : Kernel.Frame c s t) :
    Ground o m r t ∧ Stored o m r (c.group+1) t ∧ Blank t := by
  have dest:=destBounds c
  have loc : location c .output=nodeAddress 4 c.group:=c.address
  have gfit : c.group<levelCount 4:=c.gfit
  have gaps : Gaps t := by
    intro h p k pg
    have st : tdAddress≤unusedSlotAddr h p k:=by unfold unusedSlotAddr rowAddress tdAddress;omega
    change 4294971424≤_ at st
    have en:=padValid _ _ _ pg
    exact (fr _ _ (by omega) (by change _≤5905584160 at en;omega) (by rw [loc];exact (node_pad 4 c.group h p k (by decide) gfit pg).symm)).trans (beg.ground.gaps h p k pg)
  refine ⟨beg.ground.kept (fun a n lo hi sep=>fr a n (by omega) hi (by unfold Apart;omega)) gaps,?_,?_⟩
  · intro i small
    by_cases eq : i=c.group
    · subst i
      have op : ((if many then full else tailGroup).foldl update (initial writes)).out=some (wanted c.limit 4 0) := by
        rw [fullOrTail];cases many
        · exact verifiedTail.2.1
        · exact verifiedFull.2.1
      have output:=out.out _ op
      rw [loc] at output
      apply output.trans
      simpa only [Data.eval,stateData,show scale 4=1 by decide,Nat.one_mul,Nat.add_zero] using
        evalWanted o m r c.group c.limit c.gfit valid (fun j=>readBuffer s (32*j) 32) 4 0 (by decide) (by decide)
    · have earlier : i<c.group:=by omega
      have b:=Upper.bounds 4 i le_rfl (by decide) (by omega)
      apply (fr _ _ (by omega) (by omega) (Or.inl ?_)).trans (beg.roots i earlier)
      rw [loc];change 5301604576+Late.gapOffset i+32≤5301604576+Late.gapOffset c.group;have:=gap_mono i c.group earlier;omega
  · intro j small skip
    have v:=out.scratch j small
    rw [endBlanks many ⟨j,small⟩ skip] at v
    exact v

def limit (g : Nat):=min 24 (16777216-24*g)
def context (tile lane : Nat) (fits : absGroup tile lane<699051) : Kernel.Layout :=
  ⟨absGroup tile lane,limit (absGroup tile lane),nodeAddress 4 (absGroup tile lane),0,fits,Nat.min_le_left ..,by decide,rfl⟩

theorem group (o : Oracle) (m : Message) (r : Tape) (s : MachineState)
    (n tile lane : Nat) (many : Bool) (fits : absGroup tile lane<699051) (low : lane<66)
    (fullOrTail : limit (absGroup tile lane)=if many then 24 else 16)
    (data : State o m r (absGroup tile lane) s) (regs : Regs tile (start lane) s) (pc : s.pc=pcAt n)
    (sites : listed n (codeAt lane (if many then full else tailGroup)))
    (allowed_ : ready lane (start lane) (if many then full else tailGroup)=true) :
    let ls:=if many then full else tailGroup
    let steps:=(codeAt lane ls).length
    let q:=if many then 39 else 28
    ∃ t,MRun o s steps t (steps+7*q) q ∧ t.pc=pcAt (n+steps) ∧ State o m r (absGroup tile lane+1) t ∧
      Regs tile (arrived lane (start lane) ls) t := by
  let c:=context tile lane fits
  let ls:=if many then full else tailGroup
  have safe : legal c.limit writes (initial writes) ls=true:=by
    change legal (limit (absGroup tile lane)) writes _ _=true
    rw [fullOrTail];cases many <;> first | exact verifiedFull.1 | exact verifiedTail.1
  obtain ⟨t,run,ip,fr,out,rt⟩:=runPlan tile lane low (show c.group=absGroup tile lane from rfl)
    ls (start lane) (initial writes) s n (prepare c data rfl) regs pc safe allowed_ sites
  obtain ⟨ground,roots,clean⟩:=endGroup c data rfl many fullOrTail out fr
  have q : queries ls=if many then 39 else 28:=by cases many <;> first | exact verifiedFull.2.2 | exact verifiedTail.2.2
  rw [q] at run
  exact ⟨t,run,ip,⟨out.env,ground,clean,roots⟩,rt⟩
end CommitGolfCandidate.RungA.Rot
