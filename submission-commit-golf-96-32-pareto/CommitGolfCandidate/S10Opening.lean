import CommitGolfCandidate.S10Loop
import CommitGolfCandidate.S10Finish
set_option Elab.async false
set_option maxRecDepth 12000
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Machine (W Runs proofBase)
open Late (Levels SaltTape)

private theorem startCap (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (s : MachineState)
    (pc : s.pc=pcAt 46859) (frame : Frame td ps tree salt 2 0 s) :
    ∃ t,Runs .opening s t 2 2 ∧ t.pc=pcAt 46861 ∧ CapFrame td ps tree salt 0 t := by
  have ag : HAgree capMap s:=by
    intro r v h;cases r <;> cases h
    · exact frame.consts .x5 _ rfl
    · exact frame.consts .x16 _ rfl
  obtain ⟨t,run,ip,regs,mem,keep⟩:=runHeader 46859 2 s _ capInit pc ag capInitFacts (by decide)
  have saved (r : Reg) (ne : r≠.x28):=keep r (capUnwritten _ ne)
  refine ⟨t,run,ip,⟨(saved _ (by decide)).trans frame.out,regs _ _ capConst,(saved _ (by decide)).trans frame.flagBase,
    ?_,?_,?_,?_⟩⟩
  · intro q lo hi;exact (mem _ (by unfold Machine.valueBase at hi;omega) (Or.inr (by unfold tdBase at lo;omega))).trans (frame.sources q lo hi)
  · exact tableOfBytes frame.table (fun a lo hi=>mem _ (by unfold capBase tableBase at hi;omega) (Or.inr (by unfold capBase tableBase at lo;omega)))
  · intro q h;exact (mem _ (by omega) (Or.inl (by omega))).trans (frame.flags q h)
  · intro g;refine ⟨fun j hj=>?_,fun nz=>False.elim (nz rfl)⟩
    unfold outBit;rw [mem _ (by change j<515328 at hj;unfold proofBase;omega) (Or.inr (by unfold proofBase;omega))]
    exact (frame.cursor g).filled j hj

private theorem pricedPath {s t : MachineState} {p n cy : Nat} {ops : List Instr}
    (h : Straight s ops t) (pc : s.pc=pcAt p) (shape : ops.length=n ∧ clocks ops=cy ∧ Machine.Matches .opening p ops)
    (len : p+n≤Machine.Code.opening.count) : Runs .opening s t n cy ∧ t.pc=pcAt (p+n) := by
  obtain ⟨run,ip⟩:=h.exec p pc (by omega) shape.2.2
  rw [shape.1,shape.2.1] at run;rw [shape.1] at ip;exact ⟨run,ip⟩

private theorem capRun (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape)
    (agreement : Storage td tree salt) (batch : ps.card=128) (u : MachineState)
    (capPC : u.pc=pcAt 46859) (marked : Frame td ps tree salt 2 0 u) :
    ∃ w,Runs .opening u w 3775 3775 ∧ w.pc=pcAt 50634 ∧ CapFrame td ps tree salt 171 w := by
  obtain ⟨v,init,start,cap⟩:=startCap td ps tree salt u capPC marked
  obtain ⟨w,walk,endState⟩:=capWalk td ps tree salt agreement batch v cap
  obtain ⟨last,endPC⟩:=pricedPath (p:=46861) (n:=3773) (cy:=3773) walk start capShape (by decide)
  exact ⟨w,init.trans last,endPC,endState⟩

private theorem fullPath (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape)
    (agreement : Storage td tree salt) (batch : ps.card=128)
    (s0 : MachineState) (ready : S4.Open.ReadyAtOne td ps s0) :
    ∃ w,Runs .opening s0 w 52967 53735 ∧ w.pc=pcAt 50634 ∧ CapFrame td ps tree salt 171 w := by
  obtain ⟨s,firstPart,ip,rows⟩:=enter td ps batch tree salt s0 ready
  obtain ⟨u,mid,capPC,marked⟩:=runTiles td ps tree salt agreement batch s ip rows
  obtain ⟨w,last,endPC,frame⟩:=capRun td ps tree salt agreement batch u capPC marked
  exact ⟨w,(firstPart.trans mid).trans last,endPC,frame⟩

attribute [local irreducible] execute List.range S5.encode S5.opening
theorem batchResumed (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape)
    (agreement : Storage td tree salt) (batch : ps.card=BATCH) (s0 : MachineState)
    (ready : S4.Open.ReadyAtOne td ps s0) (fuel : Nat) (enough : 52973≤fuel) :
    ∃ e : Execution,execute Machine.Code.opening.image fuel s0 true=pure e ∧ e.exit=.success ∧
      Artifact.submission.openingSucceeded e=true ∧ e.oracleCalls=0 ∧ e.cycles=53741 ∧
      (Good tree salt ps → Artifact.submission.readProof e=S5.opening tree salt ps) := by
  obtain ⟨w,run,endPC,endState⟩:=fullPath td ps tree salt agreement batch s0 ready
  let slack:=fuel-52973
  obtain ⟨z,stop,len,bytes⟩:=finish td ps tree salt batch w endPC endState slack
  let e : Execution:=⟨.success,z,53741,0⟩
  refine ⟨e,?_,rfl,?_,rfl,rfl,fun g=>returned td ps tree salt batch z len _ (bytes g)⟩
  · rw [show fuel=(slack+6)+52967 by dsimp [slack];omega,run (slack+6) true,stop,pure_bind];rfl
  · change (true && decide ((z.getReg .x11).toNat≤17179869184))=true;rw [len];decide

end CommitGolfCandidate.S10
