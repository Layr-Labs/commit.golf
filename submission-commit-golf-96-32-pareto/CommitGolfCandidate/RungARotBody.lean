import CommitGolfCandidate.RungARotPointers
namespace CommitGolfCandidate.RungA.Rot
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late Kernel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
attribute [local irreducible] execute readBuffer DetRun
structure BodyStep (o : Oracle) (d : Data o) (c : Kernel.Layout) (s t : MachineState) (n k q : Nat) (b : Bank) : Prop where
  run : MRun o s k t (k+7*q) q
  pc : t.pc=pcAt (n+k)
  stable : Stable s t
  frame : Kernel.Frame c s t
  live : Obs o d c b t

theorem callStep {o d c b s} (live : Obs o d c b s) (n : Nat) (pc : s.pc=pcAt n)
    (tile lane : Nat) (ring : Wheels) (regs : Regs tile ring s) (lo : lane<66)
    (grp : c.group=absGroup tile lane)
    (w : List Nat) (src : Source) (dst : Dest) (set sh : Bool)
    (wheelOK : CorrectWheel lane ring src) (allowed_ : allowed c.limit w b (.call src dst set sh)=true)
    (sites : listed n (body lane (.call src dst set sh))=true) :
    ∃ t,BodyStep o d c s t n ((body lane (.call src dst set sh)).length) 1 (b.put dst (b.word src sh)) := by
  have valid : ReadOK c sh src ∧ DestOK dst ∧ (set=false → b.ptr=some dst) := by
    cases src <;> cases dst <;> cases set <;> cases sh <;> simp [ReadOK,DestOK,allowed] at allowed_ ⊢ <;> tauto
  have source : SourceOK c src := by
    have h:=valid.1
    cases src with
    | leaf=>exact h.1
    | scratch=>exact h
  have db:=destBounds c
  have align : location c dst%8=0 ∧ location c dst+32≤MEMORY_BYTES := by
    cases dst with
    | output=>exact ⟨db.2.2,db.2.1.trans (by decide)⟩
    | scratch j=>have bound : j<32:=valid.2.1;dsimp [location,MEMORY_BYTES];omega
  have safe:=sourceBounds c src source
  have p0 : Site n (.ADDI .x10 (useSrc lane src) (useImm lane src)) := by
    have site:=listHere sites 0 (by cases set <;> cases sh <;> simp [body])
    cases src <;> cases set <;> simpa [Site,Here,body] using site
  have p1 (h : set=true) : Site (n+1) (.ADDI .x12 (dstReg dst) (outputImm lane dst)) := by
    subst set
    have site:=listHere sites 1 (by cases sh <;> simp [body])
    cases dst <;> simpa [Site,Here,body] using site
  let k:=if set then 2 else 1
  obtain ⟨u,p⟩:=assign o s n (location c dst) (address c src) (useSrc lane src) (dstReg dst)
    (useImm lane src) (outputImm lane dst) set pc (srcValue regs lane c grp src source wheelOK) (dstValue regs lane c lo grp dst valid.2.1)
    (by cases dst <;> simp [dstReg]) (fun h=>live.ptr dst (valid.2.2 h)) p0 p1
  have ecall : Site (n+k) .ECALL := by
    have site:=listHere sites k (by cases set <;> cases sh <;> simp [body,k])
    cases set <;> cases sh <;> simpa [Site,Here,body,k] using site
  have short (h : sh=true) : Site (n+k+1) (.SH .x12 .x0 30) := by
    subst sh
    have site:=listHere sites (k+1) (by cases set <;> simp [body,k])
    cases set <;> simpa [Site,Here,body,k,Nat.add_assoc] using site
  obtain ⟨t,put⟩:=hash o s u n k (address c src) (location c dst) live.env p _ rfl sh safe.1 align.1 safe.2 align.2 ecall short
  have used : (body lane (.call src dst set sh)).length=k+1+(if sh then 1 else 0) := by cases set <;> cases sh <;> rfl
  rw [used]
  obtain ⟨fr,env,rs,cs,out⟩:=storedFacts live dst valid.2.1 (b.word src sh)
    (put.result.trans (actualWord live src sh valid.1)) put.away put.stable
  exact ⟨t,put.run,put.pc,put.stable,fr,env,rs,cs,out,fun a mem=>by
    have eq : dst=a:=Option.some.inj (by cases dst <;> exact mem)
    subst a;exact put.ptr⟩

def WheelOK (lane : Nat) (w : Wheels) : Act→Prop | .call src ..=>CorrectWheel lane w src | .clear _=>True

theorem oneStep {o d c b s} (live : Obs o d c b s) (n : Nat) (pc : s.pc=pcAt n)
    (tile lane : Nat) (ring : Wheels) (regs : Regs tile ring s) (lo : lane<66)
    (grp : c.group=absGroup tile lane) (w : List Nat) (a : Act)
    (wheelOK : WheelOK lane ring a)
    (ok : allowed c.limit w b a=true) (sites : listed n (body lane a)=true) :
    ∃ t,BodyStep o d c s t n (body lane a).length a.queries (update b a) := by
  cases a with
  | call src dst set sh=>exact callStep live n pc tile lane ring regs lo grp w src dst set sh wheelOK ok sites
  | clear j=>
    have fit : j<32:=(show j∈w ∧ j<32 from of_decide_eq_true ok).2
    obtain ⟨t,run,ip,regs,away,stored⟩:=clearCell o s n j fit sites pc
    obtain ⟨fr,e,rs,cs,out⟩:=storedFacts live (.scratch j) fit .zero stored away (fun r _=>regs r)
    exact ⟨t,run,ip,fun r _=>regs r,fr,e,rs,cs,out,fun dst h=>(regs _).trans (live.ptr dst h)⟩

end CommitGolfCandidate.RungA.Rot
