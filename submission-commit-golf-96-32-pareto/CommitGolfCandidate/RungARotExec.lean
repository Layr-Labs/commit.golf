import CommitGolfCandidate.RungARotBody
namespace CommitGolfCandidate.RungA.Rot
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late Kernel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
attribute [local irreducible] execute readBuffer DetRun

def movedW (w : Wheels) : Option Wheel→Wheels | none=>w | some k=>w.bump k

theorem move {o d c b s} (p : Obs o d c b s) (n tile : Nat) (w : Wheels) (m : Option Wheel)
    (r : Regs tile w s) (pc : s.pc=pcAt n) (site : listed n (moveOps m)) :
    ∃ u,MRun o s (moveOps m).length u (moveOps m).length 0 ∧ u.pc=pcAt (n+(moveOps m).length) ∧
      u.mem=s.mem ∧ Obs o d c b u ∧ Regs tile (movedW w m) u := by
  cases m with
  | none=>exact ⟨s,DetRun.refl o (R4.submission.image .commit) s,pc,rfl,p,r⟩
  | some k=>
    have enc : Site n (.ADD k.reg k.reg .x25):=by simpa [Here,Site,moveOps] using listHere site 0 (by simp [moveOps])
    obtain ⟨u,go,ip,mem,f,keep⟩:=bumpRun o s n tile w k r pc enc
    have env : Env u:=⟨(keep _ (by cases k <;> decide)).trans p.env.mode,(keep _ (by cases k <;> decide)).trans p.env.kind,
      (keep _ (by cases k <;> decide)).trans p.env.width,(keep _ (by cases k <;> decide)).trans p.env.root⟩
    exact ⟨u,go,ip,mem,p.moved mem env (keep _ (by cases k <;> decide)),f⟩

def priced (n q : Nat) := n+7*q
theorem runPlan {o d c} (tile lane : Nat) (low : lane<66) (g : c.group=absGroup tile lane)
    (as_ : List Act) (w : Wheels) (b : Bank) (s : MachineState) (n : Nat)
    (data : Obs o d c b s) (regs : Regs tile w s) (pc : s.pc=pcAt n)
    (can : legal c.limit writes b as_=true) (active_ : ready lane w as_=true)
    (sites : listed n (programOps lane w as_)) :
    let ops:=programOps lane w as_
    ∃ t,MRun o s ops.length t (priced ops.length (queries as_)) (queries as_) ∧ t.pc=pcAt (n+ops.length) ∧
      Kernel.Frame c s t ∧ Obs o d c (as_.foldl update b) t ∧ Regs tile (arrived lane w as_) t := by
  induction as_ generalizing w b s n with
  | nil=>exact ⟨s,DetRun.refl o (R4.submission.image .commit) s,pc,fun _ _ _ _ _=>rfl,data,regs⟩
  | cons a xs ih=>
    let m:=bump lane w a
    let w':=after lane w a
    let start:=moveOps m
    let ops:=body lane a
    let tailOps:=programOps lane w' xs
    obtain ⟨ok,tailOK⟩:=Bool.and_eq_true_iff.mp can
    obtain ⟨f,fe⟩:=Bool.and_eq_true_iff.mp active_
    change listed n ((start++ops)++tailOps)=true at sites
    obtain ⟨h12,h3⟩:=listed_take sites;obtain ⟨h1,h2⟩:=listed_take h12
    obtain ⟨u,first,ip,um,ud,ur⟩:=move data n tile w m regs pc h1
    change Regs tile w' u at ur
    have valid : WheelOK lane w' a := by
      cases a with
      | clear=>trivial
      | call src dst wr sh=>
        cases src with
        | scratch=>trivial
        | leaf j=>change w'.get (wheel (window lane j))=window lane j;exact of_decide_eq_true f
    obtain ⟨v,bodyRun⟩:=oneStep ud (n+start.length) ip tile lane w' ur low g writes a valid ok h2
    have ip3 : v.pc=pcAt (n+(start++ops).length):=by simpa only [List.length_append,Nat.add_assoc] using bodyRun.pc
    obtain ⟨t,last,tp,fr,out,rt⟩:=ih w' (update b a) v _ bodyRun.live (ur.stable bodyRun.stable) ip3 tailOK fe h3
    have joined:=(first.trans bodyRun.run).trans last
    change MRun o s (start.length+ops.length+tailOps.length) t (start.length+(ops.length+7*a.queries)+priced tailOps.length (queries xs)) (0+a.queries+queries xs) at joined
    change ∃ t,MRun o s ((start++ops)++tailOps).length t (priced ((start++ops)++tailOps).length (a.queries+queries xs)) (a.queries+queries xs) ∧ _
    simp only [List.length_append,priced,Nat.mul_add,Nat.zero_add] at joined ⊢
    refine ⟨t,?_,?_,?_,out,rt⟩
    · convert joined using 1 <;> omega
    · simpa only [programOps,List.length_append,Nat.add_assoc] using tp
    · intro addr bytes lo hi sep
      exact (fr addr bytes lo hi sep).trans ((bodyRun.frame addr bytes lo hi sep).trans (readBuffer_of_mem_eq um _ _))
end CommitGolfCandidate.RungA.Rot
