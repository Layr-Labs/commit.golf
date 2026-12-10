import CommitGolfCandidate.S16TernaryLookup
import CommitGolfCandidate.S16Emit
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine.Open (PeerSite)
open R4b (alu aluGet aluKeep)
open S4.Machine (W Moved Safe)
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 500000
attribute [local irreducible] readBuffer RungA.DetRun
theorem liftCalc (o : Oracle) {s t n c} (law : Machine.Open.Runs s t n c) : RungA.DetRun o RungA.image s n t c 0 := by
  unfold RungA.DetRun;intro k
  have ordinary : execute RungA.image (k+n) s true=(do let e←execute RungA.image k t true;pure (e.charge c 0)):=law k
  rw [Nat.add_comm n k,ordinary]
  have same : (do let e←execute RungA.image k t true;pure (e.charge c 0))=(fun e : Execution=>e.charge c 0) <$> execute RungA.image k t true := by rw [map_eq_bind_pure_comp];rfl
  rw [same,oracle_run_map];simp only [Nat.zero_add]

def peerSite (batch second : Bool) : PeerSite := if batch then if second then .batchSecond else .batchFirst
  else if second then .normalSecond else .normalFirst
def peerEnd (b : Bool) := if b then 8 else 13
def peerSteps (b : Bool) := if b then 17 else 13
def peerCycles (b : Bool) := if b then 20 else 16
def bodyPC (b second : Bool) (h : Fin 6) := (peerSite b second).pc h
def PeerEncoding (b second : Bool) (h : Fin 6) : Prop :=
  let p:=bodyPC b second h
  if b then S4.Machine.stands .opening (p+4) (.ADDI .x15 .x7 0)=true ∧ emitSites true (p+5) 4 ∧
    S4.Machine.stands .opening (p+7) (.ADDI .x7 .x15 0)=true else emitSites false (p+4) 4
instance (b j : Bool) (h : Fin 6) : Decidable (PeerEncoding b j h) := by unfold PeerEncoding;cases b <;> infer_instance
theorem peerSites (b j : Bool) (h : Fin 6) : PeerEncoding b j h :=by revert b j h;decide +kernel
def peerOther (q : Reg) := saved q ∧ q≠.x6 ∧ q≠.x7 ∧ q≠.x15
private theorem other_ne {q} (h : peerOther q) (b j : Bool) : q≠(peerSite b j).target := by
  cases b <;> cases j <;> simp only [peerSite,ite_true,Bool.false_eq_true,ite_false,PeerSite.target]
  all_goals first | exact h.2.1 | (intro e;subst q;exact h.1.1 (by decide))

structure PeerResult (b : Bool) (s t : MachineState) (p a d digit : Nat) : Prop where
  pc : t.pc=pcAt (p+peerEnd b)
  out : t.getReg .x19=W (d+32)
  lane : t.getReg .x7=W digit
  held : b=true → t.getReg .x23=0
  count : b=true → t.getReg .x24=0
  moved : Moved s t a d 32
  other : ∀ q,peerOther q → t.getReg q=s.getReg q

theorem emitPeer (o : Oracle) (b second : Bool) (h : Fin 6) (s : MachineState) (group lane d : Nat)
    (pc : s.pc=pcAt (bodyPC b second h)) (ptr:s.getReg .x4=W group) (digit:s.getReg .x7=W lane) (small:lane<3)
    (three:s.getReg .x25=3) (dst:s.getReg .x19=W d) (buffer:b=true → s.getReg .x23=0 ∧ s.getReg .x24=0 ∧ s.getReg .x27=64)
    (al:group%8=0 ∧ d%8=0) (sa:group+96≤d) (sd:d+32≤MEMORY_BYTES) :
    let next:=(lane+1)%3
    ∃ t,RungA.DetRun o RungA.image s (peerSteps b) t (peerCycles b) 0 ∧ PeerResult b s t (bodyPC b second h) (group+32*next) d next := by
  let p:=bodyPC b second h
  let site:=peerSite b second
  let a:=group+32*((lane+1)%3)
  let u:=Machine.Open.evaluated site.ops s
  obtain ⟨math,up,mem,next,src,keep⟩:=Machine.Open.peer_lookup s site h group lane pc ptr digit small three
  have addressRun:=liftCalc o math
  have safeSrc:a+32≤d:=by dsimp [a];omega
  have align:a%8=0 ∧ d%8=0:=by dsimp [a];omega
  have keeps (q : Reg) (hq:peerOther q) : u.getReg q=s.getReg q :=
    keep q hq.2.2.1 hq.2.1 (other_ne hq b second)
  have holds (q : Reg) (skip : q≠.x7 ∧ q≠.x6 ∧ q≠.x10) : u.getReg q=s.getReg q := by
    apply keep q skip.1 skip.2.1;cases b <;> cases second <;> first | exact skip.2.1 | exact skip.2.2
  have dest : u.getReg .x19=W d := (holds _ (by decide)).trans dst
  have enc:=peerSites b second h
  cases b with
  | false=>
    have source : u.getReg .x6=W a := by cases second <;> exact src
    obtain ⟨t,push,out⟩:=emit o false (p+4) 4 a d u up enc (by decide) source dest (by simp) align (safeSrc.trans (by omega)) sd safeSrc
    refine ⟨t,addressRun.trans push,⟨out.pc,out.dst,(out.stable .x7 (by unfold saved Machine.Writer.stable;decide)).trans next,
      by simp,by simp,out.moved.congr mem.symm rfl,fun q hq=>(out.stable q hq.1).trans (keeps q hq)⟩⟩
  | true=>
    obtain ⟨saves,siteOK,restores⟩:=enc
    have bound:p+8≤1570:=(by decide +kernel : ∀ j : Bool,∀ h : Fin 6,bodyPC true j h+8≤1570) second h
    let v:=alu u .x15 (W ((lane+1)%3))
    obtain ⟨save,vp⟩:=addI o u (p+4) .x15 .x7 0 _ (by omega) up saves ((BitVec.add_zero _).trans next)
    have source : u.getReg .x10=W a:=by cases second <;> exact src
    have eq (q : Reg) (ne:q≠.x15) : v.getReg q=u.getReg q:=aluKeep _ _ _ _ ne.symm
    obtain ⟨w,push,out⟩:=emit o true (p+5) 4 a d v vp siteOK (by decide) ((eq _ (by decide)).trans source)
      ((eq _ (by decide)).trans dest) (fun _=>by obtain ⟨a,b,c⟩:=buffer rfl;exact ⟨(eq _ (by decide)).trans ((holds _ (by decide)).trans a),
        (eq _ (by decide)).trans ((holds _ (by decide)).trans b),(eq _ (by decide)).trans ((holds _ (by decide)).trans c)⟩)
      align (safeSrc.trans (by omega)) sd safeSrc
    let t:=alu w .x7 (W ((lane+1)%3))
    have number : w.getReg .x15=W ((lane+1)%3) := (out.stable .x15 (by unfold saved Machine.Writer.stable;decide)).trans (aluGet _ _ _ (by decide))
    obtain ⟨restore,tp⟩:=addI o w (p+7) .x7 .x15 0 _ (by omega) out.pc restores ((BitVec.add_zero _).trans number)
    have endReg (q : Reg) (ne:q≠.x7):t.getReg q=w.getReg q:=aluKeep _ _ _ _ ne.symm
    refine ⟨t,((addressRun.trans save).trans push).trans restore,⟨tp,(endReg _ (by decide)).trans out.dst,
      aluGet _ _ _ (by decide),fun _=>(endReg _ (by decide)).trans (out.held rfl),fun _=>(endReg _ (by decide)).trans (out.count rfl),
      out.moved.congr mem.symm rfl,fun q hq=>(endReg q hq.2.2.1).trans ((out.stable q hq.1).trans ((eq q hq.2.2.2).trans (keeps q hq)))⟩⟩
end CommitGolfCandidate.S16.Open
