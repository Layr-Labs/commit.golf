import CommitGolfCandidate.S16WriteField
import CommitGolfCandidate.S16Output
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W Moved Safe Code)
open Late (pcAt)
open R4b (imm12)
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] readBuffer RungA.DetRun
def pairOps (j : Nat) (base : Reg := .x6) : List Instr := [.LD .x28 base (imm12 (8*j)),.SD .x19 .x28 (imm12 (8*j))]
def PairSites (p n : Nat) (base : Reg := .x6) := p+2*n<1570 ∧ ∀ j : Fin n,S4.Machine.listed .opening (p+2*j.val) (pairOps j base)
instance (p n : Nat) (base : Reg) : Decidable (PairSites p n base) := inferInstanceAs (Decidable (_ ∧ _))
theorem inlinePair (base : Reg) (o : Oracle) (s : MachineState) (p a d j : Nat) (small:j<4) (pc : s.pc=pcAt p)
    (space : p+2≤1570) (site : S4.Machine.listed .opening p (pairOps j base))
    (src : s.getReg base=W a) (dst : s.getReg .x19=W d)
    (safeA : Safe (a+8*j) 8) (safeD : Safe (d+8*j) 8) :
    ∃ t,RungA.DetRun o RungA.image s 2 t 2 0 ∧ t.pc=pcAt (p+2) ∧
      Moved s t (a+8*j) (d+8*j) 8 ∧ ∀ r,r≠.x28 → t.getReg r=s.getReg r := by
  let x:=a+8*j;let y:=d+8*j
  let val:=s.getMem (W x)
  let u:=(s.setReg .x28 val).setPC (s.pc+4)
  have sr:=R4b.justLoad s .x28 base (8*j) x (R4b.smallAddr s _ _ _ src (by omega)) safeA
  have dp : u.getReg .x19=W d:=dst
  obtain ⟨tail,_⟩:=R4b.writeWord u .x19 .x28 (8*j) y (R4b.smallAddr _ _ _ _ dp (by omega)) safeD
  let t:=(u.setMem (W y) (u.getReg .x28)).setPC (u.pc+4)
  have seq:=sr.append tail
  obtain ⟨run,ip⟩:=seq.exec p pc space (S4.Machine.matchesListed site)
  refine ⟨t,RungA.liftRun o run,ip,(S4.Machine.Width.moved .dword s x y safeA safeD).congr rfl rfl,?_⟩
  intro q ne;change (s.setReg .x28 val).getReg q=s.getReg q
  exact MachineState.getReg_setReg_ne _ _ _ _ ne.symm

theorem inlineWords (base : Reg) (other : base ≠ .x28) (o : Oracle) (s : MachineState) (p a d n : Nat) (count:n≤4) (site : PairSites p n base)
    (pc : s.pc=pcAt p) (src : s.getReg base=W a) (dst : s.getReg .x19=W d)
    (al : a%8=0 ∧ d%8=0) (sa : a+8*n≤MEMORY_BYTES) (sd : d+8*n≤MEMORY_BYTES) (sep:a+8*n≤d) :
    ∃ t,RungA.DetRun o RungA.image s (2*n) t (2*n) 0 ∧ t.pc=pcAt (p+2*n) ∧ Moved s t a d (8*n) ∧
      ∀ r,r≠.x28 → t.getReg r=s.getReg r := by
  have bank (k : Nat) (fit : k≤n) : ∃ t,RungA.DetRun o RungA.image s (2*k) t (2*k) 0 ∧ t.pc=pcAt (p+2*k) ∧
      Moved s t a d (8*k) ∧ ∀ r,r≠.x28 → t.getReg r=s.getReg r := by
    induction k with
    | zero=>exact ⟨s,RungA.DetRun.refl o RungA.image s,pc,Moved.empty s a d,fun _ _=>rfl⟩
    | succ k ih=>
      obtain ⟨u,pre,up,move,keep⟩:=ih (by omega)
      obtain ⟨v,next,vp,out,reg⟩:=inlinePair base o u _ a d k (by omega) up (by have:=site.1;omega) (site.2 ⟨k,by omega⟩)
        ((keep _ other).trans src) ((keep _ (by decide)).trans dst) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
      have joined:=pre.trans next
      have copied:=move.append out (by dsimp [MEMORY_BYTES] at sa;omega) (Or.inl (by omega))
      exact ⟨v,joined,vp.trans (congrArg pcAt (by omega)),copied,fun q ne=>(reg q ne).trans (keep q ne)⟩
  exact bank n le_rfl
end CommitGolfCandidate.S16.Open
