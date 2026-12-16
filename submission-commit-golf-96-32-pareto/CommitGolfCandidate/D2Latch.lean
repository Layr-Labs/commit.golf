import CommitGolfCandidate.D2Increment
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 380000
attribute [local irreducible] R4.DetRun R4.submission R4.listed R4.getOp execute
def backCost (t : Nat) := if t%42=41 then (if t+1<174762 then 12 else 11) else 9
private theorem branchLoop (o : Oracle) (s : MachineState) (pc:s.pc=pcAt 124654) (live:s.getReg .x22≠s.getReg .x20) :
    ∃ u,MRun o s 2 u 2 0 ∧ u.pc=pcAt 81981 ∧ u.mem=s.mem ∧ ∀ q,u.getReg q=s.getReg q := by
  let a:=execInstrBr s (.BEQ .x22 .x20 8)
  have br:MRun o s 1 a 1 0:=DetRun.step1 (hasOp_sound loopSite.1 s pc) rfl
  have ip:a.pc=pcAt 124655:=by dsimp only [a,execInstrBr];simp only [beq_iff_eq,if_neg live];exact pc_step_idx s 124654 pc
  let u:=a.setPC (pcAt 81981)
  have jump:MRun o a 1 u 1 0:=by
    apply DetRun.step1 (hasOp_sound loopSite.2 a ip)
    change some (a.setPC (a.pc+_))=some u;rw [ip];rfl
  have eq:a=s.setPC (s.pc+4):=by simp only [a,execInstrBr,beq_iff_eq,if_neg live]
  exact ⟨u,br.trans jump,rfl,(by change a.mem=s.mem;rw [eq];rfl),fun q=>by change a.getReg q=s.getReg q;rw [eq];rfl⟩
private theorem branchDone (o : Oracle) (s : MachineState) (pc:s.pc=pcAt 124654) (done_:s.getReg .x22=s.getReg .x20) :
    ∃ u,MRun o s 1 u 1 0 ∧ u.pc=pcAt 124656 ∧ u.mem=s.mem ∧ ∀ q,u.getReg q=s.getReg q := by
  let a:=execInstrBr s (.BEQ .x22 .x20 8)
  have br:MRun o s 1 a 1 0:=DetRun.step1 (hasOp_sound loopSite.1 s pc) rfl
  have eq:a=s.setPC (s.pc+signExtend13 8):=by simp only [a,execInstrBr,beq_iff_eq,if_pos done_]
  refine ⟨a,br,?_,(by rw [eq];rfl),fun q=>by rw [eq];rfl⟩
  rw [eq];change s.pc+signExtend13 8=_;rw [pc];rfl
private theorem beforeEnd (n : Nat) (lt:n<4161) :
    Z (5351936320+2016*n)≠Z (5351936320+2016*4161) := by
  intro eq
  have m:=congrArg BitVec.toNat eq
  change (5351936320+2016*n)%2^64=(5351936320+2016*4161)%2^64 at m
  rw [Nat.mod_eq_of_lt (by omega : 5351936320+2016*n<2^64),Nat.mod_eq_of_lt (by decide : 5351936320+2016*4161<2^64)] at m
  omega
private theorem insideNext (t : Nat) (bt:t<174762) (mid:t%42≠41) : tilePC t+1007+9=tilePC (t+1) := by
  unfold tilePC
  have more:t+1<174762:=by omega
  have mod_: (t+1)%42=t%42+1:=by omega
  rw [if_pos bt,if_pos more,mod_];omega
theorem latch (o : Oracle) (s : MachineState) (t : Nat) (bt:t<174762) (pos:s.pc=pcAt (tilePC t+1007)) (f:Fixed t s) :
    ∃ u,MRun o s (backCost t) u (backCost t) 0 ∧ u.pc=pcAt (tilePC (t+1)) ∧ u.mem=s.mem ∧ Fixed (t+1) u := by
  obtain ⟨u,go,ip,mem,fx⟩:=increment o s t bt pos f
  by_cases edge:t%42=41
  · have len:incrLength t=10:=by simp [incrLength,wrap,edge]
    rw [len] at go ip
    have reached:tilePC t+1007+10=124654:=by simp only [tilePC,if_pos bt,edge]
    rw [reached] at ip
    have mod0:(t+1)%42=0:=by omega
    have dest:u.getReg .x22=Z (5351936320+2016*((t+1)/42)):=fx.origin .x22 ⟨.roots,0⟩ rfl
    by_cases more:t+1<174762
    · have ne:u.getReg .x22≠u.getReg .x20:=by rw [dest,fx.endPtr];exact beforeEnd _ (by omega)
      obtain ⟨v,back,pc',m,regs⟩:=branchLoop o u ip ne
      have target:tilePC (t+1)=81981:=by simp [tilePC,more,mod0]
      have bill:backCost t=12:=by simp [backCost,edge,more]
      rw [bill,target];exact ⟨v,go.trans back,pc',m.trans mem,fx.stable (fun q _=>regs q)⟩
    · have eq:u.getReg .x22=u.getReg .x20:=by rw [dest,fx.endPtr,show (t+1)/42=4161 by omega]
      obtain ⟨v,done_,pc',m,regs⟩:=branchDone o u ip eq
      have target:tilePC (t+1)=124656:=by simp [tilePC,more]
      have bill:backCost t=11:=by simp [backCost,edge,more]
      rw [bill,target];exact ⟨v,go.trans done_,pc',m.trans mem,fx.stable (fun q _=>regs q)⟩
  · have len:incrLength t=9:=by simp [incrLength,wrap,edge]
    rw [len] at go ip;rw [backCost,if_neg edge]
    exact ⟨u,go,ip.trans (congrArg pcAt (insideNext t bt edge)),mem,fx⟩
end CommitGolfCandidate.RungD.Tile
