import CommitGolfCandidate.S16LatchSetup
namespace CommitGolfCandidate.S16.Fusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
attribute [local irreducible] execute readBuffer DetRun R4.submission
private theorem atLimit (t : Nat) (fits : t<4707) :
    (Z (4224*(t+1)+5070452864)≠Z tripLimit) ↔ decide (t+1<4707)=true :=
  (by decide +kernel : ∀ i : Fin 4707, (Z (4224*(i.val+1)+5070452864)≠Z tripLimit) ↔ decide (i.val+1<4707)=true) ⟨t,fits⟩

private theorem encodingTarget :
    pcAt 145758+signExtend21 (BitVec.ofInt 21 (4*(131153-145758 : Int)))=pcAt 131153 := by decide +kernel
theorem latch (o : Oracle) (s : MachineState) (t : Nat) (fits : t<4707) (entry : s.pc=pcAt 145753)
    (cursor : agrees t (before 132) s) :
    let k:=if t+1<4707 then 6 else 5
    ∃ u, MRun o s k u k 0 ∧ u.pc=pcAt (branchPC (t+1)) ∧ u.mem=s.mem ∧ agrees (t+1) (before 0) u := by
  obtain ⟨_,test,jump⟩:=latchEncoding
  obtain ⟨u,run,pc,mem,nextRegs⟩:=afterMoves o s t entry cursor
  have dst := nextRegs .x22 (Z (4224*(t+1)+5070452864)) (by rfl)
  have lim := nextRegs .x20 (Z tripLimit) (by change some (Z (0*(t+1)+tripLimit))=some _;rw [Nat.zero_mul,Nat.zero_add])
  have decision : (u.getReg .x22≠u.getReg .x20) ↔ decide (t+1<4707)=true := by rw [dst,lim];exact atLimit t fits
  obtain ⟨v,go,vp,vm,regs⟩:=S16.farBranch o u 145757 131153 .x22 .x20 _ pc (hasOp_sound test) (hasOp_sound jump) encodingTarget _ decision
  have stay : agrees (t+1) (before 0) v:=fun q val h=>(regs q).trans (nextRegs q val h)
  have whole : MRun o s (4+(if decide (t+1<4707) then 2 else 1)) v (4+(if decide (t+1<4707) then 2 else 1)) 0 := run.trans go
  have endPC : v.pc=pcAt (branchPC (t+1)):=by simpa only [branchPC,decide_eq_true_eq] using vp
  have price : (4+(if decide (t+1<4707) then 2 else 1))=(if t+1<4707 then 6 else 5) := by
    by_cases more:t+1<4707 <;> simp [more]
  exact ⟨v, (congrArg (fun n=>MRun o s n v n 0) price).mp whole,endPC,vm.trans mem,stay⟩
end CommitGolfCandidate.S16.Fusion
