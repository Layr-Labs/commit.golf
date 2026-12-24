import CommitGolfCandidate.D2BumpRegs
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
attribute [local irreducible] R4.DetRun R4.submission R4.listed R4.getOp
theorem increment (o : Oracle) (s : MachineState) (t : Nat) (bt:t<174762) (pos:s.pc=pcAt (tilePC t+1007)) (f:Fixed t s) :
    ∃ u,MRun o s (incrLength t) u (incrLength t) 0 ∧ u.pc=pcAt (tilePC t+1007+incrLength t) ∧ u.mem=s.mem ∧ Fixed (t+1) u := by
  obtain ⟨legal,site⟩:=bumps t bt
  obtain ⟨go,mem,ip⟩:=runSetup (tilePC t+1007) (rotate (wrap t)) o s pos legal site
  have len:(rotate (wrap t)).length=incrLength t:=by cases v:wrap t <;> simp [rotate,incrLength,v,bump]
  rw [len] at go ip
  have a:=known_header (rotate (wrap t)) (regValues t) s (List.all_eq_true.mp legal) (agrees_of_fixed f)
  exact ⟨_,go,ip,mem,fixed_of_agrees (fun q v h=>a q v ((bumpValues t q).trans h))⟩
end CommitGolfCandidate.RungD.Tile
