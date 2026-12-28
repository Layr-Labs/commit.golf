import CommitGolfCandidate.D2BumpRegs
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
attribute [local irreducible] R4.DetRun R4.submission R4.listed R4.getOp
theorem increment (o : Oracle) (s : MachineState) (t : Nat) (bt : t < 174762)
    (pos : s.pc = pcAt (tilePC t + 1007)) (f : Fixed t s) (last : s.getReg .x10 = Z (5335159072+96*t) ∧ s.getReg .x12 = Z (5351936320+(96*(t/2)+32*(t%2)))) :
    ∃ u, MRun o s (incrLength t) u (incrLength t) 0 ∧ u.pc = pcAt (tilePC t + 1007 + incrLength t) ∧ u.mem = s.mem ∧ Fixed (t + 1) u := by
  obtain ⟨legal, site, len⟩ := bumps t bt
  obtain ⟨go, mem, ip⟩ := runSetup (tilePC t + 1007) (rotate (t % 126)) o s pos legal site
  rw [len] at go ip
  have init : Agrees (latchRegs t) s := by
    intro q v hv
    unfold latchRegs at hv
    split at hv
    · subst q; exact Option.some.inj hv ▸ last.1
    · split at hv
      · subst q; exact Option.some.inj hv ▸ last.2
      · exact agrees_of_fixed f q v hv
  have a := known_header (rotate (t % 126)) (latchRegs t) s (List.all_eq_true.mp legal) init
  exact ⟨_, go, ip, mem, fixed_of_agrees (fun q v h => a q v (bumpValues t q v h))⟩
end CommitGolfCandidate.RungD.Tile
