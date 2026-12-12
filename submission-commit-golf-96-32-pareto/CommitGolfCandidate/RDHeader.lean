import CommitGolfCandidate.D2Latch
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open Late (pcAt)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
def exitMaskOps : List Instr := [.LUI .x28 4,.ADDI .x28 .x28 4095]
private theorem exitMaskSites : exitMaskOps.all setupOp=true ∧ listed 109112 exitMaskOps=true ∧ exitMaskOps.length=2 ∧
    (∀ q : Reg, (exitMaskOps.foldl knownStep envRegs) q = if q=.x28 then some 16383 else envRegs q) := by
  refine ⟨?_,?_,?_,?_⟩ <;> first | decide +kernel | (intro q;cases q <;> decide +kernel)
theorem finish (o : Oracle) (s : MachineState) (ip:s.pc=pcAt 109112) (e:Env s) :
    ∃ u,MRun o s 2 u 2 0 ∧ u.pc=pcAt 109114 ∧ u.mem=s.mem ∧ Env u ∧ u.getReg .x28=16383 := by
  obtain ⟨v,site,len,h⟩:=exitMaskSites
  obtain ⟨go,mem,pos⟩:=runSetup _ exitMaskOps o s ip v site
  have a:=known_header _ _ _ (List.all_eq_true.mp v) (envOk e)
  rw [len] at go pos
  exact ⟨_,go,pos,mem,⟨a _ _ (h .x5),a _ _ (h .x13),a _ _ (h .x11),a _ _ (h .x26)⟩,a _ _ (h .x28)⟩
end CommitGolfCandidate.RungD.Tile
