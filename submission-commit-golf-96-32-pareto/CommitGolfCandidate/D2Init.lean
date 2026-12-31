import CommitGolfCandidate.D2StageRegs
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Chained (Output)
open S5Machine (pcAt TreeState count scratchBase)
open S4.Machine (W)
def setupOps : List Instr := [.LUI .x24 456,.SLLI .x24 .x24 12,.ADDI .x24 .x24 32]
def emptyRegs : S5Machine.KnownRegs | .x0 | .x5 | .x13=>some 0 | .x11=>some 96 | _=>none
-- The initial zeroes survive the lower layers. Only the scratch pointer needs setup.
private theorem setupProof : setupOps.all S5Machine.setupOp=true ∧ R4.listed 228095 setupOps=true ∧
    S5Machine.decoded 228098=some (.base (.JAL .x0 (S5Machine.disp21 228098 (entry 0)))) ∧
    pcAt 228098+signExtend21 (S5Machine.disp21 228098 (entry 0))=pcAt (entry 0) := by decide +kernel
theorem init (o : Oracle) (s : MachineState) (pc:s.pc=pcAt 228095) (md:Mode s)
    (cursors:s.getReg .x10=5364519328 ∧ s.getReg .x12=5366616480) (pristine:∀ a n,7650410528≤a → a+n≤7650410624 → readBuffer s a n=0) :
    ∃ u,Run o s u 4 4 0 ∧ u.pc=pcAt (entry 0) ∧ Mode u ∧ u.getReg .x24=W scratchBase ∧
      (u.getReg .x10=5364519328 ∧ u.getReg .x12=5366616480) ∧
      (∀ a n,a+n≤scratchBase → readBuffer u a n=readBuffer s a n) ∧
      readBuffer u (scratchBase+32) 32=0 ∧ readBuffer u (scratchBase+72) 24=0 := by
  obtain ⟨legal,code,jump,target⟩:=setupProof
  obtain ⟨head,ip,mem⟩:=linear o s _ _ pc legal code
  let t:=setupOps.foldl execInstrBr s
  have known:S5Machine.Agrees emptyRegs s:=by
    intro q v eq;cases q <;> simp only [emptyRegs,Option.some.injEq,reduceCtorEq] at eq
    all_goals subst v;first | rfl | exact md.compress | exact md.length | exact md.kind
  have full:=S5Machine.known_header _ _ _ (List.all_eq_true.mp legal) known
  have mode:Mode t:=⟨full .x5 _ rfl,full .x11 _ rfl,full .x13 _ rfl⟩
  have ptr:t.getReg .x24=W scratchBase:=full _ _ rfl
  have ep:t.pc=pcAt 228098:=ip
  have found:=S5Machine.decoded_site (by decide : 228098<261754) jump t ep
  let v:=t.setPC (pcAt (entry 0))
  have st:ordinaryStep t (.base (.JAL .x0 (S5Machine.disp21 228098 (entry 0))))=some v:=by
    change some (t.setPC (t.pc+signExtend21 _))=_;rw [ep,target]
  have go:Run o t v 1 1 0:=S5Machine.runs_step found st
  have frame (a n : Nat) : readBuffer v a n=readBuffer s a n:=S5Machine.read_congr_mem v s a n mem
  refine ⟨v,S5Machine.runs_comp head go,rfl,mode.stable (fun _ _ _ _=>rfl),ptr,⟨cursors.1,cursors.2⟩,
    fun a n _=>frame a n,?_,?_⟩
  · exact (frame (scratchBase+32) 32).trans (pristine _ _ (by decide) (by decide))
  · exact (frame (scratchBase+72) 24).trans (pristine _ _ (by decide) (by decide))
theorem lowFrame {H base salt s u k} (tree:TreeState H base salt k s)
    (frame:∀ a n,a+n≤scratchBase → readBuffer u a n=readBuffer s a n) : TreeState H base salt k u := by
  refine ⟨?_,fun a n lo hi=>(frame _ _ hi).trans (tree.salts _ _ lo hi),tree.deep,?_⟩
  · intro h bound i bi;exact (frame _ _ ((S5Machine.parent_below_salts h i bi).trans (by decide))).trans (tree.nodes _ bound _ bi)
  · intro h p k pad;have hi:=S5Machine.padValid _ _ _ pad;obtain ⟨a,b⟩:=tree.pads _ _ _ pad
    change _+32≤5905584160 at hi
    exact ⟨(frame _ _ (by unfold scratchBase;omega)).trans a,fun ok=>(frame _ _ (by unfold scratchBase;omega)).trans (b ok)⟩
end CommitGolfCandidate.RungD.Stream
