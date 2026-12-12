import CommitGolfCandidate.D2StageRegs
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Chained (Output)
open S5Machine (pcAt TreeState count scratchBase)
open S4.Machine (W)
def setupOps : List Instr := [.ADDI .x5 .x0 0,.ADDI .x11 .x0 96,.ADDI .x13 .x0 0,.LUI .x24 456,.SLLI .x24 .x24 12,.ADDI .x24 .x24 32]
def emptyRegs : S5Machine.KnownRegs | .x0=>some 0 | _=>none
private theorem setupProof : setupOps.all S5Machine.setupOp=true ∧ R4.listed 114652 setupOps=true ∧
    (∀ j:Fin 8,R4.hasOp (114658+j.val) (.SD .x24 .x0 (im (32+8*j.val)))=true) := by decide +kernel
theorem init (o : Oracle) (s : MachineState) (pc:s.pc=pcAt 114652) :
    ∃ u,Run o s u 14 14 0 ∧ u.pc=pcAt 114666 ∧ Mode u ∧
      ∀ a n,a+n≤scratchBase → readBuffer u a n=readBuffer s a n := by
  obtain ⟨legal,code,clear⟩:=setupProof
  obtain ⟨head,ip,mem⟩:=linear o s _ _ pc legal code
  let t:=setupOps.foldl execInstrBr s
  have known:S5Machine.Agrees emptyRegs s:=by intro q v eq;cases q <;> simp only [emptyRegs,Option.some.injEq,reduceCtorEq] at eq;subst v;rfl
  have full:=S5Machine.known_header _ _ _ (List.all_eq_true.mp legal) known
  have mode:Mode t:=⟨full .x5 _ rfl,full .x11 _ rfl,full .x13 _ rfl⟩
  have ptr:t.getReg .x24=W scratchBase:=full _ _ rfl
  have steps (n : Nat) (b:n≤8) : ∃ u,Run o t u n n 0 ∧ u.pc=pcAt (114658+n) ∧ Mode u ∧ u.getReg .x24=W scratchBase ∧
      ∀ a k,a+k≤scratchBase → readBuffer u a k=readBuffer t a k := by
    induction n with
    | zero=>exact ⟨t,S5Machine.runs_id .commit true o t,ip,mode,ptr,fun _ _ _=>rfl⟩
    | succ j ih=>
      obtain ⟨a,x,pa,ma,ra,fr⟩:=ih (by omega)
      let addr:=scratchBase+(32+8*j)
      have loc : a.getReg .x24+signExtend12 (im (32+8*j))=W addr:=by rw [ra];exact R4.add_signExtend12_ofNat_small _ _ (by omega)
      obtain ⟨y,pb,regs,mem⟩:=singleStore o a (114658+j) addr .x24 .x0 _ 0 pa (R4.hasOp_sound (clear ⟨j,by omega⟩)) loc rfl
        (by dsimp [addr,scratchBase];omega) (by change _≤2^36;dsimp [addr,scratchBase];omega)
      refine ⟨_,S5Machine.runs_comp x y,pb,ma.stable (fun q _ _ _=>regs q),(regs _).trans ra,?_⟩
      intro a0 k fit
      exact (S5Machine.read_congr_mem _ _ _ _ mem).trans ((S5Machine.read_after_store_outside _ addr 0 _ _ (by dsimp [addr,scratchBase];omega)
        (by dsimp [addr,scratchBase];omega) (fit.trans (by decide)) (Or.inl (by dsimp [addr];omega))).trans (fr _ _ fit))
  obtain ⟨u,tail,ep,done,_,fr⟩:=steps 8 le_rfl
  exact ⟨u,S5Machine.runs_comp head tail,ep,done,fun a n fit=>(fr _ _ fit).trans (S5Machine.read_congr_mem _ _ _ _ mem)⟩
theorem lowFrame {H base salt s u k} (tree:TreeState H base salt k s)
    (frame:∀ a n,a+n≤scratchBase → readBuffer u a n=readBuffer s a n) : TreeState H base salt k u := by
  refine ⟨?_,fun a n lo hi=>(frame _ _ hi).trans (tree.salts _ _ lo hi),tree.deep,?_⟩
  · intro h bound i bi;exact (frame _ _ ((S5Machine.parent_below_salts h i bi).trans (by decide))).trans (tree.nodes _ bound _ bi)
  · intro h p k pad;have hi:=S5Machine.padValid _ _ _ pad;obtain ⟨a,b⟩:=tree.pads _ _ _ pad
    change _+32≤5905584160 at hi
    exact ⟨(frame _ _ (by unfold scratchBase;omega)).trans a,fun ok=>(frame _ _ (by unfold scratchBase;omega)).trans (b ok)⟩
end CommitGolfCandidate.RungD.Stream
