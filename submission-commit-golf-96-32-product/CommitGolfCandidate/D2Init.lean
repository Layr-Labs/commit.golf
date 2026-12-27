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
-- Scratch-window words cleared before the stream: offsets 32..56 and 72..88 (layer 0 stores its tag at 64).
def clearOff (j : Nat) : Nat := ([32,40,48,56,72,80,88] : List Nat)[j]?.getD 0
private theorem setupProof : setupOps.all S5Machine.setupOp=true ∧ R4.listed 250199 setupOps=true ∧
    S5Machine.decoded 250196=some (.base (.JAL .x0 (S5Machine.disp21 250196 250199))) ∧
    pcAt 250196+signExtend21 (S5Machine.disp21 250196 250199)=pcAt 250199 ∧
    (∀ j:Fin 7,R4.hasOp (250202+j.val) (.SD .x24 .x0 (im (clearOff j.val)))=true) ∧
    S5Machine.decoded 250209=some (.base (.JAL .x0 (S5Machine.disp21 250209 (entry 0)))) ∧
    pcAt 250209+signExtend21 (S5Machine.disp21 250209 (entry 0))=pcAt (entry 0) := by decide +kernel
private theorem clearFacts : ∀ k:Fin 7,32≤clearOff k.val ∧ clearOff k.val+8≤96 ∧ clearOff k.val%8=0 ∧
    ∀ m:Fin 7,m≠k → clearOff m.val≠clearOff k.val := by decide
theorem init (o : Oracle) (s : MachineState) (pc:s.pc=pcAt 250196) (md:Mode s) :
    ∃ u,Run o s u 12 12 0 ∧ u.pc=pcAt (entry 0) ∧ Mode u ∧ u.getReg .x24=W scratchBase ∧
      (∀ a n,a+n≤scratchBase → readBuffer u a n=readBuffer s a n) ∧
      readBuffer u (scratchBase+32) 32=0 ∧ readBuffer u (scratchBase+72) 24=0 := by
  obtain ⟨legal,code,j0,t0,clear,jump,target⟩:=setupProof
  have sb:scratchBase=7650410528:=rfl
  have f0:=S5Machine.decoded_site (by decide : 250196<261754) j0 s pc
  have st0:ordinaryStep s (.base (.JAL .x0 (S5Machine.disp21 250196 250199)))=some (s.setPC (pcAt 250199)):=by
    change some (s.setPC (s.pc+signExtend21 _))=_;rw [pc,t0]
  let s1:=s.setPC (pcAt 250199)
  have go0:Run o s s1 1 1 0:=S5Machine.runs_step f0 st0
  have r1:∀ a n,readBuffer s1 a n=readBuffer s a n:=fun _ _=>rfl
  obtain ⟨head,ip,mem⟩:=linear o s1 _ _ rfl legal code
  let t:=setupOps.foldl execInstrBr s1
  have known:S5Machine.Agrees emptyRegs s1:=by
    intro q v eq;cases q <;> simp only [emptyRegs,Option.some.injEq,reduceCtorEq] at eq
    all_goals subst v;first | rfl | exact md.compress | exact md.length | exact md.kind
  have full:=S5Machine.known_header _ _ _ (List.all_eq_true.mp legal) known
  have mode:Mode t:=⟨full .x5 _ rfl,full .x11 _ rfl,full .x13 _ rfl⟩
  have ptr:t.getReg .x24=W scratchBase:=full _ _ rfl
  have steps (n : Nat) (b:n≤7) : ∃ u,Run o t u n n 0 ∧ u.pc=pcAt (250202+n) ∧ Mode u ∧ u.getReg .x24=W scratchBase ∧
      (∀ a k,a+k≤scratchBase → readBuffer u a k=readBuffer t a k) ∧
      ∀ m,m<n → u.getMem (W (scratchBase+clearOff m))=0 := by
    induction n with
    | zero=>exact ⟨t,S5Machine.runs_id .commit true o t,ip,mode,ptr,fun _ _ _=>rfl,fun _ bad=>absurd bad (by omega)⟩
    | succ j ih=>
      obtain ⟨a,x,pa,ma,ra,fr,zs⟩:=ih (by omega)
      obtain ⟨lo,hi,al,distinct⟩:=clearFacts ⟨j,by omega⟩
      change 32≤clearOff j at lo
      change clearOff j+8≤96 at hi
      change clearOff j%8=0 at al
      let addr:=scratchBase+clearOff j
      have loc : a.getReg .x24+signExtend12 (im (clearOff j))=W addr:=by rw [ra];exact R4.add_signExtend12_ofNat_small _ _ (by omega)
      obtain ⟨y,pb,regs,mem⟩:=singleStore o a (250202+j) addr .x24 .x0 _ 0 pa (R4.hasOp_sound (clear ⟨j,by omega⟩)) loc rfl
        (by dsimp [addr];omega) (by change _≤2^36;dsimp [addr];omega)
      refine ⟨_,S5Machine.runs_comp x y,pb,ma.stable (fun q _ _ _=>regs q),(regs _).trans ra,?_,?_⟩
      · intro a0 k fit
        exact (S5Machine.read_congr_mem _ _ _ _ mem).trans ((S5Machine.read_after_store_outside _ addr 0 _ _ (by dsimp [addr];omega)
          (by dsimp [addr];omega) (fit.trans (by decide)) (Or.inl (by dsimp [addr];omega))).trans (fr _ _ fit))
      · intro m bm
        change (a.setMem (W addr) 0).getMem _=0
        by_cases same:m=j
        · rw [same];exact MachineState.getMem_setMem_eq
        · have ne:clearOff m≠clearOff j:=distinct ⟨m,by omega⟩ (fun e=>same (congrArg Fin.val e))
          have small:32≤clearOff m ∧ clearOff m+8≤96:=⟨(clearFacts ⟨m,by omega⟩).1,(clearFacts ⟨m,by omega⟩).2.1⟩
          have diff:W (scratchBase+clearOff m)≠W addr:=by
            intro e;have z:=congrArg BitVec.toNat e;change (scratchBase+clearOff m)%2^64=addr%2^64 at z
            dsimp [addr] at z;omega
          rw [MachineState.getMem_setMem_ne diff];exact zs m (by omega)
  obtain ⟨u,tail,ep,done,x24,fr,zs⟩:=steps 7 le_rfl
  have found:=S5Machine.decoded_site (by decide : 250209<261754) jump u ep
  have st:ordinaryStep u (.base (.JAL .x0 (S5Machine.disp21 250209 (entry 0))))=some (u.setPC (pcAt (entry 0))):=by
    change some (u.setPC (u.pc+signExtend21 _))=_;rw [show u.pc=pcAt 250209 from ep,target]
  let v:=u.setPC (pcAt (entry 0))
  have go:Run o u v 1 1 0:=S5Machine.runs_step found st
  have zero (a n : Nat) (fit:a+n≤scratchBase+96) (cover:∀ i,a/8 ≤ i → 8*i < a+n → ∃ m,m<7 ∧ 8*i=scratchBase+clearOff m) :
      readBuffer v a n=0:=by
    apply (Models.start v).zero _ _ (by omega)
    intro i l h;obtain ⟨m,bm,e⟩:=cover i l h
    change v.getMem (W (8*i))=0;rw [e];exact zs m bm
  refine ⟨v,S5Machine.runs_comp (S5Machine.runs_comp (S5Machine.runs_comp go0 head) tail) go,rfl,done.stable (fun _ _ _ _=>rfl),x24,
    fun a n fit=>(S5Machine.read_congr_mem v u a n rfl).trans ((fr _ _ fit).trans ((S5Machine.read_congr_mem _ _ _ _ mem).trans (r1 _ _))),?_,?_⟩
  · apply zero _ _ (by omega);intro i l h
    have k:8*i=scratchBase+32 ∨ 8*i=scratchBase+40 ∨ 8*i=scratchBase+48 ∨ 8*i=scratchBase+56:=by omega
    rcases k with e|e|e|e
    · exact ⟨0,by decide,e⟩
    · exact ⟨1,by decide,e⟩
    · exact ⟨2,by decide,e⟩
    · exact ⟨3,by decide,e⟩
  · apply zero _ _ (by omega);intro i l h
    have k:8*i=scratchBase+72 ∨ 8*i=scratchBase+80 ∨ 8*i=scratchBase+88:=by omega
    rcases k with e|e|e
    · exact ⟨4,by decide,e⟩
    · exact ⟨5,by decide,e⟩
    · exact ⟨6,by decide,e⟩
theorem lowFrame {H base salt s u k} (tree:TreeState H base salt k s)
    (frame:∀ a n,a+n≤scratchBase → readBuffer u a n=readBuffer s a n) : TreeState H base salt k u := by
  refine ⟨?_,fun a n lo hi=>(frame _ _ hi).trans (tree.salts _ _ lo hi),tree.deep,?_⟩
  · intro h bound i bi;exact (frame _ _ ((S5Machine.parent_below_salts h i bi).trans (by decide))).trans (tree.nodes _ bound _ bi)
  · intro h p k pad;have hi:=S5Machine.padValid _ _ _ pad;obtain ⟨a,b⟩:=tree.pads _ _ _ pad
    change _+32≤5905584160 at hi
    exact ⟨(frame _ _ (by unfold scratchBase;omega)).trans a,fun ok=>(frame _ _ (by unfold scratchBase;omega)).trans (b ok)⟩
end CommitGolfCandidate.RungD.Stream
