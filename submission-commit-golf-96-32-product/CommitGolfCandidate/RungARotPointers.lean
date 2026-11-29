import CommitGolfCandidate.RungARotMemory
namespace CommitGolfCandidate.RungA.Rot
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late Kernel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
attribute [local irreducible] execute readBuffer DetRun
structure Regs (tile : Nat) (w : Wheels) (s : MachineState) : Prop where
  wheel : ∀ r : Wheel,s.getReg r.reg=Z (wheelAddr tile (w.get r))
  stride : s.getReg .x25=12144
  dest : s.getReg .x22=Z (dstBase tile)
  limit : s.getReg .x20=Z (dstBase 10591)
  outputStride : s.getReg .x29=3168

theorem Regs.stable {tile w s t} (p : Regs tile w s) (st : Stable s t) : Regs tile w t :=
  ⟨fun r=>(st r.reg (by cases r <;> decide)).trans (p.wheel r),(st _ (by decide)).trans p.stride,
    (st _ (by decide)).trans p.dest,(st _ (by decide)).trans p.limit,(st _ (by decide)).trans p.outputStride⟩

def CorrectWheel (lane : Nat) (w : Wheels) : Source→Prop
  | .leaf j=>w.get (wheel (window lane j))=window lane j
  | .scratch _=>True

theorem srcValue {t w s} (p : Regs t w s) (lane : Nat) (c : Kernel.Layout)
    (group : c.group=absGroup t lane) (src : Source) (data : SourceOK c src)
    (good : CorrectWheel lane w src) :
    s.getReg (useSrc lane src)+signExtend12 (useImm lane src)=Z (address c src) := by
  cases src with
  | scratch i=>
    change i+2<32 at data
    simpa only [useSrc,useImm,address,c_getReg_x0,Nat.zero_add] using add_signExtend12_ofNat_small 0 (32*i) (by omega)
  | leaf j=>
    let k:=24*lane+j
    have e : w.get (wheel (window lane j))=window lane j:=good
    have sign : Z 1984+signExtend12 (sImm lane j)=Z (displacement (k%44)) :=
      (by decide +kernel : ∀ v : Fin 44,Z 1984+signExtend12 (BitVec.ofInt 12 ((displacement v.val : Nat)-(1984 : Int)))=Z (displacement v.val)) ⟨k%44,Nat.mod_lt _ (by decide)⟩
    change s.getReg (wheel (window lane j)).reg+_=_
    rw [p.wheel,e]
    change BitVec.ofNat 64 (rowBase+145728*t+4048*(k/44)+1984)+signExtend12 (sImm lane j)=_
    rw [BitVec.ofNat_add,BitVec.add_assoc,sign]
    change Z (rowBase+145728*t+4048*(k/44))+Z (displacement (k%44))=Z (rowPtr c+displacement j)
    apply (BitVec.ofNat_add ..).symm.trans;apply congrArg Z
    dsimp [rowPtr,displacement,k];rw [group];unfold absGroup;omega

theorem dstValue {t w s} (p : Regs t w s) (lane : Nat) (c : Kernel.Layout) (low : lane<66)
    (group : c.group=absGroup t lane) (dst : Dest) (valid : DestOK dst) :
    s.getReg (dstReg dst)+signExtend12 (outputImm lane dst)=Z (location c dst) := by
  cases dst with
  | scratch i=>
    change i<32 at valid
    simpa only [dstReg,outputImm,location,c_getReg_x0,Nat.zero_add] using add_signExtend12_ofNat_small 0 (32*i) (by omega)
  | output=>
    have sign : Z 1920+signExtend12 (dImm lane)=Z (off lane):=
      (by decide +kernel : ∀ i : Fin 66,Z 1920+signExtend12 (dImm i.val)=Z (off i.val)) ⟨lane,low⟩
    change s.getReg .x22+signExtend12 (dImm lane)=Z (c.base+c.off)
    rw [p.dest,c.address,group]
    change BitVec.ofNat 64 (nodeAddress 4 (66*t)+1920)+_ =_
    rw [BitVec.ofNat_add,BitVec.add_assoc,sign]
    apply (BitVec.ofNat_add ..).symm.trans;apply congrArg Z
    dsimp [nodeAddress,Late.gapOffset,off,absGroup];omega

theorem Obs.moved {o d c b s t} (p : Obs o d c b s) (mem : t.mem=s.mem) (env : Env t)
    (ptr : t.getReg .x12=s.getReg .x12) : Obs o d c b t :=
  ⟨env,fun j h=>(readBuffer_of_mem_eq mem _ _).trans (p.rows j h),
   fun j h=>(readBuffer_of_mem_eq mem _ _).trans (p.scratch j h),
   fun v h=>(readBuffer_of_mem_eq mem _ _).trans (p.out v h),fun k h=>ptr.trans (p.ptr k h)⟩

theorem bumpRun (o : Oracle) (s : MachineState) (n tile : Nat) (w : Wheels) (r : Wheel)
    (p : Regs tile w s) (pc : s.pc=pcAt n) (op : Site n (.ADD r.reg r.reg .x25)) :
    ∃ t,MRun o s 1 t 1 0 ∧ t.pc=pcAt (n+1) ∧ t.mem=s.mem ∧
      Regs tile (w.bump r) t ∧ ∀ q,q≠r.reg → t.getReg q=s.getReg q := by
  let v:=s.getReg r.reg+s.getReg .x25
  let t:=(s.setReg r.reg v).setPC (s.pc+4)
  have keep (q : Reg) (h : q≠r.reg) : t.getReg q=s.getReg q:=MachineState.getReg_setReg_ne _ _ _ _ h.symm
  have eq : t.getReg r.reg=Z (wheelAddr tile (w.get r+3)) := by
    change (s.setReg r.reg v).getReg r.reg=_
    rw [MachineState.getReg_setReg_eq (by cases r <;> decide)]
    dsimp [v];rw [p.wheel,p.stride]
    apply (BitVec.ofNat_add _ 12144).symm.trans;apply congrArg Z;dsimp [wheelAddr];omega
  refine ⟨t,DetRun.step1 (op s pc) rfl,pc_step_idx s n pc,c_mem_setReg ..,⟨?_,?_,?_,?_,?_⟩,keep⟩
  · intro q;by_cases same : q=r
    · subst q;cases r <;> exact eq
    · cases q <;> cases r <;> first | contradiction | exact (keep _ (by decide)).trans (p.wheel _)
  · exact (keep _ (by cases r <;> decide)).trans p.stride
  · exact (keep _ (by cases r <;> decide)).trans p.dest
  · exact (keep _ (by cases r <;> decide)).trans p.limit
  · exact (keep _ (by cases r <;> decide)).trans p.outputStride
end CommitGolfCandidate.RungA.Rot
