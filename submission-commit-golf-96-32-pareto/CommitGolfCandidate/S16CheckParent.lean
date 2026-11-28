import CommitGolfCandidate.S5CheckLeaf
import CommitGolfCandidate.S5CheckEdges
import CommitGolfCandidate.S5CheckCalc
namespace CommitGolfCandidate.S5Machine.Check
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Open (W Outside)
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] readBuffer Flow execute writeBits
def sysSetup : List Sym.Calc := [.addi .x5 .x0 0,.addi .x11 .x0 96,.addi .x13 .x0 0,.addi .x6 .x0 1]
def parentLive (q : Reg) := q∉([.x0,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x28,.x29,.x30,.x31] : List Reg)
def ParentPreserves (s t : MachineState) := ∀ q,parentLive q→t.getReg q=s.getReg q
structure FullParent (o : Oracle) (s t : MachineState) (src dst back : Nat) : Prop where
  run : Flow o s t 10 1
  pc : t.pc=pcAt back
  value : readBuffer t dst 32=o.compression (readBuffer s src 96)
  keep : ParentPreserves s t
  frame : Outside s t dst 32

private theorem returnTo (o : Oracle) (s : MachineState) (back : Nat) (fit:back<2044) (ip:s.pc=pcAt 224)
    (ra:s.getReg .x1=pcAt back) : Flow o s (s.setPC (pcAt back)) 1 0 := by
  apply one_flow o ip (known (by decide +kernel : matchesWord .check (224,.JALR .x0 .x1 0)))
  change some (s.setPC ((s.getReg .x1+signExtend12 0) &&& ~~~1#64))=_
  rw [ra,show signExtend12 0=0#64 by rfl,BitVec.add_zero,(by decide +kernel : ∀ k : Fin 2044,pcAt k.val &&& ~~~1#64=pcAt k.val) ⟨back,fit⟩]

private theorem full_return (o : Oracle) (x : MachineState) (back : Nat) (fit:back<2044)
    (entry:x.pc=pcAt 211) (full:x.getReg .x31=256) (ra:x.getReg .x1=pcAt back) :
    ∃ t,Flow o x t 3 0 ∧ t.pc=pcAt back ∧ t.mem=x.mem ∧ ∀ q,q≠.x6 → t.getReg q=x.getReg q := by
  let y:=(x.setReg .x6 256).setPC (pcAt 212)
  have size:=imm_step o x 211 .x6 .x0 256 256 entry (known (by decide +kernel)) rfl
  have yreg (q : Reg) (ne:q≠.x6) : y.getReg q=x.getReg q:=MachineState.getReg_setReg_ne x .x6 q 256 ne.symm
  have mask:=branch o y 212 224 .eq .x31 .x6 (by decide +kernel) rfl true (by
    change (y.getReg .x31==y.getReg .x6)=true;rw [(yreg _ (by decide)).trans full]
    change (256#64==256)=true;decide)
  let z:=y.setPC (pcAt 224)
  have ret:=returnTo o z back fit rfl ((yreg _ (by decide)).trans ra)
  exact ⟨z.setPC (pcAt back),(size.trans mask).trans ret,rfl,rfl,yreg⟩

private theorem beginFull (o : Oracle) (s : MachineState) (ip:s.pc=pcAt 173) (one:s.getReg .x30=1) :
    ∃ v,Flow o s v 5 0 ∧ v.pc=pcAt 178 ∧ v.mem=s.mem ∧ v.getReg .x5=0 ∧ v.getReg .x11=96 ∧ v.getReg .x13=0 ∧
      ∀ q,q∉([.x5,.x6,.x11,.x13] : List Reg) → v.getReg q=s.getReg q := by
  let u:=Sym.evaluated sysSetup s
  obtain ⟨pre,reg,mem,up⟩:=Sym.compiled o sysSetup 173 s ip (by decide +kernel) (by change ∀ e∈([] : List (Sym.Expr×Nat)),_;simp)
  have keep (q : Reg) (h:q∉([.x5,.x6,.x11,.x13] : List Reg)) : u.getReg q=s.getReg q:=by
    apply (reg q).trans;cases q <;> first | rfl | (exfalso;apply h;decide)
  have yes:=branch o u 177 180 .ne .x30 .x6 (by decide +kernel) up false (by
    change (_ != _)=false;rw [(keep _ (by decide)).trans one,show u.getReg .x6=1 from reg .x6];decide)
  exact ⟨u.setPC (pcAt 178),pre.trans yes,rfl,mem,reg .x5,reg .x11,reg .x13,keep⟩

private theorem mem_pc (s : MachineState) (ip : Word) : (s.setPC ip).mem=s.mem := rfl
private theorem digest_pc (s : MachineState) (a : Word) (v : Late.Digest) : (writeBits s a v).pc=s.pc+4:=by unfold writeBits;rfl
private theorem digest_read (s : MachineState) (a : Nat) (v : Late.Digest) : readBuffer (writeBits s (W a) v) a 32=v :=
  S5Machine.store_read s a v
private theorem queryFull (o : Oracle) (s : MachineState) (src dst : Nat) (ip:s.pc=pcAt 178)
    (mode:s.getReg .x5=0) (len:s.getReg .x11=96) (kind:s.getReg .x13=0) (rs:s.getReg .x10=W src) (rd:s.getReg .x12=W dst)
    (srcFit:src+96≤MEMORY_BYTES) (srcAl:src%8=0) (dstFit:dst+32≤MEMORY_BYTES) (dstAl:dst%8=0) :
    ∃ x,Flow o s x 2 1 ∧ x.pc=pcAt 211 ∧ readBuffer x dst 32=o.compression (readBuffer s src 96) ∧
      Outside s x dst 32 ∧ ∀ q,x.getReg q=s.getReg q := by
  let val : Late.Digest:=o.compression (readBuffer s src 96)
  let w:=writeBits s (W dst) val
  have call : Flow o s w 1 1:=reply_flow o ip (known (by decide +kernel : matchesWord .check (178,.ECALL))) mode len kind rs rd srcFit srcAl dstFit dstAl
  have wp : w.pc=pcAt 179:=(digest_pc s (W dst) val).trans ((congrArg (·+4) ip).trans (pc_succ 178))
  have leap:=jump o w 179 211 .x0 (by decide +kernel) wp
  let x:=w.setPC (pcAt 211)
  have same : x.mem=w.mem:=mem_pc w (pcAt 211)
  exact ⟨x,call.trans leap,rfl,(read_congr_mem x w _ _ same).trans (digest_read s dst val),
    fun q b al sep=>(congrFun same _).trans (reply_outside s dst val dstFit dstAl q b al sep),fun q=>(@MachineState.getReg_setPC w (pcAt 211) q).trans (writeBits_register s _ val q)⟩

theorem plain_parent (o : Oracle) (s : MachineState) (src dst back : Nat) (fit:back<2044) (ip:s.pc=pcAt 173)
    (one:s.getReg .x30=1) (full:s.getReg .x31=256) (rs:s.getReg .x10=W src) (rd:s.getReg .x12=W dst)
    (ra:s.getReg .x1=pcAt back) (srcFit:src+96≤MEMORY_BYTES) (srcAl:src%8=0) (dstFit:dst+32≤MEMORY_BYTES) (dstAl:dst%8=0) :
    ∃ t, FullParent o s t src dst back := by
  obtain ⟨u,pre,up,um,md,ln,kind,keep⟩:=beginFull o s ip one
  obtain ⟨v,query,vp,result,away,reg⟩:=queryFull o u src dst up md ln kind ((keep _ (by decide)).trans rs) ((keep _ (by decide)).trans rd) srcFit srcAl dstFit dstAl
  obtain ⟨t,tail,tp,tm,regs⟩:=full_return o v back fit vp ((reg _).trans ((keep _ (by decide)).trans full))
    ((reg _).trans ((keep _ (by decide)).trans ra))
  refine ⟨t,⟨(pre.trans query).trans tail,tp,?_,?_,?_⟩⟩
  · exact (read_congr_mem t v _ _ tm).trans (result.trans (congrArg o.compression (read_congr_mem u s _ _ um)))
  · intro q live;apply ((regs q (by intro e;subst q;exact live (by decide))).trans (reg q)).trans
    apply keep;cases q <;> simp [parentLive] at live ⊢
  · intro q bound al sep;exact (congrFun tm _).trans ((away q bound al sep).trans (congrFun um _))
end CommitGolfCandidate.S5Machine.Check
