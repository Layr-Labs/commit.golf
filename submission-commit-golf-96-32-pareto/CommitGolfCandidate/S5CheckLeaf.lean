import CommitGolfCandidate.TruncMask
import CommitGolfCandidate.S5Model
import CommitGolfCandidate.S5CheckEdges
import CommitGolfCandidate.S5CheckLeafSalt
import CommitGolfCandidate.S5CheckLeafCalls

set_option Elab.async false
namespace CommitGolfCandidate.S5Machine.Check
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Open (W Outside)
private def setupLeaf : List Sym.Calc := [.addi .x5 .x0 0,.addi .x11 .x0 96,.addi .x13 .x0 0]
private theorem setup_leaf (o : Oracle) (s : MachineState) (odd : Bool) (pc : s.pc=pcAt 157)
    (l : s.getReg .x24=W leafBuf) (r : s.getReg .x25=W rowBuf) (d : s.getReg .x27=W digestBuf)
    (slot : s.getReg .x29=W (rowBuf+laneOffset odd)) :
    ∃ t,Flow o s t 3 0 ∧ t.pc=pcAt 160 ∧ t.mem=s.mem ∧ LeafSys t odd ∧
      ∀ q,q∉([.x5,.x11,.x13] : List Reg) → t.getReg q=s.getReg q := by
  obtain ⟨run,reg,mem,ep⟩:=Sym.compiled o setupLeaf 157 s pc (by decide +kernel)
    (by change ∀ e∈([] : List (Sym.Expr×Nat)),_;simp)
  have keep (q : Reg) (h : q∉([.x5,.x11,.x13] : List Reg)) : (Sym.evaluated setupLeaf s).getReg q=s.getReg q:=by
    apply (reg q).trans;cases q <;> first | rfl | (exfalso;apply h;decide)
  exact ⟨_,run,ep,mem,⟨(keep _ (by decide)).trans l,(keep _ (by decide)).trans r,(keep _ (by decide)).trans d,
    (keep _ (by decide)).trans slot,reg .x5,reg .x13,reg .x11⟩,keep⟩

private theorem leaf_ret (o : Oracle) (s : MachineState) (back : Nat) (limit : back<2336)
    (pc : s.pc=pcAt 2337) (ra : s.getReg .x1=pcAt back) : Flow o s (s.setPC (pcAt back)) 1 0 := by
  apply one_flow o pc (known (by decide +kernel)) (i:=.JALR .x0 .x1 0)
  change some (s.setPC ((s.getReg .x1+signExtend12 0) &&& ~~~1#64))=_
  rw [ra,show signExtend12 0=0#64 by rfl,BitVec.add_zero,(by decide +kernel : ∀ j : Fin 2336,pcAt j.val &&& ~~~1#64=pcAt j.val) ⟨back,limit⟩]

private def cleared (s : MachineState) := s.setHalfword (W (digestBuf+30)) 0

private theorem cleared_store (s w : MachineState) (x : Late.Digest)
    (mem : w.mem=(S5Machine.store s digestBuf x).mem) :
    readBuffer (cleared w) digestBuf 32=Chained.pad30 x := by
  have st:(cleared w).mem=(cleared (S5Machine.store s digestBuf x)).mem:=by
    simp only [cleared,MachineState.setHalfword,MachineState.getMem,MachineState.setMem,mem]
  have eq:=Trunc.masked_reply_memory s digestBuf x (by decide) (by decide)
  exact (read_buffer_memory_congr _ _ (st.trans eq) _ _).trans (store_read ..)

private theorem cleared_leaf (H : Compression) (s w : MachineState) (odd : Bool)
    (m : w.mem=(leafEffect H s odd).mem) :
    readBuffer (cleared w) digestBuf 32=Chained.pad30 (readBuffer (leafEffect H s odd) digestBuf 32) := by
  let u := compressAt H s leafBuf (leafBuf+64)
  let z := compressAt H u (leafBuf+64) (rowBuf+laneOffset odd)
  let t := compressAt H z (leafBuf+160) (rowBuf+laneOffset odd+32)
  let x := H (readBuffer t rowBuf 96)
  exact (cleared_store t w x m).trans (congrArg Chained.pad30 (store_read t digestBuf x).symm)

private theorem cut_return (o : Oracle) (w : MachineState) (back : Nat) (limit : back<2336)
    (ip : w.pc=pcAt 172) (ra : w.getReg .x1=pcAt back) (dg : w.getReg .x27=W digestBuf) :
    Flow o w ((cleared w).setPC (pcAt back)) 3 0 := by
  have j : Flow o w (w.setPC (pcAt 2336)) 1 0:=jump o w 172 2336 .x0 (by decide +kernel) ip
  let u:=w.setPC (pcAt 2336)
  have op : Flow o u ((cleared w).setPC (pcAt 2337)) 1 0 := by
    apply one_flow o (n:=2336) (i:=.SH .x27 .x0 30) rfl (known (by decide +kernel))
    have addr:u.getReg .x27 + signExtend12 30=W (digestBuf+30):=by
      change w.getReg .x27+_= _;rw [dg];rfl
    have valid:memoryArgumentsValid u (.SH .x27 .x0 30)=true:=by change accessValid _ 2=true;rw [addr];decide
    simp only [ordinaryStep,valid,ite_true]
    change some ((u.setHalfword (u.getReg .x27+signExtend12 30) 0).setPC (u.pc+4))=_
    rw [addr];rfl
  exact (j.trans op).trans (leaf_ret o _ back limit rfl ra)

structure LeafResult (o : Oracle) (s t : MachineState) (back a : Nat) (i : Index) (v : Entry) (salt : Late.Salt) : Prop where
  run : Flow o s t (if i.val.testBit 0 then 105 else 106) 4
  pc : t.pc=pcAt back
  output : readBuffer t digestBuf 32=S5.kept o.compression (i.val.testBit 0) salt v
  advance : t.getReg .x18=W (a+256)
  keep : LeafPreserves s t
  frame : Outside s t leafBuf 800

private theorem live_subset (q : Reg) (h : leafLive q) : q∉([.x6,.x7,.x28,.x29] : List Reg) ∧
    q∉([.x5,.x11,.x13] : List Reg) ∧ q≠.x10 ∧ q≠.x12 := by cases q <;> simp_all [leafLive]
attribute [local irreducible] readBuffer leafEffect
set_option maxRecDepth 10000 in
theorem check_leaf (o : Oracle) (s : MachineState) (i : Index) (a back : Nat) (value : Entry) (salt : Late.Salt)
    (pc : s.pc=pcAt 62) (ra : s.getReg .x1=pcAt back) (limit : back<2336) (idx : s.getReg .x14=W i.val)
    (msg : readBuffer s a 256=value) (random : readBuffer s saltBuf 24=salt) (sp : s.getReg .x18=W a)
    (leaf : s.getReg .x24=W leafBuf) (row : s.getReg .x25=W rowBuf) (dg : s.getReg .x27=W digestBuf)
    (low : leafBuf+256≤a) (room : a+256≤MEMORY_BYTES) (al : a%8=0) : ∃ t,LeafResult o s t back a i value salt := by
  let odd:=i.val.testBit 0
  obtain ⟨u,start⟩:=leaf_prefix o s a value salt pc msg random sp leaf row low room al
  obtain ⟨v,pack,pcv,slot,saved,pad,frame,keep⟩:=leaf_salt o u i.val salt start.pc ((start.keep _ (by simp [leafLive])).trans idx)
    ((start.keep _ (by simp [leafLive])).trans row) start.salt start.zeros
  have vr (q : Reg) (h : leafLive q) : v.getReg q=s.getReg q:=(keep q (live_subset q h).1).trans (start.keep q h)
  obtain ⟨z,setup,ip,mem,sys,zk⟩:=setup_leaf o v odd pcv ((vr _ (by simp [leafLive])).trans leaf)
    ((vr _ (by simp [leafLive])).trans row) ((vr _ (by simp [leafLive])).trans dg) slot
  obtain ⟨w,hashes,ipw,wk,finalMem⟩:=four_leaf_calls o z odd ip sys
  have reg (q : Reg) (h : leafLive q) : w.getReg q=s.getReg q:=by
    obtain ⟨_,ok,a,b⟩:=live_subset q h;exact (wk q a b).trans ((zk q ok).trans (vr q h))
  have ret:=cut_return o w back limit ipw ((reg _ (by simp [leafLive])).trans ra) ((reg _ (by simp [leafLive])).trans dg)
  let t:=(cleared w).setPC (pcAt back)
  have vb : readBuffer v leafBuf 256=value:=by
    apply (Open.outside_read frame (by cases i.val.testBit 0 <;> decide) (by decide) _ _ (by decide)
      (Or.inl (by cases i.val.testBit 0 <;> decide))).trans start.value
  have data:=leaf_value o.compression z odd value salt ((read_buffer_memory_congr z v mem _ _).trans vb)
    ((read_buffer_memory_congr z v mem _ _).trans pad) ((read_buffer_memory_congr z v mem _ _).trans saved)
  have wframe:=leaf_frame o.compression z odd
  have all:=(((start.run.trans pack).trans setup).trans hashes).trans ret
  refine ⟨t,⟨?_,rfl,(read_buffer_memory_congr t (cleared w) rfl _ _).trans
      ((cleared_leaf _ _ _ _ finalMem).trans (congrArg Chained.pad30 data)),?_,
    fun q h=>reg q h,?_⟩⟩
  · generalize i.val.testBit 0=b at all ⊢;cases b <;> exact all
  · exact (wk _ (by decide) (by decide)).trans ((zk _ (by decide)).trans ((keep _ (by decide)).trans start.advance))
  · intro q h aq out
    have sep : q<rowBuf+saltOffset (i.val.testBit 0) ∨ rowBuf+saltOffset (i.val.testBit 0)+24≤q := by
      cases i.val.testBit 0 <;> unfold leafBuf at out <;> change _ ∨ _≤_ <;> dsimp [rowBuf,saltOffset] <;> omega
    have smallOut : q<leafBuf ∨ leafBuf+352≤q:=by omega
    have f1:=start.frame q h aq smallOut
    have f2:=frame q h aq sep
    have f3:=congrFun mem (W q)
    have f4:=wframe q h aq out
    have apart : W q ≠ alignToDword (W (digestBuf+30)) := by
      intro e;have hh:=congrArg BitVec.toNat e
      change q%2^64=66328 at hh
      have l : q<68719476736:=h
      rw [Nat.mod_eq_of_lt (by omega)] at hh;unfold leafBuf at out;omega
    change (cleared w).getMem (W q)=_
    rw [cleared,MachineState.setHalfword,MachineState.getMem_setMem_ne apart]
    exact (congrFun finalMem (W q)).trans (f4.trans (f3.trans (f2.trans f1)))
end CommitGolfCandidate.S5Machine.Check
