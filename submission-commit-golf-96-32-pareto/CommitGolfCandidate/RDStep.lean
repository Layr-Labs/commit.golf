import CommitGolfCandidate.RDHash
import CommitGolfCandidate.RDQuery
import CommitGolfCandidate.RDClear
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late
open RungA.Kernel (Write Assigned Stable stableReg setPointer)
attribute [local irreducible] execute readBuffer writeBits R4.DetRun
inductive Action
 | ptr (src : Bool) (p : Port)
 | hash (q : Query) (src dst : Addr)
 | clear (useSrc : Bool) (base : Addr) (off : Nat)
 deriving DecidableEq,Repr
def Action.ops : Action→List Instr
 | .ptr b p=>[.ADDI (if b then .x10 else .x12) p.reg p.imm]
 | .hash q _ _=>hashOps q
 | .clear b _ off=>clears (if b then .x10 else .x0) off
def Action.out : Action→Option Fact
 | .ptr ..=>none | .hash q _ a=>some ⟨a,q.output⟩ | .clear _ a off=>some ⟨a.next off,.zero32⟩
def Action.costQ : Action→Nat | .hash ..=>1 | _=>0
structure Frame where
  src : Option Addr
  dst : Option Addr
  facts : List Fact
def Action.next (a : Action) (f : Frame) : Frame := match a with
 | .ptr true p=>{f with src:=some p.dest} | .ptr false p=>{f with dst:=some p.dest}
 | .hash q _ d=>{f with src:=none,facts:=⟨d,q.output⟩::f.facts}
 | .clear _ base off=>{f with facts:=⟨base.next off,.zero32⟩::f.facts}
def Action.ok (count : Nat) (f : Frame) : Action→Bool
 | .ptr _ p=>p.ok
 | .hash q a b=>decide (f.src=some a ∧ f.dst=some b ∧ Fits a 96 ∧ Fits b 32) && q.legal count && Good f.facts (q.needs count a)
 | .clear src a off=>decide (off+24<2048 ∧ Fits (a.next off) 32 ∧ (if src then f.src=some a else a=⟨.mem,0⟩))
def AtPort (v : Option Addr) (tile : Nat) (s : MachineState) (r : Reg) := ∀ a,v=some a → s.getReg r=Z (a.atTile tile)
structure Sound (o : Oracle) (d : Inputs) (t : Nat) (f : Frame) (s : MachineState) : Prop where
  fixed : Fixed t s
  src : AtPort f.src t s .x10
  dst : AtPort f.dst t s .x12
  data : Live o.compression d t s f.facts
def Protect (tile : Nat) (w : List Fact) (s u : MachineState) :=
  ∀ a n,a+n≤2^64 → (∀ f∈w,Apart a n (f.addr.atTile tile) f.value.width) → readBuffer u a n=readBuffer s a n

theorem applyOne (o : Oracle) (d : Inputs) (t : Nat) (bt:t≤174762) (f : Frame) (s : MachineState)
    (st : Sound o d t f s) (i : Action) (valid:i.ok d.count f=true) (p : Nat) (site:listed p i.ops) (pc:s.pc=pcAt p) :
    ∃ u,MRun o s i.ops.length u (i.ops.length+7*i.costQ) i.costQ ∧ u.pc=pcAt (p+i.ops.length) ∧
      Sound o d t (i.next f) u ∧ Protect t i.out.toList s u := by
  cases i with
  | ptr src port=>
    have eqv:=st.fixed.resolve port valid
    obtain ⟨u,go,ip,eqm,ok,regs⟩:=setPointer o s p (if src then .x10 else .x12) port.reg port.imm _ (by cases src <;> decide)
      (listHere site 0 (by simp [Action.ops])) pc eqv
    have stable : Stable s u:=by intro q h;apply regs;cases src <;> simp [stableReg] at h ⊢ <;> tauto
    refine ⟨u,go,ip,?_,fun a n _ _=>readBuffer_of_mem_eq eqm a n⟩
    cases src with
    | false=>exact ⟨st.fixed.stable stable,fun a v=>(regs _ (by decide)).trans (st.src a v),fun a v=>Option.some.inj v ▸ ok,st.data.mem eqm⟩
    | true=>exact ⟨st.fixed.stable stable,fun a v=>Option.some.inj v ▸ ok,fun a v=>(regs _ (by decide)).trans (st.dst a v),st.data.mem eqm⟩
  | hash q a b=>
    obtain ⟨prior,needs⟩:=Bool.and_eq_true_iff.mp valid
    obtain ⟨checks,legal⟩:=Bool.and_eq_true_iff.mp prior
    obtain ⟨src,dst,af,bf⟩:=of_decide_eq_true checks
    obtain ⟨u,go,ip,fx,ptr,val,away⟩:=runHash o s t p (a.atTile t) (b.atTile t) q st.fixed pc
      (st.src _ src) (st.dst _ dst) (inMemory a 96 t bt af).1 (inMemory _ _ _ bt af).2
      (inMemory b 32 t bt bf).1 (inMemory _ _ _ bt bf).2 site
    have actual : (Fact.mk b q.output).trueAt o.compression d t u:=by
      have v:=queryRead o.compression d t s a q legal (st.data.needs _ needs)
      cases q <;> apply BitVec.eq_of_toNat_eq <;> exact (congrArg BitVec.toNat val).trans v.symm
    have fit : (Fact.mk b q.output).fit:=by cases q <;> exact bf
    have unset : AtPort none t u .x10 := by intro a e;cases e
    have keep : AtPort f.dst t u .x12 := by
      intro a e;rw [dst] at e;exact Option.some.inj e ▸ ptr
    have fr : MemPreservedOutside s u (b.atTile t) (b.atTile t+q.output.width) := by cases q <;> exact away
    refine ⟨u,go,ip,⟨fx,unset,keep,st.data.store bt _ fit (by cases q <;> rfl) actual fr⟩,?_⟩
    · intro a n fits dis
      apply away.readBuffer_eq fits
      have h:=dis ⟨b,q.output⟩ (by simp [Action.out])
      cases q <;> exact h
  | clear useSrc base off=>
    obtain ⟨small,fit,access⟩:=of_decide_eq_true valid
    let dest:=base.next off
    have reach : s.getReg (if useSrc then .x10 else .x0)=Z (base.atTile t):=by
      cases useSrc with
      | true=>exact st.src _ access
      | false=>change base=⟨.mem,0⟩ at access;subst base;rfl
    have loc (k : Nat) (bound:k<4) : s.getReg (if useSrc then .x10 else .x0)+signExtend12 (BitVec.ofNat 12 (off+8*k))=Z (dest.atTile t+8*k) := by
      rw [reach,add_signExtend12_ofNat_small _ _ (by omega)]
      exact congrArg Z (by dsimp [dest];rw [next_addr];omega)
    obtain ⟨u,go,ip,regs,fr,zero⟩:=clearDynamic o s p (dest.atTile t) off _ (inMemory _ 32 _ bt fit).2 (inMemory _ 32 _ bt fit).1 loc site pc
    have len : (Action.clear useSrc base off).ops.length=4 := by simp [Action.ops,clears]
    rw [len]
    refine ⟨u,go,ip,⟨st.fixed.stable (fun q _=>regs q),fun a h=>(regs _).trans (st.src a h),
      fun a h=>(regs _).trans (st.dst a h),st.data.store bt _ fit rfl zero fr⟩,?_⟩
    intro a n fits dis
    exact fr.readBuffer_eq fits (dis ⟨dest,.zero32⟩ (by simp [dest,Action.out]))
end CommitGolfCandidate.RungD.Tile
