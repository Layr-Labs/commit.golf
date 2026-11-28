import CommitGolfCandidate.S16PeerEmit
import CommitGolfCandidate.S16Auth
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W proofBase valueBase Moved)
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 450000
attribute [local irreducible] readBuffer RungA.DetRun
def persist (q : Reg) := q∈([.x3,.x8,.x9,.x18,.x20,.x21,.x22,.x25,.x26,.x27] : List Reg)
def Persist (s t : MachineState) := ∀ q,persist q → t.getReg q=s.getReg q
theorem Persist.trans {s t u} (a : Persist s t) (b : Persist t u) : Persist s u:=fun q h=>(b q h).trans (a q h)
private theorem persistent {q} (h:persist q) : peerOther q := by
  cases q <;> simp [persist,peerOther,saved,Machine.Writer.stable] at h ⊢
def tablePC (b : Bool) (h : Nat) :=
  if h<6 then if b then 710+23*h else 1081+33*h
  else if b then 848+12*(h-6) else 1279+19*(h-6)
def phaseSteps (b : Bool) (h : Nat) := if h<6 then (if b then 155 else 33) else (if b then 78 else 19)
def phaseCycles (b : Bool) (h : Nat) := if h<6 then (if b then 167 else 45) else (if b then 78 else 19)
def phaseBytes (start : MachineState) (i : Index) (h : Nat) :=
  (List.range (radix h-1)).flatMap fun n=>Late.bytes (n:=32) (readBuffer start (peerAddr i h n) 32)
theorem phaseSize (start i h) : (phaseBytes start i h).length=32*(radix h-1) := by
  by_cases low:h<6 <;> simp [phaseBytes,radix,low,List.range_succ,Late.bytes]

structure LayerState (b : Bool) (start s : MachineState) (i : Index) (h : Nat) (p : Proof) (xs : List Index) : Prop where
  source : Output start s p xs 22
  control : s.pc=pcAt (tablePC b h)
  dest : s.getReg .x19=W (proofBase+p.length)
  path : s.getReg .x14=W (atLevel i.val h)
  table : s.getReg .x3=W 2048
  radixThree : s.getReg .x25=3
  held : b=true → s.getReg .x23=0 ∧ s.getReg .x24=0 ∧ s.getReg .x27=64

private theorem tableBounds (h : Fin 21) (i : Index) :
    4294971424≤base h ∧ base h+96*(atLevel i.val (h.val+1))+96≤5905584160 := by
  have baseBound : ∀ d : Fin 21,4294971424≤base d ∧ base d+96*width (d.val+1)≤5905584160:=by decide +kernel
  have high : h.val+1<22:=by have:=h.isLt;omega
  have pos:=atBound i ⟨h.val+1,high⟩
  change atLevel i.val (h.val+1)<width (h.val+1) at pos
  obtain ⟨lo,hi⟩:=baseBound h;omega

theorem ternary (o : Oracle) (b : Bool) (start s : MachineState) (i : Index) (hf : Fin 6) (p : Proof) (xs : List Index)
    (state : LayerState b start s i hf p xs) (aligned : p.length%8=0) (room : proofBase+p.length+64≤MEMORY_BYTES) :
    ∃ t,RungA.DetRun o RungA.image s (phaseSteps b hf) t (phaseCycles b hf) 0 ∧
      LayerState b start t i (hf.val+1) (p++phaseBytes start i hf) xs ∧ Persist s t := by
  let h:=hf.val;let pos:=atLevel i.val h;let row:=base h+96*(pos/3);let a:=pos%3
  let d:=proofBase+p.length
  have tri : radix h=3:=if_pos hf.isLt
  let first:=row+32*((a+1)%3);let second:=row+32*((a+2)%3)
  let word (x : Nat):=Late.bytes (n:=32) (readBuffer start x 32)
  have len (x : Nat) : (word x).length=32:=List.length_ofFn
  have q0 : peerAddr i h 0=first:=by dsimp [peerAddr,first,row,a,pos,rawSlot];rw [tri]
  have q1 : peerAddr i h 1=second:=by dsimp [peerAddr,second,row,a,pos,rawSlot];rw [tri]
  have fields : phaseBytes start i h=word first++word second :=by
    unfold phaseBytes;rw [tri];change word (peerAddr i h 0)++(word (peerAddr i h 1)++[])=_;rw [q0,q1,List.append_nil]
  have nextPos : atLevel i.val (h+1)=pos/3:=by rw [Auth.nextIndex,tri]
  have bounds:=tableBounds ⟨h,by have:=hf.isLt;dsimp [h];omega⟩ i
  change 4294971424≤base h ∧ base h+96*atLevel i.val (h+1)+96≤5905584160 at bounds
  rw [nextPos] at bounds
  have ceiling : row+96≤proofBase:=by dsimp [row,proofBase];omega
  have align : row%8=0:=by
    have ab:= (by decide +kernel : ∀ x : Fin 6,base x%8=0) hf
    change base h%8=0 at ab;change (base h+96*(pos/3))%8=0;omega
  have entry : s.pc=pcAt (Machine.Open.bottomPC b hf):=by cases b <;> simpa [tablePC,hf.isLt,Machine.Open.bottomPC] using state.control
  let u:=Machine.Open.evaluated (Machine.Open.bottomOps hf) s
  have small : pos<2^64:=by have:=Nat.div_le_self i.val (span h);have big:i.val<16777216:=i.isLt;dsimp [pos,atLevel];omega
  obtain ⟨math,up,um,group,digit,idx,keep⟩:=Machine.Open.bottom_lookup s b hf pos small entry state.table
    (state.source.table h (by have:=hf.isLt;dsimp [h];omega)) state.path state.radixThree
  have reserved (q : Reg) (skip:q≠.x4 ∧ q≠.x6 ∧ q≠.x7 ∧ q≠.x14) :=keep q skip.1 skip.2.1 skip.2.2.1 skip.2.2.2
  have ud : u.getReg .x19=W d:=(reserved _ (by decide)).trans state.dest
  have three: u.getReg .x25=3:=(reserved _ (by decide)).trans state.radixThree
  have ub : b=true → u.getReg .x23=0 ∧ u.getReg .x24=0 ∧ u.getReg .x27=64 := fun yes=>
    ⟨(reserved _ (by decide)).trans (state.held yes).1,(reserved _ (by decide)).trans (state.held yes).2.1,
      (reserved _ (by decide)).trans (state.held yes).2.2⟩
  have dal : d%8=0:=by dsimp [d,proofBase];omega
  have fp : u.pc=pcAt (bodyPC b false hf):=by cases b <;> exact up
  obtain ⟨v,push,one⟩:=emitPeer o b false hf u row a d fp group digit (Nat.mod_lt _ (by decide)) three ud ub
    ⟨align,dal⟩ (ceiling.trans (by dsimp [d];omega)) (by dsimp [d];omega)
  have sp : v.pc=pcAt (bodyPC b true hf):=by cases b <;> exact one.pc
  obtain ⟨t,push',two⟩:=emitPeer o b true hf v row ((a+1)%3) (d+32) sp
    ((one.other .x4 (by simp [peerOther,saved,Machine.Writer.stable])).trans group) one.lane (Nat.mod_lt _ (by decide))
    ((one.other .x25 (by simp [peerOther,saved,Machine.Writer.stable])).trans three) one.out
    (fun yes=>⟨one.held yes,one.count yes,(one.other .x27 (by simp [peerOther,saved,Machine.Writer.stable])).trans (ub yes).2.2⟩)
    ⟨align,by omega⟩ (by dsimp [d];omega) (by dsimp [d];omega)
  have wrap : ((a+1)%3+1)%3=(a+2)%3:=by omega
  rw [wrap] at two
  have mem1:= (state.source.mem um).copy (by decide) first 32 (by dsimp [first,row];omega)
    (by dsimp [first,row,valueBase];omega) (by dsimp [d,MEMORY_BYTES] at room;omega) one.moved
  have len1 : (p++word first).length=p.length+32:=by rw [List.length_append,len]
  have moved2 : Moved v t second (proofBase+(p++word first).length) 32:=by rw [len1,←Nat.add_assoc];exact two.moved
  have mem2:=mem1.copy (by decide) second 32 (by dsimp [second,row];omega) (by dsimp [second,row,valueBase];omega)
    (by rw [len1];dsimp [MEMORY_BYTES] at room;omega) moved2
  have persist' : Persist s t:=by
    intro q hq
    have less : q≠.x4 ∧ q≠.x6 ∧ q≠.x7 ∧ q≠.x14:=by cases q <;> simp [persist] at hq ⊢
    exact (two.other q (persistent hq)).trans ((one.other q (persistent hq)).trans (reserved q less))
  have totalLength : (p++phaseBytes start i h).length=p.length+64:=by rw [fields,List.length_append,List.length_append,len,len]
  have endPC : bodyPC b true hf+peerEnd b=tablePC b (h+1) :=
    (by decide +kernel : ∀ b : Bool,∀ j : Fin 6,bodyPC b true j+peerEnd b=tablePC b (j.val+1)) b hf
  have all:=((liftCalc o math).trans push).trans push'
  refine ⟨t,?_,⟨?_,two.pc.trans (congrArg pcAt endPC),?_,?_,(persist' _ (by unfold persist;decide)).trans state.table,
    (persist' _ (by unfold persist;decide)).trans state.radixThree,fun y=>⟨two.held y,two.count y,
    (persist' _ (by unfold persist;decide)).trans (state.held y).2.2⟩⟩,persist'⟩
  · cases b <;> simpa only [phaseSteps,phaseCycles,if_pos hf.isLt,ite_true,Bool.false_eq_true,ite_false,
        peerSteps,peerCycles] using all
  · rw [fields,←List.append_assoc];exact mem2
  · rw [totalLength];exact two.out.trans (congrArg W (by dsimp [d];omega))
  · rw [nextPos];exact (two.other _ (by simp [peerOther,saved,Machine.Writer.stable])).trans
      ((one.other _ (by simp [peerOther,saved,Machine.Writer.stable])).trans idx)
end CommitGolfCandidate.S16.Open
