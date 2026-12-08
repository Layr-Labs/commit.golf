import CommitGolfCandidate.S4CodecCode
import CommitGolfCandidate.S4Directions

set_option Elab.async false
namespace CommitGolfCandidate.S4.Codec
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine
open Late (pcAt pc_succ)

def controlReg (r : Reg) := r∉[Reg.x21,.x6,.x7,.x8]
/-- a2c4: the encoder's top bits of piece `p` taken from the whole omitted byte `z`; a2c6: piece 0 without the mask
(bits 0..5 of `z <<< 6` are zero and the byte store drops bits 8 and up). -/
def pieceBits (p : Nat) (z : Word) : Word :=
  if p=3 then z &&& 192 else if p=0 then z <<< (6-2*p) else (z <<< (6-2*p)) &&& 192
/-- a2c6: the encoder ors the bits into the carrier as loaded (no `andi x6,x6,63`). -/
def loadedField (dec : Bool) (old : Byte) (z : Word) (p : Nat) : Word :=
  let a:=old.zeroExtend 64
  if dec then a &&& 63 else a ||| pieceBits p z
def highWord (v : Byte) : Word := v.zeroExtend 64 >>> 6
def preValue (dec : Bool) (old : Byte) (z : Word) : Word := if dec then highWord old else z
/-- a2c5: the piece's prefix: its lead (0 or 1 words), the carrier `lbu`, the bit work. -/
def preLen (dec : Bool) (p idx : Nat) := (lead dec idx).length+1+(compute dec p).length

private theorem shortImm : ∀ j : Fin 331,signExtend12 (BitVec.ofNat 12 j.val)=W j.val := by decide
theorem immediate (j : Nat) (b : j<331) : signExtend12 (BitVec.ofNat 12 j)=W j := shortImm ⟨j,b⟩
theorem prevAddr (base c : Nat) (hc : c<1309) :
    W (base+Carry.prev c)+signExtend12 (BitVec.ofNat 12 (Carry.delta c))=W (base+Carry.carrier c) := by
  have g:=Carry.walk c hc
  rw [immediate _ (by omega),←BitVec.ofNat_add];exact congrArg W (by omega)

structure PrefixResult (dec : Bool) (p idx : Nat) (c : Code) (s t : MachineState) (site base : Nat) : Prop where
  run : Runs c s t (preLen dec p idx) (preLen dec p idx)
  pc : t.pc=pcAt (site+preLen dec p idx)
  mem : t.mem=s.mem
  addr : t.getReg .x21=W (base+ptrAfter dec idx)
  slot : t.getReg .x21+signExtend12 (offImm dec idx)=W (base+Carry.carrier idx)
  val : t.getReg .x6=loadedField dec (byte s (base+Carry.carrier idx)) (s.getReg .x7) p
  next : t.getReg .x7=preValue dec (byte s (base+Carry.carrier idx)) (s.getReg .x7)
  accumulator : dec=true → t.getReg .x8=s.getReg .x8
  keep : ∀ r,controlReg r → t.getReg r=s.getReg r

private theorem computeFacts (d : Bool) (p : Nat) (hp : p<4) :
    (compute d p).all (fun op=>op.dst != .x0)=true ∧ Sym.requirements Sym.original (compute d p)=[] ∧
    Sym.price (compute d p)=(compute d p).length ∧ registersPreserved (compute d p) [.x6,.x7,.x8] := by
  interval_cases p <;> cases d <;> exact ⟨rfl,rfl,rfl,by decide⟩
private theorem computeX6 (p : Nat) (hp : p<4) (v : MachineState) :
    (Sym.evaluated (compute false p) v).getReg .x6=v.getReg .x6 ||| pieceBits p (v.getReg .x7) := by
  interval_cases p <;> rfl
private theorem computeX7 (p : Nat) (hp : p<4) (v : MachineState) :
    (Sym.evaluated (compute false p) v).getReg .x7=v.getReg .x7 := by
  interval_cases p <;> rfl

/-- a2c5: the piece's lead moves `x21` from `ptrBefore` to `ptrAfter` and keeps every other register and memory. -/
theorem runLead (dec : Bool) (c : Code) (s : MachineState) (site base idx : Nat) (ci : idx<1309)
    (pc : s.pc=pcAt site) (room : site+(lead dec idx).length≤c.count)
    (code : Matches c site ((lead dec idx).map Sym.Calc.instr))
    (ptr : s.getReg .x21=W (base+ptrBefore dec idx)) :
    ∃ u,Runs c s u (lead dec idx).length (lead dec idx).length ∧ u.pc=pcAt (site+(lead dec idx).length) ∧
      u.mem=s.mem ∧ u.getReg .x21=W (base+ptrAfter dec idx) ∧ (∀ r,r≠.x21 → u.getReg r=s.getReg r) := by
  have spec:=anchorSpec idx ci
  cases dec with
  | true =>
    let off:=BitVec.ofNat 12 (Carry.delta idx)
    have one : (lead true idx).length=1:=rfl
    have layout : Matches c site [.ADDI .x21 .x21 off]:=code
    refine ⟨execInstrBr s (.ADDI .x21 .x21 off),stepAdd c s site .x21 .x21 off (by omega) pc layout.head,
      addPC .x21 .x21 off pc,rfl,?_,fun r h=>keepAdd s .x21 .x21 r off (Ne.symm h)⟩
    rw [getAfterAdd s .x21 .x21 off (by decide),ptr];exact prevAddr base idx ci
  | false =>
    by_cases mv : moves idx=true
    · have hl : lead false idx=[.addi .x21 .x21 2040]:=by simp [lead,mv]
      have one : (lead false idx).length=1:=by rw [hl];rfl
      have layout : Matches c site [.ADDI .x21 .x21 2040]:=by rw [hl] at code;exact code
      rw [one]
      refine ⟨execInstrBr s (.ADDI .x21 .x21 2040),stepAdd c s site .x21 .x21 2040 (by omega) pc layout.head,
        addPC .x21 .x21 2040 pc,rfl,?_,fun r h=>keepAdd s .x21 .x21 r 2040 (Ne.symm h)⟩
      have e := spec.2.2;rw [if_pos mv] at e
      rw [getAfterAdd s .x21 .x21 2040 (by decide),ptr,show signExtend12 (2040 : BitVec 12)=W 2040 by decide,
        ←BitVec.ofNat_add];exact congrArg W (by simp only [ptrBefore,ptrAfter,Bool.false_eq_true,ite_false];omega)
    · have hl : lead false idx=[]:=by simp [lead,mv]
      have zero : (lead false idx).length=0:=by rw [hl];rfl
      rw [zero]
      refine ⟨s,Runs.refl c s,pc,rfl,?_,fun _ _=>rfl⟩
      have e := spec.2.2;rw [if_neg mv] at e
      rw [ptr];exact congrArg W (by simp only [ptrBefore,ptrAfter,Bool.false_eq_true,ite_false];omega)

theorem runPrefix (dec : Bool) (p : Nat) (hp : p<4) (c : Code) (s : MachineState) (site base idx : Nat) (ci : idx<1309)
    (pc : s.pc=pcAt site) (room : site+preLen dec p idx≤c.count)
    (matchesCode : Matches c site ((before dec idx p).map Sym.Calc.instr))
    (ptr : s.getReg .x21=W (base+ptrBefore dec idx)) (bound : base+70080≤MEMORY_BYTES) :
    ∃ t,PrefixResult dec p idx c s t site base := by
  let a:=base+Carry.carrier idx
  let L:=(lead dec idx).length
  have parts : Matches c site ((lead dec idx).map Sym.Calc.instr++
      (.LBU .x6 .x21 (offImm dec idx)::(compute dec p).map Sym.Calc.instr)):=by
    simpa only [before,List.map_append,List.map_cons,List.map_nil,List.singleton_append,List.append_assoc,Sym.Calc.instr]
      using matchesCode
  have leadCode:=parts.left
  have rest:=parts.right
  rw [List.length_map] at rest
  obtain ⟨cNZ,cReads,cost,cKeep⟩:=computeFacts dec p hp
  have roomL : site+L≤c.count:=by unfold preLen at room;dsimp only [L];omega
  obtain ⟨u,leadRun,ip1,umem,ra0,ukeep⟩:=runLead dec c s site base idx ci pc roomL leadCode ptr
  have spec:=anchorSpec idx ci
  have ra : u.getReg .x21+signExtend12 (offImm dec idx)=W a:=by
    rw [ra0];cases dec
    · simp only [offImm,ptrAfter,Bool.false_eq_true,ite_false];rw [spec.2.1,←BitVec.ofNat_add];exact congrArg W (by
        dsimp only [a];omega)
    · simp only [offImm,ptrAfter,ite_true];exact BitVec.add_zero _
  let v:=execInstrBr u (.LBU .x6 .x21 (offImm dec idx))
  have okA : a+1≤MEMORY_BYTES:=by dsimp only [a];have:=(Carry.location idx ci).2;omega
  have valid : memoryArgumentsValid u (.LBU .x6 .x21 (offImm dec idx))=true:=by
    change accessValid (u.getReg .x21+signExtend12 (offImm dec idx)) 1=true
    rw [ra];exact Safe.valid ⟨okA,Nat.mod_one _⟩
  have step2 : Runs c u v 1 1:=one (by unfold preLen at room;dsimp only [L] at *;omega) ip1 _ rest.head
    (by simp only [ordinaryStep,if_pos valid];rfl)
  have ip2 : v.pc=pcAt (site+L+1):=(congrArg (·+4) ip1).trans (pc_succ (site+L)).symm
  let t:=Sym.evaluated (compute dec p) v
  have preSize : site+L+1+(compute dec p).length≤c.count:=by unfold preLen at room;dsimp only [L];omega
  obtain ⟨run,regs,frame,endPC⟩:=calcRegs c v (compute dec p) (site+L+1) ip2 preSize rest.tail cNZ cReads
  have rd6 : v.getReg .x6=(byte s a).zeroExtend 64:=by
    change (u.getByte (u.getReg .x21+signExtend12 (offImm dec idx))).zeroExtend 64=_
    rw [ra];simp only [byte,MachineState.getByte,MachineState.getMem,umem]
  have rd7 : v.getReg .x7=s.getReg .x7:=(MachineState.getReg_setPC.trans
    (MachineState.getReg_setReg_ne _ _ _ _ (by decide))).trans (ukeep _ (by decide))
  have fr : v.mem=s.mem:=umem
  have keep0 (r : Reg) (nr : controlReg r) : v.getReg r=s.getReg r:=by
    have diff : Reg.x21≠r ∧ Reg.x6≠r:=by
      unfold controlReg at nr;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at nr
      exact ⟨Ne.symm nr.1,Ne.symm nr.2.1⟩
    exact MachineState.getReg_setPC.trans ((MachineState.getReg_setReg_ne _ _ _ _ diff.2).trans (ukeep r (Ne.symm diff.1)))
  have v21 : v.getReg .x21=u.getReg .x21:=MachineState.getReg_setPC.trans
    (MachineState.getReg_setReg_ne _ _ _ _ (by decide))
  rw [cost] at run
  have t21 : t.getReg .x21=u.getReg .x21:=(outsideCalc (compute dec p) v t regs [.x6,.x7,.x8] cKeep .x21 (by decide)).trans v21
  refine ⟨t,⟨?_,?_,frame.trans fr,?_,?_,?_,?_,?_,?_⟩⟩
  · unfold preLen;exact (leadRun.trans step2).trans run
  · exact endPC.trans (congrArg pcAt (by unfold preLen;dsimp only [L];omega))
  · exact t21.trans ra0
  · rw [t21];exact ra
  · cases dec
    · show (Sym.evaluated (compute false p) v).getReg .x6=_
      rw [computeX6 p hp v,rd6,rd7];rfl
    · change v.getReg .x6 &&& 63=_;rw [rd6];rfl
  · cases dec
    · show (Sym.evaluated (compute false p) v).getReg .x7=_
      exact (computeX7 p hp v).trans rd7
    · change v.getReg .x6 >>> 6=_;rw [rd6];rfl
  · intro yes;subst dec
    have e8 : (Sym.evaluated (compute true p) v).getReg .x8=v.getReg .x8:=rfl
    exact e8.trans ((MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ (by decide))).trans
      (ukeep .x8 (by decide)))
  · intro r nr
    have away : r∉[Reg.x6,.x7,.x8]:=by intro h;exact nr (List.mem_cons_of_mem _ h)
    exact (outsideCalc (compute dec p) v t regs [.x6,.x7,.x8] cKeep r away).trans (keep0 r nr)
end CommitGolfCandidate.S4.Codec
