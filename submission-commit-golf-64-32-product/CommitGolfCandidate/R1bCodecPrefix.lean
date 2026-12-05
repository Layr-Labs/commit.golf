import CommitGolfCandidate.R1bCodecCode
namespace CommitGolfCandidate.R1b.Codec
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Machine
open R1bPC (pcAt pc_succ)

def controlReg (r : Reg) := r∉[Reg.x21,.x6,.x7,.x8]
def loadedField (dec : Bool) (old : Byte) (z : Word) : Word :=
  let a:=old.zeroExtend 64
  if dec then a &&& 63 else a ||| (z <<< 6)
def highWord (v : Byte) : Word := v.zeroExtend 64 >>> 6
def preValue (dec : Bool) (old : Byte) (z : Word) : Word := if dec then highWord old else z
def preLen (d : Bool) (c : Nat) := (moveOps d c).length+3

private theorem shortImm : ∀ j : Fin 353,signExtend12 (BitVec.ofNat 12 j.val)=W j.val := by decide
theorem immediate (j : Nat) (b : j<353) : signExtend12 (BitVec.ofNat 12 j)=W j := shortImm ⟨j,b⟩
private theorem offsets (d : Bool) (c : Nat) (bounded : c<1396) :
    cursor d (Carry.prev c) + advance d c = cursor d (Carry.carrier c) ∧
    cursor d (Carry.carrier c) + fieldOffset d c = Carry.carrier c ∧
    signExtend12 (BitVec.ofNat 12 (advance d c)) = W (advance d c) ∧
    signExtend12 (BitVec.ofNat 12 (fieldOffset d c)) = W (fieldOffset d c) :=
  (show ∀ b : Bool, ∀ i : Fin 1396,
    cursor b (Carry.prev i.val) + advance b i.val = cursor b (Carry.carrier i.val) ∧
    cursor b (Carry.carrier i.val) + fieldOffset b i.val = Carry.carrier i.val ∧
    signExtend12 (BitVec.ofNat 12 (advance b i.val)) = W (advance b i.val) ∧
    signExtend12 (BitVec.ofNat 12 (fieldOffset b i.val)) = W (fieldOffset b i.val) by decide) d ⟨c,bounded⟩

structure PrefixResult (dec : Bool) (c : Code) (s t : MachineState) (site base idx a : Nat) : Prop where
  run : Runs c s t (preLen dec idx) (preLen dec idx)
  pc : t.pc=pcAt (site+preLen dec idx)
  mem : t.mem=s.mem
  cursorReg : t.getReg .x21=W (base + cursor dec (Carry.carrier idx))
  addr : t.getReg .x21+signExtend12 (BitVec.ofNat 12 (fieldOffset dec idx))=W a
  val : t.getReg .x6=loadedField dec (byte s a) (s.getReg .x7)
  next : t.getReg .x7=preValue dec (byte s a) (s.getReg .x7)
  accumulator : dec=true → t.getReg .x8=s.getReg .x8
  keep : ∀ r,controlReg r → t.getReg r=s.getReg r

theorem before_length (d : Bool) (c : Nat) : (before d c).length = preLen d c := by
  cases d <;> simp [before,compute,preLen]
theorem runPrefix (dec : Bool) (c : Code) (s : MachineState) (site base idx : Nat) (ci : idx<1396)
    (pc : s.pc=pcAt site) (room : site+preLen dec idx≤c.count)
    (matchesCode : Matches c site ((before dec idx).map Sym.Calc.instr))
    (ptr : s.getReg .x21=W (base+cursor dec (Carry.prev idx))) (bound : base+67488≤MEMORY_BYTES) :
    ∃ t,PrefixResult dec c s t site base idx (base+Carry.carrier idx) := by
  let a:=base+Carry.carrier idx
  let moves:=moveOps dec idx
  let m:=moves.length
  let off:=BitVec.ofNat 12 (fieldOffset dec idx)
  let u:=Sym.evaluated moves s
  let v:=execInstrBr u (.LBU .x6 .x21 off)
  have space : site+m+3≤c.count:=room
  have layout : Matches c site ((moves.map Sym.Calc.instr)++(.LBU .x6 .x21 off)::(compute dec).map Sym.Calc.instr):=by
    simpa only [before,List.map_append,List.map_cons,Sym.Calc.instr] using matchesCode
  have rest:=layout.right
  rw [List.length_map] at rest
  have start:=calcRegs c s moves site pc (by omega) layout.left
    (by unfold moves moveOps;split <;> rfl) (by unfold moves moveOps;split <;> rfl)
  obtain ⟨moveRun,moveRegs,moveMem,movePC⟩:=start
  have movePrice : Sym.price moves=m:=by dsimp [m,moves,moveOps];split <;> rfl
  rw [movePrice] at moveRun
  obtain ⟨advanceEq,offsetEq,advanceImm,offsetImm⟩:=offsets dec idx ci
  have moved : u.getReg .x21=W (base+cursor dec (Carry.carrier idx)):=by
    by_cases same : advance dec idx=0
    · have nilMoves : moves=[]:=by simp [moves,moveOps,same]
      simpa only [u,nilMoves,Sym.evaluated,List.map_nil,List.foldl_nil] using
        ptr.trans (congrArg (fun n => W (base+n)) (by simpa [same] using advanceEq))
    · change (Sym.evaluated (moveOps dec idx) s).getReg .x21 = _
      rw [moveOps,if_neg same]
      change s.getReg .x21 + signExtend12 (BitVec.ofNat 12 (advance dec idx))=_
      rw [ptr,advanceImm,←BitVec.ofNat_add,Nat.add_assoc,advanceEq]
  have ra : u.getReg .x21+signExtend12 off=W a:=by
    rw [moved,offsetImm,←BitVec.ofNat_add,Nat.add_assoc,offsetEq]
  have okA : a+1≤MEMORY_BYTES:=by dsimp only [a];have:=(Carry.location idx ci).2;omega
  have valid : memoryArgumentsValid u (.LBU .x6 .x21 off)=true:=by
    change accessValid (u.getReg .x21+signExtend12 off) 1=true
    rw [ra];exact Safe.valid ⟨okA,Nat.mod_one _⟩
  have readRun : Runs c u v 1 1:=one (by omega) movePC _ rest.head (by change (if memoryArgumentsValid u (.LBU .x6 .x21 off) then some v else none) = _; rw [if_pos valid])
  have ip2 : v.pc=pcAt (site+m+1):=(congrArg (·+4) movePC).trans (pc_succ (site+m)).symm
  let t:=Sym.evaluated (compute dec) v
  have compLen : (compute dec).length=2:=by cases dec <;> rfl
  obtain ⟨run,regs,frame,endPC⟩:=calcRegs c v (compute dec) (site+m+1) ip2 (by omega) rest.tail
    (by cases dec <;> rfl) (by cases dec <;> rfl)
  have cost : Sym.price (compute dec)=2:=by cases dec <;> rfl
  rw [cost] at run
  have rd6 : v.getReg .x6=(byte s a).zeroExtend 64:=by
    change (u.getByte (u.getReg .x21+signExtend12 off)).zeroExtend 64=_
    rw [ra]
    simp only [byte,MachineState.getByte,MachineState.getMem,moveMem,u]
  have stayed (r : Reg) (h : r≠.x21) : u.getReg r=s.getReg r:=
    outsideCalc moves s u moveRegs [.x21] (by unfold moves moveOps;split <;> rfl) r (by simpa)
  have rd7 : v.getReg .x7=s.getReg .x7:=stayed .x7 (by decide)
  have fr : v.mem=s.mem:=moveMem
  have keep0 (r : Reg) (nr : controlReg r) : v.getReg r=s.getReg r:=by
    have diff : Reg.x21≠r ∧ Reg.x6≠r:=by
      unfold controlReg at nr;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at nr
      exact ⟨Ne.symm nr.1,Ne.symm nr.2.1⟩
    exact MachineState.getReg_setPC.trans ((MachineState.getReg_setReg_ne _ _ _ _ diff.2).trans (stayed r (Ne.symm diff.1)))
  have cursorAt : t.getReg .x21=W (base+cursor dec (Carry.carrier idx)) :=
    (outsideCalc (compute dec) v t regs [.x6,.x7,.x8] (by cases dec <;> decide) .x21 (by decide)).trans moved
  refine ⟨t,⟨?_,?_,frame.trans fr,cursorAt,?_,?_,?_,?_,?_⟩⟩
  · rw [compLen] at run
    exact (moveRun.trans readRun).trans run
  · exact endPC.trans (congrArg pcAt (by change site+m+1+(compute dec).length=site+(m+3);omega))
  · rw [cursorAt,offsetImm,←BitVec.ofNat_add,Nat.add_assoc,offsetEq]
  · cases dec
    · change (v.getReg .x6) ||| (v.getReg .x7 <<< 6)=_;rw [rd6,rd7];rfl
    · change v.getReg .x6 &&& 63=_;rw [rd6];rfl
  · cases dec
    · exact rd7
    · change v.getReg .x6 >>> 6=_;rw [rd6];rfl
  · intro yes;subst dec; exact stayed .x8 (by decide)
  · intro r nr
    have away : r∉[Reg.x6,.x7,.x8]:=by intro h;exact nr (List.mem_cons_of_mem _ h)
    exact (outsideCalc (compute dec) v t regs [.x6,.x7,.x8] (by cases dec <;> decide) r away).trans (keep0 r nr)
end CommitGolfCandidate.R1b.Codec
