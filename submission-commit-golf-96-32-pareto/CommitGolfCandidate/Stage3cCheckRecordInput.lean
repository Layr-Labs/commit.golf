import CommitGolfCandidate.Stage3cCheckPath
import CommitGolfCandidate.Stage3cCheckDispatch
set_option Elab.async false
namespace CommitGolfCandidate.Chained.BinaryMachine.Check
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Open (W Outside)
def RecordFrame (s t : MachineState) := ∀ q<MEMORY_BYTES,q%8=0 →
  (q<leafBuf ∨ leafBuf+800≤q) → (q<saltBuf ∨ saltBuf+64≤q) → Open.wordAt t q=Open.wordAt s q
theorem RecordFrame.trans {s t u} (a : RecordFrame s t) (b : RecordFrame t u) : RecordFrame s u :=
  fun q h al w salt=>(b q h al w salt).trans (a q h al w salt)
theorem RecordFrame.cache {s t} (m : Outside s t leafBuf 800) : RecordFrame s t:=fun q h a l _=>m q h a l
theorem RecordFrame.row {s t} (m : RowFrame s t) : RecordFrame s t:=fun q h a l _=>m q h a (by change q<65536 ∨ 65536+800≤q at l;change q<65792 ∨ 65792+544≤q;omega)
theorem RecordFrame.salt {s t} (m : Outside s t saltBuf 64) : RecordFrame s t:=fun q h a _ l=>m q h a l
theorem RecordFrame.same {s t : MachineState} (m : t.mem=s.mem) : RecordFrame s t:=fun q _ _ _ _=>congrFun m (W q)

/-- The batch prelude's stored word: base tag minus 184 * (i0 / 2), kept at saltBuf+64 for the records. -/
def tagBase (x : CheckInput) : Word :=
  W (Reader.window (Pw.packedInput x) 0 64) - W (184*((Pw.recordIndex x.positions 0).val/2))
structure RecordRegs (b : Bool) (x : CheckInput) (r : Nat) (s : MachineState) : Prop where
  root : s.getReg .x8=W rootBase
  indices : s.getReg .x9=W (indexBase+8*r)
  values : s.getReg .x18=W (valueBase+256*r)
  count : s.getReg .x23=W (x.positions.card-r)
  leaf : s.getReg .x24=W leafBuf
  fixed : PathRegs s
  stream : WireCursor b x s ((64+3690*r)) (792*r)
  high : HighInput x s
  stored : b=true → Open.wordAt s (saltBuf+64)=tagBase x

def recordHead (b : Bool) : List Sym.Calc:=if b then [.ld .x14 .x9 0,.addi .x9 .x9 8] else [.ld .x14 .x9 0,.addi .x9 .x9 8,.lui .x6 32]
/-- Where the salt read starts: the batch record block (2163) or the plain copy (1110). -/
def saltEntry (b : Bool) := if b then 2163 else 1110
theorem record_head (o : Oracle) (x : CheckInput) (r : Nat) (b : Bool) (s : MachineState) (hr : r<x.positions.card)
    (pc : s.pc=pcAt (recordBegin b)) (reg : RecordRegs b x r s) :
    ∃ t,Flow o s t 3 0 ∧ t.pc=pcAt (saltEntry b) ∧ t.getReg .x14=W (Pw.recordIndex x.positions r).val ∧
      t.getReg .x9=W (indexBase+8*(r+1)) ∧ (b=false → t.getReg .x6=W saltBuf) ∧ t.mem=s.mem ∧
      ∀ q,q∉([.x6,.x9,.x10,.x14] : List Reg)→t.getReg q=s.getReg q := by
  let a:=indexBase+8*r
  have cap : x.positions.card≤LENGTH:=by simpa using Finset.card_le_univ x.positions
  change x.positions.card≤16777216 at cap
  have bound : a+8≤MEMORY_BYTES:=by dsimp [a,indexBase,MEMORY_BYTES];omega
  have align : a%8=0:=by dsimp [a,indexBase];omega
  have ea : s.getReg .x9+0#64=W a:=by rw [BitVec.add_zero];exact reg.indices
  have site : ∀ mode : Bool,Sym.Listed (recordHead mode) (recordBegin mode):=by decide +kernel
  have valid : ∀ e∈Sym.requirements Sym.original (recordHead b),accessValid (e.1.eval s) e.2=true:=by
    intro e he
    have he' : e∈[(Sym.Expr.op .add (.reg .x9) (.lit 0),8)] := by cases b <;> exact he
    obtain rfl:=List.mem_singleton.mp he'
    change accessValid (s.getReg .x9+0#64) 8=true;rw [ea];apply access_ok _ _ bound (by change _≤2^36 at bound;omega) align
  obtain ⟨flow,regs,mem,ip⟩:=Sym.compiled o _ _ s pc (site b) valid
  have live : s.getMem (s.getReg .x9+0#64)=W (Pw.recordIndex x.positions r).val:=by
    rw [ea];exact (reg.high a (by dsimp [a,indexBase,rootBase];omega) (by omega) align).trans (loaded_index x r hr)
  have advance : s.getReg .x9+8#64=W (indexBase+8*(r+1)) := (congrArg (·+8#64) reg.indices).trans
    ((BitVec.ofNat_add (indexBase+8*r) 8).symm.trans (congrArg W (by omega)))
  cases b
  · refine ⟨_,flow,ip,?_,?_,fun _=>?_,mem,?_⟩
    · exact (regs .x14).trans live
    · exact (regs .x9).trans advance
    · exact (regs .x6).trans rfl
    · intro q h;apply (regs q).trans;cases q <;> first | (exfalso;apply h;decide) | rfl
  · let u:=Sym.evaluated (recordHead true) s
    have jp : JumpSite 234 2163 .x0 := by decide +kernel
    have leap:=jump o u 234 2163 .x0 jp ip
    have keep (q : Reg) : ((u.setReg .x0 (pcAt (234+1))).setPC (pcAt 2163)).getReg q=u.getReg q := by
      rw [MachineState.getReg_setPC];cases q <;> rfl
    refine ⟨_,flow.trans leap,rfl,?_,?_,fun h=>absurd h (by decide),rfl,?_⟩
    · exact (keep _).trans ((regs .x14).trans live)
    · exact (keep _).trans ((regs .x9).trans advance)
    · intro q h;apply (keep q).trans;apply (regs q).trans;cases q <;> first | (exfalso;apply h;decide) | rfl
end CommitGolfCandidate.Chained.BinaryMachine.Check
