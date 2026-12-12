import CommitGolfCandidate.F64RowMachine
import CommitGolfCandidate.F64Actions

namespace CommitGolfCandidate.F64.Fused
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
attribute [local irreducible] execute DetRun readBuffer writeBits

def bits (h : Nat) := if h=1 then SliceWidth.full else if h=6 then .narrow else .short
def inLoc (arena rep : Nat) (r : Row) := if r.height=1 then rep+400*r.index else cellAddr arena r.input

private theorem inValue (a b : Nat) (r : Row) : (inAddr r).value (W a) (W b)=W (inLoc a b r) := by
  unfold inAddr inLoc;split <;> exact (BitVec.ofNat_add ..).symm

private theorem outValue (a b : Nat) (r : Row) : (outAddr r).value (W a) (W b)=W (cellAddr a r.dest) :=
  (BitVec.ofNat_add ..).symm

private theorem projected (H : Compression) (h : Nat) (x y : BitVec 256) :
    (bits h).retain (H (y++x)) = parent .B H h x y := by
  unfold bits parent
  by_cases a : h=1
  · simp only [a,ite_true];rfl
  · by_cases b : h=6 <;> simp [a,b,SliceWidth.retain,projectReply,pad238,TwoPermutationPrototype.RV64.low240] <;> rfl

theorem rowCode (l : Nat) (a : Act) :
    body l a = assignOps (sourceExpr l a.src) .x22 (destImm l a) ++ (bits a.row.height).ops := by
  cases hd : destImm l a <;> simp only [body,hd,assignOps,Option.toList,List.map,List.singleton_append,
    List.cons_append,List.nil_append,List.nil_append,maskOps,bits] <;> split_ifs <;> rfl

structure GroupState (s : MachineState) (arena rep lane : Nat) (leaf bank : Nat → BitVec 256)
    (lastSrc lastDst : Option Ptr) : Prop where
  regs : Realizes s (W arena) (W rep) (table lane lastSrc lastDst)
  cells : CellView s arena bank
  replies : ∀ i<32, readBuffer s (rep+400*i) 64=leaf (2*i+1) ++ leaf (2*i)
  separation : arena+32*18≤rep
  limit : rep+12800≤MEMORY_BYTES
  aAlign : arena%8=0
  rAlign : rep%8=0
  mode : s.getReg .x5=0
  width : s.getReg .x11=64
  kind : s.getReg .x13=0
  mask : s.getReg .x27=16383

def Frame (arena : Nat) (s t : MachineState) :=
  ∀ a n, a+n≤2^64 → (a+n≤arena ∨ arena+32*18≤a) → readBuffer t a n=readBuffer s a n

theorem step {s arena rep lane leaf bank lastSrc lastDst} (im : Image) (o : Oracle) (ip : Nat) (a : Act)
    (ok : valid lane lastSrc lastDst a) (inv : GroupState s arena rep lane leaf bank lastSrc lastDst)
    (here : s.pc=W (4096+4*ip)) (code : Listed im ip (body lane a)) :
    let n := (body lane a).length
    ∃ t, DetRun o im s n t (n+7) 1 ∧ t.pc=W (4096+4*(ip+n)) ∧ Frame arena s t ∧
      (∀ r : Reg, r≠.x7 → r≠.x10 → r≠.x12 → t.getReg r=s.getReg r) ∧
      GroupState t arena rep lane leaf (runRow (parent .B o.compression) leaf bank a.row)
        (some (inAddr a.row)) (some (outAddr a.row)) := by
  obtain ⟨read,write,od,readable,lo,hi⟩:=ok
  let src:=inLoc arena rep a.row
  let dst:=cellAddr arena a.row.dest
  have pv : (sourceExpr lane a.src).value s=W src :=
    (symSound inv.regs _ _ read).trans (inValue ..)
  have prior (no : destImm lane a=none) : s.getReg .x12=W dst := by
    rw [no] at write
    exact (inv.regs .x12 _ write).trans (outValue ..)
  have fresh (k) (set_ : destImm lane a=some k) : s.getReg .x22 + signExtend12 k=W dst := by
    rw [set_] at write
    exact (symSound inv.regs (.immediate .x22 k) _ write).trans (outValue ..)
  have sep:=inv.separation
  have limit:=inv.limit
  have aa:=inv.aAlign
  have ra:=inv.rAlign
  have sa : src%8=0 ∧ src+64≤MEMORY_BYTES := by
    dsimp [src,inLoc];split <;> simp_all [cellAddr] <;> omega
  have da : dst%8=0 ∧ dst+32≤MEMORY_BYTES := by dsimp [dst,cellAddr];constructor <;> omega
  rw [rowCode] at code
  obtain ⟨t,R⟩ := rowMachine o .x22 (by decide) (sourceExpr lane a.src) (destImm lane a)
    (bits a.row.height) src dst here pv prior fresh sa.1 da.1 sa.2 da.2
    inv.mode inv.width inv.kind (Or.inl inv.mask) code
  let v := (bits a.row.height).retain (o.compression (readBuffer s src 64))
  have writeEq : t.mem=(writeBits s (W dst) v).mem := R.mem
  have upd:=inv.cells.update a.row.dest od v writeEq
  have preserve (addr bytes : Nat) (fit : addr+bytes≤2^64)
      (separate : addr+bytes≤dst ∨ dst+32≤addr) : readBuffer t addr bytes=readBuffer s addr bytes :=
    (read_buffer_memory_congr _ _ writeEq addr bytes).trans
      (write_bits_read_outside s v dst addr bytes (da.2.trans (by decide)) fit separate)
  refine ⟨t,by simpa only [rowCode] using R.run,by simpa only [rowCode] using R.pc,?_,R.keep,
    ⟨?_,?_,?_,sep,limit,aa,ra,(R.keep .x5 (by decide) (by decide) (by decide)).trans inv.mode,
    (R.keep .x11 (by decide) (by decide) (by decide)).trans inv.width,
    (R.keep .x13 (by decide) (by decide) (by decide)).trans inv.kind,
    (R.keep .x27 (by decide) (by decide) (by decide)).trans inv.mask⟩⟩
  · intro x n fit off
    apply preserve _ _ fit
    unfold dst cellAddr;omega
  · intro r p val
    by_cases h10 : r = .x10
    · subst r
      change some (inAddr a.row) = some p at val
      cases val
      exact R.inPtr.trans (inValue arena rep a.row).symm
    by_cases h12 : r = .x12
    · subst r
      change some (outAddr a.row) = some p at val
      cases val
      exact R.outPtr.trans (outValue arena rep a.row).symm
    by_cases h7 : r = .x7
    · subst r; change none = some p at val; contradiction
    have oldVal : table lane lastSrc lastDst r = some p := by
      cases r <;> first | contradiction | exact val
    exact (R.keep r h7 h10 h12).trans (inv.regs r p oldVal)
  · refine ⟨upd.small,?_⟩
    intro k hk;rw [upd.live k hk];unfold runRow
    by_cases hit : k=a.row.dest
    · simp only [hit,ite_true]
      by_cases one : a.row.height=1
      · have j : a.row.index<32 := by simpa [one] using readable
        simp only [one,ite_true]
        have eq : src=rep+400*a.row.index := by simp [src,inLoc,one]
        simp [v,eq,inv.replies _ j,bits,one,parent,SliceWidth.retain] <;> rfl
      · have j : a.row.input+1<18 := by simpa [one] using readable
        simp only [one,ite_false]
        have eq : src=cellAddr arena a.row.input := by simp [src,inLoc,one]
        change (bits a.row.height).retain (o.compression (readBuffer s src 64)) = _
        rw [eq,inv.cells.pair j,projected]
    · simp [hit]
  · intro j bound
    rw [preserve _ _ (by unfold MEMORY_BYTES at limit;omega) (Or.inr (by unfold dst cellAddr;omega))]
    exact inv.replies j bound

end CommitGolfCandidate.F64.Fused
