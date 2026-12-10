import CommitGolfCandidate.F64Assign
import CommitGolfCandidate.F64Hash

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64
set_option Elab.async false
set_option maxHeartbeats 550000
attribute [local irreducible] execute DetRun writeBits readBuffer

inductive SliceWidth where | full | short | narrow deriving DecidableEq, Repr

def SliceWidth.retain : SliceWidth → BitVec 256 → BitVec 256
  | .full, x => x
  | .short, x => projectReply x
  | .narrow, x => pad238 x

def SliceWidth.ops : SliceWidth → List Instr
  | .full => [.ECALL]
  | .short => [.ECALL,.SH .x12 .x0 30]
  | .narrow => [.ECALL,.LHU .x7 .x12 28,.AND .x7 .x7 .x27,.SW .x12 .x7 28]

def Listed (im : Image) (ip : Nat) (ops : List Instr) : Prop :=
  ∀ j (h : j<ops.length), Site im (ip+j) ops[j]

theorem listedAppend {im ip xs ys} (all_ : Listed im ip (xs++ys)) :
    Listed im ip xs ∧ Listed im (ip+xs.length) ys := by
  constructor
  · intro j hj
    have p:=all_ j (by simp;omega)
    simpa only [List.getElem_append_left hj] using p
  · intro j hj
    have p:=all_ (xs.length+j) (by simp [hj])
    have b : ¬xs.length+j<xs.length := by omega
    simpa only [List.getElem_append_right (by omega : xs.length ≤ xs.length+j), Nat.add_sub_cancel_left,
      Nat.add_assoc] using p

private theorem hashWithWidth {im s ip src dst} (o : Oracle) (w : SliceWidth)
    (h : HashInput im s ip src dst) (mask : s.getReg .x27=16383 ∨ w≠.narrow)
    (listed : Listed im ip w.ops) :
    ∃ t, HashEffect o im s t w.ops.length dst (w.retain (o.compression (readBuffer s src 64))) := by
  cases w with
  | full => exact ⟨_,fullHash o h⟩
  | short => exact hash240 o h (listed 1 (by decide))
  | narrow => exact hash238 o h (mask.resolve_right (by simp)) (listed 1 (by decide))
                (listed 2 (by decide)) (listed 3 (by decide))

def assignOps (src : AddressExpr) (b : Reg) (offset : Option (BitVec 12)) : List Instr :=
  match offset with
  | none => [src.op .x10]
  | some k => [src.op .x10,.ADDI .x12 b k]

structure RowResult (o : Oracle) (im : Image) (s t : MachineState) (ip steps src dst : Nat)
    (v : BitVec 256) : Prop where
  run : DetRun o im s steps t (steps+7) 1
  pc : t.pc=W (4096+4*(ip+steps))
  inPtr : t.getReg .x10=W src
  outPtr : t.getReg .x12=W dst
  keep : ∀ r : Reg, r≠.x7 → r≠.x10 → r≠.x12 → t.getReg r=s.getReg r
  mem : t.mem=(writeBits s (W dst) v).mem

theorem rowMachine {im s ip} (o : Oracle) (b : Reg) (noAlias : b≠.x10)
    (e : AddressExpr) (off : Option (BitVec 12)) (w : SliceWidth) (src dst : Nat)
    (here : s.pc=W (4096+4*ip)) (source : e.value s=W src)
    (reuse : off=none → s.getReg .x12=W dst)
    (assign : ∀ k,off=some k → s.getReg b+signExtend12 k=W dst)
    (aS : src%8=0) (aD : dst%8=0) (bS : src+64≤MEMORY_BYTES) (bD : dst+32≤MEMORY_BYTES)
    (mode : s.getReg .x5=0) (width : s.getReg .x11=64) (kind : s.getReg .x13=0)
    (mask : s.getReg .x27=16383 ∨ w≠.narrow)
    (sites : Listed im ip (assignOps e b off++w.ops)) :
    let n := (assignOps e b off++w.ops).length
    ∃ t, RowResult o im s t ip n src dst (w.retain (o.compression (readBuffer s src 64))) := by
  obtain ⟨ins,hs⟩:=listedAppend sites
  let k:=if off.isSome then 2 else 1
  have len : (assignOps e b off).length=k := by cases off <;> rfl
  have f : Site im ip (e.op .x10) := by cases off <;> exact ins 0 (by simp [assignOps])
  obtain ⟨u,run,up,regs⟩:=assignArgs o im s ip e (W dst) b noAlias off here f reuse
    (fun a ha=>⟨assign a ha,by subst off;exact ins 1 (by simp [assignOps])⟩)
  have ipu : u.pc=W (4096+4*(ip+k)) := up
  rw [len] at hs
  have call : Site im (ip+k) .ECALL := by cases w <;> exact hs 0 (by decide)
  have args : HashInput im u (ip+k) src dst :=
    ⟨ipu,call,(regs.keep .x5 (by decide) (by decide)).trans mode,
      (regs.keep .x11 (by decide) (by decide)).trans width,
      (regs.keep .x13 (by decide) (by decide)).trans kind,regs.source.trans source,regs.dest,aS,aD,bS,bD⟩
  have mask' : u.getReg .x27=16383 ∨ w≠.narrow := mask.imp_left ((regs.keep .x27 (by decide) (by decide)).trans ·)
  obtain ⟨t,H⟩:=hashWithWidth o w args mask' hs
  have inp := read_buffer_memory_congr u s regs.mem src 64
  have size : (assignOps e b off++w.ops).length=k+w.ops.length := by simp only [List.length_append,len]
  dsimp only;rw [size]
  refine ⟨t,?_,?_,(H.stable .x10 (by decide)).trans (regs.source.trans source),
    (H.stable .x12 (by decide)).trans regs.dest,fun r h7 h10 h12=>(H.stable r h7).trans (regs.keep r h10 h12),?_⟩
  · simpa only [Nat.add_assoc,Nat.zero_add] using run.trans H.run
  · rw [H.next,ipu,←BitVec.ofNat_add];congr 1;omega
  · rw [H.mem,inp]
    exact write_bits_memory_congr u s (W dst) _ regs.mem

end CommitGolfCandidate.F64
