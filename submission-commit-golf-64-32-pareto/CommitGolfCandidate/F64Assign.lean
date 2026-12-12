import CommitGolfCandidate.F64FullHash

set_option Elab.async false
namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
attribute [local irreducible] execute DetRun

inductive AddressExpr where
  | immediate (base : Reg) (offset : BitVec 12)
  | sum (left right : Reg)

def AddressExpr.op (dst : Reg) : AddressExpr → Instr
  | .immediate b k => .ADDI dst b k
  | .sum a b => .ADD dst a b

def AddressExpr.value (s : MachineState) : AddressExpr → Word
  | .immediate b k => s.getReg b + signExtend12 k
  | .sum a b => s.getReg a + s.getReg b

theorem assignStep (o : Oracle) (im : Image) (s : MachineState)
    (dst : Reg) (e : AddressExpr) (ip : Nat) (pc : s.pc=W (4096+4*ip))
    (atSite : Site im ip (e.op dst)) :
    DetRun o im s 1 ((s.setReg dst (e.value s)).setPC (s.pc+4)) 1 0 := by
  cases e with
  | immediate b k =>
    exact DetRun.step1 (atSite s pc) (s':=(s.setReg dst (s.getReg b + signExtend12 k)).setPC (s.pc+4)) rfl rfl
  | sum a b =>
    exact DetRun.step1 (atSite s pc) (s':=(s.setReg dst (s.getReg a + s.getReg b)).setPC (s.pc+4)) rfl rfl

structure Assigned (s u : MachineState) (src dst : Word) : Prop where
  source : u.getReg .x10=src
  dest : u.getReg .x12=dst
  mem : u.mem=s.mem
  keep : ∀ r : Reg, r≠.x10 → r≠.x12 → u.getReg r=s.getReg r

theorem assignArgs (o : Oracle) (im : Image) (s : MachineState) (ip : Nat)
    (src : AddressExpr) (dst : Word) (dstBase : Reg) (notSrc : dstBase≠.x10) (dstOp : Option (BitVec 12))
    (pc : s.pc=W (4096+4*ip)) (code : Site im ip (src.op .x10))
    (old : dstOp=none → s.getReg .x12=dst)
    (new_ : ∀ k, dstOp=some k → s.getReg dstBase+signExtend12 k=dst ∧
      Site im (ip+1) (.ADDI .x12 dstBase k)) :
    let n:=if dstOp.isSome then 2 else 1
    ∃ u, DetRun o im s n u n 0 ∧ u.pc=W (4096+4*(ip+n)) ∧ Assigned s u (src.value s) dst := by
  let t:=(s.setReg .x10 (src.value s)).setPC (s.pc+4)
  have first : DetRun o im s 1 t 1 0 := assignStep o im s .x10 src ip pc code
  have pc1 : t.pc=W (4096+4*(ip+1)) := by
    change s.pc+4=_
    rw [pc,show (4 : Word)=W 4 by rfl,←BitVec.ofNat_add];congr 1 <;> omega
  have src1 : t.getReg .x10=src.value s := rfl
  have keep1 (r : Reg) (hr : r≠.x10) : t.getReg r=s.getReg r := by
    simp only [t,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  cases dstOp with
  | none =>
    exact ⟨t, first, pc1, src1, (keep1 _ (by decide)).trans (old rfl), rfl, fun r h1 _=>keep1 r h1⟩
  | some k =>
    obtain ⟨ptr,enc⟩:=new_ k rfl
    let u:=(t.setReg .x12 (t.getReg dstBase+signExtend12 k)).setPC (t.pc+4)
    have second : DetRun o im t 1 u 1 0 :=
      assignStep o im t .x12 (.immediate dstBase k) _ pc1 enc
    have next : u.pc=W (4096+4*(ip+2)) := by
      change t.pc+4=_
      rw [pc1,show (4 : Word)=W 4 by rfl,←BitVec.ofNat_add];congr 1 <;> omega
    have keep2 (r : Reg) (hr : r≠.x12) : u.getReg r=t.getReg r := by
      simp only [u,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
    refine ⟨u, DetRun.trans first second, next,(keep2 _ (by decide)).trans src1,?_,rfl,
      fun r h1 h2=>(keep2 r h2).trans (keep1 r h1)⟩
    change t.getReg dstBase+signExtend12 k=dst
    rw [keep1 _ notSrc,ptr]

end CommitGolfCandidate.F64
