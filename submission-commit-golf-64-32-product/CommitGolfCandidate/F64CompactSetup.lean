import RiscvZkvm.Rv64.Execution

/- Reuse the unmodified postcondition by proving full machine state equality.
   All additions to offset registers are signed 12-bit immediates. -/
namespace CommitGolfCandidate.F64.Compact
open RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def original : List Instr :=
  [.LUI .x28 3, .ADDI .x28 .x28 512,
   .LUI .x23 1, .ADDI .x23 .x23 2728, .ADD .x23 .x20 .x23,
   .LUI .x19 1, .ADDI .x19 .x19 2440,
   .LUI .x24 1, .ADDI .x24 .x24 3640,
   .LUI .x25 1, .ADDI .x25 .x25 344,
   .LUI .x26 1, .ADDI .x26 .x26 1144,
   .LUI .x1 1, .ADDI .x1 .x1 1544,
   .LUI .x2 2, .ADDI .x2 .x2 2744,
   .LUI .x3 2, .ADDI .x3 .x3 3544,
   .LUI .x4 2, .ADDI .x4 .x4 248,
   .LUI .x14 2, .ADDI .x14 .x14 648,
   .LUI .x15 2, .ADDI .x15 .x15 1848,
   .ADDI .x20 .x12 0, .ADDI .x11 .x0 64, .ADDI .x13 .x0 0]

def fast : List Instr :=
  [.LUI .x28 3, .ADDI .x28 .x28 512,
   .LUI .x23 1, .ADDI .x23 .x23 2728,
   .ADDI .x19 .x23 3808, .ADD .x23 .x20 .x23,
   .ADDI .x24 .x19 1200, .ADDI .x25 .x24 800,
   .ADDI .x26 .x25 800, .ADDI .x1 .x26 400,
   .ADDI .x2 .x1 1200, .ADDI .x3 .x2 800,
   .ADDI .x4 .x3 800, .ADDI .x14 .x4 400, .ADDI .x15 .x14 1200,
   .ADDI .x20 .x12 0, .ADDI .x11 .x0 64, .ADDI .x13 .x0 0,
   .JAL .x0 40]

theorem lengths : original.length = 28 ∧ fast.length = 19 := by decide +kernel

private theorem regPC (s : MachineState) (v : Word) (r : Reg) :
    (s.setPC v).regs r = s.regs r := rfl
private theorem regSet (s : MachineState) (v : Word) (r a : Reg) :
    (s.setReg a v).regs r = if a = .x0 then s.regs r else if r = a then v else s.regs r := by
  cases a <;> cases r <;> rfl
private theorem get (s : MachineState) (a : Reg) :
    s.getReg a = if a = .x0 then 0 else s.regs a := by cases a <;> rfl

private theorem sameRegs (s : MachineState) :
    (fast.foldl execInstrBr s).regs = (original.foldl execInstrBr s).regs := by
  funext r
  simp only [fast, original, List.foldl, execInstrBr, get, regPC, regSet, reduceCtorEq,
    ite_true, ite_false]
  cases r <;> simp only [reduceCtorEq, ite_true, ite_false] <;> first | rfl | decide

private theorem byFields (a b : MachineState) (h : a.regs = b.regs)
    (hm : a.mem = b.mem) (hc : a.code = b.code) (hp : a.pc = b.pc)
    (hk : a.committed = b.committed) (hv : a.publicValues = b.publicValues)
    (hi : a.privateInput = b.privateInput) (hb : a.inputBufBase = b.inputBufBase) :
    a = b := by
  cases a; cases b; congr <;> assumption

theorem sameState (s : MachineState) (pc : s.pc = 471280#64) :
    fast.foldl execInstrBr s = original.foldl execInstrBr s := by
  refine byFields _ _ (sameRegs s) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eq.trans (b := s.mem) rfl rfl
  · exact Eq.trans (b := s.code) rfl rfl
  · change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 +
        4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + signExtend21 40 =
      s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 +
        4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4
    rw [pc]; decide
  · exact Eq.trans (b := s.committed) rfl rfl
  · exact Eq.trans (b := s.publicValues) rfl rfl
  · exact Eq.trans (b := s.privateInput) rfl rfl
  · exact Eq.trans (b := s.inputBufBase) rfl rfl

end CommitGolfCandidate.F64.Compact
