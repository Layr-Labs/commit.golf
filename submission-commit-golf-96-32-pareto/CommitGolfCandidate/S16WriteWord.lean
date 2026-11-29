import CommitGolfCandidate.S16WriterReturn
import CommitGolfCandidate.S16VMFrame
import CommitGolfCandidate.RungAArithmetic
namespace CommitGolfCandidate.S16.Machine.Writer
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (Safe W Moved)
set_option Elab.async false
set_option maxHeartbeats 500000
def stable (r : Reg) := r∉([.x0,.x10,.x11,.x19,.x23,.x24,.x28,.x29,.x30,.x31] : List Reg)
theorem runPc (o : Oracle) (s : MachineState) (code : PathCode) (sites : code.all (matchesWord .opening))
    (ready : pathReady s code) : RungA.DetRun o RungA.image s code.length (pathEnd s code) code.length 0 :=
  RungA.liftRun o (fun fuel coins=>path_run .opening coins s code sites ready fuel)
attribute [local irreducible] pathEnd readBuffer RungA.DetRun
structure Buffer (s : MachineState) (a d n : Nat) : Prop where
  pc : s.pc=pcAt 588
  src : s.getReg .x10=W a
  todo : s.getReg .x11=W (64*n)
  dst : s.getReg .x19=W d
  held : s.getReg .x23=0
  count : s.getReg .x24=0
  threshold : s.getReg .x27=64

/-- One aligned load and store, with source, destination and bit count updated. -/
private theorem copyReady (s : MachineState) (entry : s.pc = pcAt 588)
    (todo : s.getReg .x11 ≠ 0) (src : accessValid (s.getReg .x10) 8 = true)
    (dst : accessValid (s.getReg .x19) 8 = true) :
    pathReady s copyWord ∧
    let t := pathEnd s copyWord
    t.pc = pcAt 588 ∧ t.getReg .x10 = s.getReg .x10 + 8 ∧
      t.getReg .x19 = s.getReg .x19 + 8 ∧ t.getReg .x11 = s.getReg .x11 + signExtend12 4032 ∧
      t.mem = (s.setMem (s.getReg .x19) (s.getMem (s.getReg .x10))).mem := by
  change s.regs .x11 ≠ 0#64 at todo
  change accessValid (s.regs .x10) 8 = true at src
  change accessValid (s.regs .x19) 8 = true at dst
  simp +decide [copyWord, pathReady, pathEnd, ordinaryStep, memoryArgumentsValid, memAccess,
    execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, pcAt, entry,
    signExtend12, signExtend21, todo, src, dst, MachineState.setMem, MachineState.getMem]

theorem pushWord (o : Oracle) (s : MachineState) (a d n : Nat) (small : n < 4)
    (args : Buffer s a d (n+1)) (sa : Safe a 8) (sd : Safe d 8) :
    ∃ t, RungA.DetRun o RungA.image s 7 t 7 0 ∧ Buffer t (a+8) (d+8) n ∧
      Moved s t a d 8 ∧ ∀ r, stable r → t.getReg r = s.getReg r := by
  let t := pathEnd s copyWord
  have sizes : W (64*(n+1)) ≠ 0 ∧ W (64*(n+1)) + signExtend12 4032 = W (64*n) :=
    (by decide +kernel : ∀ k : Fin 4, W (64*(k.val+1)) ≠ 0 ∧
      W (64*(k.val+1)) + signExtend12 4032 = W (64*k.val)) ⟨n, small⟩
  obtain ⟨ready, back, source, dest, count, mem⟩ := copyReady s args.pc
    (by rw [args.todo]; exact sizes.1) (by rw [args.src]; exact sa.valid)
    (by rw [args.dst]; exact sd.valid)
  have same (q : Reg) (keep : copyWord.all fun op => keepsReg q op.2) :
      t.getReg q = s.getReg q := path_keeps_reg copyWord s q keep
  have moved : t.mem = (S4.Machine.copyDword s a d).mem := by
    rw [args.src, args.dst] at mem
    exact mem
  refine ⟨t, runPc o s copyWord copy_sites ready,
    ⟨back, ?_, count.trans ((congrArg (· + signExtend12 4032) args.todo).trans sizes.2), ?_,
     (same .x23 (by decide)).trans args.held, (same .x24 (by decide)).trans args.count,
     (same .x27 (by decide)).trans args.threshold⟩,
    (S4.Machine.Width.moved .dword s a d sa sd).congr rfl moved, ?_⟩
  · rw [source, args.src]
    exact (BitVec.ofNat_add ..).symm
  · rw [dest, args.dst]
    exact (BitVec.ofNat_add ..).symm
  · intro q stableReg
    apply same
    cases q <;> first | decide | exact False.elim (stableReg (by decide))

end CommitGolfCandidate.S16.Machine.Writer
