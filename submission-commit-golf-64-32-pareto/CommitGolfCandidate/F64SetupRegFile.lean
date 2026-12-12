import CommitGolfCandidate.C3POpenRun

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv OracleComp RiscvZkvm.Rv64
open TwoPermutationPrototype TwoPermutationPrototype.PackedOpening TwoPermutationPrototype.RV64
open Prepass
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 160000
set_option pp.maxSteps 600
attribute [local irreducible] execute readBuffer

private theorem setupRegFile (a b : MachineState) (same : a.regs = b.regs) :
    (setupPrefix a 12).regs = (setupPrefix b 12).regs := by
  have one (x y : MachineState) (hxy : x.regs=y.regs) (k : Nat) (hk : k<12) :
      (execInstrBr x (setupInstructions[k]?.getD .EBREAK)).regs =
        (execInstrBr y (setupInstructions[k]?.getD .EBREAK)).regs := by
    cases x with
    | mk xr xm xc xp xu xv xi xb =>
      cases y with
      | mk yr ym yc yp yu yv yi yb =>
        change xr=yr at hxy
        subst yr
        interval_cases k <;> first
          | rfl
          | (rw [show setupInstructions[2]?.getD .EBREAK = .BEQ .x16 .x0 2644 from rfl]
             by_cases hz : xr .x16 = 0#64 <;> simp [execInstrBr, MachineState.getReg, MachineState.setPC, hz])
  have prefixRegs (k : Nat) : k≤12 → (setupPrefix a k).regs = (setupPrefix b k).regs := by
    induction k with
    | zero => intro _; exact same
    | succ k ih =>
      intro hk
      have valid : k < setupInstructions.length := by
        have length : setupInstructions.length=13 := rfl
        omega
      have eq := one (setupPrefix a k) (setupPrefix b k) (ih (by omega)) k (by omega)
      simpa only [setupPrefix, List.take_add_one, List.getElem?_eq_getElem valid, Option.toList_some,
        Option.getD_some, List.foldl_append, List.foldl_cons, List.foldl_nil] using eq
  exact prefixRegs 12 le_rfl

theorem setupRegsEq (s : Submission) (td td' : BitVec (8*s.sizes.trapdoor))
    (ps : Positions) (_pos : 0<ps.card) (r : Reg) :
    (setupPrefix (s.initialState .opening (td,ps)) 12).getReg r =
    (setupPrefix (s.initialState .opening (td',ps)) 12).getReg r := by
  have initially : (s.initialState .opening (td,ps)).regs = (s.initialState .opening (td',ps)).regs := by
    simp only [Submission.initialState, MachineState.setReg, inputCount, inputProofLength]
  have readReg {x y : MachineState} (hr : x.regs = y.regs) (q : Reg) : x.getReg q = y.getReg q := by
    cases q <;> first | exact congrFun hr _ | rfl
  exact readReg (setupRegFile _ _ initially) r

end CommitGolfCandidate.F64
