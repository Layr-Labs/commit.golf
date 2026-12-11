import CommitGolfCandidate.F64PassTransfer

namespace CommitGolfCandidate.F64.Relocate
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option Elab.async false
set_option maxHeartbeats 500000
attribute [local irreducible] execute readBuffer writeBits

/-- The first pair folds setup into an ADDI. After that short prefix the two
machines coincide modulo PC and the remaining instructions use the common proof. -/
theorem spliceHead (old new_ : Image) (d : Word) (s u s' : MachineState)
    (k cost : Nat) (xs : List Plain)
    (oldHead : ∀ fuel, execute old (k+fuel) s true =
      (do let e ← execute old fuel u true; pure (e.charge cost 0)))
    (newHead : ∀ fuel, execute new_ (k+fuel) s' true =
      (do let e ← execute new_ fuel (shift d u) true; pure (e.charge cost 0)))
    (a : Listed old u.pc xs) (b : Listed new_ (u.pc+d) xs) :
    execute new_ (k+xs.length) s' true=move d <$> execute old (k+xs.length) s true := by
  rw [oldHead,newHead,prefixRun old new_ d true xs u a b,bind_map_left,map_bind]
  apply bind_congr;intro e;rw [map_pure];rfl

theorem continueMoved (old new_ : Image) (d : Word) (s s' : MachineState) (n cy q fuel : Nat)
    (trace : OracleComp World MachineState)
    (eq : execute new_ n s' true=move d <$> execute old n s true)
    (measured : execute old n s true=cutoff cy q <$> trace) :
    execute new_ (n+fuel) s' true =
      (do let u ← trace;let e ← execute new_ fuel (shift d u) true;pure (e.charge cy q)) := by
  rw [execute_add,eq,measured,Functor.map_map,bind_map_left]
  apply bind_congr;intro u;rfl

theorem overwrite10 (s : MachineState) (a b : Word) :
    (s.setReg .x10 a).setReg .x10 b=s.setReg .x10 b := by
  cases s
  simp only [MachineState.setReg,MachineState.mk.injEq,true_and,and_true]
  funext r
  by_cases r=.x10 <;> simp_all [beq_iff_eq]

theorem adjustedAdd (s : MachineState) (oldPC : Word) (source : Reg) (v : Word)
    (oldImm newImm : BitVec 12) (eq : v+signExtend12 oldImm=s.getReg source+signExtend12 newImm) :
    let old:=(s.setReg .x10 v).setPC oldPC
    shift (s.pc-oldPC) (execInstrBr old (.ADDI .x10 .x10 oldImm)) =
      execInstrBr s (.ADDI .x10 source newImm) := by
  intro old
  have x : old.getReg .x10=v := rfl
  have ipc : old.pc+4+(s.pc-oldPC)=s.pc+4 := by
    change oldPC + 4 + (s.pc - oldPC) = s.pc + 4
    calc
      _ = (s.pc - oldPC + oldPC) + 4 := by ac_rfl
      _ = _ := by rw [BitVec.sub_add_cancel]
  change ((old.setReg .x10 (old.getReg .x10+signExtend12 oldImm)).setPC (old.pc+4+(s.pc-oldPC))) =
    (s.setReg .x10 (s.getReg source+signExtend12 newImm)).setPC (s.pc+4)
  rw [x,eq,ipc]
  change (((s.setReg .x10 v).setReg .x10 (s.getReg source + signExtend12 newImm)).setPC (s.pc+4)) = _
  rw [overwrite10]

end CommitGolfCandidate.F64.Relocate
