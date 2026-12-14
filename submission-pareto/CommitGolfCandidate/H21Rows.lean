import CommitGolfCandidate.Layout2Blocks

/-! # H21: straight-line rows with the instructions of the prepass and postpass

`Layout2.run_rows` for a wider instruction set (`SUB`, `SLLI`, `SH`, `DIVU`, `BGEU`) and either coin mode. -/
namespace CommitGolfCandidate.H21
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.Layout2 (pc eval price Ready rowsAt pc_next)

def RunsB (I : Image) (b : Bool) (s t : MachineState) (steps cycles : Nat) : Prop :=
  ∀ fuel, execute I (steps+fuel) s b = do
    let z ← execute I fuel t b
    pure (z.charge cycles 0)

attribute [local irreducible] execute
theorem runsb_zero (I : Image) (b : Bool) (s : MachineState) : RunsB I b s s 0 0 := by
  intro fuel; simp [Execution.charge]
theorem RunsB.thenDo {I b s t u n c n' c'} (first : RunsB I b s t n c) (last : RunsB I b t u n' c') :
    RunsB I b s u (n+n') (c+c') := by
  intro fuel; rw [Nat.add_assoc,first,last];simp [bind_assoc,Execution.charge,Nat.add_assoc]

def ord : Instr → Bool
 | .ADDI .. | .MUL .. | .DIVU .. | .BLTU .. | .BGEU .. | .BEQ .. | .BNE .. | .JAL .. | .LUI .. | .ADD .. | .SUB ..
 | .SLLI .. | .LBU .. | .SB .. | .SH .. => true
 | _ => false
def lin : Instr → Bool
 | .ADDI .. | .MUL .. | .DIVU .. | .LUI .. | .ADD .. | .SUB .. | .SLLI .. | .LBU .. | .SB .. | .SH .. => true
 | _ => false
def okRows : List Instr → Bool
 | [] => true
 | x::xs => ord x && (xs.isEmpty || lin x) && okRows xs

theorem rows_run (I : Image) (b : Bool) (ops : List Instr) (w : Nat) (s : MachineState)
    (atRows : rowsAt I w ops) (syntaxH : okRows ops=true) (bound : w+ops.length<2^40)
    (here : s.pc=pc w) (ready : Ready s ops) :
    RunsB I b s (eval s ops) ops.length (price ops) := by
  induction ops generalizing s w with
  | nil => exact runsb_zero I b s
  | cons x xs ih =>
    rw [okRows,Bool.and_eq_true,Bool.and_eq_true] at syntaxH
    have f:=wide_image_fetch I s w x (by omega) here (by simpa using atRows ⟨0,by simp⟩)
    have valid:=ready.1
    have ordH : ordinaryStep s (.base x)=some (execInstrBr s x) := by
      have kind:=syntaxH.1.1
      cases x <;> simp [ord] at kind <;> simp only [ordinaryStep,valid,ite_true]
    have head : RunsB I b s (execInstrBr s x) 1 (instructionCycles (.base x)) := by
      intro fuel;rw [Nat.add_comm 1 fuel, execute_ordinary_step _ _ _ _ _ _ f ordH]
    cases xs with
    | nil => simpa [eval,price] using head
    | cons y ys =>
      have linear : lin x=true := by simpa using syntaxH.1.2
      have p : (execInstrBr s x).pc=s.pc+4 := by cases x <;> first | rfl | cases linear
      have later : rowsAt I (w+1) (y::ys) := by
        intro j
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using atRows ⟨j.val+1,by simpa using j.isLt⟩
      have tail:=ih (w+1) (execInstrBr s x) later syntaxH.2
        (by simp only [List.length_cons] at bound ⊢;omega) (by rw [p,here,pc_next]) ready.2
      simpa only [eval,List.foldl_cons, List.length_cons, price,List.map_cons,List.sum_cons,Nat.add_comm 1] using head.thenDo tail

end CommitGolfCandidate.H21
