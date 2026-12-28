import CommitGolfCandidate.S16Prepare
import CommitGolfCandidate.S16Branch
namespace CommitGolfCandidate.S16.Fusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 RungA.Setup
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 350000

def latchMoves : List Instr := [.ADD .x21 .x21 .x25,.ADD .x24 .x24 .x25,.ADD .x27 .x27 .x25]
def latchEnd := latchMoves++[.ADDI .x22 .x22 384]
def branchPC (t : Nat) := if t<4707 then 131153 else 145759
theorem latchEncoding : listed 145753 latchEnd=true ∧
    hasOp 145757 (.BEQ .x22 .x20 8)=true ∧
    hasOp 145758 (.JAL .x0 (BitVec.ofInt 21 (4*(131153-145758 : Int))))=true := by decide +kernel

def finished (b : Book) : Book :=
  fun r=>if r=.x22 then (b .x22).map (fun f=>plus f (0,384)) else b r
def next (b : Book) : Book := fun r=>(b r).map (fun f=>(f.1,f.2+f.1))

private theorem readyEnd (q : Reg) : finished (latchMoves.foldl applyForm (before 132)) q=next (before 0) q := by
  cases q <;> decide +kernel

private theorem lastAdd (tile : Nat) (b : Book) :
    knownStep (interp tile b) (.ADDI .x22 .x22 384)=interp tile (finished b) := by
  funext r;by_cases e:r=.x22
  · subst r
    have shift : signExtend12 384=evalF tile (0,384) := by
      change signExtend12 384=Z (0*tile+384);rw [Nat.zero_mul,Nat.zero_add];rfl
    cases h:b .x22 with
    | none=>simp [knownStep,recordReg,interp,finished,h]
    | some f=>
      change ((b .x22).map (evalF tile)).map (·+signExtend12 384)=((b .x22).map (fun f=>plus f (0,384))).map (evalF tile)
      rw [h];change some (evalF tile f+signExtend12 384)=some (evalF tile (plus f (0,384)))
      exact congrArg some ((congrArg (evalF tile f+·) shift).trans (eval_add tile f (0,384)).symm)
  · simp [knownStep,recordReg,interp,finished,e,Ne.symm e]

private theorem advance (t : Nat) (b : Book) : interp t (next b)=interp (t+1) b := by
  funext r;change ((b r).map (fun f=>(f.1,f.2+f.1))).map (evalF t)=(b r).map (evalF (t+1));cases h:b r with
  | none=>rfl
  | some f=>
    change some (Z (f.1*t+(f.2+f.1)))=some (Z (f.1*(t+1)+f.2))
    congr 2;ring

attribute [local irreducible] DetRun readBuffer execute
theorem afterMoves (o : Oracle) (s : MachineState) (t : Nat) (entry : s.pc=pcAt 145753)
    (cursor : agrees t (before 132) s) :
    ∃ u,MRun o s 4 u 4 0 ∧ u.pc=pcAt 145757 ∧ u.mem=s.mem ∧ agrees (t+1) (before 0) u := by
  obtain ⟨enc,_,_⟩:=latchEncoding
  let u:=latchEnd.foldl execInstrBr s
  have valid : latchEnd.all setupOp=true:=by decide
  obtain ⟨run,mem,pc⟩:=runSetup _ latchEnd o s entry valid enc
  have got:=known_header latchEnd _ s (List.all_eq_true.mp valid) cursor
  have nextRegs : agrees (t+1) (before 0) u := by
    change Agrees (latchEnd.foldl knownStep (interp t (before 132))) u at got
    simp only [latchEnd,List.foldl_append,List.foldl_cons,List.foldl_nil,
      form_run latchMoves t (before 132) (by decide),lastAdd,
      show finished (latchMoves.foldl applyForm (before 132))=next (before 0) from funext readyEnd,advance] at got
    exact got
  change MRun o s 4 u 4 0 at run
  change u.pc=pcAt 145757 at pc
  exact ⟨u,run,pc,mem,nextRegs⟩

end CommitGolfCandidate.S16.Fusion
