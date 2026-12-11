import CommitGolfCandidate.Execution
import Mathlib.Tactic

set_option Elab.async false
namespace CommitGolfCandidate.F64.Relocate
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxHeartbeats 500000
attribute [local irreducible] execute

def shift (d : Word) (s : MachineState) : MachineState := s.setPC (s.pc+d)
def move (d : Word) (e : Execution) : Execution := {e with state:=shift d e.state}

theorem reg (s : MachineState) (d : Word) (r : Reg) : (shift d s).getReg r=s.getReg r := by
  cases r <;> rfl

private theorem stepPC (a d : Word) : a+d+4=a+4+d := by ac_rfl

theorem read (s : MachineState) (d : Word) (a n : Nat) :
    readBuffer (shift d s) a n=readBuffer s a n := rfl

theorem write {bits : Nat} (s : MachineState) (d a : Word) (v : BitVec bits) :
    writeBits (shift d s) a v=shift d (writeBits s a v) := by
  let f := fun (t : MachineState) (i : Nat) =>
    t.setByte (a+BitVec.ofNat 64 i) (BitVec.ofNat 8 (v.toNat / 2^(8*i)))
  have fold (xs : List Nat) (s : MachineState) (p : Word) :
      xs.foldl f (s.setPC p)=(xs.foldl f s).setPC p := by
    induction xs generalizing s with
    | nil => rfl
    | cons i xs ih =>
      rw [List.foldl_cons,List.foldl_cons]
      change xs.foldl f ((f s i).setPC p)=_
      exact ih (f s i)
  unfold writeBits shift
  change ((List.range _).foldl f (s.setPC (s.pc+d))).setPC (s.pc+d+4) =
    (((List.range _).foldl f s).setPC (s.pc+4)).setPC (s.pc+4+d)
  rw [fold,stepPC];rfl

theorem oracleArgs (s : MachineState) (d : Word) : oracleInput (shift d s)=oracleInput s := by
  rfl

theorem randomArgs (s : MachineState) (d : Word) :
    randomArgumentsValid (shift d s)=randomArgumentsValid s := by
  simp only [randomArgumentsValid,reg]

theorem oracleWrite (s : MachineState) (d a : Word) (q : PublicSpec.Domain) (ans : PublicSpec.Range q) :
    writeOracleAnswer (shift d s) a q ans=shift d (writeOracleAnswer s a q ans) := by
  cases q with
  | inl q => exact write s d _ _
  | inr q => cases q <;> exact write s d _ _

theorem charge (d : Word) (e : Execution) (c q : Nat) :
    move d (e.charge c q)=(move d e).charge c q := rfl

inductive Plain where
  | addi (dst src : Reg) (imm : BitVec 12)
  | sd (base src : Reg) (imm : BitVec 12)
  | call

def Plain.instr : Plain → Instr
  | .addi d s i => .ADDI d s i
  | .sd b s i => .SD b s i
  | .call => .ECALL

def Listed (img : Image) (start : Word) (ops : List Plain) :=
  ∀ j (h : j<ops.length) (s : MachineState), s.pc=start+BitVec.ofNat 64 (4*j) →
    fetch img s=some (.base ops[j].instr)

private theorem head {im b a xs} (h : Listed im b (a::xs)) (s : MachineState) (p : s.pc=b) :
  fetch im s=some (.base a.instr) := by exact h 0 (by simp) s (by simpa using p)

private theorem tail {im b a xs} (h : Listed im b (a::xs)) : Listed im (b+4) xs := by
  intro j hj s hp
  apply h (j+1) (by simpa using hj)
  rw [hp,show 4*j.succ=4+4*j by omega,BitVec.ofNat_add,←BitVec.add_assoc]
  rfl

private theorem addiComm (s : MachineState) (d : Word) (rd rs : Reg) (i : BitVec 12) :
    execInstrBr (shift d s) (.ADDI rd rs i)=shift d (execInstrBr s (.ADDI rd rs i)) := by
  unfold execInstrBr shift
  simp only [MachineState.getReg_setPC]
  cases rd <;> simp [MachineState.setReg,MachineState.setPC] <;> exact stepPC _ _

private theorem sdComm (s : MachineState) (d : Word) (b v : Reg) (i : BitVec 12) :
    execInstrBr (shift d s) (.SD b v i)=shift d (execInstrBr s (.SD b v i)) := by
  unfold execInstrBr shift
  simp only [MachineState.getReg_setPC]
  apply congrArg (s.setMem (s.getReg b + signExtend12 i) (s.getReg v)).setPC (stepPC s.pc d)

private theorem mapCharge {X : OracleComp World Execution} (d : Word) (cy q : Nat) :
    (do let e ← move d <$> X; pure (e.charge cy q)) =
    move d <$> (do let e ← X; pure (e.charge cy q)) := by
  simp only [bind_map_left, map_bind, map_pure, Function.comp_def,charge]


/-- A straight section can be moved without changing calls, private draws,
registers, memory, costs or faults. Only the saved program counter moves. -/
theorem prefixRun (old new_ : Image) (d : Word) (coins : Bool) :
    ∀ (ops : List Plain) (s : MachineState), Listed old s.pc ops →
      Listed new_ (s.pc+d) ops →
      execute new_ ops.length (shift d s) coins =
        move d <$> execute old ops.length s coins := by
  intro ops
  induction ops with
  | nil => intro s _ _; simp only [List.length_nil,execute,map_pure];rfl
  | cons a xs ih =>
    intro s src dst
    have h0:=head src s rfl
    have h1:=head dst (shift d s) rfl
    have cont (t : MachineState) (np : t.pc=s.pc+4) :
        execute new_ xs.length (shift d t) coins=move d <$> execute old xs.length t coins := by
      apply ih
      · rw [np];exact tail src
      · rw [np,←stepPC s.pc d];exact tail dst
    cases a with
    | addi rd rs v =>
      simp only [Plain.instr] at h0 h1
      simp only [List.length_cons,execute,h0,h1,ordinaryStep,memoryArgumentsValid,memAccess,ite_true]
      rw [addiComm,cont _ rfl,mapCharge]
    | sd b r i =>
      simp only [Plain.instr] at h0 h1
      have safe : memoryArgumentsValid (shift d s) (.SD b r i)=memoryArgumentsValid s (.SD b r i) := by
        change accessValid ((shift d s).getReg b+_) 8 = accessValid (s.getReg b+_) 8
        rw [reg]
      by_cases ok : memoryArgumentsValid s (.SD b r i)=true
      · simp only [List.length_cons,execute,h0,h1,ordinaryStep,safe,ok,ite_true]
        rw [sdComm,cont _ rfl,mapCharge]
      · simp only [List.length_cons,execute,h0,h1,ordinaryStep,safe,ite_eq_right ok,map_pure]
        rfl
    | call =>
      simp only [Plain.instr] at h0 h1
      simp only [List.length_cons,execute,h0,h1,reg,oracleArgs,randomArgs]
      split
      · split
        · simp only [map_pure];rfl
        · rw [map_bind]
          apply bind_congr;intro ans
          have pct (q : PublicSpec.Domain) (ans : PublicSpec.Range q) :
              (writeOracleAnswer s (s.getReg .x12) q ans).pc=s.pc+4 := by
              cases q with
              | inl _ => rfl
              | inr k => cases k <;> rfl
          rw [oracleWrite,cont _ (pct _ ans),mapCharge]
      · split
        · simp only [map_pure];rfl
        · split
          · rw [map_bind]
            apply bind_congr;intro ans
            rw [write,cont _ rfl,mapCharge]
            rfl
          · simp only [map_pure];rfl

end CommitGolfCandidate.F64.Relocate
