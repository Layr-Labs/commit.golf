import CommitGolfCandidate.R4CommitBase
import CommitGolfCandidate.LateTreeMemory
import CommitGolfCandidate.S4MaskState
import CommitGolfCandidate.LateCalls
set_option Elab.async false

namespace CommitGolfCandidate.R4
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Late (pcAt rowAddress nodeAddress levelCount)
abbrev Width := Fin 24
def stagePC (d : Width) := ([180278, 200777, 217863, 230169, 238455, 244865, 249677, 252791, 255215, 257213, 258341, 259307, 260111, 260645, 261089, 261335, 261563, 261677, 261785, 261927, 262003, 262049, 262077, 262099] : List Nat)[d.val]?.getD 0
def bodyPC (d : Width) := ([180296, 200792, 217878, 230184, 238470, 244880, 249692, 252806, 255230, 257228, 258356, 259322, 260126, 260660, 261104, 261350, 261578, 261692, 261795, 261937, 262013, 262059, 262087, 262109] : List Nat)[d.val]?.getD 0
def endPC (d : Width) := ([200777, 217863, 230169, 238455, 244865, 249677, 252791, 255215, 257213, 258341, 259307, 260111, 260645, 261089, 261335, 261563, 261677, 261785, 261927, 262003, 262049, 262077, 262099, 262112] : List Nat)[d.val]?.getD 0

def groupSize (d : Width) := ([6820, 4256, 3066, 2056, 1596, 798, 514, 390, 326, 182, 156, 130, 80, 68, 38, 34, 14, 14, 24, 12, 8, 4, 4, 2] : List Nat)[d.val]?.getD 0
def nodes (d : Width) := levelCount (d.val+1)
def bulkCount (d : Width) := nodes d / groupSize d * groupSize d
def extra (d : Width) := if d.val=0 ∨ d.val=23 then 0 else if d.val<5 then 1 else 3
def laneWidth (d : Width) := 3 + extra d
def bank (d : Width) (tail : Bool) := bodyPC d + (if tail && decide (0 < bulkCount d) then groupSize d * laneWidth d+3 else 0)
def bankSize (d : Width) (tail : Bool) := if tail then nodes d % groupSize d else if 0<bulkCount d then groupSize d else 0
def lane (d : Width) (tail : Bool) (j : Nat) := bank d tail+j*laneWidth d
def destInc (j : Nat) := if j%2=0 then 32 else 64
def maskOps (e : Nat) : List Instr :=
  if e=0 then [] else if e=1 then [.SH .x12 .x0 30] else [.LHU .x6 .x12 28,.AND .x6 .x6 .x28,.SW .x12 .x6 28]
def laneOps (d : Width) (j : Nat) := [Instr.ECALL] ++ maskOps (extra d) ++ [.ADDI .x10 .x10 96,.ADDI .x12 .x12 (BitVec.ofNat 12 (destInc j))]
def Here (n : Nat) (op : Instr) := ∀ s : MachineState,s.pc=pcAt n → fetch (submission.image .commit) s=some (.base op)
def getOp (n : Nat) := if h:n<162496 then decodeInstruction (Artifact.commitCode.get 32 ⟨n,h⟩) else none
def hasOp (n : Nat) (op : Instr) := match getOp n with | some (.base actual)=>decide (actual=op) | _=>false
def listed (n : Nat) (ops : List Instr) := (List.finRange ops.length).all (fun j=>hasOp (n+j.val) ops[j.val])
theorem hasOp_sound {n : Nat} {op : Instr} (h : hasOp n op) : Here n op := by
  unfold hasOp at h
  split at h
  next actual dec =>
    have equal:=of_decide_eq_true h
    subst actual
    by_cases small:n<162496
    · rw [getOp,dif_pos small] at dec
      exact fun s pc=>fetch_of_packed Artifact.commitCode _ s n small pc _ dec
    · simp [getOp,small] at dec
  next => contradiction
theorem listHere {n : Nat} {ops : List Instr} (h : listed n ops) (j : Nat) (hj : j<ops.length) : Here (n+j) ops[j] :=
  hasOp_sound (List.all_eq_true.mp h ⟨j,hj⟩ (List.mem_finRange ..))
def atLane (d : Width) (j : Nat) := ∀ t : Bool, j<bankSize d t → listed (lane d t j) (laneOps d j)=true
instance (d : Width) (j : Nat) : Decidable (atLane d j) := inferInstanceAs (Decidable (∀ t : Bool, _ → _))

def rawWord (i : Nat) : BitVec 32 :=
  if h : i<162496 then Artifact.commitCode.get 32 ⟨i,h⟩ else 0
def bankEnd (d : Width) (t : Bool) := bank d t + bankSize d t*laneWidth d-1
end CommitGolfCandidate.R4
