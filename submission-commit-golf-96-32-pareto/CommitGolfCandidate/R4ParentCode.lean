import CommitGolfCandidate.R4CommitBase
import CommitGolfCandidate.LateTreeMemory
import CommitGolfCandidate.S4MaskState
import CommitGolfCandidate.LateCalls
set_option Elab.async false

namespace CommitGolfCandidate.R4
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Late (pcAt rowAddress nodeAddress levelCount)
abbrev Width := Fin 24
def stagePC (d : Width) := ([39715, 60214, 77300, 89606, 97892, 104302, 210765, 233736, 210765, 252194, 253322, 254288, 255092, 255626, 256070, 256316, 256544, 256658, 256766, 256908, 256984, 257030, 257058, 257080] : List Nat)[d.val]?.getD 0
def bodyPC (d : Width) := ([39733, 60229, 77315, 89621, 97907, 104317, 210777, 233747, 250211, 252209, 253337, 254303, 255107, 255641, 256085, 256331, 256559, 256673, 256776, 256918, 256994, 257040, 257068, 257090] : List Nat)[d.val]?.getD 0
def endPC (d : Width) := ([60214, 77300, 89606, 97892, 104302, 109114, 233736, 210765, 252194, 253322, 254288, 255092, 255626, 256070, 256316, 256544, 256658, 256766, 256908, 256984, 257030, 257058, 257080, 257093] : List Nat)[d.val]?.getD 0

def groupSize (d : Width) := ([6820, 4256, 3066, 2056, 1596, 798, 3798, 2730, 326, 182, 156, 130, 80, 68, 38, 34, 14, 14, 24, 12, 8, 4, 4, 2] : List Nat)[d.val]?.getD 0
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
def getOp (n : Nat) := if h:n<223259 then decodeInstruction (Artifact.commitCode.get 32 ⟨n,h⟩) else none
def hasOp (n : Nat) (op : Instr) := match getOp n with | some (.base actual)=>decide (actual=op) | _=>false
def listed (n : Nat) (ops : List Instr) := (List.finRange ops.length).all (fun j=>hasOp (n+j.val) ops[j.val])
theorem hasOp_sound {n : Nat} {op : Instr} (h : hasOp n op) : Here n op := by
  unfold hasOp at h
  split at h
  next actual dec =>
    have equal:=of_decide_eq_true h
    subst actual
    by_cases small:n<223259
    · rw [getOp,dif_pos small] at dec
      exact fun s pc=>fetch_of_packed Artifact.commitCode _ s n small pc _ dec
    · simp [getOp,small] at dec
  next => contradiction
theorem listHere {n : Nat} {ops : List Instr} (h : listed n ops) (j : Nat) (hj : j<ops.length) : Here (n+j) ops[j] :=
  hasOp_sound (List.all_eq_true.mp h ⟨j,hj⟩ (List.mem_finRange ..))
end CommitGolfCandidate.R4
