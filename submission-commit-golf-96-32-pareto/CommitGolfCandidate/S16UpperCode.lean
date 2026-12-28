import CommitGolfCandidate.S16Setup
import CommitGolfCandidate.S16Layout
namespace CommitGolfCandidate.S16.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
open S16.Fusion (opsAt envRegs)
open RungA.Setup
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 2200000
def entry (d : Fin 18) := (#[151801,152845,153781,154873,156004,157153,158310,159186,160209,161304,161853,162133,162278,162356,162401,162429,162448,162464] : Array Nat)[d.val]?.getD 0
def bodyPC (d : Fin 18) := (#[151814,152858,153794,154886,156017,157165,158323,159199,160222,161313,161863,162143,162287,162365,162411,162439,162458,162474] : Array Nat)[d.val]?.getD 0
def latchPC (d : Fin 18) := (#[152390,153434,154370,155462,156593,157741,158899,159775,160798,161313,161863,162143,162287,162365,162411,162439,162458,162474] : Array Nat)[d.val]?.getD 0
def tailPC (d : Fin 18) := (#[152392,153436,154372,155464,156595,157743,158901,159777,160800,161313,161863,162143,162287,162365,162411,162439,162458,162474] : Array Nat)[d.val]?.getD 0
def endPC (d : Fin 18) := (#[152845,153781,154873,156004,157153,158310,159186,160209,161304,161853,162133,162278,162356,162401,162429,162448,162464,162477] : Array Nat)[d.val]?.getD 0

def source (d : Fin 18) := 3+d.val
def count (d : Fin 18) := width (source d+1)
def tiles (d : Fin 18) := count d/192
def residue (d : Fin 18) := count d%192
def dstDelta (d : Fin 18) (j : Nat) := if source d+1<6 ∨ j%2=0 then 32 else 64
def step (d : Fin 18) (j : Nat) : List Instr :=
  [.ECALL,.ADDI .x10 .x10 96,.ADDI .x12 .x12 (BitVec.ofNat 12 (dstDelta d j))]
def PCs (d : Fin 18) (j : Nat) := if j<192*tiles d then bodyPC d+3*(j%192)
  else tailPC d+3*(j-192*tiles d)
def headOps (d : Fin 18) := opsAt (entry d) (bodyPC d-entry d)
def headRegs (d : Fin 18) := (headOps d).foldl knownStep envRegs
def HeadFacts (d : Fin 18) : Prop :=
  let ops:=headOps d
  let r:=headRegs d
  ops.all setupOp=true ∧ listed (entry d) ops=true ∧ entry d+ops.length=bodyPC d ∧
    r .x5=some 0 ∧ r .x11=some 96 ∧ r .x13=some 0 ∧ r .x26=some 4294971392 ∧
    r .x10=some (Z (base (source d))) ∧ r .x12=some (Z (base (source d+1))) ∧
    (tiles d>0 → r .x20=some (Z (base (source d)+192*tiles d*96)))
instance (d : Fin 18) : Decidable (HeadFacts d) := inferInstanceAs (Decidable (_ ∧ _))
def BodyFacts (d : Fin 18) (j : Fin 192) : Prop :=
  (tiles d>0 → listed (bodyPC d+3*j.val) (step d j)) ∧
  (j.val<residue d → listed (tailPC d+3*j.val) (step d j))
instance (d : Fin 18) (j : Fin 192) : Decidable (BodyFacts d j) := inferInstanceAs (Decidable (_ ∧ _))
def CtrlFacts (d : Fin 18) : Prop :=
    (tiles d>0 → hasOp (latchPC d) (.BEQ .x10 .x20 8)=true ∧
      hasOp (latchPC d+1) (.JAL .x0 (BitVec.ofInt 21 (4*((bodyPC d : Int)-((latchPC d : Int)+1)))))=true ∧
      latchPC d=bodyPC d+576 ∧ tailPC d=latchPC d+2) ∧
    (tiles d=0 → tailPC d=bodyPC d) ∧ endPC d=tailPC d+3*residue d
instance (d : Fin 18) : Decidable (CtrlFacts d) := inferInstanceAs (Decidable (_ ∧ _))
end CommitGolfCandidate.S16.Upper
