import CommitGolfCandidate.W64GroupCode

namespace CommitGolfCandidate.W64.Pointers
open CommitGolf RiscvZkvm.Rv64 TwoPermutationPrototype.RV64 W64.Slots
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

inductive Base where | num | arena | reply deriving DecidableEq
structure Ptr where
  base : Base
  off : Word
  deriving DecidableEq

def Ptr.value (a p : Word) (x : Ptr) : Word :=
  (match x.base with | .num => 0 | .arena => a | .reply => p) + x.off

def input : Op → Ptr
  | .pair n _ => ⟨.reply,BitVec.ofNat 64 (2048*(n-32))⟩
  | .parent _ src _ => ⟨.arena,BitVec.ofNat 64 (32*src)⟩

def output (op : Op) : Ptr := ⟨.arena,BitVec.ofNat 64 (32*dst op)⟩

/-- The root's final 238-bit projection uses x10 as a temporary. -/
def afterInput (op : Op) : Option Ptr :=
  if node op = 1 then none else some (input op)

/-- The two lanes use one absolute address. Its offset from the lane's
first input drops by 64 KiB in the second lane. -/
def replyBias (lane : Nat) : Nat :=
  -- The terminal state keeps the last pair's address, 63488 bytes behind the next lane.
  if lane=64 then 2^64-63488 else if lane%2=0 then 67584 else 2048

/-- Before a lane's first output `x12` sits one root below the lane's arena. -/
def lead : Word := BitVec.ofNat 64 (2^64-32)

def table (lane : Nat) (prev : Option Op) : Reg → Option Ptr
  | .x10 => prev.bind afterInput
  | .x12 => some (match prev with | none => ⟨.arena,lead⟩ | some op => output op)
  | .x14 => some ⟨.reply,BitVec.ofNat 64 (replyBias lane)⟩
  | .x8 => some ⟨.num,4096⟩ | .x9 => some ⟨.num,8192⟩
  | .x18 => some ⟨.num,12288⟩ | .x19 => some ⟨.num,16384⟩
  | .x20 => some ⟨.num,20480⟩ | .x21 => some ⟨.num,24576⟩
  | .x22 => some ⟨.num,28672⟩ | .x23 => some ⟨.num,32768⟩
  | .x25 => some ⟨.num,36864⟩ | .x26 => some ⟨.num,40960⟩
  | .x27 => some ⟨.num,45056⟩ | .x29 => some ⟨.num,49152⟩
  | .x30 => some ⟨.num,53248⟩ | .x4 => some ⟨.num,57344⟩
  | .x7 => some ⟨.num,61440⟩ | .x6 => some ⟨.num,65536⟩
  | _ => none

inductive Move where | imm (r : Reg) (k : BitVec 12) | regs (a b : Reg) (subtract : Bool)

def Move.instr (rd : Reg) : Move → Instr
  | .imm r k => .ADDI rd r k
  | .regs a b sub => if sub then .SUB rd a b else .ADD rd a b

def shift (x : Ptr) (w : Word) : Ptr := {x with off:=x.off+w}
def eval (tab : Reg → Option Ptr) : Move → Option Ptr
  | .imm r k => (tab r).map (shift · (signExtend12 k))
  | .regs a b sub => do
      let x ← tab a
      let y ← tab b
      if y.base=.num then return shift x (if sub then -y.off else y.off) else none

def Realizes (s : MachineState) (a p : Word) (tab : Reg → Option Ptr) :=
  ∀ r x, tab r=some x → s.getReg r=Ptr.value a p x

theorem value_sound (s : MachineState) (a p : Word) (tab : Reg → Option Ptr) (h : Realizes s a p tab)
    (m : Move) (rd : Reg) (nz : rd ≠ .x0) (v : Ptr) (ok : eval tab m=some v) :
    (execInstrBr s (m.instr rd)).getReg rd=Ptr.value a p v := by
  cases m with
  | imm r k =>
    cases hit : tab r with
    | none => simp [eval,hit] at ok
    | some x =>
      have eq : shift x (signExtend12 k)=v := by simpa [eval,hit] using ok
      subst v
      simp [Move.instr,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_eq nz,
        h _ _ hit,Ptr.value,shift,BitVec.add_assoc]
  | regs l r sub =>
    cases left : tab l with
    | none => simp [eval,left] at ok
    | some x =>
      cases right : tab r with
      | none => simp [eval,left,right] at ok
      | some y =>
        by_cases number : y.base=.num
        · have eq : shift x (if sub then -y.off else y.off)=v := by simpa [eval,left,right,number] using ok
          subst v
          cases sub <;> simp [Move.instr,execInstrBr,MachineState.getReg_setPC,
            MachineState.getReg_setReg_eq nz,h _ _ left,h _ _ right,Ptr.value,shift,number,
            BitVec.sub_eq_add_neg,BitVec.add_assoc]
        · simp [eval,left,right,number] at ok

def far (n : Nat) : Reg := match n with
  | 2 => .x8 | 4 => .x9 | 6 => .x18 | 8 => .x19 | 10 => .x20 | 12 => .x21
  | 14 => .x22 | 16 => .x23 | 18 => .x25 | 20 => .x26 | 22 => .x27
  | 24 => .x29 | 26 => .x30 | 28 => .x4 | 30 => .x7 | _ => .x6

/-- One past the slot `x12` addresses after `prev` (zero before a lane's first output). -/
def cur1 : Option Op → Nat
  | none => 0
  | some p => dst p+1

/-- Arena addresses are relative to the previous output in `x12`. -/
def cell (prev : Option Op) (slot : Nat) := Move.imm .x12 (BitVec.ofNat 12 (32*(slot+1)+4096-32*cur1 prev))

def src (lane : Nat) (prev : Option Op) : Op → Move
  | .parent _ r _ => cell prev r
  | .pair n _ =>
    let q := n-32+32*(lane%2)
    if n%2=0 then .imm .x10 2048
    else if q=33 then .imm .x14 0
    else .regs .x14 (far ((q-33)+(33-q))) (q<33)

def setDst (prev : Option Op) (op : Op) := prev.map dst != some (dst op)

def valid (lane : Nat) (prev : Option Op) (op : Op) : Bool :=
  let tab := table lane prev
  eval tab (src lane prev op) == some (input op) &&
    (if setDst prev op then eval tab (cell prev (dst op)) else tab .x12) == some (output op)

def block (lane : Nat) (prev : Option Op) : List Op → Bool
  | [] => true
  | op::rest => valid lane prev op && block lane (some op) rest

theorem live_addresses (lane : Fin 64) : block lane.val none schedule=true := by
  have checked : ∀ l : Fin 64, block l.val none schedule=true := by decide +kernel
  exact checked lane

def emitted (lane : Nat) (prev : Option Op) (op : Op) : List Instr :=
  let d := if setDst prev op then [(cell prev (dst op)).instr .x12] else []
  let mask := match op with
    | .pair .. => []
    | .parent 1 .. => [.LHU .x10 .x12 28,.AND .x10 .x10 .x1,.SW .x12 .x10 28]
    | .parent .. => [.SH .x12 .x0 30]
  [(src lane prev op).instr .x10] ++ d ++ [.ECALL] ++ mask

def trailer (lane : Nat) : List Instr :=
  if GroupCode.bump lane=0 then [] else [.ADD .x14 .x14 .x16]

def instructions (lane : Nat) (prev : Option Op) : List Op → List Instr
  | [] => trailer lane
  | op::rest => emitted lane prev op ++ instructions lane (some op) rest

private def testedLane (lane : Nat) :=
  let ops := instructions lane none schedule
  ops.length == GroupCode.width lane && (List.range (GroupCode.width lane)).all fun j =>
    Manifest.decodeBase (GroupCode.delivered lane j) == some (ops[j]?.getD .EBREAK)

private theorem lane0 : testedLane 0=true := by decide +kernel
private theorem lane1 : testedLane 1=true := by decide +kernel
private theorem lane2 : testedLane 2=true := by decide +kernel
private theorem lane3 : testedLane 3=true := by decide +kernel
private theorem lane4 : testedLane 4=true := by decide +kernel
private theorem lane5 : testedLane 5=true := by decide +kernel
private theorem lane6 : testedLane 6=true := by decide +kernel
private theorem lane7 : testedLane 7=true := by decide +kernel
private theorem lane8 : testedLane 8=true := by decide +kernel
private theorem lane9 : testedLane 9=true := by decide +kernel
private theorem lane10 : testedLane 10=true := by decide +kernel
private theorem lane11 : testedLane 11=true := by decide +kernel
private theorem lane12 : testedLane 12=true := by decide +kernel
private theorem lane13 : testedLane 13=true := by decide +kernel
private theorem lane14 : testedLane 14=true := by decide +kernel
private theorem lane15 : testedLane 15=true := by decide +kernel
private theorem lane16 : testedLane 16=true := by decide +kernel
private theorem lane17 : testedLane 17=true := by decide +kernel
private theorem lane18 : testedLane 18=true := by decide +kernel
private theorem lane19 : testedLane 19=true := by decide +kernel
private theorem lane20 : testedLane 20=true := by decide +kernel
private theorem lane21 : testedLane 21=true := by decide +kernel
private theorem lane22 : testedLane 22=true := by decide +kernel
private theorem lane23 : testedLane 23=true := by decide +kernel
private theorem lane24 : testedLane 24=true := by decide +kernel
private theorem lane25 : testedLane 25=true := by decide +kernel
private theorem lane26 : testedLane 26=true := by decide +kernel
private theorem lane27 : testedLane 27=true := by decide +kernel
private theorem lane28 : testedLane 28=true := by decide +kernel
private theorem lane29 : testedLane 29=true := by decide +kernel
private theorem lane30 : testedLane 30=true := by decide +kernel
private theorem lane31 : testedLane 31=true := by decide +kernel
private theorem lane32 : testedLane 32=true := by decide +kernel
private theorem lane33 : testedLane 33=true := by decide +kernel
private theorem lane34 : testedLane 34=true := by decide +kernel
private theorem lane35 : testedLane 35=true := by decide +kernel
private theorem lane36 : testedLane 36=true := by decide +kernel
private theorem lane37 : testedLane 37=true := by decide +kernel
private theorem lane38 : testedLane 38=true := by decide +kernel
private theorem lane39 : testedLane 39=true := by decide +kernel
private theorem lane40 : testedLane 40=true := by decide +kernel
private theorem lane41 : testedLane 41=true := by decide +kernel
private theorem lane42 : testedLane 42=true := by decide +kernel
private theorem lane43 : testedLane 43=true := by decide +kernel
private theorem lane44 : testedLane 44=true := by decide +kernel
private theorem lane45 : testedLane 45=true := by decide +kernel
private theorem lane46 : testedLane 46=true := by decide +kernel
private theorem lane47 : testedLane 47=true := by decide +kernel
private theorem lane48 : testedLane 48=true := by decide +kernel
private theorem lane49 : testedLane 49=true := by decide +kernel
private theorem lane50 : testedLane 50=true := by decide +kernel
private theorem lane51 : testedLane 51=true := by decide +kernel
private theorem lane52 : testedLane 52=true := by decide +kernel
private theorem lane53 : testedLane 53=true := by decide +kernel
private theorem lane54 : testedLane 54=true := by decide +kernel
private theorem lane55 : testedLane 55=true := by decide +kernel
private theorem lane56 : testedLane 56=true := by decide +kernel
private theorem lane57 : testedLane 57=true := by decide +kernel
private theorem lane58 : testedLane 58=true := by decide +kernel
private theorem lane59 : testedLane 59=true := by decide +kernel
private theorem lane60 : testedLane 60=true := by decide +kernel
private theorem lane61 : testedLane 61=true := by decide +kernel
private theorem lane62 : testedLane 62=true := by decide +kernel
private theorem lane63 : testedLane 63=true := by decide +kernel

theorem decoded (l : Fin 64) (j : Nat) (hj : j<GroupCode.width l.val) :
    Manifest.decodeBase (GroupCode.delivered l.val j) =
      some ((instructions l.val none schedule)[j]?.getD .EBREAK) := by
  have yes : testedLane l.val=true := by
    have bound:=l.isLt
    generalize l.val=n at *
    interval_cases n
    · exact lane0
    · exact lane1
    · exact lane2
    · exact lane3
    · exact lane4
    · exact lane5
    · exact lane6
    · exact lane7
    · exact lane8
    · exact lane9
    · exact lane10
    · exact lane11
    · exact lane12
    · exact lane13
    · exact lane14
    · exact lane15
    · exact lane16
    · exact lane17
    · exact lane18
    · exact lane19
    · exact lane20
    · exact lane21
    · exact lane22
    · exact lane23
    · exact lane24
    · exact lane25
    · exact lane26
    · exact lane27
    · exact lane28
    · exact lane29
    · exact lane30
    · exact lane31
    · exact lane32
    · exact lane33
    · exact lane34
    · exact lane35
    · exact lane36
    · exact lane37
    · exact lane38
    · exact lane39
    · exact lane40
    · exact lane41
    · exact lane42
    · exact lane43
    · exact lane44
    · exact lane45
    · exact lane46
    · exact lane47
    · exact lane48
    · exact lane49
    · exact lane50
    · exact lane51
    · exact lane52
    · exact lane53
    · exact lane54
    · exact lane55
    · exact lane56
    · exact lane57
    · exact lane58
    · exact lane59
    · exact lane60
    · exact lane61
    · exact lane62
    · exact lane63
  simp only [testedLane,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at yes
  exact yes.2 j (List.mem_range.mpr hj)

end CommitGolfCandidate.W64.Pointers
