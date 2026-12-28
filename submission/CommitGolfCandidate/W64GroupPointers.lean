import CommitGolfCandidate.W64GroupCode

namespace CommitGolfCandidate.W64.Pointers
open CommitGolf RiscvZkvm.Rv64 TwoPermutationPrototype.RV64 W64.Slots
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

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

/-- The page window straddles the tile edge. Lane 0 begins in its second quarter;
lanes 1 and 2 lie above the cursor and lane 3 starts a fresh window. -/
def replyBias (lane : Nat) : Nat :=
  if lane%4=0 then 63488 else if lane%4=1 then 2^64-2048
  else if lane%4=2 then 2^64-67584 else 129024

/-- Before a lane's first output `x12` sits one root below the lane's arena. -/
def lead : Word := BitVec.ofNat 64 (2^64-32)

def table (lane : Nat) (prev : Option Op) : Reg → Option Ptr
  | .x10 => prev.bind afterInput
  | .x12 => some (match prev with | none => ⟨.arena,lead⟩ | some op => output op)
  | .x14 => some ⟨.reply,BitVec.ofNat 64 (replyBias lane)⟩
  | .x15 => some ⟨.num,10485760⟩
  | .x3 => some ⟨.num,134217696⟩
  | .x17 => some ⟨.num,136839136⟩
  | .x28 => some ⟨.num,139460608⟩
  | .x31 => some ⟨.num,142082048⟩
  | .x8 => some ⟨.num,65536⟩
  | .x19 => some ⟨.num,69632⟩
  | .x23 => some ⟨.num,73728⟩
  | .x25 => some ⟨.num,77824⟩
  | .x26 => some ⟨.num,81920⟩
  | .x27 => some ⟨.num,86016⟩
  | .x29 => some ⟨.num,90112⟩
  | .x30 => some ⟨.num,94208⟩
  | .x4 => some ⟨.num,98304⟩
  | .x7 => some ⟨.num,102400⟩
  | .x6 => some ⟨.num,106496⟩
  | .x9 => some ⟨.num,110592⟩
  | .x18 => some ⟨.num,114688⟩
  | .x20 => some ⟨.num,118784⟩
  | .x21 => some ⟨.num,122880⟩
  | .x22 => some ⟨.num,126976⟩
  | .x2 => some ⟨.num,BitVec.ofNat 64 (2^64-131072)⟩
  | _ => none

inductive Move where | imm (r : Reg) (k : BitVec 12) | regs (a b : Reg) (subtract : Bool)
  | logic (b : Reg) (up : Bool)

def Move.instr (rd : Reg) : Move → Instr
  | .imm r k => .ADDI rd r k
  | .regs a b sub => if sub then .SUB rd a b else .ADD rd a b
  | .logic b up => if up then .OR rd .x14 b else .XOR rd .x14 b

def bits (up : Bool) (x y : Word) : Word := if up then x ||| y else x ^^^ y

private theorem join_nat (h : BitVec 47) (l : BitVec 17) :
    (h ++ l : Word).toNat=h.toNat*131072+l.toNat := by
  rw [BitVec.toNat_append,←Nat.shiftLeft_add_eq_or_of_lt l.isLt,Nat.shiftLeft_eq]

/-- Only the low 17 bits change. The upper 47 bits of the cursor are arbitrary. -/
private theorem bits_shift (up : Bool) (x y : Word) (hx : x.toNat%131072=0x108a8)
    (hy : y.toNat<131072) : bits up x y=x+(bits up 0x108a8 y-0x108a8) := by
  let hi := BitVec.ofNat 47 (x.toNat/131072)
  let lo := BitVec.ofNat 17 y.toNat
  have ex : x=(hi ++ 0x108a8#17) := by
    apply BitVec.eq_of_toNat_eq
    rw [join_nat,show (0x108a8#17).toNat=67752 from rfl]
    unfold hi;rw [BitVec.toNat_ofNat];have := x.isLt;omega
  have ey : y=(0#47 ++ lo) := by
    apply BitVec.eq_of_toNat_eq
    rw [join_nat,BitVec.toNat_zero];unfold lo;rw [BitVec.toNat_ofNat];omega
  have c : (0x108a8 : Word)=(0#47 ++ 0x108a8#17) := by decide
  rw [ex,ey,c]
  have shift (l : BitVec 17) : (hi ++ l : Word) =
      (hi ++ 0x108a8#17 : Word)+((0#47 ++ l : Word)-(0#47 ++ 0x108a8#17 : Word)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_sub,join_nat,join_nat,join_nat,join_nat,
      BitVec.toNat_zero,show (0x108a8#17).toNat=67752 from rfl]
    have := hi.isLt;have := l.isLt;omega
  have split (a : BitVec 47) : bits up (a ++ 0x108a8#17) (0#47 ++ lo) =
      (a ++ (if up then 0x108a8#17 ||| lo else 0x108a8#17 ^^^ lo)) := by
    cases up
    · exact (BitVec.xor_append (x₁:=a) (x₂:=0#47) (y₁:=0x108a8#17) (y₂:=lo)).trans
        (by rw [BitVec.xor_zero];rfl)
    · exact (BitVec.or_append (x₁:=a) (x₂:=0#47) (y₁:=0x108a8#17) (y₂:=lo)).trans
        (by rw [BitVec.or_zero];rfl)
  rw [split,split];exact shift _

def shift (x : Ptr) (w : Word) : Ptr := {x with off:=x.off+w}
def eval (tab : Reg → Option Ptr) : Move → Option Ptr
  | .imm r k => (tab r).map (shift · (signExtend12 k))
  | .regs a b sub => do
      let x ← tab a
      let y ← tab b
      if y.base=.num then return shift x (if sub then -y.off else y.off) else none
  | .logic b up => do
      let x ← tab .x14
      let y ← tab b
      if x.base=.reply ∧ y.base=.num ∧ y.off.toNat<131072 then
        return shift x (bits up 0x108a8 y.off-0x108a8)
      else none

def Realizes (s : MachineState) (a p : Word) (tab : Reg → Option Ptr) :=
  ∀ r x, tab r=some x → s.getReg r=Ptr.value a p x

theorem value_sound (s : MachineState) (a p : Word) (tab : Reg → Option Ptr) (h : Realizes s a p tab)
    (low : (s.getReg .x14).toNat%131072=0x108a8)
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
  | logic b up =>
    cases left : tab .x14 with
    | none => simp [eval,left] at ok
    | some x =>
      cases right : tab b with
      | none => simp [eval,left,right] at ok
      | some y =>
        by_cases test : x.base=.reply ∧ y.base=.num ∧ y.off.toNat<131072
        · have eq : shift x (bits up 0x108a8 y.off-0x108a8)=v := by simpa [eval,left,right,test] using ok
          subst v
          obtain ⟨bx,by_,oy⟩ := test
          have aligned : (p+x.off).toNat%131072=0x108a8 := by
            simpa only [h _ _ left,Ptr.value,bx] using low
          have result := bits_shift up (p+x.off) y.off aligned oy
          cases up <;> simpa [Move.instr,execInstrBr,MachineState.getReg_setPC,
            MachineState.getReg_setReg_eq nz,h _ _ left,h _ _ right,Ptr.value,shift,bx,by_,bits,
            BitVec.add_assoc] using result
        · simp [eval,left,right,test] at ok

def far (pages : Nat) : Reg := match pages with
  | 16 => .x8
  | 17 => .x19
  | 18 => .x23
  | 19 => .x25
  | 20 => .x26
  | 21 => .x27
  | 22 => .x29
  | 23 => .x30
  | 24 => .x4
  | 25 => .x7
  | 26 => .x6
  | 27 => .x9
  | 28 => .x18
  | 29 => .x20
  | 30 => .x21
  | 31 => .x22
  | 32 => .x2
  | _ => .x0

/-- One past the slot `x12` addresses after `prev` (zero before a lane's first output). -/
def cur1 : Option Op → Nat
  | none => 0
  | some p => dst p+1

/-- Arena addresses are relative to the previous output in `x12`. -/
def cell (prev : Option Op) (slot : Nat) := Move.imm .x12 (BitVec.ofNat 12 (32*(slot+1)+4096-32*cur1 prev))

def src (lane : Nat) (prev : Option Op) : Op → Move
  | .parent _ r _ => cell prev r
  | .pair n _ =>
    let q := (n-33)/2+16*((lane+1)%4)
    let d := (q-31)+(31-q)
    if n%2=0 then .imm .x10 2048
    else if d=0 then .imm .x14 0
    -- With page bits 10000, OR and XOR reuse the far-page constants.
    -- The +32 endpoint subtracts the negative displacement used to form x1.
    else if d<16 then
      if q<31 then .logic (far (32-d)) false else .logic (far (16+d)) true
    else .regs .x14 (far d) (q<31 || d=32)

/-- x15 is the distance between the two four-slot work areas.
x3/x17 and x28/x31 translate the same local positions in either area. -/
def outMove (l : Nat) (prev : Option Op) (op : Op) : Move :=
  let x := if l%2=0 then Reg.x3 else Reg.x17
  let y := if l%2=0 then Reg.x28 else Reg.x31
  match node op with
  | 33 | 49 => .regs .x12 y false
  | 41 | 57 => .regs .x12 x false
  | 37 => .regs .x12 .x15 false
  | 8 | 12 => .regs .x10 y true
  | 10 | 14 => .regs .x10 x true
  | 2 => .regs .x10 .x15 true
  | _ => cell prev (dst op)

def postSrc (tab : Reg → Option Ptr) (op : Op) (q : Reg) :=
  if q=.x10 then some (input op) else tab q

def setDst (prev : Option Op) (op : Op) := prev.map dst != some (dst op)

def valid (lane : Nat) (prev : Option Op) (op : Op) : Bool :=
  let tab := table lane prev
  eval tab (src lane prev op) == some (input op) &&
    (if setDst prev op then eval (postSrc tab op) (outMove lane prev op) else tab .x12) == some (output op)

def block (lane : Nat) (prev : Option Op) : List Op → Bool
  | [] => true
  | op::rest => valid lane prev op && block lane (some op) rest

theorem live_addresses (lane : Fin 64) : block lane.val none (schedule lane.val)=true := by
  have checked : ∀ l : Fin 64, block l.val none (schedule l.val)=true := by decide +kernel
  exact checked lane

def emitted (lane : Nat) (prev : Option Op) (op : Op) : List Instr :=
  let d := if setDst prev op then [(outMove lane prev op).instr .x12] else []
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
  let ops := instructions lane none (schedule lane)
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
      some ((instructions l.val none (schedule l.val))[j]?.getD .EBREAK) := by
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
