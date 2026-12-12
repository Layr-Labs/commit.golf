import CommitGolfCandidate.F64Assign
import CommitGolfCandidate.F64Cells
import CommitGolfCandidate.F64Boundary
import CommitGolfCandidate.F64BTemplate

set_option Elab.async false
namespace CommitGolfCandidate.F64.Fused
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

inductive Source where
  | last (offset : BitVec 12)
  | cursor (offset : BitVec 12)
  | far (reg : Reg)
  | cell (index : Nat)
  deriving DecidableEq

structure Act where
  row : Row
  src : Source
  setDst : Bool
  deriving DecidableEq

def actions : List Act := [
  ⟨⟨1,23,0,3⟩,.far .x2,true⟩,
  ⟨⟨1,22,0,2⟩,.last 3696,true⟩,
  ⟨⟨2,11,2,2⟩,.cell 2,false⟩,
  ⟨⟨1,20,0,0⟩,.far .x1,true⟩,
  ⟨⟨1,21,0,1⟩,.last 400,true⟩,
  ⟨⟨2,10,0,1⟩,.cell 0,false⟩,
  ⟨⟨3,5,1,1⟩,.cell 1,false⟩,
  ⟨⟨1,17,0,7⟩,.far .x25,true⟩,
  ⟨⟨1,16,0,6⟩,.last 3696,true⟩,
  ⟨⟨2,8,6,6⟩,.cell 6,false⟩,
  ⟨⟨1,19,0,8⟩,.far .x26,true⟩,
  ⟨⟨1,18,0,7⟩,.last 3696,true⟩,
  ⟨⟨2,9,7,7⟩,.cell 7,false⟩,
  ⟨⟨3,4,6,0⟩,.cell 6,true⟩,
  ⟨⟨4,2,0,0⟩,.cell 0,false⟩,
  ⟨⟨1,31,0,4⟩,.far .x15,true⟩,
  ⟨⟨1,30,0,3⟩,.last 3696,true⟩,
  ⟨⟨2,15,3,3⟩,.cell 3,false⟩,
  ⟨⟨1,28,0,1⟩,.far .x14,true⟩,
  ⟨⟨1,29,0,2⟩,.last 400,true⟩,
  ⟨⟨2,14,1,2⟩,.cell 1,false⟩,
  ⟨⟨3,7,2,2⟩,.cell 2,false⟩,
  ⟨⟨1,25,0,8⟩,.far .x3,true⟩,
  ⟨⟨1,24,0,7⟩,.last 3696,true⟩,
  ⟨⟨2,12,7,7⟩,.cell 7,false⟩,
  ⟨⟨1,27,0,9⟩,.far .x4,true⟩,
  ⟨⟨1,26,0,8⟩,.last 3696,true⟩,
  ⟨⟨2,13,8,8⟩,.cell 8,false⟩,
  ⟨⟨3,6,7,1⟩,.cell 7,true⟩,
  ⟨⟨4,3,1,1⟩,.cell 1,false⟩,
  ⟨⟨5,1,0,1⟩,.cell 0,false⟩,
  ⟨⟨1,7,0,11⟩,.cursor 440,true⟩,
  ⟨⟨1,6,0,10⟩,.last 3696,true⟩,
  ⟨⟨2,3,10,10⟩,.cell 10,false⟩,
  ⟨⟨1,4,0,8⟩,.cursor 3336,true⟩,
  ⟨⟨1,5,0,9⟩,.last 400,true⟩,
  ⟨⟨2,2,8,9⟩,.cell 8,false⟩,
  ⟨⟨3,1,9,9⟩,.cell 9,false⟩,
  ⟨⟨1,1,0,8⟩,.cursor 2136,true⟩,
  ⟨⟨1,0,0,7⟩,.last 3696,true⟩,
  ⟨⟨2,0,7,7⟩,.cell 7,false⟩,
  ⟨⟨1,2,0,13⟩,.cursor 2536,true⟩,
  ⟨⟨1,3,0,14⟩,.last 400,true⟩,
  ⟨⟨2,1,13,8⟩,.cell 13,true⟩,
  ⟨⟨3,0,7,8⟩,.cell 7,false⟩,
  ⟨⟨4,0,8,8⟩,.cell 8,false⟩,
  ⟨⟨1,15,0,12⟩,.far .x24,true⟩,
  ⟨⟨1,14,0,11⟩,.last 3696,true⟩,
  ⟨⟨2,7,11,11⟩,.cell 11,false⟩,
  ⟨⟨1,12,0,9⟩,.far .x19,true⟩,
  ⟨⟨1,13,0,10⟩,.last 400,true⟩,
  ⟨⟨2,6,9,10⟩,.cell 9,false⟩,
  ⟨⟨3,3,10,10⟩,.cell 10,false⟩,
  ⟨⟨1,9,0,16⟩,.cursor 1240,true⟩,
  ⟨⟨1,8,0,15⟩,.last 3696,true⟩,
  ⟨⟨2,4,15,15⟩,.cell 15,false⟩,
  ⟨⟨1,11,0,17⟩,.cursor 2040,true⟩,
  ⟨⟨1,10,0,16⟩,.last 3696,true⟩,
  ⟨⟨2,5,16,16⟩,.cell 16,false⟩,
  ⟨⟨3,2,15,9⟩,.cell 15,true⟩,
  ⟨⟨4,1,9,9⟩,.cell 9,false⟩,
  ⟨⟨5,0,8,0⟩,.cell 8,true⟩,
  ⟨⟨6,0,0,0⟩,.cell 0,false⟩]
theorem planned : actions.map Act.row = rows := rfl

def sourceExpr (lane : Nat) : Source → AddressExpr
  | .last k => .immediate .x10 k
  | .cursor k => .immediate .x23 k
  | .far r => .sum .x23 r
  | .cell j => .immediate .x22 (BitVec.ofNat 12 (32*(j+lane)))

def destImm (lane : Nat) (a : Act) : Option (BitVec 12) :=
  if a.setDst then some (BitVec.ofNat 12 (32*(a.row.dest+lane))) else none

def maskOps (h : Nat) : List Instr :=
  if h=1 then [] else if h=6 then [.LHU .x7 .x12 28,.AND .x7 .x7 .x27,.SW .x12 .x7 28]
  else [.SH .x12 .x0 30]

def body (lane : Nat) (a : Act) : List Instr :=
  [(sourceExpr lane a.src).op .x10] ++
  ((destImm lane a).toList.map fun k => Instr.ADDI .x12 .x22 k) ++
  [.ECALL] ++ maskOps a.row.height

def groupOps (lane : Nat) := actions.flatMap (body lane)
inductive Base where | number | arena | replies deriving DecidableEq
structure Ptr where
  base : Base
  off : Word
  deriving DecidableEq

def Ptr.value (arena replies : Word) (v : Ptr) : Word :=
  (match v.base with | .number=>0 | .arena=>arena | .replies=>replies)+v.off

def Ptr.add (x : Ptr) (w : Word) : Ptr := {x with off:=x.off+w}

def inAddr (r : Row) : Ptr :=
  if r.height=1 then ⟨.replies,W (400*r.index)⟩ else ⟨.arena,W (32*r.input)⟩
def outAddr (r : Row) : Ptr := ⟨.arena,W (32*r.dest)⟩

def table (lane : Nat) (lastSrc lastDst : Option Ptr) : Reg → Option Ptr
  | .x10 => lastSrc
  | .x12 => lastDst
  | .x22 => some ⟨.arena,-W (32*lane)⟩
  | .x23 => some ⟨.replies,2360⟩
  | .x19 => some ⟨.number,2440⟩
  | .x24 => some ⟨.number,3640⟩
  | .x25 => some ⟨.number,4440⟩
  | .x26 => some ⟨.number,5240⟩
  | .x1 => some ⟨.number,5640⟩
  | .x2 => some ⟨.number,6840⟩
  | .x3 => some ⟨.number,7640⟩
  | .x4 => some ⟨.number,8440⟩
  | .x14 => some ⟨.number,8840⟩
  | .x15 => some ⟨.number,10040⟩
  | _ => none

def sym (t : Reg → Option Ptr) : AddressExpr → Option Ptr
  | .immediate r k => (t r).map (fun a=>a.add (signExtend12 k))
  | .sum l r => do
      let a ← t l
      let b ← t r
      if b.base=.number then some (a.add b.off) else none

def valid (lane : Nat) (lastSrc lastDst : Option Ptr) (a : Act) : Prop :=
  let t:=table lane lastSrc lastDst
  sym t (sourceExpr lane a.src)=some (inAddr a.row) ∧
  (match destImm lane a with
   | none=>lastDst=some (outAddr a.row)
   | some k=>sym t (.immediate .x22 k)=some (outAddr a.row)) ∧
  a.row.dest<18 ∧ (if a.row.height=1 then a.row.index<32 else a.row.input+1<18) ∧
  1≤a.row.height ∧ a.row.height≤6

instance (l : Nat) (s d : Option Ptr) (a : Act) : Decidable (valid l s d a) := by
  unfold valid
  split <;> infer_instance

def legal (lane : Nat) (s d : Option Ptr) : List Act → Bool
  | []=>true
  | a::xs=>decide (valid lane s d a) && legal lane (some (inAddr a.row)) (some (outAddr a.row)) xs

theorem addresses : ∀ l : Fin 32, legal l.val none none actions=true := by decide +kernel
theorem groupLength : ∀ l : Fin 32, (groupOps l.val).length=196 := by decide +kernel

def Realizes (s : MachineState) (a b : Word) (tab : Reg → Option Ptr) :=
  ∀ r v, tab r=some v → s.getReg r=v.value a b

theorem symSound {s a b tab} (h : Realizes s a b tab) (e : AddressExpr) (v : Ptr)
    (ok : sym tab e=some v) : e.value s = v.value a b := by
  cases e with
  | immediate r k =>
    cases hit : tab r with
    | none => simp [sym,hit] at ok
    | some x =>
      have eq : x.add (signExtend12 k)=v := by simpa [sym,hit] using ok
      subst v;rw [AddressExpr.value,h r x hit];simp [Ptr.value,Ptr.add,BitVec.add_assoc]
  | sum l r =>
    cases left : tab l with
    | none=>simp [sym,left] at ok
    | some x=>
      cases right : tab r with
      | none=>simp [sym,left,right] at ok
      | some y=>
        by_cases num : y.base=.number
        · have eq : x.add y.off=v := by simpa [sym,left,right,num] using ok
          subst v
          rw [AddressExpr.value,h l x left,h r y right]
          simp [Ptr.value,Ptr.add,num,BitVec.add_assoc]
        · simp [sym,left,right,num] at ok

end CommitGolfCandidate.F64.Fused
