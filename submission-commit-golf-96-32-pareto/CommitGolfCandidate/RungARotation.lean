import CommitGolfCandidate.RungATemplates
import CommitGolfCandidate.RungALive
namespace CommitGolfCandidate.RungA.Rot
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late Kernel
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000

structure Wheels where
  first : Nat
  second : Nat
  third : Nat
  deriving DecidableEq, Repr
inductive Wheel | a | b | c deriving DecidableEq, Repr
def Wheel.reg : Wheel→Reg | .a=>.x21 | .b=>.x24 | .c=>.x27
def Wheels.get (w : Wheels) : Wheel→Nat | .a=>w.first | .b=>w.second | .c=>w.third
def Wheels.bump (w : Wheels) : Wheel→Wheels
  | .a=>{w with first:=w.first+3} | .b=>{w with second:=w.second+3} | .c=>{w with third:=w.third+3}
def wheel (i : Nat) := if i%3=0 then Wheel.a else if i%3=1 then .b else .c
def start (lane : Nat) : Wheels :=
  let win:=(24*lane-1)/44
  ⟨3*(win/3),1+3*((win-1)/3),2+3*((win-2)/3)⟩
def window (lane j : Nat) := (24*lane+j)/44
def wheelAddr (tile win : Nat) := rowBase+145728*tile+4048*win+1984
def dstBase (tile : Nat) := nodeAddress 4 (66*tile)+1920
def absGroup (tile lane : Nat) := 66*tile+lane
def sImm (lane j : Nat) := BitVec.ofInt 12 ((displacement ((24*lane+j)%44) : Nat)-(1984 : Int))
def dImm (lane : Nat) := BitVec.ofInt 12 ((off lane : Nat)-(1920 : Int))
def bump (lane : Nat) (w : Wheels) : Act→Option Wheel
  | .call (.leaf j) ..=>
    let n:=window lane j
    if w.get (wheel n)=n then none else some (wheel n)
  | _=>none
def after (lane : Nat) (w : Wheels) (a : Act) := match bump lane w a with | none=>w | some r=>w.bump r
def active (lane : Nat) (w : Wheels) : Act→Bool
  | .call (.leaf j) dst set short=>
    let n:=window lane j
    decide ((after lane w (.call (.leaf j) dst set short)).get (wheel n)=n)
  | _=>true
def useSrc (lane : Nat) : Source→Reg | .leaf j=>(wheel (window lane j)).reg | .scratch _=>.x0
def useImm (lane : Nat) : Source→BitVec 12 | .leaf j=>sImm lane j | .scratch n=>BitVec.ofNat 12 (32*n)
def outputImm (lane : Nat) : Dest→BitVec 12 | .output=>dImm lane | .scratch n=>BitVec.ofNat 12 (32*n)
def body (lane : Nat) : Act→List Instr
  | .clear n=>clearOps n
  | .call src dst set sh=>
    [.ADDI .x10 (useSrc lane src) (useImm lane src)]++(if set then [.ADDI .x12 (dstReg dst) (outputImm lane dst)] else [])++
      [.ECALL]++(if sh then [.SH .x12 .x0 30] else [])
def moveOps : Option Wheel→List Instr | none=>[] | some r=>[.ADD r.reg r.reg .x25]
def programOps (lane : Nat) (w : Wheels) : List Act→List Instr
  | []=>[]
  | a::as_=>moveOps (bump lane w a) ++ body lane a ++ programOps lane (after lane w a) as_
def ready (lane : Nat) (w : Wheels) : List Act→Bool
  | []=>true
  | a::as_=>active lane w a && ready lane (after lane w a) as_
def arrived (lane : Nat) (w : Wheels) (ls : List Act) := ls.foldl (after lane) w
end CommitGolfCandidate.RungA.Rot
