import CommitGolfCandidate.W64BlockParts
import CommitGolfCandidate.W64LowBank

namespace CommitGolfCandidate.W64.Sym
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype.RV64
open Straight
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 650000

inductive Expr
  | val (v : Word) | reg (r : Reg) | mem (i : Fin 32)
  | plus (a b : Expr) | minus (a b : Expr) | band (a b : Expr)
  | shl (a : Expr) (k : Nat) | shr (a : Expr) (k : Nat)
  deriving DecidableEq

def value (b : Bank) : Expr → Word
  | .val v => v | .reg r => b.reg r | .mem i => b.low i
  | .plus a c => value b a+value b c
  | .minus a c => value b a-value b c
  | .band a c => value b a &&& value b c
  | .shl a i => value b a <<< i
  | .shr a i => value b a >>> i

def plus : Expr → Expr → Expr
  | .val a,.val b => .val (a+b) | x,y => .plus x y
def minus : Expr → Expr → Expr
  | .val a,.val b => .val (a-b) | x,y => .minus x y
def band : Expr → Expr → Expr
  | .val a,.val b => .val (a &&& b) | x,y => .band x y
def shl : Expr → Nat → Expr
  | .val a,k => .val (a <<< k) | a,k => .shl a k
def shr : Expr → Nat → Expr
  | .val a,k => .val (a >>> k) | a,k => .shr a k

private theorem evplus (b : Bank) (x y : Expr) : value b (plus x y)=value b x+value b y := by cases x <;> cases y <;> rfl
private theorem evminus (b : Bank) (x y : Expr) : value b (minus x y)=value b x-value b y := by cases x <;> cases y <;> rfl
private theorem evband (b : Bank) (x y : Expr) : value b (band x y)=value b x &&& value b y := by cases x <;> cases y <;> rfl
private theorem evshl (b : Bank) (x : Expr) (k : Nat) : value b (shl x k)=value b x <<< k := by cases x <;> rfl
private theorem evshr (b : Bank) (x : Expr) (k : Nat) : value b (shr x k)=value b x >>> k := by cases x <;> rfl

structure File where
  reg : Reg → Expr
  mem : Fin 32 → Expr
def start : File := ⟨fun r => if r=.x0 then .val 0 else .reg r,.mem⟩
def put (q : File) (d : Reg) (x : Expr) : File := ⟨fun r => if d=r ∧ d≠.x0 then x else q.reg r,q.mem⟩
def op (q : File) : Cmd → File
  | .add d a b => put q d (plus (q.reg a) (q.reg b))
  | .sub d a b => put q d (minus (q.reg a) (q.reg b))
  | .band d a b => put q d (band (q.reg a) (q.reg b))
  | .addi d a k => put q d (plus (q.reg a) (.val (signExtend12 k)))
  | .lui d k => put q d (.val ((k.zeroExtend 32 <<< (12:Nat)).signExtend 64))
  | .slli d a k => put q d (shl (q.reg a) k.toNat)
  | .srli d a k => put q d (shr (q.reg a) k.toNat)
  | .load d i => put q d (q.mem i)
  | .save r i => ⟨q.reg,fun j => if j=i then q.reg r else q.mem j⟩
def read (b : Bank) (q : File) : Bank := ⟨fun r => value b (q.reg r),fun j => value b (q.mem j)⟩

private theorem read_put (b : Bank) (q : File) (d : Reg) (v : Expr) :
    read b (put q d v)=(read b q).set d (value b v) := by
  apply Bank.ext
  · funext r
    change value b (if d=r ∧ d≠.x0 then v else q.reg r) = (if d=r ∧ d≠.x0 then value b v else value b (q.reg r))
    split <;> rfl
  · rfl

theorem read_op (b : Bank) (q : File) (c : Cmd) : read b (op q c)=evalCmd (read b q) c := by
  cases c <;> simp only [op,evalCmd,read_put,evplus,evminus,evband,evshl,evshr,value]
  all_goals first | rfl | skip
  rename_i r i
  apply Bank.ext
  · rfl
  · funext j;by_cases h : j=i <;> simp [read,h]

private theorem fold_read (b : Bank) (q : File) (cs : List Cmd) :
    read b (cs.foldl op q)=cs.foldl evalCmd (read b q) := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih => simp only [List.foldl_cons,ih,read_op]

def sym (cs : List Cmd) := cs.foldl op start

theorem correct (s : MachineState) (cs : List Cmd) : snap (seq s cs)=read (snap s) (sym cs) := by
  have init : read (snap s) start=snap s := by
    apply Bank.ext
    · funext r;cases r <;> rfl
    · rfl
  rw [snap_seq,sym,fold_read,init]

theorem reg (s : MachineState) (cs : List Cmd) (r : Reg) (v : Expr) (h : (sym cs).reg r=v) :
    (seq s cs).getReg r=value (snap s) v := by
  have e := congrArg (fun b : Bank => b.reg r) (correct s cs)
  change _=value (snap s) ((sym cs).reg r) at e
  rwa [h] at e

theorem low (s : MachineState) (cs : List Cmd) (j : Fin 32) (v : Expr) (h : (sym cs).mem j=v) :
    memoryView (seq s cs) j.val=value (snap s) v := by
  have e := congrArg (fun b : Bank => b.low j) (correct s cs)
  change _=value (snap s) ((sym cs).mem j) at e
  rwa [h] at e

end CommitGolfCandidate.W64.Sym
