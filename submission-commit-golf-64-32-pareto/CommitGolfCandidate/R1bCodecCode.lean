import CommitGolfCandidate.R1bCarryState
import CommitGolfCandidate.R1bKernels
namespace CommitGolfCandidate.R1b.Codec
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Machine
open Carry (group carrier pieces prev delta)
def program (d : Bool) : Code := if d then .check else .opening
def entry (d : Bool) := if d then 396 else 2842
def headerLength (decode : Bool) := if decode then 5 else 2
def firstOps (decode : Bool) : List Sym.Calc :=
  if decode then
    [.addi .x21 .x18 0, .addi .x22 .x0 32, .slli .x22 .x22 11,
     .addi .x22 .x22 1952, .add .x22 .x21 .x22]
  else
    [.addi .x21 .x20 0, .add .x22 .x21 .x6]
def bytePC (d : Bool) (k : Nat) := entry d + headerLength d + 7 * group k 0 + (if d then k else 0)
def beginByte (d : Bool) (k : Nat) : Sym.Calc := if d then .addi .x8 .x0 0 else .lbu .x7 .x22 (BitVec.ofNat 12 k)
def piecePC (d : Bool) (k p : Nat) := bytePC d k+1+(if d then 7*p-(if p=0 then 0 else 1) else 7*p)
def before (d : Bool) (c : Nat) : List Sym.Calc :=
  [.addi .x21 .x21 (BitVec.ofNat 12 (delta c)),.lbu .x6 .x21 0]++
  (if d then [.srli .x7 .x6 6,.andi .x6 .x6 63] else
    [.slli .x8 .x7 6,.andi .x6 .x6 63,.bor .x6 .x6 .x8])
def after (d more : Bool) (p : Nat) : List Sym.Calc :=
  if d then (if p=0 then [] else [.slli .x7 .x7 (BitVec.ofNat 6 (2*p))])++[.bor .x8 .x8 .x7]
  else if more then [.srli .x7 .x7 2] else []
def prefixOps (d : Bool) (k p : Nat) := before d (group k p)
def suffixOps (d : Bool) (k p : Nat) := after d (decide (p+1<pieces k)) p
def sequence (d : Bool) (k p : Nat) := (prefixOps d k p).map Sym.Calc.instr++
    [.SB .x21 .x6 0]++(suffixOps d k p).map Sym.Calc.instr
def endByte (k : Nat) : Instr := .SB .x22 .x8 (BitVec.ofNat 12 k)
def donePC (d : Bool) := bytePC d 352
def nextPiece (d : Bool) (k p : Nat) :=
  if p+1<pieces k then piecePC d k (p+1) else bytePC d (k+1)-(if d then 1 else 0)
set_option maxRecDepth 12000
private theorem prices : ∀ d : Bool,∀ k : Fin 352,∀ p : Fin 4,p.val<pieces k →
    piecePC d k p+(sequence d k p).length=nextPiece d k p ∧
    piecePC d k p+(sequence d k p).length≤(program d).count := by decide
theorem price (d : Bool) (k p : Nat) (hk : k<352) (hp : p<pieces k) :
    piecePC d k p+(sequence d k p).length=nextPiece d k p ∧
    piecePC d k p+(sequence d k p).length≤(program d).count := by
  have four : p<4:=by unfold pieces at hp;split at hp <;> omega
  exact prices d ⟨k,hk⟩ ⟨p,four⟩ hp
end CommitGolfCandidate.R1b.Codec
