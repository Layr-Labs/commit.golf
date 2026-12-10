import CommitGolfCandidate.S5CheckCopy
import CommitGolfCandidate.S5CheckEdges
import CommitGolfCandidate.S5CheckCalc
import CommitGolfCandidate.S5ClearWords
import CommitGolfCandidate.S16VerifyModel

set_option Elab.async false
namespace CommitGolfCandidate.S5Machine.Check
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Chained
structure RowSite where
  batch : Bool
  height : Fin 21
deriving DecidableEq,Fintype
def RowSite.allowed (p : RowSite) := !p.batch || decide (p.height.val<12)
def levelCalls (_ : Nat) := 1
def rowPC (b : Bool) (h : Nat) := if h<6 then (if b then 238+42*h else 1057+56*h) else
  if b then 490+35*(h-6) else 1393+42*(h-6)
def RowSite.pc (p : RowSite) := rowPC p.batch p.height.val
def RowSite.radix (p : RowSite) := S16.radix p.height.val
def RowSite.header (p : RowSite) : List Sym.Calc :=
  (if p.height.val<6 then [.remu .x4 .x14 .x3,.divu .x14 .x14 .x3] else [.andi .x4 .x14 1,.srli .x14 .x14 1])++
    [.slli .x6 .x4 5,.add .x6 .x25 .x6]
def currentCopy : CopySpec :=⟨.x7,.x27,.x6,0,0⟩
def normalCopy : CopySpec :=⟨.x7,.x19,.x6,0,0⟩
def RowSite.peerOps (p : RowSite) : List Sym.Calc:=
  (if p.height.val<6 then [.addi .x4 .x4 1,.remu .x4 .x4 .x3] else [.xori .x4 .x4 1])++
    [.slli .x6 .x4 5,.add (if p.batch then .x10 else .x6) .x25 .x6]
def RowSite.peerPC (p : RowSite) (peer : Nat):=p.pc+24+(if p.batch then 6 else 13)*peer
def RowSite.hashPC (p : RowSite) := rowPC p.batch (p.height.val+1)-6
def RowSite.hashOps (p : RowSite) : List Sym.Calc:=
  [.addi .x10 .x25 0,.addi .x12 .x27 0,.addi .x29 .x0 (BitVec.ofNat 12 (p.height.val+1)),
   .addi .x30 .x0 (BitVec.ofNat 12 (levelCalls p.height.val)),
   .addi .x31 .x0 (BitVec.ofNat 12 (S16.VerifyAuth.bits (p.height.val+1)))]
def RowSite.valid (p : RowSite) : Prop :=
  ZeroSites .x25 p.pc 12 ∧ Sym.Listed p.header (p.pc+12) ∧ CopySites currentCopy (p.pc+16) 4 ∧
  Sym.Listed p.hashOps p.hashPC ∧ JumpSite (p.hashPC+5) 173 .x1 ∧ p.hashPC+6=rowPC p.batch (p.height.val+1) ∧
  ∀ k : Fin 2,k.val<p.radix-1 →
    let s:=p.peerPC k.val
    let a:=s+p.peerOps.length
    Sym.Listed p.peerOps s ∧
      (if p.batch then
        matchesWord .check (a,.ADDI .x11 .x0 (BitVec.ofNat 12 (S16.VerifyAuth.bits p.height.val))) ∧ JumpSite (a+1) 21 .x1
      else CopySites normalCopy a 4 ∧ matchesWord .check (a+8,.ADDI .x19 .x19 32)) ∧
      (if p.batch then a+2 else a+9)=(if k.val+1<p.radix-1 then p.peerPC (k.val+1) else p.hashPC)
instance (p : RowSite) : Decidable p.valid:=by unfold RowSite.valid ZeroSites CopySites;infer_instance
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem row_sites : ∀ p : RowSite,p.allowed=true → p.valid := by decide +kernel
theorem kernel_immediates : ∀ h : Fin 21,
    signExtend12 (BitVec.ofNat 12 (h.val+1))=Open.W (h.val+1) ∧
    signExtend12 (BitVec.ofNat 12 (levelCalls h.val))=Open.W (levelCalls h.val) ∧
    signExtend12 (BitVec.ofNat 12 (S16.VerifyAuth.bits (h.val+1)))=Open.W (S16.VerifyAuth.bits (h.val+1)) ∧
    signExtend12 (BitVec.ofNat 12 (S16.VerifyAuth.bits h.val))=Open.W (S16.VerifyAuth.bits h.val) := by decide +kernel
end CommitGolfCandidate.S5Machine.Check
