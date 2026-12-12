import CommitGolfCandidate.D2Machine
import CommitGolfCandidate.S5Gates
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Chained (Height calls)
open S5Machine (pcAt tagWord KnownRegs)
open S4.Machine (W)
abbrev Layer := Fin 8
def height (l : Layer) : Height := ⟨8+l.val,by have:=l.isLt;omega⟩
theorem chained (l : Layer) : S5Machine.chained (height l):=⟨by dsimp [height];omega,by have:=l.isLt;dsimp [height];omega⟩
def span (d : Height) (j : Nat) := (6+2*calls d)*j+j/2
def gap (j : Nat) := 96*(j/2)+32*(j%2)
def im (v : Nat) := BitVec.ofNat 12 v
def headOps (d : Height) (j : Nat) : List Instr := [
  .SD .x21 .x29 (im (96*j+64)),.ADDI .x10 .x21 (im (96*j)),.ADDI .x12 .x22 (im (gap j)),.ECALL,.ADDI .x10 .x12 0]++
  (if j%2=1 then [.SD .x10 .x0 32] else [])
def contOps (i : Nat) (final : Bool) : List Instr := [.SD .x10 (tagReg i) 64]++replyOps final
def laneOps (d : Height) (j : Nat) := headOps d j++((List.range (calls d-1)).flatMap fun i=>contOps (i+1) (decide (i+2=calls d)))
def closeOps : List Instr := [.ADDI .x21 .x21 1920,.ADDI .x22 .x22 960,.ADDI .x20 .x20 4095]
def entry (l : Layer) : Nat := ([114666, 114962, 115319, 115752, 116477, 117302, 118223, 119106] : List Nat)[l.val]?.getD 0
def loop (l : Layer) : Nat := ([114683, 114980, 115339, 115774, 116503, 117332, 118253, 119135] : List Nat)[l.val]?.getD 0
def latch (l : Layer) : Nat := ([114896, 115273, 115712, 116227, 117116, 118105, 119026, 119908] : List Nat)[l.val]?.getD 0
def ending (l : Layer) : Nat := ([114962, 115319, 115752, 116477, 117302, 118223, 119106, 120334] : List Nat)[l.val]?.getD 0
def header (l : Layer) : List Instr := ([
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.ADDI .x6 .x6 2304,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.LUI .x30 1,.ADDI .x30 .x30 4095,.LUI .x21 320,.ADDI .x21 .x21 3073,.SLLI .x21 .x21 12,.ADDI .x21 .x21 416,.LUI .x22 320,.ADDI .x22 .x22 3585,.SLLI .x22 .x22 12,.ADDI .x22 .x22 480,.ADDI .x20 .x0 1092],
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.ADDI .x6 .x6 2560,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.ADDI .x3 .x29 2,.ADDI .x4 .x29 3,.ADDI .x30 .x0 1023,.LUI .x21 320,.ADDI .x21 .x21 3585,.SLLI .x21 .x21 12,.ADDI .x21 .x21 480,.LUI .x22 320,.ADDI .x22 .x22 3841,.SLLI .x22 .x22 12,.ADDI .x22 .x22 512,.ADDI .x20 .x0 546],
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.ADDI .x6 .x6 2816,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.ADDI .x3 .x29 2,.ADDI .x4 .x29 3,.ADDI .x6 .x29 4,.ADDI .x7 .x29 5,.ADDI .x30 .x0 511,.LUI .x21 320,.ADDI .x21 .x21 3841,.SLLI .x21 .x21 12,.ADDI .x21 .x21 512,.LUI .x22 320,.ADDI .x22 .x22 3969,.SLLI .x22 .x22 12,.ADDI .x22 .x22 576,.ADDI .x20 .x0 273],
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.ADDI .x6 .x6 3072,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.ADDI .x3 .x29 2,.ADDI .x4 .x29 3,.ADDI .x6 .x29 4,.ADDI .x7 .x29 5,.ADDI .x28 .x29 6,.ADDI .x8 .x29 7,.ADDI .x30 .x0 255,.LUI .x21 320,.ADDI .x21 .x21 3969,.SLLI .x21 .x21 12,.ADDI .x21 .x21 576,.LUI .x22 320,.ADDI .x22 .x22 4033,.SLLI .x22 .x22 12,.ADDI .x22 .x22 608,.ADDI .x20 .x0 136],
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.ADDI .x6 .x6 3328,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.ADDI .x3 .x29 2,.ADDI .x4 .x29 3,.ADDI .x6 .x29 4,.ADDI .x7 .x29 5,.ADDI .x28 .x29 6,.ADDI .x8 .x29 7,.ADDI .x9 .x29 8,.ADDI .x19 .x29 9,.ADDI .x14 .x29 10,.ADDI .x15 .x29 11,.ADDI .x30 .x0 127,.LUI .x21 320,.ADDI .x21 .x21 4033,.SLLI .x21 .x21 12,.ADDI .x21 .x21 608,.LUI .x22 320,.ADDI .x22 .x22 4065,.SLLI .x22 .x22 12,.ADDI .x22 .x22 672,.ADDI .x20 .x0 68],
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.ADDI .x6 .x6 3584,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.ADDI .x3 .x29 2,.ADDI .x4 .x29 3,.ADDI .x6 .x29 4,.ADDI .x7 .x29 5,.ADDI .x28 .x29 6,.ADDI .x8 .x29 7,.ADDI .x9 .x29 8,.ADDI .x19 .x29 9,.ADDI .x14 .x29 10,.ADDI .x15 .x29 11,.ADDI .x16 .x29 12,.ADDI .x17 .x29 13,.ADDI .x26 .x29 14,.ADDI .x27 .x29 15,.ADDI .x30 .x0 63,.LUI .x21 320,.ADDI .x21 .x21 4065,.SLLI .x21 .x21 12,.ADDI .x21 .x21 672,.LUI .x22 320,.ADDI .x22 .x22 4081,.SLLI .x22 .x22 12,.ADDI .x22 .x22 704,.ADDI .x20 .x0 34],
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.ADDI .x6 .x6 3840,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.ADDI .x3 .x29 2,.ADDI .x4 .x29 3,.ADDI .x6 .x29 4,.ADDI .x7 .x29 5,.ADDI .x28 .x29 6,.ADDI .x8 .x29 7,.ADDI .x9 .x29 8,.ADDI .x19 .x29 9,.ADDI .x14 .x29 10,.ADDI .x15 .x29 11,.ADDI .x16 .x29 12,.ADDI .x17 .x29 13,.ADDI .x26 .x29 14,.ADDI .x27 .x29 15,.ADDI .x30 .x0 63,.LUI .x21 320,.ADDI .x21 .x21 4081,.SLLI .x21 .x21 12,.ADDI .x21 .x21 704,.LUI .x22 320,.ADDI .x22 .x22 4089,.SLLI .x22 .x22 12,.ADDI .x22 .x22 768,.ADDI .x20 .x0 17],
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.ADDI .x3 .x29 2,.ADDI .x4 .x29 3,.ADDI .x6 .x29 4,.ADDI .x7 .x29 5,.ADDI .x28 .x29 6,.ADDI .x8 .x29 7,.ADDI .x9 .x29 8,.ADDI .x19 .x29 9,.ADDI .x14 .x29 10,.ADDI .x15 .x29 11,.ADDI .x16 .x29 12,.ADDI .x17 .x29 13,.ADDI .x26 .x29 14,.ADDI .x27 .x29 15,.ADDI .x30 .x0 63,.LUI .x21 320,.ADDI .x21 .x21 4089,.SLLI .x21 .x21 12,.ADDI .x21 .x21 768,.LUI .x22 320,.ADDI .x22 .x22 4093,.SLLI .x22 .x22 12,.ADDI .x22 .x22 800,.ADDI .x20 .x0 8]
] : List (List Instr))[l.val]?.getD []

def origin (l : Layer) (tail : Bool) := if tail then latch l+2 else loop l
def lanePC (l : Layer) (tail : Bool) (j : Nat) := origin l tail+span (height l) j
def validLanes (l : Layer) (tail : Bool) := if tail then S5Machine.count (height l)%20 else 20
def inputRegs : KnownRegs | .x0 | .x5 | .x13=>some 0 | .x11=>some 96 | _=>none
def headerRegs (l : Layer) := (header l).foldl S5Machine.knownStep inputRegs
def HeaderCheck (l : Layer) : Prop :=
    let d:=height l;let q:=headerRegs l
    (header l).all S5Machine.setupOp=true ∧ R4.listed (entry l) (header l)=true ∧ entry l+(header l).length=loop l ∧
    q .x5=some 0 ∧ q .x11=some 96 ∧ q .x13=some 0 ∧ q .x21=some (W (S5Machine.srcAddr d 0)) ∧
    q .x22=some (W (S5Machine.dstAddr d 0)) ∧ q .x30=some (S5Machine.heldMask d) ∧
    q .x20=some (W (S5Machine.count d/20)) ∧ ∀ j:Fin 16,j.val<calls d → q (tagReg j)=some (tagWord d j)
instance (l : Layer) : Decidable (HeaderCheck l):=inferInstanceAs (Decidable (_∧_∧_∧_∧_∧_∧_∧_∧_∧_))
theorem headers : ∀ l,HeaderCheck l := by decide +kernel
def Sites (l : Layer) : Prop :=
  R4.listed (latch l-3) closeOps=true ∧
  (S5Machine.Gate false (loop l) (latch l+1) ∧ latch l+1<121069 ∧
    S5Machine.decoded (latch l+1)=some (.base (.JAL .x0 (S5Machine.disp21 (latch l+1) (latch l+2)))) ∧
    pcAt (latch l+1)+signExtend21 (S5Machine.disp21 (latch l+1) (latch l+2))=pcAt (latch l+2)) ∧
  R4.hasOp (ending l-1) (.SD .x12 .x0 64)=true ∧
  lanePC l false 20=latch l-3 ∧ lanePC l true (validLanes l true)=ending l-1 ∧
  ∀ tail : Bool,∀ j:Fin 20,j.val<validLanes l tail →
    R4.listed (lanePC l tail j) (laneOps (height l) j)=true
instance (l : Layer): Decidable (Sites l):=inferInstanceAs (Decidable (_∧_∧_∧_∧_∧_))
private theorem site0 : Sites 0 :=by decide +kernel
private theorem site1 : Sites 1 :=by decide +kernel
private theorem site2 : Sites 2 :=by decide +kernel
private theorem site3 : Sites 3 :=by decide +kernel
private theorem site4 : Sites 4 :=by decide +kernel
private theorem site5 : Sites 5 :=by decide +kernel
private theorem site6 : Sites 6 :=by decide +kernel
private theorem site7 : Sites 7 :=by decide +kernel
theorem allSites (l : Layer) : Sites l := by
  fin_cases l
  · exact site0
  · exact site1
  · exact site2
  · exact site3
  · exact site4
  · exact site5
  · exact site6
  · exact site7
theorem shape : ∀ l:Layer,1<S5Machine.count (height l)/20 ∧ 0<validLanes l true ∧
    validLanes l true<20 ∧ 2≤calls (height l) ∧ calls (height l)≤16 := by decide
end CommitGolfCandidate.RungD.Stream
