import CommitGolfCandidate.D2Machine
import CommitGolfCandidate.S5Gates
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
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
def srcIm0 (j : Nat) := BitVec.ofNat 12 (2048+96*j+64)
def srcIm1 (j : Nat) := BitVec.ofNat 12 (2048+96*j)
def dstIm (back : Bool) (j : Nat) := im (gap j + 4096 - dstBias back)
theorem dstIm_ok : ∀ back : Bool, ∀ j : Fin 42,
    W (dstBias back) + signExtend12 (dstIm back j.val) = W (gap j.val) := by decide +kernel
def headOps (d : Height) (back : Bool) (j : Nat) : List Instr := [
  .SD .x21 .x29 (srcIm0 j),.ADDI .x10 .x21 (srcIm1 j),.ADDI .x12 .x22 (dstIm back j),.ECALL,.ADDI .x10 .x12 0]++
  (if j%2=1 then [.SD .x10 .x0 32] else [])
def contOps (i : Nat) (final : Bool) : List Instr := [.SD .x10 (tagReg i) 64]++replyOps final
def closeOps (back next : Bool) : List Instr :=
  if back then [.ADD .x21 .x21 .x27]
  else if next then [.ADD .x21 .x21 .x27,.ADD .x22 .x22 .x27]
  else [.ADD .x21 .x21 .x27,.ADDI .x22 .x22 2016]
def rotateBank (d : Height) (b : Nat) := closeOps (ahead d b) (ahead d (b+1))

def entry (l : Layer) : Nat := ([228289, 232588, 238761, 244843, 250896, 254804, 258310, 259712] : List Nat)[l.val]?.getD 0
def loop (l : Layer) : Nat := ([228311, 232610, 238790, 244872, 250929, 254837, 258339, 259740] : List Nat)[l.val]?.getD 0
def latch (l : Layer) : Nat := ([232526, 238715, 244783, 250865, 253998, 257906, 259538, 260939] : List Nat)[l.val]?.getD 0
def ending (l : Layer) : Nat := ([232588, 238761, 244843, 250896, 254804, 258310, 259712, 261027] : List Nat)[l.val]?.getD 0
def header (l : Layer) : List Instr := ([
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.ADDI .x6 .x6 2304,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.LUI .x30 1,.ADDI .x30 .x30 4095,.LUI .x21 320,.ADDI .x21 .x21 3074,.SLLI .x21 .x21 12,.ADDI .x21 .x21 2464,.LUI .x22 320,.ADDI .x22 .x22 3585,.SLLI .x22 .x22 12,.ADDI .x22 .x22 480,.LUI .x10 512,.ADDI .x10 .x10 3584,.ADD .x20 .x21 .x10,.LUI .x27 1,.ADDI .x27 .x27 4032],
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.ADDI .x6 .x6 2560,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.ADDI .x3 .x29 2,.ADDI .x4 .x29 3,.ADDI .x30 .x0 1023,.LUI .x21 320,.ADDI .x21 .x21 3586,.SLLI .x21 .x21 12,.ADDI .x21 .x21 2528,.LUI .x22 320,.ADDI .x22 .x22 3841,.SLLI .x22 .x22 12,.ADDI .x22 .x22 512,.LUI .x10 256,.ADDI .x10 .x10 3840,.ADD .x20 .x21 .x10],
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.ADDI .x6 .x6 2816,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.ADDI .x3 .x29 2,.ADDI .x4 .x29 3,.ADDI .x6 .x29 4,.ADDI .x7 .x29 5,.ADDI .x28 .x29 6,.ADDI .x8 .x29 7,.ADDI .x9 .x29 8,.ADDI .x19 .x29 9,.ADDI .x14 .x29 10,.ADDI .x30 .x0 127,.LUI .x21 320,.ADDI .x21 .x21 3842,.SLLI .x21 .x21 12,.ADDI .x21 .x21 2560,.LUI .x22 320,.ADDI .x22 .x22 3969,.SLLI .x22 .x22 12,.ADDI .x22 .x22 576,.LUI .x10 128,.ADDI .x10 .x10 3968,.ADD .x20 .x21 .x10],
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.ADDI .x6 .x6 3072,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.ADDI .x3 .x29 2,.ADDI .x4 .x29 3,.ADDI .x6 .x29 4,.ADDI .x7 .x29 5,.ADDI .x28 .x29 6,.ADDI .x8 .x29 7,.ADDI .x9 .x29 8,.ADDI .x19 .x29 9,.ADDI .x14 .x29 10,.ADDI .x30 .x0 127,.LUI .x21 320,.ADDI .x21 .x21 3970,.SLLI .x21 .x21 12,.ADDI .x21 .x21 2624,.LUI .x22 320,.ADDI .x22 .x22 4033,.SLLI .x22 .x22 12,.ADDI .x22 .x22 608,.LUI .x10 64,.ADDI .x10 .x10 4032,.ADD .x20 .x21 .x10],
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.ADDI .x6 .x6 3328,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.ADDI .x3 .x29 2,.ADDI .x4 .x29 3,.ADDI .x6 .x29 4,.ADDI .x7 .x29 5,.ADDI .x28 .x29 6,.ADDI .x8 .x29 7,.ADDI .x9 .x29 8,.ADDI .x19 .x29 9,.ADDI .x14 .x29 10,.ADDI .x15 .x29 11,.ADDI .x16 .x29 12,.ADDI .x17 .x29 13,.ADDI .x26 .x29 14,.ADDI .x30 .x0 63,.LUI .x21 320,.ADDI .x21 .x21 4034,.SLLI .x21 .x21 12,.ADDI .x21 .x21 2656,.LUI .x22 320,.ADDI .x22 .x22 4065,.SLLI .x22 .x22 12,.ADDI .x22 .x22 672,.LUI .x10 32,.ADDI .x10 .x10 2048,.ADD .x20 .x21 .x10],
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.ADDI .x6 .x6 3584,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.ADDI .x3 .x29 2,.ADDI .x4 .x29 3,.ADDI .x6 .x29 4,.ADDI .x7 .x29 5,.ADDI .x28 .x29 6,.ADDI .x8 .x29 7,.ADDI .x9 .x29 8,.ADDI .x19 .x29 9,.ADDI .x14 .x29 10,.ADDI .x15 .x29 11,.ADDI .x16 .x29 12,.ADDI .x17 .x29 13,.ADDI .x26 .x29 14,.ADDI .x30 .x0 63,.LUI .x21 320,.ADDI .x21 .x21 4066,.SLLI .x21 .x21 12,.ADDI .x21 .x21 2720,.LUI .x22 320,.ADDI .x22 .x22 4081,.SLLI .x22 .x22 12,.ADDI .x22 .x22 704,.LUI .x10 16,.ADDI .x10 .x10 3072,.ADD .x20 .x21 .x10],
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.ADDI .x6 .x6 3840,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.ADDI .x3 .x29 2,.ADDI .x4 .x29 3,.ADDI .x6 .x29 4,.ADDI .x7 .x29 5,.ADDI .x28 .x29 6,.ADDI .x8 .x29 7,.ADDI .x9 .x29 8,.ADDI .x19 .x29 9,.ADDI .x14 .x29 10,.ADDI .x30 .x0 127,.LUI .x21 320,.ADDI .x21 .x21 4082,.SLLI .x21 .x21 12,.ADDI .x21 .x21 2752,.LUI .x22 320,.ADDI .x22 .x22 4089,.SLLI .x22 .x22 12,.ADDI .x22 .x22 768,.LUI .x10 8,.ADDI .x10 .x10 3584,.ADD .x20 .x21 .x10],
[.ADDI .x29 .x0 1,.SLLI .x29 .x29 63,.LUI .x6 1,.OR .x29 .x29 .x6,.ADDI .x1 .x29 1,.ADDI .x3 .x29 2,.ADDI .x4 .x29 3,.ADDI .x6 .x29 4,.ADDI .x7 .x29 5,.ADDI .x28 .x29 6,.ADDI .x8 .x29 7,.ADDI .x9 .x29 8,.ADDI .x19 .x29 9,.ADDI .x14 .x29 10,.ADDI .x30 .x0 127,.LUI .x21 320,.ADDI .x21 .x21 4090,.SLLI .x21 .x21 12,.ADDI .x21 .x21 2816,.LUI .x22 320,.ADDI .x22 .x22 4093,.SLLI .x22 .x22 12,.ADDI .x22 .x22 800,.LUI .x10 4,.ADDI .x10 .x10 3840,.ADD .x20 .x21 .x10]
] : List (List Instr))[l.val]?.getD []

def bankWords (l : Layer) := if l.val=0 then 420 else span (height l) 42
def bankSlot (l : Layer) (i : Nat) := loop l + bankWords l*i + i + (i+1)/2
def bankStart (l : Layer) (b : Nat) := bankSlot l (bankIndex (height l) b)
def boundary (l : Layer) (b : Nat) := bankIndex (height l) b = 0
instance (l b) : Decidable (boundary l b) := inferInstanceAs (Decidable (_ = _))
def afterBump (l : Layer) (b : Nat) := if boundary l b then latch l else bankStart l b
def origin (l : Layer) (tail : Bool) (b : Nat) := if tail then latch l+2 else bankStart l b
def lanePC (l : Layer) (tail : Bool) (b j : Nat) := origin l tail b + span (height l) j
def validLanes (l : Layer) (tail : Bool) := if tail then S5Machine.count (height l)%42 else 42
def inputRegs : KnownRegs | .x0 | .x5 | .x13=>some 0 | .x11=>some 96 | _=>none
def scratchRegs : KnownRegs | .x24=>some (W 7650410528) | q=>inputRegs q
def strideRegs : KnownRegs | .x27=>some 4032 | q=>scratchRegs q
-- Layers 1..7 inherit the stride x27=4032 from the previous layer.
def inputRegsL (l : Layer) : KnownRegs := if l.val=0 then scratchRegs else strideRegs
def headerRegs (l : Layer) := (header l).foldl S5Machine.knownStep (inputRegsL l)
-- Layer 0 has one store (the scratch window's constant tag) between its header and its loop;
-- layers 1..7 jump over two unused words.
def prelude (l : Layer) : Nat := if l.val=0 then 1 else 2
def HeaderCheck (l : Layer) : Prop :=
    let d:=height l;let q:=headerRegs l
    (header l).all S5Machine.setupOp=true ∧ R4.listed (entry l) (header l)=true ∧ entry l+(header l).length+prelude l=loop l ∧
    q .x5=some 0 ∧ q .x11=some 96 ∧ q .x13=some 0 ∧ q .x21=some (W (S5Machine.srcAddr d 0+2048)) ∧
    q .x22=some (W (S5Machine.dstAddr d 0)) ∧ q .x30=some (S5Machine.heldMask d) ∧
    q .x20=some (W (S5Machine.srcAddr d (42*(S5Machine.count d/42))+2048)) ∧
    q .x27=some 4032 ∧ q .x24=some (W 7650410528) ∧ ∀ j:Fin 16,j.val<calls d → q (tagReg j)=some (tagWord d j)
instance (l : Layer) : Decidable (HeaderCheck l):=inferInstanceAs (Decidable (_∧_∧_∧_∧_∧_∧_∧_∧_∧_∧_∧_∧_))
theorem headers : ∀ l,HeaderCheck l := by decide +kernel
def HopSite (l : Layer) : Prop :=
  l.val≠0 → loop l-2<261754 ∧ S5Machine.decoded (loop l-2)=some (.base (.JAL .x0 (S5Machine.disp21 (loop l-2) (loop l)))) ∧
    pcAt (loop l-2)+signExtend21 (S5Machine.disp21 (loop l-2) (loop l))=pcAt (loop l)
instance (l : Layer) : Decidable (HopSite l) := by unfold HopSite;infer_instance
theorem hops : ∀ l,HopSite l := by decide +kernel
def PtrGate (l : Layer) : Prop :=
  let n:=latch l;let target:=loop l
  n+1<261754 ∧ S5Machine.decoded n=some (.base (.BEQ .x21 .x20 8)) ∧
  S5Machine.decoded (n+1)=some (.base (.JAL .x0 (S5Machine.disp21 (n+1) target))) ∧
  pcAt (n+1)+signExtend21 (S5Machine.disp21 (n+1) target)=pcAt target
instance (l : Layer) : Decidable (PtrGate l) := by unfold PtrGate; infer_instance
theorem gates : ∀ l, PtrGate l := by decide +kernel
theorem bankEndPhase : ∀ l : Layer, bankIndex (height l) (S5Machine.count (height l)/42) = 0 := by
  decide +kernel
theorem atBoundary {l b} (yes : boundary l b) : bankStart l b = loop l := by
  unfold boundary at yes
  simp [bankStart,yes,bankSlot]
def ShiftSites (l : Layer) (b : Nat) : Prop :=
  let d:=height l;let ops:=rotateBank d b
  (ahead d b = true → ahead d (b+1) = false) ∧
  R4.listed (bankStart l b + bankWords l) ops = true ∧
  bankStart l b + bankWords l + ops.length = afterBump l (b+1)
instance (l b) : Decidable (ShiftSites l b) := by unfold ShiftSites; infer_instance
set_option maxHeartbeats 16000000 in
theorem shiftSites : ∀ l : Layer, ∀ b : Fin (S5Machine.count (height l)/42),
    ShiftSites l b.val := by decide +kernel
def Sites (l : Layer) : Prop :=
  R4.hasOp (ending l-1) (.SD .x12 .x0 64)=true ∧
  lanePC l true (S5Machine.count (height l)/42) (validLanes l true)=ending l-1
instance (l : Layer) : Decidable (Sites l) := by unfold Sites; infer_instance
theorem allSites : ∀ l : Layer, l.val≠0 → Sites l := by decide +kernel
theorem shape : ∀ l:Layer,1<S5Machine.count (height l)/42 ∧ 0<validLanes l true ∧
    validLanes l true<42 ∧ 2≤calls (height l) ∧ calls (height l)≤16 := by decide
end CommitGolfCandidate.RungD.Stream
