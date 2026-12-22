import CommitGolfCandidate.Layout2Writer2Program

/-! Fused opener (Layout 2 V2 Increment 4b): the record writer of a phase, as Astra's V2a writer model
(`Layout2Writer2.rows`) run on different registers.

Compared with the V2b body (`Layout2Writer2.listing`):
- the head is two instructions `lhu t3,12(t5) ; add t3,t3,s5` (the table entry holds `32 (pos % 4)`): the saved L22
  pointer is in `s2` (`x18`), kept there by the fused loop's head, and the four L22 loads read `0..24(s2)`;
- the band-B carry lives in `tp` (`x4`) instead of `a1` (`x11`, which keeps the oracle width 200).

- the sibling addresses come from a biased node register. `t1` holds node `l` plus a bias `b` (132 at odd levels, 66 at
  even levels), and `x9` holds `2^32 + 32`, so `slli t2,t1,5 ; xor t2,t2,x9` flips the low node bit and adds `2^32` at
  once; the bias moves the heap offset `4128` into the range of a load displacement (`4128 - 32 b`). A shift halves
  the bias, so only every second level needs an `addi`.

Rows that are V2a's go through `Row3.old`; the locator rows are new. `correct3 p q` is checked by the kernel
(`Layout2Writer3Phase*`). -/
namespace CommitGolfCandidate.Layout2Writer3
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Layout2Phase Layout2Writer Layout2Writer2
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- Registers of the model's names in the fused writer: the carry `c` is `tp`. -/
def reg3 : T → Reg | .n=>.x6 | .ptr=>.x7 | .a=>.x10 | .c=>.x4 | .aux=>.x28 | .d=>.x31

/-- The bias of the node register at level `l`. -/
def bias (l : Nat) : Nat := if l%2=1 then 132 else 66

/-- Rows of the fused writer: V2a's rows and the biased locator rows. -/
inductive Row3 where
  | old (r : Row)
  | eighth | plant | climb (l b : Nat) | lift (l b : Nat) | slot (l b : Nat) | cross (l b : Nat)
  | fetch (d : T) (l b j : Nat)

/-- The instruction of a V2a row: L22 loads read through `s2`, everything else as V2a with `reg3`. -/
def opOld : Row → Instr
  | .store t j => if routed j then .SD .x28 (reg3 t) (BitVec.ofNat 12 (8*(9+(j-9)%4)))
                   else .SD .x21 (reg3 t) (BitVec.ofNat 12 (8*j))
  | .load d _ _ j => .LD (reg3 d) .x18 (BitVec.ofNat 12 (8*j))
  | .shl d t n => .SLLI (reg3 d) (reg3 t) (BitVec.ofNat 6 n)
  | .shr d t n => .SRLI (reg3 d) (reg3 t) (BitVec.ofNat 6 n)
  | .bor d x y => .OR (reg3 d) (reg3 x) (reg3 y)
  | r => instruction r

def op3 : Row3 → Instr
  | .old r => opOld r
  | .eighth => .SRLI .x6 .x6 3
  | .plant => .ADD .x6 .x6 .x19
  | .climb _ _ => .SRLI .x6 .x6 1
  | .lift _ _ => .ADDI .x6 .x6 99
  | .slot _ _ => .SLLI .x7 .x6 5
  | .cross _ _ => .XOR .x7 .x7 .x9
  | .fetch d _ b j => .LD (reg3 d) .x7 (BitVec.ofNat 12 (8224-32*b+8*j))

/-- The model after the fused head: `x7` holds no field address yet. -/
def start3 : Model := ⟨fun t=>match t with | .n=>.pos | .c=>.carry | x=>.orig x,fun _=>none⟩

def advance3 (m : Model) : Row3 → Model
  | .old r => advance m r
  | .eighth => changeReg m .n (.shr .pos 3)
  | .plant => changeReg m .n (.lane 1 132)
  | .climb l b => changeReg m .n (.lane (l+1) (b/2))
  | .lift l b => changeReg m .n (.lane l (b+99))
  | .slot l b => changeReg m .ptr (.slot l b)
  | .cross l b => changeReg m .ptr (.sib l b)
  | .fetch d l _ j => changeReg m d (.data (start (4+l)+8*j))

/-- Premises of a V2a row in the fused writer. -/
def needOld (q p : Nat) (m : Model) (r : Row) : Prop :=
  match r with
  | .store _ j => 8*j+8≤stride p ∧ (routed j=true → m.reg .aux=.orig .aux ∧ 9+4*q≤j ∧ j<13+4*q)
  | .load _ _ f j => f=4 ∧ 8*j+8≤width 4
  | .shl .. | .shr .. | .bor .. => pre p m r
  | _ => False

instance (q p m r) : Decidable (needOld q p m r) := by
  cases r <;> unfold needOld <;> infer_instance

def need3 (q p : Nat) (m : Model) : Row3 → Prop
  | .old r => needOld q p m r
  | .eighth => m.reg .n=.pos
  | .plant => m.reg .n=.shr .pos 3
  | .climb l b => m.reg .n=.lane l b ∧ b%2=0 ∧ b≤200
  | .lift l b => m.reg .n=.lane l b
  | .slot l b => m.reg .n=.lane l b
  | .cross l b => m.reg .ptr=.slot l b ∧ b%2=0 ∧ b≤200
  | .fetch _ l b j => m.reg .ptr=.sib l b ∧ 0<l ∧ (b=132 ∨ b=66) ∧ 8*j+8≤width (4+l)

instance (q p m r) : Decidable (need3 q p m r) := by
  cases r <;> unfold need3 <;> infer_instance

def valid3 (q p : Nat) (m : Model) : List Row3→Bool
  | [] => true
  | r::rs => decide (need3 q p m r) && valid3 q p (advance3 m r) rs

private def quadCopies (dst : Nat) : List Row3 :=
  (List.range 4).flatMap fun j=>[.old (.load .d .ptr 4 j),.old (.store .d (dst+j))]
private def copies3 (l dst count : Nat) : List Row3 :=
  (List.range count).flatMap fun j=>[.fetch .d l (bias l) j,.old (.store .d (dst+j))]
/-- The address of the level-`l` sibling: at level 1 from the position, above from the level below. -/
private def levelRows3 (l : Nat) : List Row3 :=
  (if l=1 then [.eighth,.plant]
   else .climb (l-1) (bias (l-1)) :: (if l%2=1 then [.lift l 33] else [])) ++ [.slot l (bias l),.cross l (bias l)]
private def bandA3 (i : Nat) : List Row3 :=
  let l:=2+i
  levelRows3 l ++ copies3 l (if i=0 then 6 else 22+3*i) 3 ++
    (match i with
     | 0 => [.fetch .a l (bias l) 3]
     | 1 => [.fetch .d l (bias l) 3,.old (.shl .aux .d 48),.old (.bor .a .a .aux),.old (.store .a 34),.old (.shr .a .d 16)]
     | 2 => [.fetch .d l (bias l) 3,.old (.shl .aux .d 32),.old (.bor .a .a .aux),.old (.store .a 35),.old (.shr .a .d 32)]
     | _ => [.fetch .d l (bias l) 3,.old (.shl .aux .d 16),.old (.bor .a .a .aux),.old (.store .a 36)])
private def bandB3 (p i : Nat) : List Row3 :=
  let l:=6+i
  let n:= (carryIn p+46*i)%64
  let out:=61+(carryIn p+46*i)/64
  levelRows3 l ++ copies3 l (37+3*i) 3 ++
    if n=0 then [.fetch .c l (bias l) 3]
    else if n<18 then [.fetch .d l (bias l) 3,.old (.shl .d .d n),.old (.bor .c .c .d)]
    else if n=18 then [.fetch .d l (bias l) 3,.old (.shl .d .d 18),.old (.bor .c .c .d),.old (.store .c out)]
    else [.fetch .d l (bias l) 3,.old (.shl .aux .d n),.old (.bor .c .c .aux),.old (.store .c out),.old (.shr .c .d (64-n))]

/-- The rows of the fused writer of phase `p` for a position with `pos % 4 = q`. -/
def rows3 (p q : Nat) : List Row3 :=
  quadCopies (qword q 0) ++ levelRows3 1 ++ copies3 1 2 4 ++
  (List.range 4).flatMap bandA3 ++ (List.range 8).flatMap (bandB3 p)

def finalModel3 (p q : Nat) := (rows3 p q).foldl advance3 start3

def correct3 (p q : Nat) : Prop :=
  valid3 q p start3 (rows3 p q)=true ∧ 2+(rows3 p q).length+10=Layout2Phase2.bodyLen p ∧
    (finalModel3 p q).reg .c=(symStream p).1 ∧ (finalModel3 p q).reg .n=.lane 13 132 ∧
    ∀ d : Fin (stride p/8), (finalModel3 p q).out d.val =
      if Layout2Phase2.written q d.val then some ((expected p).getD (Layout2Phase2.v1Dword d.val) (.data 0)) else none

instance (p q) : Decidable (correct3 p q) := by unfold correct3;infer_instance

def headOps3 : List Instr := [.LHU .x28 .x30 12,.ADD .x28 .x28 .x21]
def listing3 (p q : Nat) := headOps3 ++ (rows3 p q).map op3

/-- Number of instructions of the fused writer of phase `p` (ten fewer than V2b's body). -/
def writerLen (p : Nat) : Nat := Layout2Phase2.bodyLen p-10

theorem same_listing3 : ∀ p q : Fin 4, listing3 p q=listing3 p 0 := by decide +kernel

theorem listing3_length : ∀ p : Fin 4, (listing3 p 0).length=writerLen p := by decide +kernel

end CommitGolfCandidate.Layout2Writer3
