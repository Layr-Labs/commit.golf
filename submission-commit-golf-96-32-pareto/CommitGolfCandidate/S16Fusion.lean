import CommitGolfCandidate.RungAPlan
namespace CommitGolfCandidate.S16.Fusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 RungA.Kernel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
def full : List Act := [
  .call (.leaf 0) (.scratch 1) true false,
  .call (.leaf 1) (.scratch 2) true false,
  .call (.leaf 2) (.scratch 3) true false,
  .call (.scratch 1) (.scratch 3) false false,
  .call (.leaf 4) (.scratch 5) true false,
  .call (.leaf 5) (.scratch 6) true false,
  .call (.leaf 3) (.scratch 4) true false,
  .call (.scratch 4) (.scratch 4) false false,
  .call (.leaf 7) (.scratch 6) true false,
  .call (.leaf 8) (.scratch 7) true false,
  .call (.leaf 6) (.scratch 5) true false,
  .call (.scratch 5) (.scratch 5) false false,
  .call (.scratch 3) (.scratch 5) false false,
  .call (.leaf 10) (.scratch 7) true false,
  .call (.leaf 11) (.scratch 8) true false,
  .call (.leaf 9) (.scratch 6) true false,
  .call (.scratch 6) (.scratch 6) false false,
  .call (.leaf 13) (.scratch 8) true false,
  .call (.leaf 14) (.scratch 9) true false,
  .call (.leaf 12) (.scratch 7) true false,
  .call (.scratch 7) (.scratch 7) false false,
  .call (.leaf 16) (.scratch 9) true false,
  .call (.leaf 17) (.scratch 10) true false,
  .call (.leaf 15) (.scratch 8) true false,
  .call (.scratch 8) (.scratch 8) false false,
  .call (.scratch 6) (.scratch 6) true false,
  .call (.leaf 19) (.scratch 8) true false,
  .call (.leaf 20) (.scratch 9) true false,
  .call (.leaf 18) (.scratch 7) true false,
  .call (.scratch 7) (.scratch 7) false false,
  .call (.leaf 22) (.scratch 9) true false,
  .call (.leaf 23) (.scratch 10) true false,
  .call (.leaf 21) (.scratch 8) true false,
  .call (.scratch 8) (.scratch 8) false false,
  .call (.leaf 25) (.scratch 10) true false,
  .call (.leaf 26) (.scratch 11) true false,
  .call (.leaf 24) (.scratch 9) true false,
  .call (.scratch 9) (.scratch 9) false false,
  .call (.scratch 7) (.scratch 7) true false,
  .call (.scratch 5) .output true false]
def tail : List Act := [
  .call (.leaf 0) (.scratch 1) true false,
  .call (.leaf 1) (.scratch 2) true false,
  .call (.leaf 2) (.scratch 3) true false,
  .call (.scratch 1) (.scratch 3) false false,
  .call (.leaf 4) (.scratch 5) true false,
  .call (.leaf 5) (.scratch 6) true false,
  .call (.leaf 3) (.scratch 4) true false,
  .call (.scratch 4) (.scratch 4) false false,
  .call (.leaf 7) (.scratch 6) true false,
  .call (.leaf 8) (.scratch 7) true false,
  .call (.leaf 6) (.scratch 5) true false,
  .call (.scratch 5) (.scratch 5) false false,
  .call (.scratch 3) (.scratch 5) false false,
  .clear 7,
  .clear 8,
  .call (.leaf 9) (.scratch 6) true false,
  .call (.scratch 6) (.scratch 6) false false,
  .clear 7,
  .clear 8,
  .call (.scratch 6) (.scratch 6) true false,
  .clear 7,
  .call (.scratch 5) .output true false]

def written := scratchWrites full ++ scratchWrites tail
def ternary (limit : Nat) : Nat → Nat → Term
  | 0,j => if j<limit then .leaf j else .zero
  | h+1,j => if 3^(h+1)*j<limit then
      .hash false (ternary limit h (3*j)) (ternary limit h (3*j+1)) (ternary limit h (3*j+2))
    else .zero
theorem fullPlan : legal 27 written (initial written) full=true ∧
    (full.foldl update (initial written)).out=some (ternary 27 3 0) ∧ queries full=40 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
theorem tailPlan : legal 10 written (initial written) tail=true ∧
    (tail.foldl update (initial written)).out=some (ternary 10 3 0) ∧ queries tail=17 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def wheelReg (w : Nat) : Reg := if w%3=0 then .x21 else if w%3=1 then .x24 else .x27
def imm (x bias : Nat) := BitVec.ofInt 12 ((x : Int)-bias)
def slotDelta (j : Nat) := 184*(j/2)+88*(j%2)
def src (lane : Nat) : Source → Instr
  | .leaf j => let k:=27*lane+j; .ADDI .x10 (wheelReg (k/44)) (imm (slotDelta (k%44)) 1984)
  | .scratch j => .ADDI .x10 .x0 (BitVec.ofNat 12 (32*j))
def body (lane : Nat) : Act → List Instr
  | .clear n => clearOps n
  | .call source dst set sh =>
    [src lane source] ++ (if set then [destOp ((32*(lane%60)+4096-1024)%4096) dst] else []) ++
      [.ECALL] ++ (if sh then [.SH .x12 .x0 30] else [])
def bulkAt (j : Nat) := (#[131153,131263,131373,131483,131593,131704,131814,131925,132035,132146,132257,132367,132478,132588,132699,132810,132920,133031,133142,133252,133363,133473,133584,133695,133805,133916,134026,134137,134248,134358,134469,134580,134690,134801,134911,135022,135133,135243,135354,135464,135575,135686,135796,135907,136017,136128,136239,136349,136460,136571,136681,136792,136902,137013,137124,137234,137345,137455,137566,137677,137787,137899,138010,138120,138231,138341,138452,138563,138673,138784,138894,139005,139116,139226,139337,139448,139558,139669,139779,139890,140001,140111,140222,140332,140443,140554,140664,140775,140885,140996,141107,141217,141328,141439,141549,141660,141770,141881,141992,142102,142213,142323,142434,142545,142655,142766,142877,142987,143098,143208,143319,143430,143540,143651,143761,143872,143983,144093,144204,144315,144425,144537,144647,144758,144869,144979,145090,145200,145311,145422,145532,145643,145753] : Array Nat)[j]?.getD 0
def tailAt (j : Nat) := (#[145759,145869,145979,146089,146199,146310,146420,146531,146641,146752,146863,146973,147084,147194,147305,147416,147526,147637,147748,147858,147969,148079,148190,148301,148411,148522,148632,148743,148854,148964,149075,149186,149296,149407,149517,149628,149739,149849,149960,150070,150181,150292,150402,150513,150623,150734,150845,150955,151066,151177,151287,151398,151508,151619,151730,151796] : Array Nat)[j]?.getD 0
/-- At most one new 44-row window is reached during one group. The first three windows
are supplied by initialization. The destination register advances at each 60th group. -/
def prep (j size : Nat) : List Instr :=
  let hi:=(27*j+size-1)/44
  (if j>0 ∧ j%60=0 then [.ADD .x22 .x22 .x23] else []) ++
    (if hi≥3 ∧ (j=0 ∨ hi>(27*j-1)/44) then [.ADD (wheelReg hi) (wheelReg hi) .x25] else [])
def groupOps (j size : Nat) (plan : List Act) := prep j size ++ plan.flatMap (body j)
def Sites (atPC : Nat→Nat) (j size : Nat) (plan : List Act) : Prop :=
  listed (atPC j) (groupOps j size plan)=true ∧ atPC j+(groupOps j size plan).length=atPC (j+1)
instance (f : Nat→Nat) (j n : Nat) (p : List Act) : Decidable (Sites f j n p) :=
  inferInstanceAs (Decidable (_ ∧ _))
end CommitGolfCandidate.S16.Fusion
