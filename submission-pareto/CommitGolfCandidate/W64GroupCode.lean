import CommitGolfCandidate.W64CommonCode
import CommitGolfCandidate.W64Slots

namespace CommitGolfCandidate.W64.GroupCode
open CommitGolf CommitGolfCandidate.W64.Slots

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

/-- Emit an ADDI address within the register-biased window of 64 roots. -/
private def localPtr (rd lane slot : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (((32*(lane+slot)+2078)%4096)*2^20 + 17*2^15 + rd*2^7 + 19)

/-- x14 points to pair 33 of the two consecutive lanes. All right
siblings differ from it by a multiple of 4096 bytes. -/
private def pairReg (delta : Nat) : Nat :=
  match delta with
  | 2 => 8 | 4 => 9 | 6 => 18 | 8 => 19 | 10 => 20 | 12 => 21
  | 14 => 22 | 16 => 23 | 18 => 25 | 20 => 26 | 22 => 27
  | 24 => 29 | 26 => 30 | 28 => 4 | 30 => 7 | 32 => 6 | _ => 0

private def pairPtr (lane n : Nat) : BitVec 32 :=
  let q := n-32+32*(lane%2)
  if n%2=0 then 0x80050513
  else if q=33 then 0x00070513
  else BitVec.ofNat 32 ((if q<33 then 2^30 else 0) +
    pairReg ((q-33)+(33-q))*2^20 + 14*2^15 + 10*2^7 + 51)

private def parts (lane : Nat) (prev : Option Op) (op : Op) : List (BitVec 32) :=
  let input := match op with
    | .pair n _ => pairPtr lane n
    | .parent _ r _ => localPtr 10 lane r
  let output := if prev.map dst = some (dst op) then [] else [localPtr 12 lane (dst op)]
  let mask : List (BitVec 32) := match op with
    | .pair .. => [0x00061f23]
    | .parent 1 .. => [0x01c65503,0x00157533,0x00a62e23]
    | .parent .. => [0x00061f23]
  [input] ++ output ++ [0x73] ++ mask

/-- There is no following pair of lanes after lane 63. -/
def bump (lane : Nat) : Nat := if lane=63 then 0 else lane%2

theorem bump_one (l : Nat) (nz : bump l ≠ 0) : bump l=1 := by
  by_cases h : l=63
  · simp [bump,h] at nz
  · simp only [bump,ite_eq_right h] at nz ⊢
    omega

private def emit (lane : Nat) (prev : Option Op) : List Op → List (BitVec 32)
  | [] => if bump lane=0 then [] else [0x01070733]
  | op::rest => parts lane prev op ++ emit lane (some op) rest

def groupWords (lane : Nat) := emit lane none schedule
def width (lane : Nat) := 228+bump lane
def startWord (lane : Nat) := 181067+228*lane+(lane/2-(if 64≤lane then 1 else 0))

def delivered (lane j : Nat) : BitVec 32 :=
  let n := startWord lane+j
  if h : n<238948 then Artifact.commitCode.get 32 ⟨n,h⟩ else 0

private def tested (lane : Nat) : Bool :=
  let words := groupWords lane
  words.length == width lane && (List.range (width lane)).all fun j => delivered lane j == words[j]?.getD 0

private theorem lane0 : tested 0 = true := by decide +kernel
private theorem lane1 : tested 1 = true := by decide +kernel
private theorem lane2 : tested 2 = true := by decide +kernel
private theorem lane3 : tested 3 = true := by decide +kernel
private theorem lane4 : tested 4 = true := by decide +kernel
private theorem lane5 : tested 5 = true := by decide +kernel
private theorem lane6 : tested 6 = true := by decide +kernel
private theorem lane7 : tested 7 = true := by decide +kernel
private theorem lane8 : tested 8 = true := by decide +kernel
private theorem lane9 : tested 9 = true := by decide +kernel
private theorem lane10 : tested 10 = true := by decide +kernel
private theorem lane11 : tested 11 = true := by decide +kernel
private theorem lane12 : tested 12 = true := by decide +kernel
private theorem lane13 : tested 13 = true := by decide +kernel
private theorem lane14 : tested 14 = true := by decide +kernel
private theorem lane15 : tested 15 = true := by decide +kernel
private theorem lane16 : tested 16 = true := by decide +kernel
private theorem lane17 : tested 17 = true := by decide +kernel
private theorem lane18 : tested 18 = true := by decide +kernel
private theorem lane19 : tested 19 = true := by decide +kernel
private theorem lane20 : tested 20 = true := by decide +kernel
private theorem lane21 : tested 21 = true := by decide +kernel
private theorem lane22 : tested 22 = true := by decide +kernel
private theorem lane23 : tested 23 = true := by decide +kernel
private theorem lane24 : tested 24 = true := by decide +kernel
private theorem lane25 : tested 25 = true := by decide +kernel
private theorem lane26 : tested 26 = true := by decide +kernel
private theorem lane27 : tested 27 = true := by decide +kernel
private theorem lane28 : tested 28 = true := by decide +kernel
private theorem lane29 : tested 29 = true := by decide +kernel
private theorem lane30 : tested 30 = true := by decide +kernel
private theorem lane31 : tested 31 = true := by decide +kernel
private theorem lane32 : tested 32 = true := by decide +kernel
private theorem lane33 : tested 33 = true := by decide +kernel
private theorem lane34 : tested 34 = true := by decide +kernel
private theorem lane35 : tested 35 = true := by decide +kernel
private theorem lane36 : tested 36 = true := by decide +kernel
private theorem lane37 : tested 37 = true := by decide +kernel
private theorem lane38 : tested 38 = true := by decide +kernel
private theorem lane39 : tested 39 = true := by decide +kernel
private theorem lane40 : tested 40 = true := by decide +kernel
private theorem lane41 : tested 41 = true := by decide +kernel
private theorem lane42 : tested 42 = true := by decide +kernel
private theorem lane43 : tested 43 = true := by decide +kernel
private theorem lane44 : tested 44 = true := by decide +kernel
private theorem lane45 : tested 45 = true := by decide +kernel
private theorem lane46 : tested 46 = true := by decide +kernel
private theorem lane47 : tested 47 = true := by decide +kernel
private theorem lane48 : tested 48 = true := by decide +kernel
private theorem lane49 : tested 49 = true := by decide +kernel
private theorem lane50 : tested 50 = true := by decide +kernel
private theorem lane51 : tested 51 = true := by decide +kernel
private theorem lane52 : tested 52 = true := by decide +kernel
private theorem lane53 : tested 53 = true := by decide +kernel
private theorem lane54 : tested 54 = true := by decide +kernel
private theorem lane55 : tested 55 = true := by decide +kernel
private theorem lane56 : tested 56 = true := by decide +kernel
private theorem lane57 : tested 57 = true := by decide +kernel
private theorem lane58 : tested 58 = true := by decide +kernel
private theorem lane59 : tested 59 = true := by decide +kernel
private theorem lane60 : tested 60 = true := by decide +kernel
private theorem lane61 : tested 61 = true := by decide +kernel
private theorem lane62 : tested 62 = true := by decide +kernel
private theorem lane63 : tested 63 = true := by decide +kernel

theorem listed (lane : Fin 64) : tested lane.val = true := by
  have bound := lane.isLt
  generalize lane.val = n at *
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

theorem group_word (lane : Fin 64) (j : Nat) (hj : j<width lane.val) :
    delivered lane.val j=(groupWords lane.val)[j]?.getD 0 := by
  have ok := listed lane
  simp only [tested,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  exact ok.2 j (List.mem_range.mpr hj)

end CommitGolfCandidate.W64.GroupCode
