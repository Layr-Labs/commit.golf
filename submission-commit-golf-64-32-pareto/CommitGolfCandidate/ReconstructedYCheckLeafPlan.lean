import CommitGolfCandidate.ReconstructedYCheckLeafImage
import CommitGolfCandidate.ReconstructedCheckParentRun
import CommitGolfCandidate.ReconstructedCheckOracleMemory

/-! Lane Y: symbolic plan of the checker's leaf block (check words 197..237).

Frame region 1 (`x8 = frame+2400`, `x6 = frame+72`), value region 2. The value is copied to frame
offsets 72..328; `q = C(E[0:64))` lands at 56..88 (call 0), `r = C(E[192:256))` at 88..120 (call 1), the salt
words at 120..136, the three tag bytes at 87, 119 and 135, and the permutation of the 200-byte window at
64..264 writes 2088..2288 (call 2). -/

namespace CommitGolfCandidate.Reconstruction.YCheckLeafPlan
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Binding Binding.Machine CheckValues CheckParentRun CheckOracleMemory
open YCheckLeafImage
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000

def table : Tables where
  allowed := fun a=>decide (a.offset.toNat%8=0) && match a.region with
    | 1=>decide (a.offset.toNat<2400)
    | 2=>decide (a.offset.toNat<256)
    | _=>false
  initial := fun a=> if a=loc 1 16 then some 3633 else none

def start : State where
  pc:=CommitBlocks.addr 197
  regs:=fun r=>match r with
    | .x8=>ptr 1 2400
    | .x6 | .x17=>ptr 1 72
    | .x7=>ptr 1 328
    | .x13=>ptr 2 0
    | _=>.reg r
  writes:=[]

/-- Compression call `q` (0: `E[0:64)`, 1: `E[192:256)`): input and output frame slots. -/
def carg (q : Nat) := loc 1 (if q=0 then 72 else 264)
def cdst (q : Nat) := loc 1 (if q=0 then 56 else 88)
def coperand (q i : Nat) : Term := .old (loc 2 (8*(i+24*q)))

def callTestC (q : Nat) (m : State) : Prop :=
  m.get .x5=.lit 0 ∧ m.get .x10=.ptr (carg q) ∧ m.get .x11=.lit 64 ∧ m.get .x12=.ptr (cdst q) ∧
    m.get .x13=.lit 0 ∧ ∀ i : Fin 8, look table (atIndex (carg q) i) m.writes=coperand q i
deriving instance Decidable for callTestC

def modelCallC (q : Nat) (m : State) : State :=
  {m with pc:=m.pc+4,writes:=install (cdst q) q m.writes 4}

def parg := loc 1 64
def pdst := loc 1 2088

/-- The window words: `q[8:32)` with tag A, `r` with tag B, the salt words with tag C, and value words 8..23. -/
def poperand (i : Nat) : Term :=
  if i<2 then .answer 0 (i+1)
  else if i=2 then sbWord (.answer 0 3) (.reg .x16) 7
  else if i<6 then .answer 1 (i-3)
  else if i=6 then sbWord (.answer 1 3) (.bin .shr (.reg .x16) (.lit 8)) 7
  else if i=7 then .reg .x14
  else if i=8 then sbWord (.reg .x15) (.bin .shr (.reg .x16) (.lit 16)) 7
  else .old (loc 2 (8*(i-1)))

def permTest (m : State) : Prop :=
  m.get .x5=.lit 0 ∧ m.get .x10=.ptr parg ∧ m.get .x11=.lit 200 ∧ m.get .x12=.ptr pdst ∧
    m.get .x13=.lit 1 ∧ ∀ i : Fin 25, look table (atIndex parg i) m.writes=poperand i
deriving instance Decidable for permTest

def modelCallP (m : State) : State :=
  {m with pc:=m.pc+4,writes:=install pdst 2 m.writes 25}

def digestWord (i : Nat) : Term :=
  if i=0 then .bin .bitXor (.answer 2 0) (.answer 0 0)
  else if i=3 then .bin .shr (.bin .shl (.answer 2 3) (.lit 16)) (.lit 16) else .answer 2 i

def callerSaved : List Reg := [.x1,.x2,.x3,.x4,.x9,.x19,.x20,.x21,.x22,.x23,.x24,.x26,.x28,.x29,.x30,.x31]
def savedUpper := Term.bin .bitAnd (.reg .x10) (.lit 63)
def lowHalf (r : Reg) := Term.bin .shr (.bin .shl (.reg r) (.lit 32)) (.lit 32)

def finalTest (m : State) : Prop :=
  m.get .x12=digestWord 0 ∧ m.get .x13=digestWord 1 ∧ m.get .x14=digestWord 2 ∧ m.get .x11=digestWord 3 ∧
    (∀ a∈m.writes,a.1.region=1) ∧ (∀ a∈m.writes,40≤a.1.offset.toNat ∧ a.1.offset.toNat<2288) ∧
    m.get .x8=ptr 1 2400 ∧ m.get .x25=lowHalf .x11 ∧ m.get .x18=lowHalf .x12 ∧ m.get .x27=savedUpper ∧
    ∀ r∈callerSaved, m.get r=.reg r
deriving instance Decidable for finalTest

def firstRun := run table lookup (CommitBlocks.addr 212) 185 start
def first := firstRun.getD ⟨0,start⟩
def secondRun := run table lookup (CommitBlocks.addr 215) 5 (modelCallC 0 first.state)
def second := secondRun.getD ⟨0,start⟩
def thirdRun := run table lookup (CommitBlocks.addr 227) 15 (modelCallC 1 second.state)
def third := thirdRun.getD ⟨0,start⟩
def fourthRun := run table lookup (CommitBlocks.addr 238) 12 (modelCallP third.state)
def fourth := fourthRun.getD ⟨0,start⟩

theorem firstReceipt : firstRun.isSome=true ∧ first.ticks=170 ∧ callTestC 0 first.state := by decide +kernel
theorem secondReceipt : secondRun.isSome=true ∧ second.ticks=2 ∧ callTestC 1 second.state := by decide +kernel
theorem thirdReceipt : thirdRun.isSome=true ∧ third.ticks=11 ∧ permTest third.state := by decide +kernel
theorem fourthReceipt : fourthRun.isSome=true ∧ fourth.ticks=10 ∧ finalTest fourth.state := by decide +kernel

end CommitGolfCandidate.Reconstruction.YCheckLeafPlan
