import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6197, 6716, 7493, 8270, 9047, 9825, 9883, 9954, 10037, 10120, 10203, 10287, 10370, 10453, 10560, 10666, 11185, 11446, 11580, 11650, 11688, 11710, 11724] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6202, 6723, 7500, 8277, 9055, 9843, 9902, 9973, 10056, 10139, 10223, 10306, 10389, 10472, 10578, 10671, 11190, 11452, 11586, 11656, 11694, 11716, 11730] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6197, 6716, 7493, 8270, 9047, 9825, 9883, 9954, 10037, 10120, 10203, 10287, 10370, 10453, 10560, 10666, 11185, 11446, 11580, 11650, 11688, 11710, 11724, 11731] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([33685509, 16842757, 12615687, 6307847, 3153927, 1576968, 2621458, 1703955, 1048595, 524307, 262163, 131092, 65555, 32787, 22547, 11282, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([92405765, 46202885, 27295751, 13647879, 6823943, 3411976, 6291474, 4456467, 2883603, 1441811, 720915, 360468, 180243, 90131, 65555, 32786, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11190, 11452, 11586, 11656, 11694, 11716, 11730] : List Nat)[h.val]?.getD 0
def mainExit (h : Height) : Nat := passEnd h

def count (h : Height) :=levelCount (h.val+1)
def chained (h : Height) := 6≤h.val ∧ h.val<16
instance (h : Height) : Decidable (chained h) := inferInstanceAs (Decidable (6≤h.val ∧ h.val<16))
/-- Unchained parents run in groups of 128. The chain still runs in pairs. -/
def tileSize (h : Height) := if chained h then 2 else if 128≤count h then 128 else 0
def tiles (h : Height) :=count h/tileSize h
def remainder (h : Height) :=count h%tileSize h
def mask240 (h : Height) := decide (wireWidth h=240)
def laneWords (h : Height) := if wireWidth h=256 then 3 else if wireWidth h=240 then 4 else 6
def mainLane (h : Height) (j : Nat) := mainPC h+laneWords h*j
def tailWords (h : Height) := laneWords h

theorem phase_counts : ∀ h : Height,passCycles h=passSteps h+7*count h*calls h := by decide +kernel
theorem spend : ((List.finRange 24).map passSteps).sum =80607501 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =206314502 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
