import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6197, 6974, 7751, 8528, 8575, 8633, 8691, 8762, 8845, 8928, 9011, 9095, 9178, 9285, 9368, 9450, 9969, 10230, 10364, 10434, 10472, 10494, 10508] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6204, 6981, 7758, 8547, 8593, 8651, 8710, 8781, 8864, 8947, 9031, 9114, 9197, 9304, 9386, 9455, 9974, 10236, 10370, 10440, 10478, 10500, 10514] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6197, 6974, 7751, 8528, 8575, 8633, 8691, 8762, 8845, 8928, 9011, 9095, 9178, 9285, 9368, 9450, 9969, 10230, 10364, 10434, 10472, 10494, 10508, 10515] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([33685509, 25231367, 12615687, 6307847, 7340051, 5242898, 2621458, 1703955, 1048595, 524307, 262163, 131092, 65555, 45075, 16403, 8210, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([92405765, 54591495, 27295751, 13647879, 14680083, 12582930, 6291474, 4456467, 2883603, 1441811, 720915, 360468, 180243, 131091, 45075, 22546, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9974, 10236, 10370, 10440, 10478, 10500, 10514] : List Nat)[h.val]?.getD 0
def mainExit (h : Height) : Nat := passEnd h

def count (h : Height) :=levelCount (h.val+1)
def chained (h : Height) := 4≤h.val ∧ h.val<16
instance (h : Height) : Decidable (chained h) := inferInstanceAs (Decidable (4≤h.val ∧ h.val<16))
/-- Unchained parents run in groups of 128. The chain still runs in pairs. -/
def tileSize (h : Height) := if chained h then 2 else if 128≤count h then 128 else 0
def tiles (h : Height) :=count h/tileSize h
def remainder (h : Height) :=count h%tileSize h
def mask240 (h : Height) := decide (wireWidth h=240)
def laneWords (h : Height) := if wireWidth h=256 then 3 else if wireWidth h=240 then 4 else 6
def mainLane (h : Height) (j : Nat) := mainPC h+laneWords h*j
def tailWords (h : Height) := laneWords h

theorem phase_counts : ∀ h : Height,passCycles h=passSteps h+7*count h*calls h := by decide +kernel
theorem spend : ((List.finRange 24).map passSteps).sum =96851237 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =231740446 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
