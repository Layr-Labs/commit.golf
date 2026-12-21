import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6197, 6716, 7493, 8270, 8317, 8375, 8445, 8528, 8611, 8694, 8777, 8861, 8944, 9027, 9110, 9192, 9711, 9972, 10106, 10176, 10214, 10236, 10250] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6202, 6723, 7500, 8289, 8335, 8393, 8464, 8547, 8630, 8713, 8797, 8880, 8963, 9046, 9128, 9197, 9716, 9978, 10112, 10182, 10220, 10242, 10256] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6197, 6716, 7493, 8270, 8317, 8375, 8445, 8528, 8611, 8694, 8777, 8861, 8944, 9027, 9110, 9192, 9711, 9972, 10106, 10176, 10214, 10236, 10250, 10257] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([33685509, 16842757, 12615687, 6307847, 7340051, 5242898, 3407890, 2097171, 1048595, 524307, 262163, 131092, 65555, 32787, 16403, 8210, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([92405765, 46202885, 27295751, 13647879, 14680083, 12582930, 8912914, 5767187, 2883603, 1441811, 720915, 360468, 180243, 90131, 45075, 22546, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9716, 9978, 10112, 10182, 10220, 10242, 10256] : List Nat)[h.val]?.getD 0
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
theorem spend : ((List.finRange 24).map passSteps).sum =89629987 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =227243036 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
