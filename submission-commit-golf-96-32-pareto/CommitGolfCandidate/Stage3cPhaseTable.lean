import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6197, 6716, 7493, 8270, 9047, 9099, 9181, 9264, 9347, 9430, 9513, 9597, 9680, 9763, 9846, 9928, 10447, 10708, 10842, 10912, 10950, 10972, 10986] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6202, 6723, 7500, 8277, 9065, 9117, 9200, 9283, 9366, 9449, 9533, 9616, 9699, 9782, 9864, 9933, 10452, 10714, 10848, 10918, 10956, 10978, 10992] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6197, 6716, 7493, 8270, 9047, 9099, 9181, 9264, 9347, 9430, 9513, 9597, 9680, 9763, 9846, 9928, 10447, 10708, 10842, 10912, 10950, 10972, 10986, 10993] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([33685509, 16842757, 12615687, 6307847, 3153927, 4456466, 4194322, 2097171, 1048595, 524307, 262163, 131092, 65555, 32787, 16403, 8210, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([92405765, 46202885, 27295751, 13647879, 6823943, 9961490, 11534354, 5767187, 2883603, 1441811, 720915, 360468, 180243, 90131, 45075, 22546, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10452, 10714, 10848, 10918, 10956, 10978, 10992] : List Nat)[h.val]?.getD 0
def mainExit (h : Height) : Nat := passEnd h

def count (h : Height) :=levelCount (h.val+1)
def chained (h : Height) := 5≤h.val ∧ h.val<16
instance (h : Height) : Decidable (chained h) := inferInstanceAs (Decidable (5≤h.val ∧ h.val<16))
/-- Unchained parents run in groups of 128. The chain still runs in pairs. -/
def tileSize (h : Height) := if chained h then 2 else if 128≤count h then 128 else 0
def tiles (h : Height) :=count h/tileSize h
def remainder (h : Height) :=count h%tileSize h
def mask240 (h : Height) := decide (wireWidth h=240)
def laneWords (h : Height) := if wireWidth h=256 then 3 else if wireWidth h=240 then 4 else 6
def mainLane (h : Height) (j : Nat) := mainPC h+laneWords h*j
def tailWords (h : Height) := laneWords h

theorem phase_counts : ∀ h : Height,passCycles h=passSteps h+7*count h*calls h := by decide +kernel
theorem spend : ((List.finRange 24).map passSteps).sum =85443863 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =219386896 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
