import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6197, 6974, 7751, 8528, 9305, 9357, 9415, 9498, 9581, 9664, 9747, 9831, 9914, 10021, 10104, 10186, 10705, 10966, 11100, 11170, 11208, 11230, 11244] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6204, 6981, 7758, 8535, 9323, 9375, 9434, 9517, 9600, 9683, 9767, 9850, 9933, 10040, 10122, 10191, 10710, 10972, 11106, 11176, 11214, 11236, 11250] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6197, 6974, 7751, 8528, 9305, 9357, 9415, 9498, 9581, 9664, 9747, 9831, 9914, 10021, 10104, 10186, 10705, 10966, 11100, 11170, 11208, 11230, 11244, 11251] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([33685509, 25231367, 12615687, 6307847, 3153927, 4456466, 2621458, 2097171, 1048595, 524307, 262163, 131092, 65555, 45075, 16403, 8210, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([92405765, 54591495, 27295751, 13647879, 6823943, 9961490, 6291474, 5767187, 2883603, 1441811, 720915, 360468, 180243, 131091, 45075, 22546, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10710, 10972, 11106, 11176, 11214, 11236, 11250] : List Nat)[h.val]?.getD 0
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
theorem spend : ((List.finRange 24).map passSteps).sum =92271897 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =222573586 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
