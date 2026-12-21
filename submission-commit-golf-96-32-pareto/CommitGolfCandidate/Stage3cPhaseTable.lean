import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6197, 6716, 7493, 8270, 9047, 9094, 9146, 9205, 9264, 9335, 9418, 9502, 9585, 9668, 9799, 9929, 10448, 10709, 10843, 10913, 10951, 10973, 10987] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6202, 6723, 7500, 8277, 9066, 9112, 9165, 9224, 9283, 9354, 9438, 9521, 9604, 9687, 9817, 9934, 10453, 10715, 10849, 10919, 10957, 10979, 10993] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6197, 6716, 7493, 8270, 9047, 9094, 9146, 9205, 9264, 9335, 9418, 9502, 9585, 9668, 9799, 9929, 10448, 10709, 10843, 10913, 10951, 10973, 10987, 10994] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([33685509, 16842757, 12615687, 6307847, 3153927, 3670035, 2228242, 1310739, 655379, 426003, 262163, 131092, 65555, 32787, 28691, 14354, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([92405765, 46202885, 27295751, 13647879, 6823943, 7340051, 4980754, 3145747, 1572883, 1114131, 720915, 360468, 180243, 90131, 86035, 43026, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10453, 10715, 10849, 10919, 10957, 10979, 10993] : List Nat)[h.val]?.getD 0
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
theorem spend : ((List.finRange 24).map passSteps).sum =81431832 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =206013457 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
