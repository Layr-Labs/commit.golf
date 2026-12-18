import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6197, 6974, 7751, 8528, 9305, 10083, 10860, 11637, 11720, 11803, 11886, 11970, 12053, 12136, 12267, 12397, 12916, 13177, 13311, 13381, 13419, 13441, 13455] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6204, 6981, 7758, 8535, 9313, 10090, 10867, 11656, 11739, 11822, 11906, 11989, 12072, 12155, 12285, 12402, 12921, 13183, 13317, 13387, 13425, 13447, 13461] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6197, 6974, 7751, 8528, 9305, 10083, 10860, 11637, 11720, 11803, 11886, 11970, 12053, 12136, 12267, 12397, 12916, 13177, 13311, 13381, 13419, 13441, 13455, 13462] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([33685509, 25231367, 12615687, 6307847, 3153927, 1576968, 788487, 394247, 1048595, 524307, 262163, 131092, 65555, 32787, 28691, 14354, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([92405765, 54591495, 27295751, 13647879, 6823943, 3411976, 1705991, 852999, 2883603, 1441811, 720915, 360468, 180243, 90131, 86035, 43026, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12921, 13183, 13317, 13387, 13425, 13447, 13461] : List Nat)[h.val]?.getD 0
def mainExit (h : Height) : Nat := passEnd h

def count (h : Height) :=levelCount (h.val+1)
def chained (h : Height) := 8≤h.val ∧ h.val<16
instance (h : Height) : Decidable (chained h) := inferInstanceAs (Decidable (8≤h.val ∧ h.val<16))
/-- Unchained parents run in groups of 128. The chain still runs in pairs. -/
def tileSize (h : Height) := if chained h then 2 else if 128≤count h then 128 else 0
def tiles (h : Height) :=count h/tileSize h
def remainder (h : Height) :=count h%tileSize h
def mask240 (h : Height) := decide (wireWidth h=240)
def laneWords (h : Height) := if wireWidth h=256 then 3 else if wireWidth h=240 then 4 else 6
def mainLane (h : Height) (j : Nat) := mainPC h+laneWords h*j
def tailWords (h : Height) := laneWords h

theorem phase_counts : ∀ h : Height,passCycles h=passSteps h+7*count h*calls h := by decide +kernel
theorem spend : ((List.finRange 24).map passSteps).sum =85862648 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =206544881 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
