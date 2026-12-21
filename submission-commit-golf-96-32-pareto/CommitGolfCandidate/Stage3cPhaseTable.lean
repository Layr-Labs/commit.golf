import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6197, 6974, 7751, 8528, 8575, 8622, 8680, 8739, 8798, 8857, 8940, 9024, 9107, 9190, 9321, 9451, 9970, 10231, 10365, 10435, 10473, 10495, 10509] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6204, 6981, 7758, 8547, 8594, 8640, 8699, 8758, 8817, 8876, 8960, 9043, 9126, 9209, 9339, 9456, 9975, 10237, 10371, 10441, 10479, 10501, 10515] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6197, 6974, 7751, 8528, 8575, 8622, 8680, 8739, 8798, 8857, 8940, 9024, 9107, 9190, 9321, 9451, 9970, 10231, 10365, 10435, 10473, 10495, 10509, 10516] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([33685509, 25231367, 12615687, 6307847, 7340051, 3670035, 2621458, 1310739, 655379, 327699, 262163, 131092, 65555, 32787, 28691, 14354, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([92405765, 54591495, 27295751, 13647879, 14680083, 7340051, 6291474, 3145747, 1572883, 786451, 720915, 360468, 180243, 90131, 86035, 43026, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9975, 10237, 10371, 10441, 10479, 10501, 10515] : List Nat)[h.val]?.getD 0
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
theorem spend : ((List.finRange 24).map passSteps).sum =94301478 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =223241247 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
