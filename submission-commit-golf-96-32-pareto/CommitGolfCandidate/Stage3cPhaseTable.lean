import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6197, 6716, 7235, 8012, 8789, 9567, 10344, 11121, 11204, 11287, 11370, 11454, 11537, 11620, 11751, 11881, 12400, 12661, 12795, 12865, 12903, 12925, 12939] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6202, 6721, 7242, 8019, 8797, 9574, 10351, 11140, 11223, 11306, 11390, 11473, 11556, 11639, 11769, 11886, 12405, 12667, 12801, 12871, 12909, 12931, 12945] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6197, 6716, 7235, 8012, 8789, 9567, 10344, 11121, 11204, 11287, 11370, 11454, 11537, 11620, 11751, 11881, 12400, 12661, 12795, 12865, 12903, 12925, 12939, 12946] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([33685509, 16842757, 8421381, 6307847, 3153927, 1576968, 788487, 394247, 1048595, 524307, 262163, 131092, 65555, 32787, 28691, 14354, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([92405765, 46202885, 23101445, 13647879, 6823943, 3411976, 1705991, 852999, 2883603, 1441811, 720915, 360468, 180243, 90131, 86035, 43026, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12405, 12667, 12801, 12871, 12909, 12931, 12945] : List Nat)[h.val]?.getD 0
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
theorem spend : ((List.finRange 24).map passSteps).sum =73279732 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =193961965 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
