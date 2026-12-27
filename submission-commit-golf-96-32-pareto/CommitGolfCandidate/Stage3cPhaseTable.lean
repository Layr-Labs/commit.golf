import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6197, 6716, 7235, 8012, 8789, 9567, 10344, 11121, 11169, 11228, 11299, 11383, 11490, 11621, 11752, 11882, 12401, 12662, 12796, 12866, 12904, 12926, 12940] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6202, 6721, 7242, 8019, 8797, 9574, 10351, 11141, 11188, 11247, 11319, 11402, 11509, 11640, 11770, 11887, 12406, 12668, 12802, 12872, 12910, 12932, 12946] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6197, 6716, 7235, 8012, 8789, 9567, 10344, 11121, 11169, 11228, 11299, 11383, 11490, 11621, 11752, 11882, 12401, 12662, 12796, 12866, 12904, 12926, 12940, 12947] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([33685509, 16842757, 8421381, 6307847, 3153927, 1576968, 788487, 394247, 458772, 327699, 213011, 131092, 90131, 57363, 28691, 14354, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([92405765, 46202885, 23101445, 13647879, 6823943, 3411976, 1705991, 852999, 917524, 786451, 557075, 360468, 262163, 172051, 86035, 43026, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12406, 12668, 12802, 12872, 12910, 12932, 12946] : List Nat)[h.val]?.getD 0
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
theorem spend : ((List.finRange 24).map passSteps).sum =72493301 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =191340526 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
