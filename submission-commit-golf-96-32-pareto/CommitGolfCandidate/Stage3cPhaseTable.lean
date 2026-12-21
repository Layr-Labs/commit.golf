import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6197, 6716, 7235, 8012, 8789, 9567, 9625, 9684, 9755, 9838, 9921, 10005, 10088, 10195, 10302, 10408, 10927, 11188, 11322, 11392, 11430, 11452, 11466] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6202, 6721, 7242, 8019, 8797, 9585, 9644, 9703, 9774, 9857, 9941, 10024, 10107, 10214, 10320, 10413, 10932, 11194, 11328, 11398, 11436, 11458, 11472] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6197, 6716, 7235, 8012, 8789, 9567, 9625, 9684, 9755, 9838, 9921, 10005, 10088, 10195, 10302, 10408, 10927, 11188, 11322, 11392, 11430, 11452, 11466, 11473] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([33685509, 16842757, 8421381, 6307847, 3153927, 1576968, 2621458, 1310739, 851987, 524307, 262163, 131092, 65555, 45075, 22547, 11282, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([92405765, 46202885, 23101445, 13647879, 6823943, 3411976, 6291474, 3145747, 2228243, 1441811, 720915, 360468, 180243, 131091, 65555, 32786, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10932, 11194, 11328, 11398, 11436, 11458, 11472] : List Nat)[h.val]?.getD 0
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
theorem spend : ((List.finRange 24).map passSteps).sum =75835659 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =200195076 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
