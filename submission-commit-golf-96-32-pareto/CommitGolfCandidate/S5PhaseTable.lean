import CommitGolfCandidate.S5Code
import CommitGolfCandidate.S5Layout
import CommitGolfCandidate.Stage3cParent

set_option Elab.async false
namespace CommitGolfCandidate.S5Machine
open CommitGolfCandidate.Chained
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
def passHeader (h : Height) : Nat := ([7230, 8020, 9063, 10106, 11149, 12191, 13741, 15291, 100465, 100516, 100596, 100670, 100785, 100894, 101081, 101214, 241957, 242240, 242523, 242548, 242573, 242598, 242623, 242648] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([7238, 8030, 9073, 10116, 11158, 12200, 13763, 15313, 100488, 100538, 100618, 100691, 100806, 100915, 101102, 101234, 241966, 242249, 0, 0, 0, 0, 0, 0] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([8020, 9571, 10614, 11657, 12699, 13741, 15291, 16841, 100516, 100596, 100670, 100785, 100894, 101081, 101214, 241957, 242240, 242523, 242548, 242573, 242598, 242623, 242648, 242659] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([17043676, 16910454, 8455240, 4227626, 2113825, 1057731, 1273301, 986194, 493122, 246574, 123312, 61669, 30858, 15442, 9808, 4917, 552, 282, 287, 149, 87, 49, 37, 11] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([56190518, 36483875, 18241954, 9120983, 4560507, 2281072, 3719997, 3432890, 1716498, 858262, 429184, 214605, 107354, 53690, 36142, 18084, 1154, 583, 441, 226, 129, 70, 51, 18] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([8010, 9558, 10601, 11644, 12686, 13728, 15278, 16828, 0, 0, 0, 0, 0, 0, 0, 0, 242227, 242510, 242535, 242560, 242585, 242610, 242635, 242656] : List Nat)[h.val]?.getD 0
def mainExit (h : Height) : Nat := ([8006, 9554, 10597, 11640, 12682, 13724, 15274, 16824, 100516, 100578, 100670, 100755, 100894, 101027, 101214, 101346, 242223, 242506, 242548, 242573, 242598, 242623, 242648, 242659] : List Nat)[h.val]?.getD 0

def count (h : Height) :=levelCount (h.val+1)
def chained (h : Height) := 6≤h.val ∧ h.val<16
instance (h : Height) : Decidable (chained h) := inferInstanceAs (Decidable (6≤h.val ∧ h.val<16))
def tileSize (h : Height) := if chained h then 2 else if 252≤count h then 252 else if 42≤count h then 42 else 0
def tiles (h : Height) :=count h/tileSize h
def remainder (h : Height) :=count h%tileSize h
def mask240 (h : Height) := decide (wireWidth h=240)
def laneWords (h : Height) := if mask240 h then 4 else if wireWidth h=238 then 6 else 3
def mainLane (h : Height) (j : Nat) := mainPC h+laneWords h*j+j/42+j/84
def tailWords (h : Height) := if h.val=23 then 3 else laneWords h+7

theorem phase_counts : ∀ h : Height,passCycles h=passSteps h+7*count h*calls h := by decide +kernel
theorem spend : ((List.finRange 24).map passSteps).sum =53055203 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =137468287 := by decide +kernel
end CommitGolfCandidate.S5Machine
