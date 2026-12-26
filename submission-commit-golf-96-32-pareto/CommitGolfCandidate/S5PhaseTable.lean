import CommitGolfCandidate.S5Code
import CommitGolfCandidate.S5Layout
import CommitGolfCandidate.Stage3cParent

set_option Elab.async false
namespace CommitGolfCandidate.S5Machine
open CommitGolfCandidate.Chained
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
def passHeader (h : Height) : Nat := ([7230, 8020, 9063, 10106, 11149, 12191, 13741, 15291, 100465, 100516, 100596, 100670, 100785, 100894, 101081, 101214, 222543, 222826, 223109, 223134, 223159, 223184, 223209, 223234] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([7238, 8028, 9071, 10114, 11156, 12200, 13763, 15313, 100488, 100538, 100618, 100691, 100806, 100915, 101102, 101234, 222552, 222835, 0, 0, 0, 0, 0, 0] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([8020, 9063, 10106, 11149, 12191, 13741, 15291, 16841, 100516, 100596, 100670, 100785, 100894, 101081, 101214, 222543, 222826, 223109, 223134, 223159, 223184, 223209, 223234, 223245] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([17043676, 11318046, 5659034, 2829522, 1414771, 1057731, 1273301, 986194, 493122, 246574, 123312, 61669, 30858, 15442, 9808, 4917, 552, 282, 287, 149, 87, 49, 37, 11] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([56190518, 30891467, 15445748, 7722879, 3861453, 2281072, 3719997, 3432890, 1716498, 858262, 429184, 214605, 107354, 53690, 36142, 18084, 1154, 583, 441, 226, 129, 70, 51, 18] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([8010, 9052, 10095, 11138, 12180, 13728, 15278, 16828, 0, 0, 0, 0, 0, 0, 0, 0, 222813, 223096, 223121, 223146, 223171, 223196, 223221, 223242] : List Nat)[h.val]?.getD 0
def mainExit (h : Height) : Nat := ([8006, 9048, 10091, 11134, 12176, 13724, 15274, 16824, 100516, 100578, 100670, 100755, 100894, 101027, 101214, 101346, 222809, 223092, 223134, 223159, 223184, 223209, 223234, 223245] : List Nat)[h.val]?.getD 0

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
theorem spend : ((List.finRange 24).map passSteps).sum =42569431 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =126982515 := by decide +kernel
end CommitGolfCandidate.S5Machine
