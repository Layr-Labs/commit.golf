import CommitGolfCandidate.S5Code
import CommitGolfCandidate.S5Layout
import CommitGolfCandidate.Stage3cParent

set_option Elab.async false
namespace CommitGolfCandidate.S5Machine
open CommitGolfCandidate.Chained
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
def passHeader (h : Height) : Nat := ([7230, 8020, 9063, 10106, 11149, 12191, 13741, 15291, 100465, 100516, 100596, 100670, 100785, 100894, 101081, 101214, 261038, 261321, 261604, 261629, 261654, 261679, 261704, 261729] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([7238, 8028, 9071, 10114, 11156, 12200, 13750, 15300, 100488, 100538, 100618, 100691, 100806, 100915, 101102, 101234, 261047, 261330, 0, 0, 0, 0, 0, 0] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([8020, 9063, 10106, 11149, 12191, 13741, 15291, 16841, 100516, 100596, 100670, 100785, 100894, 101081, 101214, 261038, 261321, 261604, 261629, 261654, 261679, 261704, 261729, 261740] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([17043676, 11318046, 5659034, 2829522, 1414771, 1057731, 529691, 264851, 305867, 218480, 142034, 87411, 60125, 38267, 19173, 9594, 552, 282, 287, 149, 87, 49, 37, 11] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([56190518, 30891467, 15445748, 7722879, 3861453, 2281072, 1141365, 570688, 611711, 524324, 562608, 297698, 203555, 109982, 45507, 22761, 1154, 583, 441, 226, 129, 70, 51, 18] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([8010, 9052, 10095, 11138, 12180, 13728, 15278, 16828, 0, 0, 0, 0, 0, 0, 0, 0, 261308, 261591, 261616, 261641, 261666, 261691, 261716, 261737] : List Nat)[h.val]?.getD 0
def mainExit (h : Height) : Nat := ([8006, 9048, 10091, 11134, 12176, 13724, 15274, 16824, 100516, 100578, 100670, 100755, 100894, 101027, 101214, 101346, 261304, 261587, 261629, 261654, 261679, 261704, 261729, 261740] : List Nat)[h.val]?.getD 0

def count (h : Height) :=levelCount (h.val+1)
def chained (h : Height) := 8≤h.val ∧ h.val<16
instance (h : Height) : Decidable (chained h) := inferInstanceAs (Decidable (8≤h.val ∧ h.val<16))
def tileSize (h : Height) := if chained h then 2 else if 252≤count h then 252 else if 42≤count h then 42 else 0
def tiles (h : Height) :=count h/tileSize h
def remainder (h : Height) :=count h%tileSize h
def mask240 (h : Height) := decide (wireWidth h=240)
def laneWords (h : Height) := if mask240 h then 4 else if wireWidth h=238 then 6 else 3
def mainLane (h : Height) (j : Nat) := mainPC h+laneWords h*j+j/42+j/84
def tailWords (h : Height) := if h.val=23 then 3 else laneWords h+7

theorem phase_counts : ∀ h : Height,passCycles h=passSteps h+7*count h*calls h := by decide +kernel
theorem spend : ((List.finRange 24).map passSteps).sum =40999727 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =120486008 := by decide +kernel
end CommitGolfCandidate.S5Machine
