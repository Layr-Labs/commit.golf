import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6069, 6588, 7107, 7626, 8145, 8665, 9184, 9232, 9285, 9344, 9403, 9487, 9594, 9725, 9856, 9986, 10505, 10766, 10900, 10970, 11008, 11030, 11044] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6074, 6593, 7112, 7631, 8151, 8670, 9204, 9251, 9304, 9363, 9423, 9506, 9613, 9744, 9874, 9991, 10510, 10772, 10906, 10976, 11014, 11036, 11050] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6069, 6588, 7107, 7626, 8145, 8665, 9184, 9232, 9285, 9344, 9403, 9487, 9594, 9725, 9856, 9986, 10505, 10766, 10900, 10970, 11008, 11030, 11044, 11051] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([25296901, 16842757, 8421381, 4210693, 2105349, 1052678, 526341, 917524, 557075, 327699, 163859, 131092, 90131, 57363, 28691, 14354, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([84017157, 46202885, 23101445, 11550725, 5775365, 2887686, 1443845, 1835028, 1245203, 786451, 393235, 360468, 262163, 172051, 86035, 43026, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10510, 10772, 10906, 10976, 11014, 11036, 11050] : List Nat)[h.val]?.getD 0
def mainExit (h : Height) : Nat := passEnd h

def count (h : Height) :=levelCount (h.val+1)
def chained (h : Height) := 7≤h.val ∧ h.val<16
instance (h : Height) : Decidable (chained h) := inferInstanceAs (Decidable (7≤h.val ∧ h.val<16))
/-- Unchained parents run in groups of 128. The chain still runs in pairs. -/
def tileSize (h : Height) := if chained h then 2 else if 128≤count h then 128 else 0
def tiles (h : Height) :=count h/tileSize h
def remainder (h : Height) :=count h%tileSize h
def mask240 (h : Height) := decide (wireWidth h=240)
def laneWords (h : Height) := if wireWidth h=256 then 3 else if wireWidth h=240 then 4 else 6
def mainLane (h : Height) (j : Nat) := mainPC h+laneWords h*j
def tailWords (h : Height) := laneWords h

theorem phase_counts : ∀ h : Height,passCycles h=passSteps h+7*count h*calls h := by decide +kernel
theorem spend : ((List.finRange 24).map passSteps).sum =60744953 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =180165618 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
