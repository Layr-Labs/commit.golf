import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6069, 6460, 6979, 7498, 8017, 8537, 9056, 9575, 9623, 9682, 9753, 9837, 9944, 10075, 10206, 10336, 10855, 11116, 11250, 11320, 11358, 11380, 11394] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6074, 6465, 6984, 7503, 8023, 8542, 9061, 9595, 9642, 9701, 9773, 9856, 9963, 10094, 10224, 10341, 10860, 11122, 11256, 11326, 11364, 11386, 11400] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6069, 6460, 6979, 7498, 8017, 8537, 9056, 9575, 9623, 9682, 9753, 9837, 9944, 10075, 10206, 10336, 10855, 11116, 11250, 11320, 11358, 11380, 11394, 11401] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([25296901, 12648453, 8421381, 4210693, 2105349, 1052678, 526341, 263173, 458772, 327699, 213011, 131092, 90131, 57363, 28691, 14354, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([84017157, 42008581, 23101445, 11550725, 5775365, 2887686, 1443845, 721925, 917524, 786451, 557075, 360468, 262163, 172051, 86035, 43026, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10860, 11122, 11256, 11326, 11364, 11386, 11400] : List Nat)[h.val]?.getD 0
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
theorem spend : ((List.finRange 24).map passSteps).sum =55847147 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =174694372 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
