import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6069, 6460, 6851, 7242, 7761, 8281, 8800, 9319, 9367, 9426, 9497, 9581, 9688, 9819, 9950, 10080, 10599, 10860, 10994, 11064, 11102, 11124, 11138] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6074, 6465, 6856, 7247, 7767, 8286, 8805, 9339, 9386, 9445, 9517, 9600, 9707, 9838, 9968, 10085, 10604, 10866, 11000, 11070, 11108, 11130, 11144] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6069, 6460, 6851, 7242, 7761, 8281, 8800, 9319, 9367, 9426, 9497, 9581, 9688, 9819, 9950, 10080, 10599, 10860, 10994, 11064, 11102, 11124, 11138, 11145] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([25296901, 12648453, 6324229, 3162117, 2105349, 1052678, 526341, 263173, 458772, 327699, 213011, 131092, 90131, 57363, 28691, 14354, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([84017157, 42008581, 21004293, 10502149, 5775365, 2887686, 1443845, 721925, 917524, 786451, 557075, 360468, 262163, 172051, 86035, 43026, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10604, 10866, 11000, 11070, 11108, 11130, 11144] : List Nat)[h.val]?.getD 0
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
theorem spend : ((List.finRange 24).map passSteps).sum =52701419 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =171548644 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
