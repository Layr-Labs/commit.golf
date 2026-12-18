import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6069, 6460, 6851, 7242, 7633, 8025, 8544, 9063, 9111, 9170, 9241, 9325, 9432, 9563, 9694, 9824, 10343, 10604, 10738, 10808, 10846, 10868, 10882] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6074, 6465, 6856, 7247, 7639, 8030, 8549, 9083, 9130, 9189, 9261, 9344, 9451, 9582, 9712, 9829, 10348, 10610, 10744, 10814, 10852, 10874, 10888] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6069, 6460, 6851, 7242, 7633, 8025, 8544, 9063, 9111, 9170, 9241, 9325, 9432, 9563, 9694, 9824, 10343, 10604, 10738, 10808, 10846, 10868, 10882, 10889] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([25296901, 12648453, 6324229, 3162117, 1581061, 790534, 526341, 263173, 458772, 327699, 213011, 131092, 90131, 57363, 28691, 14354, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([84017157, 42008581, 21004293, 10502149, 5251077, 2625542, 1443845, 721925, 917524, 786451, 557075, 360468, 262163, 172051, 86035, 43026, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10348, 10610, 10744, 10814, 10852, 10874, 10888] : List Nat)[h.val]?.getD 0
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
theorem spend : ((List.finRange 24).map passSteps).sum =51914987 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =170762212 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
