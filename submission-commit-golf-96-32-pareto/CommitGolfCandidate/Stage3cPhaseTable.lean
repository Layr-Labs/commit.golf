import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6069, 6460, 6851, 7242, 7633, 8153, 8672, 9191, 9239, 9298, 9369, 9453, 9560, 9691, 9822, 9952, 10471, 10732, 10866, 10936, 10974, 10996, 11010] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6074, 6465, 6856, 7247, 7639, 8158, 8677, 9211, 9258, 9317, 9389, 9472, 9579, 9710, 9840, 9957, 10476, 10738, 10872, 10942, 10980, 11002, 11016] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6069, 6460, 6851, 7242, 7633, 8153, 8672, 9191, 9239, 9298, 9369, 9453, 9560, 9691, 9822, 9952, 10471, 10732, 10866, 10936, 10974, 10996, 11010, 11017] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([25296901, 12648453, 6324229, 3162117, 1581061, 1052678, 526341, 263173, 458772, 327699, 213011, 131092, 90131, 57363, 28691, 14354, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([84017157, 42008581, 21004293, 10502149, 5251077, 2887686, 1443845, 721925, 917524, 786451, 557075, 360468, 262163, 172051, 86035, 43026, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10476, 10738, 10872, 10942, 10980, 11002, 11016] : List Nat)[h.val]?.getD 0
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
theorem spend : ((List.finRange 24).map passSteps).sum =52177131 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =171024356 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
