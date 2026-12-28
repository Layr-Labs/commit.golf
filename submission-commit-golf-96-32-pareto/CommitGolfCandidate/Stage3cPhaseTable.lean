import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6069, 6460, 6851, 7370, 7889, 8409, 8928, 9447, 9495, 9554, 9625, 9709, 9816, 9947, 10078, 10208, 10727, 10988, 11122, 11192, 11230, 11252, 11266] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6074, 6465, 6856, 7375, 7895, 8414, 8933, 9467, 9514, 9573, 9645, 9728, 9835, 9966, 10096, 10213, 10732, 10994, 11128, 11198, 11236, 11258, 11272] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6069, 6460, 6851, 7370, 7889, 8409, 8928, 9447, 9495, 9554, 9625, 9709, 9816, 9947, 10078, 10208, 10727, 10988, 11122, 11192, 11230, 11252, 11266, 11273] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([25296901, 12648453, 6324229, 4210693, 2105349, 1052678, 526341, 263173, 458772, 327699, 213011, 131092, 90131, 57363, 28691, 14354, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([84017157, 42008581, 21004293, 11550725, 5775365, 2887686, 1443845, 721925, 917524, 786451, 557075, 360468, 262163, 172051, 86035, 43026, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10732, 10994, 11128, 11198, 11236, 11258, 11272] : List Nat)[h.val]?.getD 0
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
theorem spend : ((List.finRange 24).map passSteps).sum =53749995 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =172597220 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
