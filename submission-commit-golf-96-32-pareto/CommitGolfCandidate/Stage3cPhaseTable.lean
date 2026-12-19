import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6455, 7232, 8009, 8786, 9563, 10341, 11118, 11895, 11978, 12061, 12144, 12228, 12311, 12394, 12525, 12655, 13174, 13435, 13569, 13639, 13677, 13699, 13713] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5685, 6462, 7239, 8016, 8793, 9571, 10348, 11125, 11914, 11997, 12080, 12164, 12247, 12330, 12413, 12543, 12660, 13179, 13441, 13575, 13645, 13683, 13705, 13719] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6455, 7232, 8009, 8786, 9563, 10341, 11118, 11895, 11978, 12061, 12144, 12228, 12311, 12394, 12525, 12655, 13174, 13435, 13569, 13639, 13677, 13699, 13713, 13720] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([50462727, 25231367, 12615687, 6307847, 3153927, 1576968, 788487, 394247, 1048595, 524307, 262163, 131092, 65555, 32787, 28691, 14354, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([109182983, 54591495, 27295751, 13647879, 6823943, 3411976, 1705991, 852999, 2883603, 1441811, 720915, 360468, 180243, 90131, 86035, 43026, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13179, 13441, 13575, 13645, 13683, 13705, 13719] : List Nat)[h.val]?.getD 0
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
theorem spend : ((List.finRange 24).map passSteps).sum =102639866 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =223322099 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
