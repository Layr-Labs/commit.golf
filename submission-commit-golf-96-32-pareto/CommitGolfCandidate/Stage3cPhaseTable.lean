import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6197, 6716, 7235, 7754, 8273, 8793, 9312, 9831, 9914, 9997, 10080, 10164, 10247, 10330, 10461, 10591, 11110, 11371, 11505, 11575, 11613, 11635, 11649] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6202, 6721, 7240, 7759, 8279, 8798, 9317, 9850, 9933, 10016, 10100, 10183, 10266, 10349, 10479, 10596, 11115, 11377, 11511, 11581, 11619, 11641, 11655] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6197, 6716, 7235, 7754, 8273, 8793, 9312, 9831, 9914, 9997, 10080, 10164, 10247, 10330, 10461, 10591, 11110, 11371, 11505, 11575, 11613, 11635, 11649, 11656] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([33685509, 16842757, 8421381, 4210693, 2105349, 1052678, 526341, 263173, 1048595, 524307, 262163, 131092, 65555, 32787, 28691, 14354, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([92405765, 46202885, 23101445, 11550725, 5775365, 2887686, 1443845, 721925, 2883603, 1441811, 720915, 360468, 180243, 90131, 86035, 43026, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11115, 11377, 11511, 11581, 11619, 11641, 11655] : List Nat)[h.val]?.getD 0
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
theorem spend : ((List.finRange 24).map passSteps).sum =69216490 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =189898723 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
