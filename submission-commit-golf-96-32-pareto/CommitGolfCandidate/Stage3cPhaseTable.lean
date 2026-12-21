import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6455, 7232, 8009, 8786, 8844, 8902, 8960, 9043, 9126, 9209, 9292, 9376, 9459, 9542, 9625, 9707, 10226, 10487, 10621, 10691, 10729, 10751, 10765] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5685, 6462, 7239, 8016, 8804, 8862, 8920, 8979, 9062, 9145, 9228, 9312, 9395, 9478, 9561, 9643, 9712, 10231, 10493, 10627, 10697, 10735, 10757, 10771] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6455, 7232, 8009, 8786, 8844, 8902, 8960, 9043, 9126, 9209, 9292, 9376, 9459, 9542, 9625, 9707, 10226, 10487, 10621, 10691, 10729, 10751, 10765, 10772] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([50462727, 25231367, 12615687, 6307847, 10485778, 5242898, 2621458, 2097171, 1048595, 524307, 262163, 131092, 65555, 32787, 16403, 8210, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([109182983, 54591495, 27295751, 13647879, 25165842, 12582930, 6291474, 5767187, 2883603, 1441811, 720915, 360468, 180243, 90131, 45075, 22546, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10231, 10493, 10627, 10697, 10735, 10757, 10771] : List Nat)[h.val]?.getD 0
def mainExit (h : Height) : Nat := passEnd h

def count (h : Height) :=levelCount (h.val+1)
def chained (h : Height) := 4≤h.val ∧ h.val<16
instance (h : Height) : Decidable (chained h) := inferInstanceAs (Decidable (4≤h.val ∧ h.val<16))
/-- Unchained parents run in groups of 128. The chain still runs in pairs. -/
def tileSize (h : Height) := if chained h then 2 else if 128≤count h then 128 else 0
def tiles (h : Height) :=count h/tileSize h
def remainder (h : Height) :=count h%tileSize h
def mask240 (h : Height) := decide (wireWidth h=240)
def laneWords (h : Height) := if wireWidth h=256 then 3 else if wireWidth h=240 then 4 else 6
def mainLane (h : Height) (j : Nat) := mainPC h+laneWords h*j
def tailWords (h : Height) := laneWords h

theorem phase_counts : ∀ h : Height,passCycles h=passSteps h+7*count h*calls h := by decide +kernel
theorem spend : ((List.finRange 24).map passSteps).sum =117155110 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =260273183 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
