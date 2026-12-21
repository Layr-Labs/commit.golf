import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6197, 6716, 7235, 8012, 8789, 8836, 8888, 8959, 9042, 9125, 9208, 9292, 9375, 9458, 9565, 9671, 10190, 10451, 10585, 10655, 10693, 10715, 10729] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5683, 6202, 6721, 7242, 8019, 8808, 8854, 8907, 8978, 9061, 9144, 9228, 9311, 9394, 9477, 9583, 9676, 10195, 10457, 10591, 10661, 10699, 10721, 10735] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6197, 6716, 7235, 8012, 8789, 8836, 8888, 8959, 9042, 9125, 9208, 9292, 9375, 9458, 9565, 9671, 10190, 10451, 10585, 10655, 10693, 10715, 10729, 10736] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([33685509, 16842757, 8421381, 6307847, 3153927, 3670035, 2228242, 1703955, 1048595, 524307, 262163, 131092, 65555, 32787, 22547, 11282, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([92405765, 46202885, 23101445, 13647879, 6823943, 7340051, 4980754, 4456467, 2883603, 1441811, 720915, 360468, 180243, 90131, 65555, 32786, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10195, 10457, 10591, 10661, 10699, 10721, 10735] : List Nat)[h.val]?.getD 0
def mainExit (h : Height) : Nat := passEnd h

def count (h : Height) :=levelCount (h.val+1)
def chained (h : Height) := 5≤h.val ∧ h.val<16
instance (h : Height) : Decidable (chained h) := inferInstanceAs (Decidable (5≤h.val ∧ h.val<16))
/-- Unchained parents run in groups of 128. The chain still runs in pairs. -/
def tileSize (h : Height) := if chained h then 2 else if 128≤count h then 128 else 0
def tiles (h : Height) :=count h/tileSize h
def remainder (h : Height) :=count h%tileSize h
def mask240 (h : Height) := decide (wireWidth h=240)
def laneWords (h : Height) := if wireWidth h=256 then 3 else if wireWidth h=240 then 4 else 6
def mainLane (h : Height) (j : Nat) := mainPC h+laneWords h*j
def tailWords (h : Height) := laneWords h

theorem phase_counts : ∀ h : Height,passCycles h=passSteps h+7*count h*calls h := by decide +kernel
theorem spend : ((List.finRange 24).map passSteps).sum =78113046 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =204737551 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
