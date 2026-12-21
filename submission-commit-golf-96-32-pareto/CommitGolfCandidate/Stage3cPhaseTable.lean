import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Stage3cCachedTree
namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
def passHeader (h : Height) : Nat := ([5678, 6455, 7232, 8009, 8061, 8119, 8177, 8235, 8294, 8353, 8412, 8471, 8543, 8626, 8709, 8840, 8970, 9489, 9750, 9884, 9954, 9992, 10014, 10028] : List Nat)[h.val]?.getD 0
def mainPC (h : Height) : Nat := ([5685, 6462, 7239, 8027, 8079, 8137, 8195, 8254, 8313, 8372, 8431, 8491, 8562, 8645, 8728, 8858, 8975, 9494, 9756, 9890, 9960, 9998, 10020, 10034] : List Nat)[h.val]?.getD 0
def passEnd (h : Height) : Nat := ([6455, 7232, 8009, 8061, 8119, 8177, 8235, 8294, 8353, 8412, 8471, 8543, 8626, 8709, 8840, 8970, 9489, 9750, 9884, 9954, 9992, 10014, 10028, 10035] : List Nat)[h.val]?.getD 0
def passSteps (h : Height) : Nat := ([50462727, 25231367, 12615687, 17825810, 10485778, 5242898, 2621458, 1310739, 655379, 327699, 163859, 106516, 65555, 32787, 28691, 14354, 519, 261, 134, 70, 38, 22, 14, 7] : List Nat)[h.val]?.getD 0
def passCycles (h : Height) : Nat := ([109182983, 54591495, 27295751, 39845906, 25165842, 12582930, 6291474, 3145747, 1572883, 786451, 393235, 278548, 180243, 90131, 86035, 43026, 1415, 709, 358, 182, 94, 50, 28, 14] : List Nat)[h.val]?.getD 0
def tailPC (h : Height) : Nat := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9494, 9756, 9890, 9960, 9998, 10020, 10034] : List Nat)[h.val]?.getD 0
def mainExit (h : Height) : Nat := passEnd h

def count (h : Height) :=levelCount (h.val+1)
def chained (h : Height) := 3≤h.val ∧ h.val<16
instance (h : Height) : Decidable (chained h) := inferInstanceAs (Decidable (3≤h.val ∧ h.val<16))
/-- Unchained parents run in groups of 128. The chain still runs in pairs. -/
def tileSize (h : Height) := if chained h then 2 else if 128≤count h then 128 else 0
def tiles (h : Height) :=count h/tileSize h
def remainder (h : Height) :=count h%tileSize h
def mask240 (h : Height) := decide (wireWidth h=240)
def laneWords (h : Height) := if wireWidth h=256 then 3 else if wireWidth h=240 then 4 else 6
def mainLane (h : Height) (j : Nat) := mainPC h+laneWords h*j
def tailWords (h : Height) := laneWords h

theorem phase_counts : ∀ h : Height,passCycles h=passSteps h+7*count h*calls h := by decide +kernel
theorem spend : ((List.finRange 24).map passSteps).sum =127192369 := by decide +kernel
theorem price : ((List.finRange 24).map passCycles).sum =281535530 := by decide +kernel
end CommitGolfCandidate.Chained.BinaryMachine
