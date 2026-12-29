import CommitGolfCandidate.D2RoundsFirst
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 750000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Chained (Height Output calls)
open S5Machine (pcAt dstAddr srcAddr tagWord tagStore count)
open S4.Machine (W)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
private theorem part4 : Checks 4 := by decide +kernel
private theorem part5 : Checks 5 := by decide +kernel
private theorem part6 : Checks 6 := by decide +kernel
private theorem part7 : Checks 7 := by decide +kernel
theorem roundsROM (l : Layer) (nz:l.val≠0) (tail : Bool) (b : Nat)
    (last : tail=true → b=count (height l)/42) (j : Fin 42) (ok : j.val<validLanes l tail) :
    RoundSites l tail (bankIndex (height l) b) j.val := by
  have h : Checks l := by
    revert nz
    fin_cases l
    · intro nz;exact (nz rfl).elim
    · intro _;exact roundTable1
    · intro _;exact roundTable2
    · intro _;exact roundTable3
    · intro _;exact part4
    · intro _;exact part5
    · intro _;exact part6
    · intro _;exact part7
  have phase : tail=true → bankIndex (height l) b=0 := by
    intro t;rw [last t];exact bankEndPhase l
  exact h tail ⟨bankIndex (height l) b,bankIndex_lt (height l) b⟩ phase j ok
end CommitGolfCandidate.RungD.Stream
