import CommitGolfCandidate.R5Prologue
import CommitGolfCandidate.S5PlainPass
import CommitGolfCandidate.S5Exit

set_option Elab.async false
set_option maxHeartbeats 4000000
namespace CommitGolfCandidate.RungC.High
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp S5Machine
open Chained (Height Output)
attribute [local irreducible] execute readBuffer treeNode

def stage (k : Nat) : Height := ⟨(16+k)%24,by omega⟩
def bill (f : Height→Nat) : Nat→Nat
  | 0=>0
  | k+1=>bill f k+f (stage k)
def gate (k : Nat) := if k=8 then 121055 else passHeader (stage k)
private theorem links : ∀ k : Fin 8,
    gate k.val=passHeader (stage k) ∧ passEnd (stage k)=gate (k.val+1) := by decide +kernel
theorem sums : bill passSteps 8=1454 ∧ bill passCycles 8=2672 ∧
    bill (fun d=>count d*Chained.calls d) 8=174 := by decide +kernel
theorem passes (o : Oracle) (base : Nat→Output) (frame s : MachineState)
    (pc:s.pc=pcAt (gate 0)) (cm:Common s) (st:TreeState o.compression base frame 16 s)
    (k : Nat) (limit:k≤8) :
    ∃ t,t.pc=pcAt (gate k) ∧ Common t ∧ TreeState o.compression base frame (16+k) t ∧
      Runs .commit true o s t (bill passSteps k) (bill passCycles k) (bill (fun d=>count d*Chained.calls d) k) := by
  induction k with
  | zero=>exact ⟨s,pc,cm,st,runs_id .commit true o s⟩
  | succ k ih=>
    obtain ⟨t,ip,ctx,known,path⟩:=ih (by omega)
    have val : (stage k).val=16+k := Nat.mod_eq_of_lt (by omega)
    obtain ⟨first,last⟩:=links ⟨k,by omega⟩
    rw [first] at ip
    have law : StageLaw (stage k) := plain_pass _ (by omega) (by unfold chained;omega)
    obtain ⟨u,ep,cm',done_,step⟩:=law o t base frame ip ctx (val.symm ▸ known)
    rw [last] at ep
    rw [val] at done_
    exact ⟨u,ep,cm',done_,runs_comp path step⟩

end CommitGolfCandidate.RungC.High
