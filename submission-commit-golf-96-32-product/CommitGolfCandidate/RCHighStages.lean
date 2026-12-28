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
def gate (k : Nat) := if k=8 then 261740 else passHeader (stage k)
private theorem links : ∀ k : Fin 8,
    gate k.val=passHeader (stage k) ∧ passEnd (stage k)=gate (k.val+1) := by decide +kernel
theorem sums : bill passSteps 8=1400 ∧ bill passCycles 8=2618 ∧
    bill (fun d=>count d*Chained.calls d) 8=174 := by decide +kernel

def GateCarry (k : Nat) (t : MachineState) : Prop :=
  if k < 8 then PassCarry (stage k) t else t.getReg .x22 = BitVec.ofNat 64 rootSource

theorem passes (o : Oracle) (base : Nat→Output) (frame s : MachineState)
    (pc:s.pc=pcAt (gate 0)) (cm:Common s) (st:TreeState o.compression base frame 16 s)
    (k : Nat) (limit:k≤8) :
    ∃ t,t.pc=pcAt (gate k) ∧ Common t ∧ GateCarry k t ∧ TreeState o.compression base frame (16+k) t ∧
      Runs .commit true o s t (bill passSteps k) (bill passCycles k) (bill (fun d=>count d*Chained.calls d) k) := by
  induction k with
  | zero=>
    refine ⟨s,pc,cm,?_,st,runs_id .commit true o s⟩
    unfold GateCarry; rw [if_pos (by omega)]
    intro h17; change 17 ≤ 16 at h17; omega
  | succ k ih=>
    have hk8 : k < 8 := by omega
    obtain ⟨t,ip,ctx,gc,known,path⟩:=ih (by omega)
    have cy : PassCarry (stage k) t := by simpa [GateCarry, hk8] using gc
    have val : (stage k).val=16+k := Nat.mod_eq_of_lt (by omega)
    obtain ⟨first,last⟩:=links ⟨k,hk8⟩
    rw [first] at ip
    obtain ⟨u,ep,cm',outc,done_,step⟩:=plain_pass_carry (stage k) (by omega) (by unfold chained;omega)
      o t base frame ip ctx cy (val.symm ▸ known)
    rw [last] at ep
    rw [val] at done_
    have gc' : GateCarry (k + 1) u := by
      unfold GateCarry OutCarry at *
      by_cases hnext : k + 1 < 8
      · have hlt23 : (stage k).val < 23 := by omega
        rw [if_pos hnext]; rw [dif_pos hlt23] at outc
        have eq_st : (⟨(stage k).val + 1, by omega⟩ : Height) = stage (k + 1) := by
          apply Fin.ext; change (stage k).val + 1 = (16 + (k + 1)) % 24
          rw [val, Nat.mod_eq_of_lt (by omega)]; omega
        simpa [eq_st] using outc
      · have hge23 : ¬ (stage k).val < 23 := by omega
        rw [if_neg hnext]; rw [dif_neg hge23] at outc
        exact outc
    exact ⟨u,ep,cm',gc',done_,runs_comp path step⟩

end CommitGolfCandidate.RungC.High
