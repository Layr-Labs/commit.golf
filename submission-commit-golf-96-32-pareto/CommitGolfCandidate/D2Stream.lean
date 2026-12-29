import CommitGolfCandidate.D2Pass
import CommitGolfCandidate.D2Init
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Chained (calls Output)
open S5Machine (pcAt count TreeState)
def layer (k : Nat) : Layer := ⟨k%10,by omega⟩
def charged (f : Layer→Nat) : Nat→Nat | 0=>0 | k+1=>charged f k+f (layer k)
def totalQ (l : Layer) := count (height l)*calls (height l)
def gate (k : Nat) := if k=10 then 241946 else entry (layer k)
private theorem link : ∀ l:Layer,gate l.val=entry l ∧ ending l=gate (l.val+1) := by decide +kernel
private theorem sums : charged stageSteps 10=3158495 ∧ charged totalQ 10=1048787 := by decide +kernel
theorem high (o : Oracle) (base : Nat→Output) (s : MachineState) (pc:s.pc=pcAt 230529)
    (low:TreeState o.compression base s 6 s) (blank:∀ a n,5360324992≤a → a+n≤5905584160 → readBuffer s a n=0) :
    ∃ u,Run o s u 3158509 10500018 1048787 ∧ u.pc=pcAt 241946 ∧ Mode u ∧ TreeState o.compression base s 16 u := by
  obtain ⟨a,start,pa,mode,frame⟩:=init o s pc
  have st:=lowFrame low frame
  have fresh:Fresh (words a) (floorAt 6 0):=by
    intro i lo hi
    change 5360324992≤8*i at lo
    unfold Ceiling at hi
    have z:=blank (8*i) 8 lo (by omega)
    exact (S5Machine.read_word a _ (by omega)).symm.trans ((frame _ _ (by unfold S5Machine.scratchBase;omega)).trans z)
  have chain (k : Nat) (bound:k≤10) :
      ∃ t,Run o a t (charged stageSteps k) (charged stageSteps k+7*charged totalQ k) (charged totalQ k) ∧
      t.pc=pcAt (gate k) ∧ Mode t ∧ TreeState o.compression base s (6+k) t ∧ Fresh (words t) (floorAt (6+k) 0) := by
    induction k with
    | zero=>exact ⟨a,S5Machine.runs_id .commit true o a,pa,mode,st,fresh⟩
    | succ k ih=>
      have small:k<10:=by omega
      let l:=layer k
      have lv:l.val=k:=Nat.mod_eq_of_lt small
      have h:(height l).val=6+k:=congrArg (6+·) lv
      obtain ⟨b,go,pb,mb,previous,empty⟩:=ih small.le
      obtain ⟨loc,end_⟩:=link l
      rw [lv] at loc end_
      obtain ⟨t,run,pt,mt,tree,blank⟩:=stage o l b s base (pb.trans (congrArg pcAt loc)) mb (h.symm ▸ previous) (h.symm ▸ empty)
      rw [h] at tree blank
      refine ⟨t,?_,pt.trans (congrArg pcAt end_),mt,tree,blank⟩
      have total:=S5Machine.runs_comp go run
      change Run o a t (charged stageSteps k+stageSteps l) ((charged stageSteps k+stageSteps l)+7*(charged totalQ k+totalQ l)) (charged totalQ k+totalQ l)
      simpa only [totalQ,Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using total
  obtain ⟨t,run,ep,mt,tree,_⟩:=chain 10 le_rfl
  rw [sums.1,sums.2] at run
  exact ⟨t,S5Machine.runs_comp start run,ep,mt,tree⟩
end CommitGolfCandidate.RungD.Stream
