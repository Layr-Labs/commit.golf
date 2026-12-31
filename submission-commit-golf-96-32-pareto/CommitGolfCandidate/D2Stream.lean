import CommitGolfCandidate.D2Pass
import CommitGolfCandidate.D2Layer0
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Chained (calls Output)
open S5Machine (pcAt count TreeState)
def layer (k : Nat) : Layer := ⟨k%8,by omega⟩
-- Layers 1..7 run the tagged-lane stage; layer 0 runs `stage0`.
def charged (f : Layer→Nat) : Nat→Nat | 0=>0 | k+1=>charged f k+f (layer (k+1))
def totalQ (l : Layer) := count (height l)*calls (height l)
def gate (k : Nat) := if k=8 then 262115 else entry (layer k)
private theorem link : ∀ l:Layer,gate l.val=entry l ∧ ending l=gate (l.val+1) := by decide +kernel
private theorem sums : charged stageSteps 7=482383 ∧ charged totalQ 7=170193 ∧ stage0Steps=219355 ∧
    count (height 0)*calls (height 0)=43692 := by decide +kernel
theorem high (o : Oracle) (base : Nat→Output) (s : MachineState) (pc:s.pc=pcAt 228095) (md:Mode s)
    (cursors:s.getReg .x10=5364519328 ∧ s.getReg .x12=5366616480)
    (low:TreeState o.compression base s 8 s) (blank:∀ a n,5366616544≤a → a+n≤5905584160 → readBuffer s a n=0)
    (pristine:∀ a n,7650410528≤a → a+n≤7650410624 → readBuffer s a n=0) :
    ∃ u,Run o s u 701742 2198937 213885 ∧ u.pc=pcAt 262115 ∧ Mode u ∧ u.getReg .x27=4032 ∧ CarryOut 15 u ∧ TreeState o.compression base s 16 u := by
  obtain ⟨a,start,pa,mode,x24,ptrs,frame,lo,hi⟩:=init o s pc md cursors pristine
  have st:=lowFrame low frame
  have fresh:Fresh (words a) (floorAt 8 0):=by
    intro i lo hi
    change 5366616544≤8*i at lo
    unfold Ceiling at hi
    have z:=blank (8*i) 8 lo (by omega)
    exact (S5Machine.read_word a _ (by omega)).symm.trans ((frame _ _ (by unfold S5Machine.scratchBase;omega)).trans z)
  obtain ⟨a0,first,p0,m0,x0,y0,t0,f0,c0⟩:=stage0 o a s base pa mode ptrs x24 st fresh lo hi
  have chain (k : Nat) (bound:k≤7) :
      ∃ t,Run o a0 t (charged stageSteps k) (charged stageSteps k+7*charged totalQ k) (charged totalQ k) ∧
      t.pc=pcAt (gate (k+1)) ∧ Mode t ∧ t.getReg .x27=4032 ∧ t.getReg .x24=S4.Machine.W 7650410528 ∧ TreeState o.compression base s (9+k) t ∧ Fresh (words t) (floorAt (9+k) 0) ∧
      CarryOut ⟨8+k,by omega⟩ t := by
    induction k with
    | zero=>exact ⟨a0,S5Machine.runs_id .commit true o a0,p0.trans (congrArg pcAt (by decide)),m0,x0,y0,t0,f0,c0⟩
    | succ k ih=>
      have small:k+1<8:=by omega
      let l:=layer (k+1)
      have lv:l.val=k+1:=Nat.mod_eq_of_lt small
      have h:(height l).val=9+k:=by change 8+l.val=9+k;rw [lv];omega
      have hp : prevHeight l = ⟨8+k,by omega⟩ := by apply Fin.ext; simp only [prevHeight,lv]; omega
      have hq : height l = ⟨8+(k+1),by omega⟩ := by simp only [height,lv]
      obtain ⟨b,go,pb,mb,xb,yb,previous,empty,prevCarry⟩:=ih (by omega)
      obtain ⟨loc,end_⟩:=link l
      rw [lv] at loc end_
      obtain ⟨t,run,pt,mt,xt,yt,tree,blank,car⟩:=stage o l (by rw [lv];omega) b s base (pb.trans (congrArg pcAt loc)) mb xb yb
        (h.symm ▸ previous) (h.symm ▸ empty) (hp ▸ prevCarry)
      rw [h] at tree blank
      refine ⟨t,?_,pt.trans (congrArg pcAt end_),mt,xt,yt,tree,blank,hq ▸ car⟩
      have total:=S5Machine.runs_comp go run
      change Run o a0 t (charged stageSteps k+stageSteps l) ((charged stageSteps k+stageSteps l)+7*(charged totalQ k+totalQ l)) (charged totalQ k+totalQ l)
      simpa only [totalQ,Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using total
  obtain ⟨t,run,ep,mt,xt,_,tree,_,car⟩:=chain 7 le_rfl
  rw [sums.1,sums.2.1] at run
  rw [sums.2.2.1,sums.2.2.2] at first
  exact ⟨t,S5Machine.runs_comp (S5Machine.runs_comp start first) run,ep,mt,xt,car,tree⟩
end CommitGolfCandidate.RungD.Stream
